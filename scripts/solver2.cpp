#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <cstring>
#include <cstdint>
#include <csignal>
#include <cstdio>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <atomic>
#include <memory>
#include <iomanip>

using namespace std;

constexpr int MAXN = 128;

enum class SearchStatus { FOUND, IMPOSSIBLE, ABORTED };

static volatile sig_atomic_t g_sigint = 0;
void handle_sigint(int) {
    g_sigint = 1;
}

// Fill row[j] = clamp(base + ceil(p * (j - i) / q), 0, cap_hi) for j = j_start .. N-1
// Zero divisions inside the loop.
inline void fill_need_bresenham(int16_t* row, int base, int p, int q, int i, int j_start, int N, int cap_hi) {
    if (j_start >= N) return;
    if (q == 1) {
        int val = base + p * (j_start - i);
        for (int j = j_start; j < N; j++) {
            row[j] = (int16_t)(val < 0 ? 0 : (val > cap_hi ? cap_hi : val));
            val += p;
        }
        return;
    }
    int step_q = p / q;
    int step_r = p % q;
    if (step_r < 0) { step_r += q; step_q--; }

    int num = p * (j_start - i);
    int val = (num >= 0) ? (num + q - 1) / q : -((-num) / q);
    int rem = val * q - num; // 0 <= rem < q

    for (int j = j_start; j < N; j++) {
        int nd = base + val;
        row[j] = (int16_t)(nd < 0 ? 0 : (nd > cap_hi ? cap_hi : nd));
        val += step_q;
        rem -= step_r;
        if (rem < 0) {
            rem += q;
            val++;
        }
    }
}

// Tighten UB[j] <= base + ceil(p * (j - i) / q) - 1
// Returns false immediately if any UB[j] < LB[j].
inline bool tighten_ub_bresenham(int16_t* UB, const int16_t* LB, int base, int p, int q, int i, int m, int N) {
    if (q == 1) {
        int val = base + p * (m - i) - 1;
        for (int j = m; j < N; j++) {
            if (val < UB[j]) {
                UB[j] = (int16_t)val;
                if (UB[j] < LB[j]) return false;
            }
            val += p;
        }
        return true;
    }
    int step_q = p / q;
    int step_r = p % q;
    if (step_r < 0) { step_r += q; step_q--; }

    int num = p * (m - i);
    int val = (num >= 0) ? (num + q - 1) / q : -((-num) / q);
    int rem = val * q - num;

    for (int j = m; j < N; j++) {
        int ub_j = base + val - 1;
        if (ub_j < UB[j]) {
            UB[j] = (int16_t)ub_j;
            if (UB[j] < LB[j]) return false;
        }
        val += step_q;
        rem -= step_r;
        if (rem < 0) {
            rem += q;
            val++;
        }
    }
    return true;
}

// Independent O(N^3) verifier for both exact (A401614) and relaxed (M1/M2) witnesses
bool verify_witness(const int* h, int n, int expected_sum, bool exact_mode, int req_left, int req_right) {
    int sum = 0;
    for (int i = 0; i < n; i++) {
        if (h[i] < 0) return false;
        sum += h[i];
        int seen = 0;
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            int lo = min(i, j);
            int hi = max(i, j);
            bool ok = true;
            for (int k = lo + 1; k < hi; k++) {
                int lhs = (h[k] - h[lo]) * (hi - lo);
                int rhs = (h[hi] - h[lo]) * (k - lo);
                if (lhs > rhs) {
                    ok = false;
                    break;
                }
            }
            if (ok) seen++;
        }
        int needed = seen + (i == 0 ? req_left : 0) + (i == n - 1 ? req_right : 0);
        if (exact_mode) {
            if (needed != h[i]) return false;
        } else {
            if (needed > h[i]) return false;
        }
    }
    return sum == expected_sum;
}

struct Task {
    int m;
    int cur_sum;
    int jz_cnt;
    int16_t seq[MAXN];
    int16_t rem_vis[MAXN];
    int16_t max_p[MAXN];
    int16_t max_q[MAXN];
    int16_t UB[MAXN];
    int16_t just_zero[MAXN];
};

// Global proven lower bounds for relaxed subsegments
int M1_lb[MAXN + 1] = {0};
int M2_lb[MAXN + 1] = {0};
bool M1_exact[MAXN + 1] = {false};
bool M2_exact[MAXN + 1] = {false};
long long M1_cap[MAXN + 1] = {0};
long long M2_cap[MAXN + 1] = {0};

void close_bounds_superadditive(int max_r) {
    M1_lb[0] = 0;
    M2_lb[0] = 0;
    if (max_r >= 1) {
        M1_lb[1] = max(M1_lb[1], 1);
        M2_lb[1] = max(M2_lb[1], 2);
        M1_exact[1] = true;
        M2_exact[1] = true;
    }
    for (int r = 2; r <= max_r; r++) {
        if (M1_lb[r] < 2 * r - 1) M1_lb[r] = 2 * r - 1;
        if (M2_lb[r] < 2 * r) M2_lb[r] = 2 * r;
        for (int k = 1; k < r; k++) {
            int c1 = M2_lb[k] + M1_lb[r - k];
            if (c1 > M1_lb[r]) M1_lb[r] = c1;
            int c2 = M2_lb[k] + M2_lb[r - k];
            if (c2 > M2_lb[r]) M2_lb[r] = c2;
        }
        if (M2_lb[r] < M1_lb[r]) M2_lb[r] = M1_lb[r];
    }
}

uint64_t hash_bounds(int up_to) {
    uint64_t h = 14695981039346656037ULL;
    auto mix = [&](uint64_t v) {
        h ^= v;
        h *= 1099511628211ULL;
    };
    for (int r = 0; r <= up_to; r++) {
        mix((uint64_t)M1_lb[r]);
        mix((uint64_t)M2_lb[r]);
    }
    return h;
}

void load_bounds_cache(const string& path, bool verbose) {
    if (path.empty() || path == "none") return;
    ifstream in(path);
    if (!in) return;

    int loaded = 0;
    string line;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        istringstream iss(line);
        int r, lb1, ex1, lb2, ex2;
        long long c1 = 0, c2 = 0;
        if (!(iss >> r >> lb1 >> ex1 >> c1 >> lb2 >> ex2 >> c2)) continue;
        if (r < 1 || r > MAXN) continue;
        if (lb1 > M1_lb[r]) M1_lb[r] = lb1;
        if (ex1) M1_exact[r] = true;
        if (c1 > M1_cap[r]) M1_cap[r] = c1;
        if (lb2 > M2_lb[r]) M2_lb[r] = lb2;
        if (ex2) M2_exact[r] = true;
        if (c2 > M2_cap[r]) M2_cap[r] = c2;
        loaded++;
    }
    close_bounds_superadditive(MAXN);
    if (verbose && loaded > 0) {
        cout << "  [loaded " << loaded << " cached M1/M2 entries from " << path << "]\n";
        cout.flush();
    }
}

void save_bounds_cache(const string& path, int max_r) {
    if (path.empty() || path == "none") return;
    string tmp = path + ".tmp";
    ofstream out(tmp);
    if (!out) return;
    out << "# r M1_lb M1_exact M1_cap M2_lb M2_exact M2_cap\n";
    for (int r = 1; r <= max_r; r++) {
        if (M1_lb[r] == 0 && M2_lb[r] == 0) continue;
        out << r << " "
            << M1_lb[r] << " " << (M1_exact[r] ? 1 : 0) << " " << M1_cap[r] << " "
            << M2_lb[r] << " " << (M2_exact[r] ? 1 : 0) << " " << M2_cap[r] << "\n";
    }
    out.close();
    remove(path.c_str());
    rename(tmp.c_str(), path.c_str());
}

struct alignas(64) Worker {
    int N = 0;
    int target_B = 0;
    bool exact_mode = true;
    int req_left = 0;
    int req_right = 0;
    int cap_hi = MAXN;

    int16_t seq[MAXN];
    int16_t rem_vis[MAXN];
    int16_t max_p[MAXN];
    int16_t max_q[MAXN];

    // Per-depth scratch arrays
    int16_t UB_buf[MAXN][MAXN];
    int16_t LB_buf[MAXN][MAXN];
    int16_t saved_rem_buf[MAXN][MAXN];
    int16_t active_i_buf[MAXN][MAXN];
    int16_t mod_idx_buf[MAXN][MAXN];
    int16_t old_p_buf[MAXN][MAXN];
    int16_t old_q_buf[MAXN][MAXN];
    int16_t next_jz_buf[MAXN][MAXN];

    // Incremental need[i][j] table + flat undo stack
    int16_t need[MAXN][MAXN];
    vector<int16_t> need_undo;
    int16_t saved_need_i_buf[MAXN][MAXN];

    long long local_nodes = 0;
    long long batch_nodes = 0;
    long long max_nodes = 0; // 0 = unlimited
    bool local_found = false;
    int found_seq[MAXN];

    atomic<bool>* stop_flag = nullptr;
    atomic<bool>* abort_flag = nullptr;
    atomic<long long>* global_nodes = nullptr;

    bool collect_mode = false;
    int split_depth = 0;
    vector<Task>* collected_tasks = nullptr;

    Worker() {
        need_undo.reserve(65536);
    }

    inline bool check_stop() {
        local_nodes++;
        if (collect_mode) return false;
        if ((++batch_nodes & 4095LL) == 0) {
            if (global_nodes) {
                long long g = global_nodes->fetch_add(4096, memory_order_relaxed) + 4096;
                if (max_nodes > 0 && g >= max_nodes) {
                    if (abort_flag) abort_flag->store(true, memory_order_relaxed);
                    if (stop_flag) stop_flag->store(true, memory_order_relaxed);
                    return true;
                }
            }
            if (stop_flag && stop_flag->load(memory_order_relaxed)) return true;
        }
        return false;
    }

    void rebuild_need_for_task(int m) {
        for (int i = 0; i < m - 1; i++) {
            if (rem_vis[i] > 0) {
                fill_need_bresenham(need[i], seq[i], max_p[i], max_q[i], i, m, N, cap_hi);
            }
        }
    }

    void dfs(int m, int cur_sum, const int16_t* parent_UB, const int16_t* just_zero, int jz_cnt) {
        if (local_found || check_stop()) return;

        if (m == N) {
            if (cur_sum != target_B) return;
            if (exact_mode) {
                for (int i = 0; i < N; i++) {
                    if (rem_vis[i] != 0) return;
                }
            }
            local_found = true;
            for (int i = 0; i < N; i++) found_seq[i] = seq[i];
            if (stop_flag) stop_flag->store(true, memory_order_relaxed);
            return;
        }

        // m-1 always sees m
        if (m > 0 && rem_vis[m - 1] == 0) return;

        const int r = N - m;
        const int rem_budget = target_B - cur_sum;
        const int* end_M = (req_right > 0) ? M2_lb : M1_lb;

        // Immediate suffix lower bound check before touching arrays
        if (m > 0 && rem_budget < end_M[r]) return;

        int16_t* UB = UB_buf[m];
        int16_t* LB = LB_buf[m];
        if (m == 0) {
            int16_t default_ub = (int16_t)(exact_mode ? (N - 1) : target_B);
            for (int j = 0; j < N; j++) UB[j] = default_ub;
        } else {
            memcpy(UB + m, parent_UB + m, r * sizeof(int16_t));
        }

        if (N == 1) {
            LB[0] = (int16_t)(req_left + req_right);
        } else {
            for (int j = m; j < N; j++) {
                if (j == 0) LB[j] = (int16_t)(1 + req_left);
                else if (j == N - 1) LB[j] = (int16_t)(1 + req_right);
                else LB[j] = 2;
            }
        }

        // Reversal symmetry when left and right boundary requirements match (A401614 and M2)
        if (req_left == req_right && m > 0 && N > 1) {
            if (LB[N - 1] < seq[0]) LB[N - 1] = seq[0];
            if (m > 1 && N > 3 && LB[N - 1] == seq[0] && UB[N - 1] == seq[0]) {
                if (LB[N - 2] < seq[1]) LB[N - 2] = seq[1];
            }
        }

        // Exact budget check at the last building
        if (r == 1) {
            if (rem_budget < LB[m] || rem_budget > UB[m]) return;
            LB[m] = UB[m] = (int16_t)rem_budget;
        }

        if (LB[m] > UB[m]) return;

        // 1. Tighten UB for vertices whose rem_vis[i] just hit 0 at step m-1
        for (int k = 0; k < jz_cnt; k++) {
            const int i = just_zero[k];
            if (!tighten_ub_bresenham(UB, LB, seq[i], max_p[i], max_q[i], i, m, N)) return;
        }

        // 2. Collect active prefix vertices (rem_vis[i] > 0)
        int16_t* active_i = active_i_buf[m];
        int active_cnt = 0;
        int rem_sum = 0;

        for (int i = 0; i < m; i++) {
            const int rv = rem_vis[i];
            if (rv > 0) {
                rem_sum += rv;
                if (i == m - 1) {
                    if (exact_mode && rv > r) return;
                } else {
                    active_i[active_cnt++] = (int16_t)i;
                }
            }
        }

        // Exact-mode mandatory internal edges + parity check
        if (exact_mode) {
            if (rem_budget < rem_sum + 2 * (r - 1)) return;
            if ((rem_budget - rem_sum) & 1) return;
        }

        // 3. Coupled fixpoint propagation:
        //    Fast O(r * |S|) subsegment DP + budget deficit + mandatory blocking + visibility bounds
        int elev[MAXN];
        int pre_s[MAXN];
        int suf_after[MAXN];
        const int last_base_lb = 1 + req_right;

        bool changed = true;
        bool lb_dirty = true;
        while (changed) {
            changed = false;

            // (a) Subsegment DP lower bounds -> slashes UB[j]
            if (lb_dirty) {
                lb_dirty = false;
                if (m > 0) {
                    // Collect elevated columns S = { j in [m, N) : LB[j] > base_lb[j] }
                    int ec = 0;
                    for (int j = m; j < N - 1; j++) {
                        if (LB[j] > 2) elev[ec++] = j;
                    }
                    if (LB[N - 1] > last_base_lb) elev[ec++] = N - 1;

                    if (ec == 0) {
                        // Fast O(r) path: no elevated columns
                        for (int j = m; j < N; j++) {
                            int max_by_dp = rem_budget - M2_lb[j - m] - end_M[N - 1 - j];
                            if (max_by_dp < UB[j]) {
                                UB[j] = (int16_t)max_by_dp;
                                if (UB[j] < LB[j]) return;
                                changed = true;
                            }
                        }
                    } else {
                        // O(|S|^2) prefix DP on elevated columns + immediate total lower bound check
                        for (int t = 0; t < ec; t++) {
                            const int k = elev[t];
                            int best = M2_lb[k - m];
                            for (int u = 0; u < t; u++) {
                                const int ku = elev[u];
                                int cand = pre_s[u] + LB[ku] + M2_lb[k - ku - 1];
                                if (cand > best) best = cand;
                            }
                            pre_s[t] = best;
                        }

                        int pre_min_N = end_M[r];
                        for (int u = 0; u < ec; u++) {
                            const int ku = elev[u];
                            int cand = pre_s[u] + LB[ku] + end_M[N - 1 - ku];
                            if (cand > pre_min_N) pre_min_N = cand;
                        }
                        if (pre_min_N > rem_budget) return;

                        // O(|S|^2) suffix DP after each elevated column
                        for (int t = ec - 1; t >= 0; t--) {
                            const int a = elev[t] + 1;
                            int best = end_M[N - a];
                            for (int u = t + 1; u < ec; u++) {
                                const int ku = elev[u];
                                int cand = M2_lb[ku - a] + LB[ku] + suf_after[u];
                                if (cand > best) best = cand;
                            }
                            suf_after[t] = best;
                        }

                        // O(r * |S|) tightening of UB[j]
                        int split = 0; // count of u with elev[u] < j
                        for (int j = m; j < N; j++) {
                            int best_pre;
                            if (split < ec && elev[split] == j) {
                                best_pre = pre_s[split];
                            } else {
                                best_pre = M2_lb[j - m];
                                for (int u = 0; u < split; u++) {
                                    const int ku = elev[u];
                                    int cand = pre_s[u] + LB[ku] + M2_lb[j - ku - 1];
                                    if (cand > best_pre) best_pre = cand;
                                }
                            }

                            int best_suf;
                            const int a = j + 1;
                            if (split < ec && elev[split] == j) {
                                best_suf = suf_after[split];
                                split++;
                            } else {
                                best_suf = end_M[N - a];
                                for (int u = split; u < ec; u++) {
                                    const int ku = elev[u];
                                    int cand = M2_lb[ku - a] + LB[ku] + suf_after[u];
                                    if (cand > best_suf) best_suf = cand;
                                }
                            }

                            int max_by_dp = rem_budget - best_pre - best_suf;
                            if (max_by_dp < UB[j]) {
                                UB[j] = (int16_t)max_by_dp;
                                if (UB[j] < LB[j]) return;
                                changed = true;
                            }
                        }
                    }
                } else {
                    // Root node (m == 0): runs once per budget, use full general DP
                    int pre_min[MAXN + 1];
                    int suf_min[MAXN + 1];
                    pre_min[0] = 0;
                    for (int j = 1; j <= N; j++) {
                        int best = pre_min[j - 1] + LB[j - 1];
                        const bool need_R = (j < N) || (req_right > 0);
                        for (int p = 0; p < j - 1; p++) {
                            const bool need_L = (p > 0) || (req_left > 0);
                            int sb = (need_L && need_R) ? M2_lb[j - p]
                                   : ((need_L || need_R) ? M1_lb[j - p] : 0);
                            int cand = pre_min[p] + sb;
                            if (cand > best) best = cand;
                        }
                        pre_min[j] = best;
                    }
                    if (pre_min[N] > rem_budget) return;

                    suf_min[N] = 0;
                    for (int k = N - 1; k >= 0; k--) {
                        int best = LB[k] + suf_min[k + 1];
                        const bool need_L = (k > 0) || (req_left > 0);
                        for (int q = k + 2; q <= N; q++) {
                            const bool need_R = (q < N) || (req_right > 0);
                            int sb = (need_L && need_R) ? M2_lb[q - k]
                                   : ((need_L || need_R) ? M1_lb[q - k] : 0);
                            int cand = sb + suf_min[q];
                            if (cand > best) best = cand;
                        }
                        suf_min[k] = best;
                    }
                    if (suf_min[0] > rem_budget) return;

                    for (int j = 0; j < N; j++) {
                        int max_by_dp = rem_budget - pre_min[j] - suf_min[j + 1];
                        if (max_by_dp < UB[j]) {
                            UB[j] = (int16_t)max_by_dp;
                            if (UB[j] < LB[j]) return;
                            changed = true;
                        }
                    }
                }
            }

            // (b) Budget deficit bound from sum_ub
            int sum_ub = 0;
            for (int j = m; j < N; j++) {
                if (LB[j] > UB[j]) return;
                sum_ub += UB[j];
            }
            if (sum_ub < rem_budget) return;

            const int deficit = sum_ub - rem_budget;
            for (int j = m; j < N; j++) {
                int min_by_budget = UB[j] - deficit;
                if (min_by_budget > LB[j]) {
                    LB[j] = (int16_t)min_by_budget;
                    if (LB[j] > UB[j]) return;
                    changed = true;
                    lb_dirty = true;
                }
            }

            // (c) If m-1 has only 1 remaining visibility, m MUST strictly block (m-1, m+1)
            if (m > 0 && m < N - 1 && rem_vis[m - 1] == 1) {
                int min_block = (seq[m - 1] + LB[m + 1]) / 2 + 1;
                if (min_block > LB[m]) {
                    LB[m] = (int16_t)min_block;
                    if (LB[m] > UB[m]) return;
                    changed = true;
                    lb_dirty = true;
                }
            }

            // (d) Direct visibility bounds on column m using cached need[i][m]
            if (m > 0) {
                int min_vis_left = 1; // always sees m-1
                int max_vis_left = 1;
                for (int idx = 0; idx < active_cnt; idx++) {
                    const int nd = need[active_i[idx]][m];
                    if (nd <= LB[m]) min_vis_left++;
                    if (nd <= UB[m]) max_vis_left++;
                }
                const int min_req_m = min_vis_left + (m < N - 1 ? 1 : 0) + (m == N - 1 ? req_right : 0);
                if (min_req_m > LB[m]) {
                    LB[m] = (int16_t)min_req_m;
                    if (LB[m] > UB[m]) return;
                    changed = true;
                    lb_dirty = true;
                }
                if (exact_mode) {
                    const int max_req_m = max_vis_left + (N - 1 - m);
                    if (max_req_m < UB[m]) {
                        UB[m] = (int16_t)max_req_m;
                        if (LB[m] > UB[m]) return;
                        changed = true;
                    }
                }
            }

            // (e) Exact-mode active visibility propagation
            if (exact_mode) {
                for (int idx = 0; idx < active_cnt; idx++) {
                    const int i = active_i[idx];
                    const int req = rem_vis[i];
                    int can_count = 0;
                    const int16_t* row = need[i];
                    for (int j = m; j < N; j++) {
                        if (row[j] <= UB[j]) can_count++;
                    }
                    if (can_count < req) return;
                    if (can_count == req) {
                        for (int j = m; j < N; j++) {
                            const int nd = row[j];
                            if (nd <= UB[j] && nd > LB[j]) {
                                LB[j] = (int16_t)nd;
                                if (LB[j] > UB[j]) return;
                                changed = true;
                                lb_dirty = true;
                            }
                        }
                    }
                }
            }
        }

        // 4. Exact-mode per-column edge capacity check
        if (exact_mode) {
            int max_absorb = 0;
            const int m1_active = (m > 0 && rem_vis[m - 1] > 0) ? 1 : 0;
            for (int j = m; j < N; j++) {
                int can_see_j = m1_active;
                for (int idx = 0; idx < active_cnt; idx++) {
                    if (need[active_i[idx]][j] <= UB[j]) can_see_j++;
                }
                int deg_cap = UB[j] - (j < N - 1 ? 1 : 0);
                if (deg_cap < 0) deg_cap = 0;
                max_absorb += (can_see_j < deg_cap) ? can_see_j : deg_cap;
            }
            if (rem_sum > max_absorb) return;
        }

        // 5. Branch on v in [LB[m], UB[m]]
        int16_t* saved_rem = saved_rem_buf[m];
        if (m > 0) memcpy(saved_rem, rem_vis, m * sizeof(int16_t));

        int16_t* mod_idx = mod_idx_buf[m];
        int16_t* old_p = old_p_buf[m];
        int16_t* old_q = old_q_buf[m];
        int16_t* next_jz = next_jz_buf[m];
        int16_t* saved_need_i = saved_need_i_buf[m];

        const int min_rem_m = (m < N - 1) ? 1 : 0;
        const int max_rem_m = N - 1 - m;
        const int ext_m = (m == 0 ? req_left : 0) + (m == N - 1 ? req_right : 0);
        const int suffix_len = N - (m + 1);
        const size_t undo_base = need_undo.size();

        for (int v = LB[m]; v <= UB[m]; v++) {
            seq[m] = (int16_t)v;
            int vis_left = 0;
            bool ok = true;
            int mod_cnt = 0;
            int next_jz_cnt = 0;
            int saved_need_cnt = 0;

            for (int i = 0; i < m; i++) {
                const int dy = v - seq[i];
                const int dx = m - i;
                if (i == m - 1 || dy * max_q[i] >= max_p[i] * dx) {
                    if (saved_rem[i] == 0) {
                        ok = false;
                        break;
                    }
                    vis_left++;
                    const int nr = saved_rem[i] - 1;
                    rem_vis[i] = (int16_t)nr;
                    if (nr == 0) next_jz[next_jz_cnt++] = (int16_t)i;

                    mod_idx[mod_cnt] = (int16_t)i;
                    old_p[mod_cnt] = max_p[i];
                    old_q[mod_cnt] = max_q[i];
                    mod_cnt++;
                    max_p[i] = (int16_t)dy;
                    max_q[i] = (int16_t)dx;
                }
            }

            if (ok) {
                const int rem_m = v - vis_left - ext_m;
                const bool rem_ok = exact_mode
                    ? (rem_m >= min_rem_m && rem_m <= max_rem_m)
                    : (rem_m >= min_rem_m);
                if (rem_ok) {
                    rem_vis[m] = (int16_t)rem_m;
                    if (collect_mode && m + 1 == split_depth) {
                        Task t;
                        t.m = m + 1;
                        t.cur_sum = cur_sum + v;
                        t.jz_cnt = next_jz_cnt;
                        memcpy(t.seq, seq, (m + 1) * sizeof(int16_t));
                        memcpy(t.rem_vis, rem_vis, (m + 1) * sizeof(int16_t));
                        memcpy(t.max_p, max_p, (m + 1) * sizeof(int16_t));
                        memcpy(t.max_q, max_q, (m + 1) * sizeof(int16_t));
                        if (suffix_len > 0) memcpy(t.UB + m + 1, UB + m + 1, suffix_len * sizeof(int16_t));
                        if (next_jz_cnt > 0) memcpy(t.just_zero, next_jz, next_jz_cnt * sizeof(int16_t));
                        collected_tasks->push_back(t);
                    } else {
                        // Incrementally update need[i][m+1 .. N-1] ONLY for modified active i
                        if (suffix_len > 0) {
                            for (int k = 0; k < mod_cnt; k++) {
                                const int i = mod_idx[k];
                                if (rem_vis[i] > 0) {
                                    if (i < m - 1) {
                                        size_t pos = need_undo.size();
                                        need_undo.resize(pos + suffix_len);
                                        memcpy(need_undo.data() + pos, need[i] + m + 1, suffix_len * sizeof(int16_t));
                                        saved_need_i[saved_need_cnt++] = (int16_t)i;
                                    }
                                    fill_need_bresenham(need[i], seq[i], max_p[i], max_q[i], i, m + 1, N, cap_hi);
                                }
                            }
                        }

                        dfs(m + 1, cur_sum + v, UB, next_jz, next_jz_cnt);

                        // Restore saved need rows
                        if (saved_need_cnt > 0) {
                            size_t pos = undo_base;
                            for (int k = 0; k < saved_need_cnt; k++) {
                                const int i = saved_need_i[k];
                                memcpy(need[i] + m + 1, need_undo.data() + pos, suffix_len * sizeof(int16_t));
                                pos += suffix_len;
                            }
                            need_undo.resize(undo_base);
                        }

                        if (local_found) return;
                    }
                }
            }

            for (int k = 0; k < mod_cnt; k++) {
                const int i = mod_idx[k];
                rem_vis[i] = saved_rem[i];
                max_p[i] = old_p[k];
                max_q[i] = old_q[k];
            }
        }
    }

    void run_task(const Task& t) {
        memcpy(seq, t.seq, t.m * sizeof(int16_t));
        memcpy(rem_vis, t.rem_vis, t.m * sizeof(int16_t));
        memcpy(max_p, t.max_p, t.m * sizeof(int16_t));
        memcpy(max_q, t.max_q, t.m * sizeof(int16_t));
        rebuild_need_for_task(t.m);
        dfs(t.m, t.cur_sum, t.UB, t.just_zero, t.jz_cnt);
    }
};

// Checkpoint helpers (per-budget resume)
void save_checkpoint(const string& path, int n, int b, bool exact_mode,
                     int req_left, int req_right, uint64_t bhash,
                     size_t total_tasks, long long nodes_so_far,
                     const vector<atomic<uint8_t>>& task_done) {
    if (path.empty()) return;
    string tmp = path + ".tmp";
    ofstream out(tmp);
    if (!out) return;
    out << "CKPT1 " << n << " " << b << " " << (exact_mode ? 1 : 0) << " "
        << req_left << " " << req_right << " " << bhash << " "
        << total_tasks << " " << nodes_so_far << "\n";
    for (size_t i = 0; i < total_tasks; i++) {
        out.put(task_done[i].load(memory_order_relaxed) ? '1' : '0');
    }
    out << "\n";
    out.close();
    remove(path.c_str());
    rename(tmp.c_str(), path.c_str());
}

bool load_checkpoint(const string& path, int n, int b, bool exact_mode,
                     int req_left, int req_right, uint64_t bhash,
                     size_t total_tasks, long long& out_nodes,
                     vector<atomic<uint8_t>>& task_done, size_t& out_done_cnt) {
    if (path.empty()) return false;
    ifstream in(path);
    if (!in) return false;
    string magic;
    int cn, cb, cex, cl, cr;
    uint64_t chash;
    size_t ctotal;
    long long cnodes;
    if (!(in >> magic >> cn >> cb >> cex >> cl >> cr >> chash >> ctotal >> cnodes)) return false;
    if (magic != "CKPT1" || cn != n || cb != b || cex != (exact_mode ? 1 : 0) ||
        cl != req_left || cr != req_right || chash != bhash || ctotal != total_tasks) {
        return false;
    }
    string bits;
    if (!(in >> bits) || bits.size() != total_tasks) return false;
    size_t done_cnt = 0;
    for (size_t i = 0; i < total_tasks; i++) {
        uint8_t d = (bits[i] == '1') ? 1 : 0;
        task_done[i].store(d, memory_order_relaxed);
        done_cnt += d;
    }
    out_nodes = cnodes;
    out_done_cnt = done_cnt;
    return true;
}

// Persistent thread pool with coordinator-driven periodic checkpointing & SIGINT handling
class ThreadPool {
public:
    int num_threads;
    vector<unique_ptr<Worker>> workers;
    unique_ptr<Worker> master;
    vector<thread> threads;

    mutex mtx;
    condition_variable cv_start;
    condition_variable cv_done;
    int generation = 0;
    int active_workers = 0;
    bool shutdown = false;

    const vector<Task>* cur_tasks = nullptr;
    vector<atomic<uint8_t>>* cur_done = nullptr;
    atomic<size_t> next_task{0};
    atomic<bool> stop_flag{false};
    atomic<bool> abort_flag{false};
    atomic<long long> global_nodes{0};

    explicit ThreadPool(int nt) : num_threads(max(1, nt)) {
        master = make_unique<Worker>();
        workers.resize(num_threads);
        for (int i = 0; i < num_threads; i++) {
            workers[i] = make_unique<Worker>();
        }
        for (int t = 0; t < num_threads; t++) {
            threads.emplace_back([this, t]() { worker_loop(t); });
        }
    }

    ~ThreadPool() {
        {
            lock_guard<mutex> lk(mtx);
            shutdown = true;
            generation++;
        }
        cv_start.notify_all();
        for (auto& th : threads) th.join();
    }

    void run_parallel(int n, int b, bool exact_mode, int req_left, int req_right,
                      long long max_nodes, const vector<Task>& tasks,
                      vector<atomic<uint8_t>>& task_done,
                      const string& ckpt_path, int ckpt_sec, uint64_t bhash,
                      long long prior_nodes, bool show_timing) {
        cur_tasks = &tasks;
        cur_done = &task_done;
        next_task.store(0, memory_order_relaxed);
        stop_flag.store(false, memory_order_relaxed);
        abort_flag.store(false, memory_order_relaxed);
        global_nodes.store(0, memory_order_relaxed);

        int cap_hi = exact_mode ? (n + 1) : (b + 1);
        for (int t = 0; t < num_threads; t++) {
            auto& w = workers[t];
            w->N = n;
            w->target_B = b;
            w->exact_mode = exact_mode;
            w->req_left = req_left;
            w->req_right = req_right;
            w->cap_hi = cap_hi;
            w->local_nodes = 0;
            w->batch_nodes = 0;
            w->max_nodes = max_nodes;
            w->local_found = false;
            w->stop_flag = &stop_flag;
            w->abort_flag = &abort_flag;
            w->global_nodes = &global_nodes;
            w->collect_mode = false;
            w->need_undo.clear();
        }

        {
            lock_guard<mutex> lk(mtx);
            active_workers = num_threads;
            generation++;
        }
        cv_start.notify_all();

        auto last_ckpt = chrono::steady_clock::now();
        {
            unique_lock<mutex> lk(mtx);
            while (active_workers > 0) {
                cv_done.wait_for(lk, chrono::seconds(1));
                if (g_sigint) {
                    abort_flag.store(true, memory_order_relaxed);
                    stop_flag.store(true, memory_order_relaxed);
                }
                if (!ckpt_path.empty() && active_workers > 0) {
                    auto now = chrono::steady_clock::now();
                    if (chrono::duration_cast<chrono::seconds>(now - last_ckpt).count() >= ckpt_sec) {
                        last_ckpt = now;
                        long long cur_n = prior_nodes + global_nodes.load(memory_order_relaxed);
                        save_checkpoint(ckpt_path, n, b, exact_mode, req_left, req_right,
                                        bhash, tasks.size(), cur_n, task_done);
                        if (show_timing) {
                            size_t done_cnt = 0;
                            for (size_t i = 0; i < tasks.size(); i++) {
                                done_cnt += task_done[i].load(memory_order_relaxed);
                            }
                            cout << "  [ckpt n=" << n << ", B=" << b << ": "
                                 << done_cnt << "/" << tasks.size() << " tasks, ~"
                                 << cur_n << " nodes]\n";
                            cout.flush();
                        }
                    }
                }
            }
        }

        if (!ckpt_path.empty() && g_sigint) {
            long long cur_n = prior_nodes;
            for (int t = 0; t < num_threads; t++) cur_n += workers[t]->local_nodes;
            save_checkpoint(ckpt_path, n, b, exact_mode, req_left, req_right,
                            bhash, tasks.size(), cur_n, task_done);
            cout << "  [SIGINT: checkpoint saved to " << ckpt_path << "]\n";
            cout.flush();
        }
    }

private:
    void execute_worker(int tid) {
        Worker* w = workers[tid].get();
        const auto& tasks = *cur_tasks;
        auto& done = *cur_done;
        const size_t ntasks = tasks.size();
        while (!stop_flag.load(memory_order_relaxed)) {
            size_t idx = next_task.fetch_add(1, memory_order_relaxed);
            if (idx >= ntasks) break;
            if (done[idx].load(memory_order_relaxed)) continue;
            w->run_task(tasks[idx]);
            if (w->local_found) break;
            if (!stop_flag.load(memory_order_relaxed)) {
                done[idx].store(1, memory_order_relaxed);
            }
        }
    }

    void worker_loop(int tid) {
        int seen_gen = 0;
        while (true) {
            {
                unique_lock<mutex> lk(mtx);
                cv_start.wait(lk, [this, seen_gen]() { return generation != seen_gen; });
                if (shutdown) return;
                seen_gen = generation;
            }
            execute_worker(tid);
            {
                lock_guard<mutex> lk(mtx);
                if (--active_workers == 0) cv_done.notify_one();
            }
        }
    }
};

SearchStatus search_budget(ThreadPool& pool, int n, int b, bool exact_mode,
                           int req_left, int req_right, long long max_nodes,
                           const string& ckpt_path, int ckpt_sec, bool show_timing,
                           long long& out_nodes, int out_seq[MAXN]) {
    Worker* master = pool.master.get();
    master->N = n;
    master->target_B = b;
    master->exact_mode = exact_mode;
    master->req_left = req_left;
    master->req_right = req_right;
    master->cap_hi = exact_mode ? (n + 1) : (b + 1);
    master->local_nodes = 0;
    master->batch_nodes = 0;
    master->max_nodes = max_nodes;
    master->local_found = false;
    master->need_undo.clear();

    // Fast single-threaded path for small n or 1 thread (without checkpointing)
    if ((pool.num_threads <= 1 && ckpt_path.empty()) || n <= 8) {
        atomic<bool> stop_flag{false};
        atomic<bool> abort_flag{false};
        atomic<long long> global_nodes{0};
        master->stop_flag = &stop_flag;
        master->abort_flag = &abort_flag;
        master->global_nodes = &global_nodes;
        master->collect_mode = false;

        master->dfs(0, 0, nullptr, nullptr, 0);
        out_nodes = master->local_nodes;
        if (master->local_found) {
            memcpy(out_seq, master->found_seq, n * sizeof(int));
            return SearchStatus::FOUND;
        }
        return (abort_flag.load() || g_sigint) ? SearchStatus::ABORTED : SearchStatus::IMPOSSIBLE;
    }

    // Deterministic single-pass BFS frontier expansion
    vector<Task> frontier, next_frontier;
    long long collect_nodes = 0;
    const size_t target_tasks = (n >= 40)
        ? max((size_t)pool.num_threads * 64, (size_t)512)
        : (size_t)pool.num_threads * 32;
    const int max_split_depth = min((n >= 40 ? 10 : 8), n - 2);

    master->collect_mode = true;
    master->split_depth = 1;
    master->collected_tasks = &frontier;
    master->stop_flag = nullptr;
    master->abort_flag = nullptr;
    master->global_nodes = nullptr;
    master->dfs(0, 0, nullptr, nullptr, 0);
    collect_nodes += master->local_nodes;
    if (master->local_found) {
        out_nodes = collect_nodes;
        memcpy(out_seq, master->found_seq, n * sizeof(int));
        return SearchStatus::FOUND;
    }

    for (int depth = 1; depth < max_split_depth && !frontier.empty() && frontier.size() < target_tasks; depth++) {
        next_frontier.clear();
        master->local_nodes = 0;
        master->local_found = false;
        master->collect_mode = true;
        master->split_depth = depth + 1;
        master->collected_tasks = &next_frontier;

        for (const auto& t : frontier) {
            master->run_task(t);
            if (master->local_found) {
                out_nodes = collect_nodes + master->local_nodes;
                memcpy(out_seq, master->found_seq, n * sizeof(int));
                return SearchStatus::FOUND;
            }
        }
        collect_nodes += master->local_nodes;
        frontier.swap(next_frontier);
    }

    if (frontier.empty()) {
        out_nodes = collect_nodes;
        return SearchStatus::IMPOSSIBLE;
    }

    long long rem_node_limit = 0;
    if (max_nodes > 0) {
        if (collect_nodes >= max_nodes) {
            out_nodes = collect_nodes;
            return SearchStatus::ABORTED;
        }
        rem_node_limit = max_nodes - collect_nodes;
    }

    vector<atomic<uint8_t>> task_done(frontier.size());
    for (auto& d : task_done) d.store(0, memory_order_relaxed);

    uint64_t bhash = hash_bounds(n);
    long long prior_nodes = collect_nodes;
    if (!ckpt_path.empty()) {
        long long ckpt_nodes = 0;
        size_t done_cnt = 0;
        if (load_checkpoint(ckpt_path, n, b, exact_mode, req_left, req_right,
                            bhash, frontier.size(), ckpt_nodes, task_done, done_cnt)) {
            prior_nodes = ckpt_nodes;
            if (show_timing) {
                cout << "  [resumed n=" << n << ", B=" << b << " from " << ckpt_path
                     << ": " << done_cnt << "/" << frontier.size() << " tasks done]\n";
                cout.flush();
            }
        }
    }

    pool.run_parallel(n, b, exact_mode, req_left, req_right, rem_node_limit,
                      frontier, task_done, ckpt_path, ckpt_sec, bhash, prior_nodes, show_timing);

    out_nodes = prior_nodes;
    bool found = false;
    for (int t = 0; t < pool.num_threads; t++) {
        out_nodes += pool.workers[t]->local_nodes;
        if (!found && pool.workers[t]->local_found) {
            found = true;
            memcpy(out_seq, pool.workers[t]->found_seq, n * sizeof(int));
        }
    }

    if (found) {
        if (!ckpt_path.empty()) remove(ckpt_path.c_str());
        return SearchStatus::FOUND;
    }
    if (pool.abort_flag.load() || g_sigint) return SearchStatus::ABORTED;
    if (!ckpt_path.empty()) remove(ckpt_path.c_str());
    return SearchStatus::IMPOSSIBLE;
}

// Compute or upgrade proven lower bounds M1_lb[1..target_r] and M2_lb[1..target_r]
void precompute_subsegment_bounds(ThreadPool& pool, int target_r, int exact_limit,
                                  long long m_node_cap, const string& cache_path, bool show_timing) {
    close_bounds_superadditive(max(target_r, MAXN));
    auto t_start = chrono::steady_clock::now();
    int witness[MAXN];
    bool any_work = false;

    for (int r = 2; r <= target_r && !g_sigint; r++) {
        if (r > exact_limit) continue;

        bool need_m1 = !M1_exact[r] && (m_node_cap == 0 || m_node_cap > M1_cap[r]);
        bool need_m2 = !M2_exact[r] && (m_node_cap == 0 || m_node_cap > M2_cap[r]);
        if (!need_m1 && !need_m2) continue;

        any_work = true;
        long long n1_total = 0, n2_total = 0;

        if (need_m1) {
            int b1 = M1_lb[r];
            while (!g_sigint) {
                long long nodes = 0;
                SearchStatus st = search_budget(pool, r, b1, false, 1, 0, m_node_cap, "", 30, false, nodes, witness);
                n1_total += nodes;
                if (st == SearchStatus::FOUND) {
                    if (!verify_witness(witness, r, b1, false, 1, 0)) {
                        cerr << "// INTERNAL ERROR: M1(" << r << ") witness invalid!\n";
                        exit(1);
                    }
                    M1_lb[r] = b1;
                    M1_exact[r] = true;
                    M1_cap[r] = m_node_cap;
                    break;
                } else if (st == SearchStatus::IMPOSSIBLE) {
                    b1++;
                    M1_lb[r] = b1;
                } else {
                    M1_lb[r] = b1;
                    if (!g_sigint && m_node_cap > M1_cap[r]) M1_cap[r] = m_node_cap;
                    break;
                }
            }
            close_bounds_superadditive(MAXN);
        }

        if (need_m2 && !g_sigint) {
            int b2 = max(M2_lb[r], M1_lb[r]);
            while (!g_sigint) {
                long long nodes = 0;
                SearchStatus st = search_budget(pool, r, b2, false, 1, 1, m_node_cap, "", 30, false, nodes, witness);
                n2_total += nodes;
                if (st == SearchStatus::FOUND) {
                    if (!verify_witness(witness, r, b2, false, 1, 1)) {
                        cerr << "// INTERNAL ERROR: M2(" << r << ") witness invalid!\n";
                        exit(1);
                    }
                    M2_lb[r] = b2;
                    M2_exact[r] = true;
                    M2_cap[r] = m_node_cap;
                    break;
                } else if (st == SearchStatus::IMPOSSIBLE) {
                    b2++;
                    M2_lb[r] = b2;
                } else {
                    M2_lb[r] = b2;
                    if (!g_sigint && m_node_cap > M2_cap[r]) M2_cap[r] = m_node_cap;
                    break;
                }
            }
            close_bounds_superadditive(MAXN);
        }

        save_bounds_cache(cache_path, MAXN);

        if (show_timing) {
            cout << "  [precomp r=" << r
                 << ": M1" << (M1_exact[r] ? "=" : ">=") << M1_lb[r] << " (" << n1_total << "n)"
                 << ", M2" << (M2_exact[r] ? "=" : ">=") << M2_lb[r] << " (" << n2_total << "n)]\n";
            cout.flush();
        }
    }

    if (show_timing && any_work) {
        auto t_end = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t_end - t_start).count();
        cout << fixed << setprecision(2)
             << "  [precomp up to r=" << target_r << " done in " << ms << "ms]\n";
        cout.flush();
    }
}

void solve_for_n(ThreadPool& pool, int n, int start_b, int max_b,
                 int exact_m_limit, long long m_node_cap,
                 const string& cache_path, const string& ckpt_path, int ckpt_sec,
                 bool show_timing) {
    if (n < 0 || n >= MAXN) {
        cout << "// ERROR: n=" << n << " out of valid range [0, " << MAXN - 1 << "]\n";
        cout.flush();
        return;
    }

    if (n <= 1) {
        cout << "a(" << n << ") = 0";
        if (n == 1) cout << "  witness: 0";
        cout << "\n";
        cout.flush();
        return;
    }

    precompute_subsegment_bounds(pool, n - 1, exact_m_limit, m_node_cap, cache_path, show_timing);
    if (g_sigint) return;

    int lb_b = 2 * n - 2;
    for (int k = 1; k < n; k++) {
        lb_b = max(lb_b, M1_lb[k] + M1_lb[n - k]);
    }
    int b = max(lb_b, start_b);
    if (b & 1) b++;

    auto t_total0 = chrono::steady_clock::now();
    long long total_nodes = 0;
    int witness[MAXN];

    for (; (max_b < 0 || b <= max_b) && !g_sigint; b += 2) {
        long long nodes = 0;
        auto t0 = chrono::steady_clock::now();
        SearchStatus st = search_budget(pool, n, b, true, 0, 0, 0,
                                        ckpt_path, ckpt_sec, show_timing, nodes, witness);
        auto t1 = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t1 - t0).count();
        double mnps = (ms > 0.0) ? (nodes / (ms * 1000.0)) : 0.0;
        total_nodes += nodes;

        if (st == SearchStatus::ABORTED) {
            cout << "// INTERRUPTED at n=" << n << ", B=" << b << " (nodes=" << nodes << ")\n";
            cout.flush();
            return;
        }

        if (show_timing && st == SearchStatus::IMPOSSIBLE) {
            cout << fixed << setprecision(2)
                 << "  [n=" << n << ", B=" << b << " impossible, nodes=" << nodes
                 << ", " << ms << "ms, " << mnps << " Mnodes/s]\n";
            cout.flush();
        }

        if (st == SearchStatus::FOUND) {
            if (!verify_witness(witness, n, b, true, 0, 0)) {
                cout << "// INTERNAL ERROR: witness verification failed for n=" << n << ", B=" << b << "\n";
                cout.flush();
                return;
            }
            double total_ms = chrono::duration<double, milli>(t1 - t_total0).count();
            cout << "a(" << n << ") = " << b << "  witness:";
            for (int i = 0; i < n; i++) cout << " " << witness[i];
            if (show_timing) {
                cout << fixed << setprecision(2)
                     << "  (nodes=" << total_nodes << ", " << total_ms
                     << "ms, threads=" << pool.num_threads << ")";
            }
            cout << "\n";
            cout.flush();
            return;
        }
    }

    if (!g_sigint) {
        cout << "// REACHED max-b=" << max_b << " for n=" << n << " (no witness found)\n";
        cout.flush();
    }
}

int main(int argc, char* argv[]) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    signal(SIGINT, handle_sigint);

    bool show_timing = false;
    int start_b = 0;
    int max_b = -1;
    int exact_m_limit = MAXN;
    long long m_node_cap = 2'000'000LL;
    string cache_path = "a401614_bounds.txt";
    string ckpt_path = "";
    int ckpt_sec = 30;
    int precomp_only = -1;
    int num_threads = (int)thread::hardware_concurrency();
    if (num_threads <= 0) num_threads = 1;
    vector<int> args;

    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        if (arg == "-t" || arg == "--timing") {
            show_timing = true;
        } else if ((arg == "-b" || arg == "--start-b") && i + 1 < argc) {
            start_b = stoi(argv[++i]);
        } else if (arg == "--max-b" && i + 1 < argc) {
            max_b = stoi(argv[++i]);
        } else if ((arg == "-j" || arg == "--threads") && i + 1 < argc) {
            num_threads = max(1, stoi(argv[++i]));
        } else if ((arg == "-m" || arg == "--m-limit") && i + 1 < argc) {
            exact_m_limit = max(0, stoi(argv[++i]));
        } else if (arg == "--m-nodes" && i + 1 < argc) {
            m_node_cap = max(0LL, stoll(argv[++i]));
        } else if (arg == "--cache" && i + 1 < argc) {
            cache_path = argv[++i];
        } else if (arg == "--ckpt" && i + 1 < argc) {
            ckpt_path = argv[++i];
        } else if (arg == "--ckpt-sec" && i + 1 < argc) {
            ckpt_sec = max(5, stoi(argv[++i]));
        } else if (arg == "--precomp-only" && i + 1 < argc) {
            precomp_only = stoi(argv[++i]);
        } else if (arg == "--no-m") {
            exact_m_limit = 0;
        } else {
            try {
                size_t pos = 0;
                int val = stoi(arg, &pos);
                if (pos != arg.size()) throw invalid_argument("trailing chars");
                args.push_back(val);
            } catch (...) {
                cout << "// ERROR: Invalid argument '" << arg << "'\n";
                return 1;
            }
        }
    }

    if (precomp_only < 0 && (args.empty() || args.size() > 2)) {
        cout << "Usage: " << argv[0]
             << " [-t] [-j threads] [-b start_B] [--max-b max_B]\n"
             << "       [-m exact_M_limit] [--m-nodes cap] [--cache file|none]\n"
             << "       [--ckpt file] [--ckpt-sec sec] [--precomp-only R] <n> | <start_n> <end_n>\n";
        return 1;
    }

    load_bounds_cache(cache_path, show_timing);
    ThreadPool pool(num_threads);

    if (precomp_only >= 0) {
        int lim = min(precomp_only, MAXN);
        precompute_subsegment_bounds(pool, lim, lim, m_node_cap, cache_path, true);
        return 0;
    }

    if (args.size() == 1) {
        solve_for_n(pool, args[0], start_b, max_b, exact_m_limit, m_node_cap,
                    cache_path, ckpt_path, ckpt_sec, show_timing);
    } else {
        int a = args[0], b = args[1];
        int step = (a <= b) ? 1 : -1;
        for (int n = a; !g_sigint; n += step) {
            solve_for_n(pool, n, start_b, max_b, exact_m_limit, m_node_cap,
                        cache_path, ckpt_path, ckpt_sec, show_timing);
            if (n == b) break;
        }
    }

    return 0;
}
