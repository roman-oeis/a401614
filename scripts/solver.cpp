#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <memory>
#include <thread>
#include <vector>

#if defined(_MSC_VER)
#include <intrin.h>
#endif

using namespace std;

static constexpr int MAXN = 63;
static constexpr int MAX_E = 128;
static constexpr int MAX_HB = 16;

// Precomputed exact minimum height sum of a suffix of length r (y_1..y_{r-1} >= 2, y_r >= hb)
// containing at most e non-adjacent visible pairs strictly inside the suffix.
struct SuffixBounds {
    int min_rem_sum[MAXN + 1][MAX_E + 1][MAX_HB + 1];

    // Exact minimum sum of t strictly concave integer vertices between endpoints a and b.
    static int arch_internal_sum(int t, int a, int b) {
        int mod = t + 1;
        int R = ((b - a) - (t * (t + 1)) / 2) % mod;
        if (R < 0) R += mod;
        int twice = t * (a + b) + (t * (t + 1) * (t + 2)) / 6 + R * (mod - R);
        return twice >> 1;
    }

    SuffixBounds() {
        static constexpr int INF = 1e9;
        static int dpA[MAXN + 1][MAX_E + 1];
        static int dpV[MAXN + 1][MAX_E + 1];

        for (int i = 0; i <= MAXN; i++) {
            for (int e = 0; e <= MAX_E; e++) {
                dpA[i][e] = INF;
                dpV[i][e] = INF;
            }
        }

        for (int i = 1; i <= MAXN - 2; i++) {
            // Entire prefix 1..i is one A-run between 2 and 2.
            dpA[i][0] = min(dpA[i][0], 2 + arch_internal_sum(i, 2, 2));
            for (int t = 1; t < i; t++) {
                int add = arch_internal_sum(t, 2, 2);
                for (int e = 0; e <= MAX_E; e++) {
                    if (dpV[i - t][e] < INF) {
                        dpA[i][e] = min(dpA[i][e], dpV[i - t][e] + add);
                    }
                }
            }

            // Entire prefix 1..i is one V-run of length i.
            int ec_all = (i * (i + 1)) >> 1;
            if (ec_all <= MAX_E) {
                dpV[i][ec_all] = min(dpV[i][ec_all], 2 + 2 * i);
            }
            for (int c = 1; c < i; c++) {
                int ec = (c * (c + 1)) >> 1;
                if (ec > MAX_E) break;
                for (int e = 0; e <= MAX_E - ec; e++) {
                    if (dpA[i - c][e] < INF) {
                        dpV[i][e + ec] = min(dpV[i][e + ec], dpA[i - c][e] + 2 * c);
                    }
                }
            }
        }

        for (int r = 0; r <= MAXN; r++) {
            for (int e = 0; e <= MAX_E; e++) {
                for (int hb = 0; hb <= MAX_HB; hb++) {
                    if (r == 0) {
                        min_rem_sum[r][e][hb] = 0;
                    } else if (r == 1) {
                        min_rem_sum[r][e][hb] = hb;
                    } else if (r == 2) {
                        min_rem_sum[r][e][hb] = 2 + hb;
                    } else {
                        int m = r - 2;
                        int best = INF;
                        if (dpV[m][e] < INF) best = min(best, dpV[m][e] + hb);
                        for (int t = 1; t <= m; t++) {
                            int prev = (t == m) ? ((e == 0) ? 2 : INF) : dpV[m - t][e];
                            if (prev < INF) {
                                best = min(best, prev + arch_internal_sum(t, 2, hb) + hb);
                            }
                        }
                        if (e > 0) best = min(best, min_rem_sum[r][e - 1][hb]);
                        min_rem_sum[r][e][hb] = best;
                    }
                }
            }
        }
    }

    inline int query(int r, int e, int hb) const {
        int h = (hb > MAX_HB) ? MAX_HB : hb;
        if (e <= MAX_E) return min_rem_sum[r][e][h];
        return (r >= 2) ? (2 * (r - 1) + h) : h;
    }
};

static const SuffixBounds g_bounds;

struct WorkItem {
    int depth;
    int s_val;
    int extra_val;
    int l_val;
    int u_val;
    int act_cnt;
    int h_prefix[8];
    int act[MAXN + 1];
    int d[MAXN + 1];
    int p[MAXN + 1];
    int q[MAXN + 1];
    int sat_u[MAXN + 1];
};

struct SkylineSolver {
    int n = 0;
    int b = 0;

    int h[MAXN + 1];
    int l[MAXN + 1];
    int u[MAXN + 1];
    int s[MAXN + 2];
    int extra[MAXN + 2];
    int act_cnt[MAXN + 2];
    int act[MAXN + 2][MAXN + 1];
    int d[MAXN + 2][MAXN + 1];
    int p[MAXN + 2][MAXN + 1];
    int q[MAXN + 2][MAXN + 1];
    int sat_u[MAXN + 2][MAXN + 1];

    static inline int floor_div(int num, int den) {
        return (num >= 0) ? (num / den) : ((num - den + 1) / den);
    }

    static inline int ceil_div(int num, int den) {
        return (num >= 0) ? ((num + den - 1) / den) : (num / den);
    }

    static inline int ctz64(uint64_t x) {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_ARM64))
        unsigned long idx;
        _BitScanForward64(&idx, x);
        return static_cast<int>(idx);
#elif defined(__GNUC__) || defined(__clang__)
        return __builtin_ctzll(x);
#else
        int c = 0;
        while ((x & 1ULL) == 0) { x >>= 1; c++; }
        return c;
#endif
    }

    // Core backtracking loop starting at depth `start_j` and terminating if j < min_j.
    // If `collect_depth > 0`, states reaching depth `collect_depth` are pushed to `out_items`.
    bool run(int start_j, int min_j, int collect_depth,
             vector<WorkItem>* out_items, atomic<bool>* stop_flag) {
        int j = start_j;
        uint32_t iters = 0;

        int ns_idx[MAXN + 1];
        int ns_p[MAXN + 1];
        int ns_q[MAXN + 1];
        int U[MAXN + 1];
        int L[MAXN + 1];
        int can_see[MAXN + 1];

        while (j >= min_j) {
            if (stop_flag && ((++iters & 4095u) == 0)) {
                if (stop_flag->load(memory_order_relaxed)) return false;
            }

            int hj = ++h[j];
            if (hj > u[j]) {
                j--;
                continue;
            }

            int r = n - j;
            int c = 0;
            bool ok = true;

            int* dj = d[j];
            int* pj = p[j];
            int* qj = q[j];
            int* dn = d[j + 1];
            int* pn = p[j + 1];
            int* qn = q[j + 1];
            int* aj = act[j];
            int* an = act[j + 1];

            int ac = act_cnt[j];
            int na = 0;
            int ns_cnt = 0;
            int deficit = 0;

            // Update active (unsaturated) buildings strictly before j - 1 (all have qi >= 1).
            int lim = (j > 1) ? (ac - 1) : 0;
            for (int idx = 0; idx < lim; idx++) {
                int i = aj[idx];
                int di = dj[i];
                int pi = pj[i];
                int qi = qj[i];

                int dh = hj - h[i];
                int dx = j - i;

                if (dh * qi >= dx * pi) {
                    di++;
                    c++;
                    pi = dh;
                    qi = dx;
                }

                int need = h[i] - di;
                if (need > r) {
                    ok = false;
                    break;
                }

                if (need == 0) {
                    ns_idx[ns_cnt] = i;
                    ns_p[ns_cnt] = pi;
                    ns_q[ns_cnt] = qi;
                    ns_cnt++;
                } else {
                    an[na++] = i;
                    dn[i] = di;
                    pn[i] = pi;
                    qn[i] = qi;
                    deficit += need;
                }
            }
            if (!ok) continue;

            // Immediate left neighbor i = j - 1 is always active and always visible to j.
            if (j > 1) {
                int prev = j - 1;
                int di = dj[prev] + 1;
                int need = h[prev] - di;
                if (need > r) continue;
                c++;
                int pi = hj - h[prev];
                if (need == 0) {
                    ns_idx[ns_cnt] = prev;
                    ns_p[ns_cnt] = pi;
                    ns_q[ns_cnt] = 1;
                    ns_cnt++;
                } else {
                    an[na++] = prev;
                    dn[prev] = di;
                    pn[prev] = pi;
                    qn[prev] = 1;
                    deficit += need;
                }
            }

            // Right visibility of j is in [1, min(r, 1 + extra[j])] since j <= n - 1.
            int min_vis_j = c + 1;
            int max_right = (1 + extra[j] < r) ? (1 + extra[j]) : r;
            int max_vis_j = c + max_right;
            if (hj < min_vis_j || hj > max_vis_j) continue;

            int new_s = s[j] + hj;
            if (new_s > b) continue;

            int need_j = hj - c;
            deficit += need_j;

            // Exact remaining non-adjacent visible pairs strictly inside [j+1..n].
            int slack = b - new_s - deficit - 2 * (r - 1);
            if (slack < 0) continue;
            int next_extra = slack >> 1;
            int max_extra = (r > 2) ? (((r - 1) * (r - 2)) >> 1) : 0;
            if (next_extra > max_extra) continue;

            // Append j to active list.
            an[na++] = j;
            dn[j] = c;
            pn[j] = 0;
            qn[j] = 0;
            act_cnt[j + 1] = na;

            // Copy saturated ceilings and bake newly saturated buildings into sat_u[j+1].
            int* su_prev = sat_u[j];
            int* su_next = sat_u[j + 1];
            int next_j = j + 1;
            memcpy(su_next + next_j, su_prev + next_j, sizeof(int) * r);

            for (int t = 0; t < ns_cnt; t++) {
                int i = ns_idx[t];
                int pi = ns_p[t];
                int qi = ns_q[t];
                int hi = h[i];

                if (pi == 0) {
                    int lim_v = hi - 1;
                    if (lim_v < h[1] || (r > 1 && lim_v < 2)) { ok = false; break; }
                    for (int k = next_j; k <= n; k++) {
                        if (lim_v < su_next[k]) su_next[k] = lim_v;
                    }
                } else if (qi == 1) {
                    int lim_v = hi + pi * (next_j - i) - 1;
                    for (int k = next_j; k <= n; k++, lim_v += pi) {
                        if (lim_v < su_next[k]) {
                            su_next[k] = lim_v;
                            if (lim_v < ((k == n) ? h[1] : 2)) { ok = false; break; }
                        }
                    }
                    if (!ok) break;
                } else {
                    int num = pi * (next_j - i) - 1;
                    for (int k = next_j; k <= n; k++, num += pi) {
                        if (num < (su_next[k] - hi) * qi) {
                            int lim_v = hi + floor_div(num, qi);
                            su_next[k] = lim_v;
                            if (lim_v < ((k == n) ? h[1] : 2)) { ok = false; break; }
                        }
                    }
                    if (!ok) break;
                }
            }
            if (!ok) continue;

            // Fast exact resolution of the final building j + 1 == n (r == 1).
            if (r == 1) {
                int hn = b - new_s; // Guaranteed == na when slack == 0 and all need == 1.
                if (hn != na || hn < h[1] || hn > su_next[n]) continue;
                for (int idx = 0; idx < na - 1; idx++) {
                    int i = an[idx];
                    if ((hn - h[i]) * qn[i] < pn[i] * (n - i)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    h[n] = hn;
                    if (stop_flag) stop_flag->store(true, memory_order_relaxed);
                    return true;
                }
                continue;
            }

            // O(1) concave-arch / valley-run suffix height lower bound.
            int rem_b = b - new_s;
            if (g_bounds.query(r, next_extra, h[1]) > rem_b) continue;

            // Initialize per-position [L[k], U[k]] over [j+1..n].
            for (int k = next_j; k <= n; k++) {
                int cap = na + (k > next_j) + (k < n) + next_extra;
                int uk = (su_next[k] < cap) ? su_next[k] : cap;
                int lk = (k == n) ? h[1] : 2;
                if (lk > uk) { ok = false; break; }
                U[k] = uk;
                L[k] = lk;
                can_see[k] = 0;
            }
            if (!ok) continue;

            // Reachability count & mandatory L[k] propagation for active buildings i < j.
            int all_reach = 1; // Building j itself can reach any k in [j+1..n].
            for (int idx = 0; idx < na - 1; idx++) {
                int i = an[idx];
                int need = h[i] - dn[i];
                int pi = pn[i];
                int qi = qn[i];
                int hi = h[i];

                // If ray stays <= 1 everywhere on [j+1..n], i can reach every k.
                if (pi <= 0 && (1 - hi) * qi >= pi * (next_j - i)) {
                    all_reach++;
                    continue;
                }

                int rhs = pi * (next_j - i);
                int cnt = 0;
                uint64_t mask = 0;
                for (int k = next_j; k <= n; k++, rhs += pi) {
                    if ((U[k] - hi) * qi >= rhs) {
                        cnt++;
                        mask |= (1ULL << k);
                        can_see[k]++;
                    }
                }

                if (cnt < need) { ok = false; break; }

                if (cnt == need) {
                    uint64_t m = mask;
                    while (m) {
                        int k = ctz64(m);
                        m &= m - 1;
                        int num = pi * (k - i);
                        if (num > (L[k] - hi) * qi) {
                            int req = hi + ceil_div(num, qi);
                            if (req > L[k]) {
                                L[k] = req;
                                if (req > U[k]) { ok = false; break; }
                            }
                        }
                    }
                    if (!ok) break;
                }
            }
            if (!ok) continue;

            // Tighten U[k] with exact reachability counts and compute sum bounds.
            int sum_L = 0;
            int sum_U = 0;
            for (int k = next_j; k <= n; k++) {
                int cap = all_reach + can_see[k] + (k > next_j) + (k < n) + next_extra;
                if (cap < U[k]) {
                    U[k] = cap;
                    if (L[k] > cap) { ok = false; break; }
                }
                sum_L += L[k];
                sum_U += U[k];
            }
            if (!ok) continue;

            if (sum_L > rem_b || sum_U < rem_b) continue;
            if (L[n] > h[1] && g_bounds.query(r, next_extra, L[n]) > rem_b) continue;

            int next_l = L[next_j];
            int min_from_u = rem_b - (sum_U - U[next_j]);
            if (min_from_u > next_l) next_l = min_from_u;

            int next_u = U[next_j];
            int max_from_l = rem_b - (sum_L - L[next_j]);
            if (max_from_l < next_u) next_u = max_from_l;

            // If j will saturate immediately upon placing j+1, enforce j's future ray now.
            if (need_j == 1) {
                for (int k = next_j + 1; k <= n; k++) {
                    int req = hj + ceil_div(L[k] - hj + 1, k - j);
                    if (req > next_l) next_l = req;
                }
            }

            if (next_l > next_u) continue;

            if (collect_depth > 0 && next_j == collect_depth) {
                WorkItem item;
                item.depth = next_j;
                item.s_val = new_s;
                item.extra_val = next_extra;
                item.l_val = next_l;
                item.u_val = next_u;
                item.act_cnt = na;
                for (int i = 1; i <= j; i++) item.h_prefix[i] = h[i];
                for (int idx = 0; idx < na; idx++) {
                    int i = an[idx];
                    item.act[idx] = i;
                    item.d[i] = dn[i];
                    item.p[i] = pn[i];
                    item.q[i] = qn[i];
                }
                memcpy(item.sat_u + next_j, su_next + next_j, sizeof(int) * r);
                out_items->push_back(item);
                continue;
            }

            s[next_j] = new_s;
            extra[next_j] = next_extra;
            l[next_j] = next_l;
            u[next_j] = next_u;
            h[next_j] = next_l - 1;
            j = next_j;
        }

        return false;
    }

    bool init_root(int n_, int b_) {
        n = n_;
        b = b_;
        if (n <= 1) return b == 0;
        if (n > MAXN || (b & 1)) return false;

        int init_extra = (b >> 1) - (n - 1);
        if (init_extra < 0) return false;

        s[1] = 0;
        extra[1] = init_extra;
        act_cnt[1] = 0;
        l[1] = 1;
        u[1] = min(n - 1, init_extra + 1);
        if (u[1] < 1) return false;
        h[1] = 0;
        for (int k = 1; k <= n; k++) sat_u[1][k] = n - 1;
        return true;
    }

    bool solve_single(int n_, int b_) {
        if (n_ <= 1) return b_ == 0;
        if (!init_root(n_, b_)) return false;
        return run(1, 1, 0, nullptr, nullptr);
    }

    bool load_and_solve(int n_, int b_, const WorkItem& item, atomic<bool>* stop_flag) {
        n = n_;
        b = b_;
        int d0 = item.depth;
        for (int i = 1; i < d0; i++) h[i] = item.h_prefix[i];
        s[d0] = item.s_val;
        extra[d0] = item.extra_val;
        l[d0] = item.l_val;
        u[d0] = item.u_val;
        h[d0] = item.l_val - 1;
        act_cnt[d0] = item.act_cnt;
        for (int idx = 0; idx < item.act_cnt; idx++) {
            int i = item.act[idx];
            act[d0][idx] = i;
            d[d0][i] = item.d[i];
            p[d0][i] = item.p[i];
            q[d0][i] = item.q[i];
        }
        memcpy(sat_u[d0] + d0, item.sat_u + d0, sizeof(int) * (n - d0 + 1));
        return run(d0, d0, 0, nullptr, stop_flag);
    }
};

static bool solve_parallel(int n, int b, int num_threads) {
    if (num_threads <= 1 || n < 16) {
        auto solver = make_unique<SkylineSolver>();
        return solver->solve_single(n, b);
    }

    int split_d = (n >= 20) ? 5 : 4;
    auto root_solver = make_unique<SkylineSolver>();
    if (!root_solver->init_root(n, b)) return false;

    vector<WorkItem> items;
    items.reserve(2048);
    if (root_solver->run(1, 1, split_d, &items, nullptr)) return true;
    if (items.empty()) return false;

    atomic<size_t> next_idx{0};
    atomic<bool> found{false};
    int workers = min(num_threads, static_cast<int>(items.size()));

    vector<thread> pool;
    pool.reserve(workers);
    for (int t = 0; t < workers; t++) {
        pool.emplace_back([&]() {
            auto local = make_unique<SkylineSolver>();
            while (!found.load(memory_order_relaxed)) {
                size_t idx = next_idx.fetch_add(1, memory_order_relaxed);
                if (idx >= items.size()) break;
                if (local->load_and_solve(n, b, items[idx], &found)) {
                    found.store(true, memory_order_relaxed);
                    break;
                }
            }
        });
    }

    for (auto& th : pool) th.join();
    return found.load(memory_order_relaxed);
}

int main(int argc, char* argv[]) {
    int max_n = 24;
    if (argc > 1) max_n = atoi(argv[1]);

    int num_threads = static_cast<int>(thread::hardware_concurrency());
    if (num_threads < 1) num_threads = 1;
    if (argc > 2) num_threads = max(1, atoi(argv[2]));

    using clock = chrono::steady_clock;
    auto total_start = clock::now();

    int prev_b = 0;
    for (int n = 0; n <= max_n; n++) {
        auto start = clock::now();
        int val = 0;
        if (n <= 1) {
            val = 0;
        } else {
            int b = max(2 * n - 2, prev_b + 2);
            while (!solve_parallel(n, b, num_threads)) {
                b += 2;
            }
            val = b;
            prev_b = b;
        }
        auto end = clock::now();
        double ms = chrono::duration<double, milli>(end - start).count();

        cout << "n=" << n << ": " << val
             << " (" << fixed << setprecision(3) << ms << " ms)" << endl;
    }

    double total_s = chrono::duration<double>(clock::now() - total_start).count();
    cout << "total (" << num_threads << " threads): "
         << fixed << setprecision(3) << total_s << " s" << endl;
    return 0;
}
