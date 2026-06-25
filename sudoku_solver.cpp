#include <iostream>
#include <array>
#include <bitset>
#include <queue>
#include <vector>
#include <chrono>
#include <string>
#include <iomanip>
#include <algorithm>
#include <numeric>

// ─── Board representation ─────────────────────────────────────
// board[i] = digit 1-9, or 0 for empty. i = row*9 + col
using Board = std::array<int, 81>;
using Domain = std::array<std::bitset<10>, 81>;  // bits 1-9

// Precomputed peer lookup: peers[i] = list of all cells in same row/col/box
std::array<std::array<int, 20>, 81> PEERS;
std::array<std::array<int, 9>, 81>  ROW_PEERS, COL_PEERS, BOX_PEERS;

void precompute_peers() {
    for (int i = 0; i < 81; i++) {
        int r = i / 9, c = i % 9;
        int br = (r / 3) * 3, bc = (c / 3) * 3;
        std::vector<int> p;
        for (int j = 0; j < 9; j++) {
            int ri = r * 9 + j, ci = j * 9 + c;
            int bi = (br + j / 3) * 9 + (bc + j % 3);
            if (ri != i) p.push_back(ri);
            if (ci != i) p.push_back(ci);
            if (bi != i && bi != ri && bi != ci) p.push_back(bi);
            ROW_PEERS[i][j] = ri;
            COL_PEERS[i][j] = ci;
            BOX_PEERS[i][j] = bi;
        }
        // deduplicate
        std::sort(p.begin(), p.end());
        p.erase(std::unique(p.begin(), p.end()), p.end());
        for (int k = 0; k < 20; k++) PEERS[i][k] = p[k];
    }
}

// ─── Stats ────────────────────────────────────────────────────
struct Stats {
    long long calls      = 0;
    long long backtracks = 0;
    long long filled     = 0;
    double    time_us    = 0.0;
};

// ─── Helpers ──────────────────────────────────────────────────
inline bool is_valid(const Board& b, int i, int v) {
    for (int p : PEERS[i]) if (b[p] == v) return false;
    return true;
}

Domain init_domains(const Board& b) {
    Domain d;
    for (int i = 0; i < 81; i++) {
        if (b[i] != 0) {
            d[i].reset();
            d[i].set(b[i]);
        } else {
            for (int v = 1; v <= 9; v++) d[i].set(v);
            for (int p : PEERS[i]) if (b[p] != 0) d[i].reset(b[p]);
        }
    }
    return d;
}

// ─── Algorithm 1: Naive Backtracking ─────────────────────────
bool naive_bt(Board& b, Stats& s) {
    s.calls++;
    int first = -1;
    for (int i = 0; i < 81; i++) { if (b[i] == 0) { first = i; break; } }
    if (first == -1) return true;  // solved
    for (int v = 1; v <= 9; v++) {
        if (is_valid(b, first, v)) {
            b[first] = v; s.filled++;
            if (naive_bt(b, s)) return true;
            b[first] = 0; s.backtracks++; s.filled--;
        }
    }
    return false;
}

// ─── Algorithm 2: Backtracking + Forward Checking ────────────
bool bt_fc(Board& b, Domain& d, Stats& s) {
    s.calls++;
    int best = -1, best_cnt = 10;
    for (int i = 0; i < 81; i++) {
        if (b[i] != 0) continue;
        int cnt = (int)d[i].count();
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best = i; }
    }
    if (best == -1) return true;

    // snapshot peers' domains for rollback
    std::vector<std::pair<int,int>> removed;
    for (int v = 1; v <= 9; v++) {
        if (!d[best].test(v)) continue;
        b[best] = v; s.filled++;
        removed.clear();
        bool ok = true;
        for (int p : PEERS[best]) {
            if (b[p] == 0 && d[p].test(v)) {
                d[p].reset(v);
                removed.push_back({p, v});
                if (d[p].count() == 0) { ok = false; break; }
            }
        }
        if (ok && bt_fc(b, d, s)) return true;
        b[best] = 0; s.backtracks++; s.filled--;
        for (auto& [p, val] : removed) d[p].set(val);
    }
    return false;
}

// ─── Algorithm 3: Backtracking + MRV (no domains, pure check) 
bool bt_mrv(Board& b, Stats& s) {
    s.calls++;
    int best = -1, best_cnt = 10;
    for (int i = 0; i < 81; i++) {
        if (b[i] != 0) continue;
        int cnt = 0;
        for (int v = 1; v <= 9; v++) if (is_valid(b, i, v)) cnt++;
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best = i; }
    }
    if (best == -1) return true;
    for (int v = 1; v <= 9; v++) {
        if (is_valid(b, best, v)) {
            b[best] = v; s.filled++;
            if (bt_mrv(b, s)) return true;
            b[best] = 0; s.backtracks++; s.filled--;
        }
    }
    return false;
}

// ─── Algorithm 4: AC-3 ────────────────────────────────────────
bool ac3(Board& b, Domain& d) {
    using Arc = std::pair<int,int>;
    std::queue<Arc> q;
    for (int i = 0; i < 81; i++)
        for (int p : PEERS[i]) q.push({i, p});

    while (!q.empty()) {
        auto [xi, xj] = q.front(); q.pop();
        if (b[xi] != 0) continue;
        bool changed = false;
        for (int v = 1; v <= 9; v++) {
            if (!d[xi].test(v)) continue;
            // check if xj has at least one value != v (arc-consistent)
            bool supported = false;
            if (b[xj] != 0) {
                supported = (b[xj] != v);
            } else {
                for (int w = 1; w <= 9; w++)
                    if (w != v && d[xj].test(w)) { supported = true; break; }
            }
            if (!supported) { d[xi].reset(v); changed = true; }
        }
        if (changed) {
            if (d[xi].none()) return false;
            for (int k : PEERS[xi]) if (b[k] == 0) q.push({k, xi});
        }
    }
    // propagate forced cells
    for (int i = 0; i < 81; i++) {
        if (b[i] == 0 && d[i].count() == 1) {
            for (int v = 1; v <= 9; v++) if (d[i].test(v)) { b[i] = v; break; }
        }
    }
    return true;
}

// AC-3 preprocessing + BT+FC
bool ac3_bt(Board& b, Stats& s) {
    Domain d = init_domains(b);
    if (!ac3(b, d)) return false;
    return bt_fc(b, d, s);
}

// ─── Board I/O ────────────────────────────────────────────────
Board parse(const std::string& s) {
    Board b{};
    for (int i = 0; i < 81; i++) b[i] = (s[i] == '.') ? 0 : (s[i] - '0');
    return b;
}

void print_board(const Board& b) {
    for (int r = 0; r < 9; r++) {
        if (r == 3 || r == 6) std::cout << "------+-------+------\n";
        for (int c = 0; c < 9; c++) {
            if (c == 3 || c == 6) std::cout << " |";
            std::cout << ' ' << (b[r*9+c] ? char('0'+b[r*9+c]) : '.');
        }
        std::cout << '\n';
    }
}

// ─── Benchmark runner ─────────────────────────────────────────
struct BenchResult {
    std::string name;
    double      time_us;
    long long   calls;
    long long   backtracks;
    bool        solved;
};

template<typename Fn>
BenchResult bench(const std::string& name, Board b, Fn fn) {
    Stats s;
    auto t0 = std::chrono::high_resolution_clock::now();
    bool ok = fn(b, s);
    auto t1 = std::chrono::high_resolution_clock::now();
    double us = std::chrono::duration<double, std::micro>(t1 - t0).count();
    return { name, us, s.calls, s.backtracks, ok };
}

void print_bench_table(const std::vector<BenchResult>& results) {
    std::cout << "\n";
    std::cout << std::left
              << std::setw(18) << "Algorithm"
              << std::setw(14) << "Time (µs)"
              << std::setw(14) << "Calls"
              << std::setw(14) << "Backtracks"
              << "Status\n";
    std::cout << std::string(66, '-') << "\n";
    for (auto& r : results) {
        std::cout << std::left
                  << std::setw(18) << r.name
                  << std::setw(14) << std::fixed << std::setprecision(1) << r.time_us
                  << std::setw(14) << r.calls
                  << std::setw(14) << r.backtracks
                  << (r.solved ? "SOLVED" : "FAILED") << "\n";
    }
    // speedup vs naive
    double naive_t = results[0].time_us;
    std::cout << "\nSpeedup vs Naive Backtracking:\n";
    for (size_t i = 1; i < results.size(); i++) {
        double sp = naive_t / results[i].time_us;
        std::cout << "  " << std::left << std::setw(16) << results[i].name
                  << std::fixed << std::setprecision(1) << sp << "x faster\n";
    }
}

// ─── Main ─────────────────────────────────────────────────────
int main() {
    precompute_peers();

    // Test puzzles: 81-char strings, 0 or . = empty
    const std::vector<std::pair<std::string, std::string>> puzzles = {
        { "Easy",
          "530070000600195000098000060800060003400803001700020006060000280000419005000080079" },
        { "Hard (SE 8.3)",
          "800000000003600000070090200060005300400001060000300090041800700009200000000079003" },
        { "Expert / AI Escargot",
          "100007090030020008009600500005300900010080002600004000300000010041000007007000300" },
        { "Evil (minimal, 17 clues)",
          "000000000000003085001020000000507000004000100090000000500000073002010000000040009" },
    };

    for (auto& [name, str] : puzzles) {
        Board orig = parse(str);
        std::cout << "\n═══════════════════════════════════════════════════════════════════\n";
        std::cout << "Puzzle: " << name << "\n";
        std::cout << "═══════════════════════════════════════════════════════════════════\n";
        print_board(orig);

        std::vector<BenchResult> results;
        results.push_back(bench("Naive BT",   orig, [](Board b, Stats& s){ return naive_bt(b,s); }));
        results.push_back(bench("BT + FC",    orig, [](Board b, Stats& s){ Domain d=init_domains(b); return bt_fc(b,d,s); }));
        results.push_back(bench("BT + MRV",   orig, [](Board b, Stats& s){ return bt_mrv(b,s); }));
        results.push_back(bench("AC-3 + BT",  orig, [](Board b, Stats& s){ return ac3_bt(b,s); }));

        print_bench_table(results);

        // Print solution from best algorithm (AC-3 + BT)
        Board sol = orig;
        Stats dummy;
        ac3_bt(sol, dummy);
        std::cout << "\nSolution:\n";
        print_board(sol);
    }

    std::cout << "\nDone.\n";
    return 0;
}
