// Exact exclusion of column-fixing C3 x C3. GNU C++14. See README.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Vec = array<int, 5>;
static int pc(unsigned x) { return __builtin_popcount(x); }
static int low(unsigned x) { return __builtin_ctz(x); }
static int bit(int j) { return 1 << j; }
int pw[] = {1, 3, 9, 27, 81};

// A small auxiliary problem on 3 letters. The missing quadruples in
// columns 0..3 have been normalized to sum zero.
namespace tiny {
int col[243][5], avail[243], need[270], room[270], tri[243][10];
long long nodes;
void change(int x, int d) {
    if ((avail[x] += d) == (d > 0 ? 0 : -1))
        for (int t : tri[x])
            room[t] += d;
}
bool rec(int k) {
    ++nodes;
    int best = -1, m = 500;
    for (int t = 0; t < 270; t++) {
        if (room[t] < need[t] || need[t] < 0)
            return false;
        if (need[t] && room[t] < m) {
            best = t;
            m = room[t];
        }
    }
    if (best < 0)
        return k == 54;
    // Try the first still usable row at this triple, with two branches.
    int x = -1;
    for (int y = 0; y < 243 && x < 0; y++)
        if (avail[y] == 0)
            for (int t : tri[y])
                if (t == best)
                    x = y;
    assert(x >= 0);
    vector<int> ban;
    for (int y = 0; y < 243; y++)
        if (!avail[y]) {
            for (int j = 0; j < 5; j++)
                if (col[y][j] == col[x][j]) {
                    ban.push_back(y);
                    change(y, -1);
                    break;
                }
        }
    for (int t : tri[x])
        --need[t];
    if (rec(k + 1))
        return true;
    for (int t : tri[x])
        ++need[t];
    for (int y : ban)
        change(y, 1);
    change(x, -1);
    if (rec(k))
        return true;
    change(x, 1);
    return false;
}
bool solve() {
    for (int &v : need)
        v = 2;
    for (int x = 0; x < 243; x++) {
        int s = 0, k = 0;
        for (int i = 0; i < 5; i++) {
            col[x][i] = x % pw[i] + x / (3 * pw[i]) * pw[i];
            if (i < 4)
                s += x / pw[i] % 3;
            for (int j = i + 1; j < 5; j++) {
                int y = x % pw[j] + x / (3 * pw[j]) * pw[j];
                tri[x][k] = 27 * k + y % pw[i] + y / (3 * pw[i]) * pw[i];
                ++k;
            }
        }
        if (s % 3 == 0)
            avail[x] = -1;
        else
            for (int t : tri[x])
                ++room[t];
    }
    return rec(0);
}
} // namespace tiny

// Projection to a quotient by two translations. Record the first two
// independent coordinates as pivots and subtract the unique translation
// that sends both to zero.
int slope[2][5][2];
int project(int layer, Vec v, int mask) {
    auto &a = slope[layer];
    int i = low(mask), j = -1, det = 0;
    for (int r = i + 1; r < 5; r++)
        if (mask & bit(r)) {
            det = (a[i][0] * a[r][1] - a[i][1] * a[r][0] + 6) % 3;
            if (det) {
                j = r;
                break;
            }
        }
    assert(j >= 0);
    int u = (det * (v[i] * a[j][1] - v[j] * a[i][1]) + 30) % 3;
    int w = (det * (v[j] * a[i][0] - v[i] * a[j][0]) + 30) % 3;
    int code = 0;
    for (int k = 0; k < 5; k++)
        if ((mask & bit(k)) && k != i && k != j)
            code = 3 * code + (v[k] + 12 - u * a[k][0] - w * a[k][1]) % 3;
    return code;
}
int sq[5][5];
struct Grid {
    int pts = 0, pr[5] = {}, ct[10][3] = {};
};
struct Mask {
    Bits v[11] = {};
    void add(int t) { v[t / 64] |= Bits(1) << (t % 64); }
    int count(int w) const {
        int c = 0;
        for (int k = 0; k < w; k++)
            c += __builtin_popcountll(v[k]);
        return c;
    }
    void take(const Mask &u, int w) {
        for (int k = 0; k < w; k++)
            v[k] &= u.v[k];
    }
};
struct Layer {
    vector<Grid> g[10];
    Mask full[10], canon[10], by[10][10][3][4];
    int words[10], pr[27][5], tri[27][10], sub[5][9][5];
    bool ok[5][512] = {};
    void gen(Grid v, int t, int n) {
        g[n].push_back(v);
        for (int x = t; x < 27; x++) {
            Grid a = v;
            bool free = true;
            for (int i = 0; i < 5; i++) {
                int p = bit(pr[x][i]);
                if (v.pr[i] & p) {
                    free = false;
                    break;
                }
                a.pr[i] |= p;
            }
            if (!free)
                continue;
            a.pts |= bit(x);
            for (int l = 0; l < 10; l++)
                a.ct[l][tri[x][l]]++;
            gen(a, x + 1, n + 1);
        }
    }
    // Coordinate translations and simultaneous negation.
    bool minimal(int m) {
        for (int a = 0; a < 27; a++)
            for (int w = 1; w <= 2; w++) {
                unsigned r = 0;
                for (int p = m; p; p &= p - 1) {
                    int x = low(p), y = 0;
                    for (int j = 0; j < 3; j++)
                        y += pw[j] * ((w * (x / pw[j] % 3) + a / pw[j] % 3) % 3);
                    r |= bit(y);
                }
                if (r < unsigned(m))
                    return false;
            }
        return true;
    }
    void prepare(int l) {
        for (int x = 0; x < 27; x++) {
            Vec v = {{0, x % 3, 0, (x / 3) % 3, x / 9}};
            for (int i = 0; i < 5; i++) {
                int m = 31 ^ bit(i), p = project(l, v, m);
                pr[x][i] = p;
                for (int j = 0; j < 5; j++)
                    if (i != j) {
                        int b = project(l, v, m ^ bit(j));
                        sub[i][p][j] = b;
                        if (i < j)
                            tri[x][sq[i][j]] = b;
                    }
            }
        }
        for (int i = 0; i < 5; i++)
            for (int h = 0; h < 512; h++) {
                bool good = true;
                for (int j = 0; j < 5; j++)
                    if (i != j) {
                        int m = 0;
                        for (int q = h; q; q &= q - 1)
                            m |= bit(sub[i][low(q)][j]);
                        if (pc(m) != pc(h))
                            good = false;
                    }
                ok[i][h] = good;
            }
        gen(Grid(), 0, 0);
        for (int n = 0; n < 10; n++) {
            assert(g[n].size() <= 704);
            words[n] = (g[n].size() + 63) / 64;
            for (size_t t = 0; t < g[n].size(); t++) {
                auto &a = g[n][t];
                full[n].add(t);
                if (minimal(a.pts))
                    canon[n].add(t);
                for (int j = 0; j < 10; j++)
                    for (int k = 0; k < 3; k++) {
                        assert(a.ct[j][k] <= 3);
                        by[n][j][k][a.ct[j][k]].add(t);
                    }
            }
        }
    }
};
struct Model {
    Layer layers[2];
    vector<Mask> edge[2][10][10][5];
    int N[32], chosen[32];
    long long nodes = 0;
    Layer &L(int b) { return layers[b >> 4]; }
    void edges(int b, int i) {
        int c = b ^ bit(i), r = N[b], s = N[c];
        auto &rel = edge[b >> 4][r][s][i];
        if (!rel.empty())
            return;
        for (auto &x : L(b).g[r]) {
            Mask m;
            for (size_t t = 0; t < L(c).g[s].size(); t++) {
                int a = x.pr[i], d = L(c).g[s][t].pr[i];
                if (!(a & d) && L(b).ok[i][511 ^ (a | d)])
                    m.add(t);
            }
            rel.push_back(m);
        }
    }
    bool dfs(unsigned rem, Mask *pool) {
        ++nodes;
        if (!rem)
            return true;
        int b = -1, best = 10000;
        for (unsigned u = rem; u; u &= u - 1) {
            int i = low(u), k = pool[i].count(L(i).words[N[i]]);
            if (!k)
                return false;
            if (k < best) {
                b = i;
                best = k;
            }
        }
        rem ^= 1u << b;
        for (int w = 0; w < L(b).words[N[b]]; w++)
            for (Bits p = pool[b].v[w]; p; p &= p - 1) {
                int t = chosen[b] = 64 * w + __builtin_ctzll(p);
                Mask v[32];
                bool fail = false;
                for (unsigned u = rem; u; u &= u - 1)
                    v[low(u)] = pool[low(u)];
                for (int j = 0; j < 5; j++) {
                    int c = b ^ bit(j);
                    if (!(rem >> c & 1))
                        continue;
                    int n = L(c).words[N[c]];
                    v[c].take(edge[b >> 4][N[b]][N[c]][j][t], n);
                    if (!v[c].count(n)) {
                        fail = true;
                        break;
                    }
                }
                // Each square must contribute five times to each ternary class.
                for (int i = 0; i < 5 && !fail; i++)
                    for (int j = i + 1; j < 5; j++) {
                        int a[4] = {b, b ^ bit(i), b ^ bit(j), b ^ bit(i) ^ bit(j)}, s = -1, f = 0;
                        for (int c : a)
                            if (rem >> c & 1) {
                                s = c;
                                f++;
                            }
                        if (f > 1)
                            continue;
                        int k = sq[i][j];
                        for (int z = 0; z < 3; z++) {
                            int h = 5;
                            for (int c : a)
                                if (c != s)
                                    h -= L(c).g[N[c]][chosen[c]].ct[k][z];
                            if (h < 0 || h > 3 || (s < 0 && h)) {
                                fail = true;
                                break;
                            }
                            if (s >= 0)
                                v[s].take(L(s).by[N[s]][k][z][h], L(s).words[N[s]]);
                        }
                        if (fail || (s >= 0 && !v[s].count(L(s).words[N[s]]))) {
                            fail = true;
                            break;
                        }
                    }
                if (!fail && dfs(rem, v))
                    return true;
            }
        return false;
    }
    bool run(int type) {
        // 0 = AABBC, 1 = AABB{C,D}, 2 = AABC{B,C}.
        int dirs[4][2] = {{1, 0}, {0, 1}, {1, 1}, {1, 2}};
        for (int l = 0; l < 2; l++) {
            int idx[5] = {0, 0, 1, type == 2 ? 2 : 1, type == 0 ? 2 : (type == 1 ? 2 + l : 1 + l)};
            for (int j = 0; j < 5; j++)
                for (int r = 0; r < 2; r++)
                    slope[l][j][r] = dirs[idx[j]][r];
            layers[l].prepare(l);
        }
        int cases = 0;
        // Flip the first four bits to make h[0]..h[3] positive.
        // Keep both signs of p. Sort only truly interchangeable pairs.
        for (int m = 0; m < 32; m++) {
            int h[5];
            for (int j = 0; j < 5; j++)
                h[j] = (m >> j & 1) ? 3 : 1;
            if (h[0] > h[1] || (type != 2 && h[2] > h[3]))
                continue;
            if (type != 2 && h[0] + h[1] > h[2] + h[3])
                continue;
            for (int sign : {1, -1})
                for (int p = -15; p <= 15; p++) {
                    if (type != 2 && p < 0)
                        continue;
                    h[4] = sign * ((m >> 4 & 1) ? 3 : 1);
                    bool ok = true;
                    int start = -1, sc = 1000;
                    Mask pool[32];
                    for (int b = 0; b < 32; b++) {
                        int z = 15 + p * (pc(b) % 2 ? -1 : 1);
                        for (int j = 0; j < 5; j++)
                            z += h[j] * (pc(b & ~bit(j)) % 2 ? -1 : 1);
                        if (z < 0 || z % 4 || z > 36) {
                            ok = false;
                            break;
                        }
                        int n = N[b] = z / 4;
                        pool[b] = L(b).full[n];
                        int k = L(b).canon[n].count(L(b).words[n]);
                        if (n && k < sc) {
                            start = b;
                            sc = k;
                        }
                    }
                    if (!ok)
                        continue;
                    ++cases;
                    for (int b = 0; b < 32; b++)
                        for (int j = 0; j < 5; j++)
                            edges(b, j);
                    pool[start] = L(start).canon[N[start]];
                    if (dfs(~0u, pool))
                        return true;
                }
        }
        cout << "type " << type << ": cases=" << cases << " nodes=" << nodes << ", no solution\n";
        return false;
    }
};
int main() {
    static_assert(sizeof(unsigned) == 4, "32-bit unsigned required");
    if (tiny::solve()) {
        cerr << "unexpected ternary solution\n";
        return 1;
    }
    cout << "ternary index 2: no solution, nodes=" << tiny::nodes << endl;
    int k = 0;
    for (int i = 0; i < 5; i++)
        for (int j = i + 1; j < 5; j++)
            sq[i][j] = k++;
    for (int t = 0; t < 3; t++) {
        Model *m = new Model();
        if (m->run(t)) {
            cerr << "candidate in type " << t << endl;
            return 2;
        }
        delete m;
    }
}
