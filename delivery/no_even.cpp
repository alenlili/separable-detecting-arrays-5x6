// Exhaustive test for four-column holes with even binary parity. GNU C++14.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Ull = unsigned long long;

// A vertex is a ternary word of length four whose coordinate sum is nonzero.
int d[81], g[4][27][2], ex[54], cv[54][6], cy[54][6], clr[54];
Ull masks[54], cm[54], allcol[3];
int dg(int x, int i) { return x / (i == 0 ? 1 : i == 1 ? 3 : i == 2 ? 9 : 27) % 3; }
int sum(int x) { return (dg(x, 0) + dg(x, 1) + dg(x, 2) + dg(x, 3)) % 3; }
int pos(int x, int i) {
    int q = i == 0 ? 1 : i == 1 ? 3 : i == 2 ? 9 : 27;
    return x % q + x / (3 * q) * q;
}
long long ct, steps;
void init() {
    int k = 0;
    for (int x = 0; x < 81; x++)
        if (sum(x))
            d[x] = k++;
    int r = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < i; j++)
            for (int t = 0; t < 9; t++) {
                int l = 0;
                for (int x = 0; x < 81; x++)
                    if (sum(x) && pos(pos(x, i), j) == t) {
                        cy[r][l++] = d[x];
                        cv[d[x]][ex[d[x]]++] = r;
                        cm[r] |= 1ULL << d[x];
                    }
                r++;
            }
    for (int i = 0; i < 4; i++)
        for (int x = 0; x < 81; x++)
            if (sum(x)) {
                g[i][pos(x, i)][sum(x) - 1] = d[x];
                for (int y = 0; y < 81; y++)
                    if (sum(y) && x != y && pos(x, i) == pos(y, i))
                        masks[d[x]] |= 1ULL << d[y];
            }
}
using Pattern = array<unsigned char, 54>;
vector<Pattern> patterns;
void store_pattern();

// Enumerate proper colourings. Every six-cycle from a coordinate pair
// must use all three colours. Introduce new colours in first-use order.
void dfs(Ull rem) {
    ++steps;
    if (!rem) {
        ct++;
        store_pattern();
        return;
    }
    int best = 0, m = -1, col = 7;
    for (Ull z = rem; z; z &= z - 1) {
        int h = __builtin_ctzll(z);
        Ull v = masks[h] & ~rem;
        int opts = 7 - !!(v & allcol[0]) - 2 * !!(v & allcol[1]) - 4 * !!(v & allcol[2]);
        int score = 10 * (3 - __builtin_popcount(opts)) + __builtin_popcountll(v);
        for (int i = 0; i < 6 && opts; i++) {
            Ull a = cm[cv[h][i]];
            if ((a & rem) == (1ULL << h)) {
                int b = (!bool(a & allcol[0])) + 2 * (!bool(a & allcol[1])) +
                        4 * (!bool(a & allcol[2]));
                if (b)
                    opts &= b;
            }
        }
        if (!opts)
            return;
        if (__builtin_popcount(opts) == 1)
            score += 100;
        if (score > m) {
            m = score;
            best = h;
            col = opts;
        }
    }
    if (!allcol[0])
        col &= 1;
    if (!allcol[1])
        col &= 3;
    for (int j = 0; j < 3; j++)
        if (col >> j & 1) {
            clr[best] = j;
            allcol[j] |= 1ULL << best;
            dfs(rem ^ (1ULL << best));
            allcol[j] ^= 1ULL << best;
        }
}
using Word = array<unsigned char, 54>;
vector<Word> perms;
void make() {
    int ix[4] = {0, 1, 2, 3};
    do {
        for (int s = 1; s <= 2; s++)
            for (int a = 0; a < 81; a++)
                if (!sum(a)) {
                    Word m;
                    for (int x = 0; x < 81; x++)
                        if (sum(x)) {
                            int y = 0;
                            for (int i = 3; i >= 0; i--)
                                y = 3 * y + (dg(x, ix[i]) * s + dg(a, i)) % 3;
                            m[d[x]] = d[y];
                        }
                    perms.push_back(m);
                }
    } while (next_permutation(ix, ix + 4));
}
// Keep the lexicographically first colour-normalized orbit representative.
void store_pattern() {
    Word a;
    int map[3] = {-1, -1, -1}, c = 0;
    for (int i = 0; i < 54; i++) {
        int x = clr[i];
        if (map[x] < 0)
            map[x] = c++;
        a[i] = map[x];
    }
    for (const auto &p : perms) {
        int f[3] = {-1, -1, -1}, z = 0;
        for (int i = 0; i < 54; i++) {
            int x = a[p[i]];
            if (f[x] < 0)
                f[x] = z++;
            if (f[x] < a[i])
                return;
            if (f[x] > a[i])
                break;
        }
    }
    patterns.push_back(a);
}
#include <unordered_set>
unordered_set<Ull> lookup;
int stage;
// Encode a 27-entry function modulo output colour permutations.
Ull code(int *x) {
    int v = 0;
    while (v < 27 && x[v] == x[0])
        v++;
    int s = v == 27 ? 1 : (x[v] + 3 - x[0]) % 3;
    Ull r = 0;
    for (int i = 1; i < 27; i++)
        r = r * 3 + (x[i] + 3 - x[0]) * s % 3;
    return r;
}

void augment(Pattern a) {
    int u[27];
    for (int j = 0; j < 4; j++) {
        int ix[3] = {0, 1, 2};
        do {
            for (int s = 0; s < 8; s++)
                for (int t = 0; t < 27; t++) {
                    for (int i = 0; i < 27; i++) {
                        int v = 0;
                        for (int k = 2; k >= 0; k--)
                            v = v * 3 + (dg(t, k) + (1 + (s >> k & 1)) * dg(i, ix[k])) % 3;
                        u[i] = 3 - a[g[j][v][0]] - a[g[j][v][1]];
                    }
                    lookup.insert(code(u));
                }
        } while (next_permutation(ix, ix + 3));
    }
}
int bad[3][24][3], A[27], B[27], nbr[27][3][2], powt[] = {1, 3, 9};
long long total, alive, hcand;

void boot() {
    for (int i = 0; i < 27; i++)
        for (int j = 0; j < 3; j++) {
            int offset = powt[j];
            for (int k = 0; k < 2; k++)
                nbr[i][j][k] = i + offset * ((dg(i, j) + k + 1) % 3 - dg(i, j));
        }
}
bool searchB(int t, int *forb) {
    if (t == 27) {
        hcand++;
        return !stage || lookup.count(code(B));
    }

    for (int k = 0; k < 3; k++)
        if (!(forb[k] >> t & 1)) {
            bool ok = true;
            for (int i = 0; i < 3 && ok; i++) {
                int j = nbr[t][i][0], l = nbr[t][i][1];
                assert(j >= 0 && j < 27 && l >= 0 && l < 27);
                if ((j < t && B[j] == k && A[j] == A[t]) || (l < t && B[l] == k && A[l] == A[t]) ||
                    (l < t && j < t && B[l] == k && B[j] == k))
                    ok = false;
            }
            if (ok) {
                B[t] = k;
                if (searchB(t + 1, forb))
                    return true;
            }
        }
    return false;
}
// Try all triples of affine missing planes for a pair of singleton blocks.
bool partner(int j0, unsigned char *a) {
    memset(bad, 0, sizeof bad);
    for (int i = 0; i < 27; i++) {
        A[i] = 3 - a[g[j0][i][0]] - a[g[j0][i][1]];
        for (int j = 0; j < 3; j++)
            for (int k = 0; k < 24; k++) {
                int y = k / 8 + ((k & 1) ? 1 : 2) * A[i] + ((k & 2) ? 1 : 2) * dg(i, (j + 1) % 3) +
                        ((k & 4) ? 1 : 2) * dg(i, (j + 2) % 3);
                bad[j][k][y % 3] |= 1 << i;
            }
    }
    for (int a = 0; a < 24; a++)
        for (int b = 0; b < 24; b++)
            for (int c = 0; c < 24; c++) {
                int f[3];
                for (int k = 0; k < 3; k++)
                    f[k] = bad[0][a][k] | bad[1][b][k] | bad[2][c][k];
                total++;
                if (!(f[0] & f[1] & f[2])) {
                    alive++;
                    if (searchB(0, f))
                        return true;
                }
            }
    return false;
}
int main() {
    init();
    boot();
    make();
    dfs((1ULL << 54) - 1);
    cout << "proper colourings (mod colours)=" << ct << ", reduced=" << patterns.size() << endl;
    for (stage = 0; stage < 2; stage++) {
        lookup.clear();
        if (stage)
            for (auto a : patterns)
                augment(a);
        int counts[5] = {};
        vector<Pattern> w;
        for (auto a : patterns) {
            int k = 0;
            for (int j = 0; j < 4; j++)
                k += partner(j, a.data());
            if (k == 4)
                w.push_back(a);
            counts[k]++;
        }
        cout << "pass " << stage + 1 << ", partner function keys=" << lookup.size()
             << ", bins 0..4:";
        for (int c : counts)
            cout << " " << c;
        cout << endl;
        patterns.swap(w);
    }
    if (!patterns.empty()) {
        cerr << "candidates remain" << endl;
        return 1;
    }
    cout << "No solution with even binary holes." << endl;
}