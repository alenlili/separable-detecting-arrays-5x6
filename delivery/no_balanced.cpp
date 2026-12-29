// A finite obstruction for balanced ternary pair projections inside all 32 bit
// blocks. No assumption of a group action. See balanced.md for the reduction.
// Input-free, one thread. Requires GNU bit counting intrinsics.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U = unsigned long long;
const int pow3[] = {1, 3, 9, 27, 81, 243};
int dig(int x, int i) { return x / pow3[i] % 3; }
int omit(int x, int i) { return x % pow3[i] + x / (pow3[i] * 3) * pow3[i]; }
int pc(int s) { return __builtin_popcount(s); }
int low(int s) { return __builtin_ctz(s); }
using V3 = array<int, 3>;
using V4 = array<int, 4>;
using Block =
    array<unsigned char, 27>; // binary 3-bit sets at each ternary triple.
using T = array<int, 27>;
int k;
vector<V3> perms;
int Dg[243][5], O[81][4];
void init() {
  V3 p = {0, 1, 2};
  do {
    perms.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (int w = 0; w < 243; w++)
    for (int i = 0; i < 5; i++)
      Dg[w][i] = dig(w, i);
  for (int w = 0; w < 81; w++)
    for (int i = 0; i < 4; i++)
      O[w][i] = omit(w, i);
}
vector<T> types;
void gettypes(int v) {
  k = v;
  types.clear();
  vector<array<int, 9>> squares;
  for (int a = 0; a <= k; a++)
    for (int b = 0; b <= k - a; b++)
      for (int c = 0; c <= k - a; c++)
        for (int d = 0; d <= k - max(b, c); d++) {
          array<int, 9> L = {a,         b,         k - a - b,
                             c,         d,         k - c - d,
                             k - a - c, k - b - d, a + b + c + d - k};
          if (L[8] >= 0)
            squares.push_back(L);
        }
  set<T> seen;
  for (auto a : squares)
    for (auto b : squares) {
      T x = {};
      bool ok = true;
      for (int i = 0; i < 9; i++) {
        x[i] = a[i];
        x[9 + i] = b[i];
        if ((x[18 + i] = k - a[i] - b[i]) < 0)
          ok = false;
      }
      if (!ok || seen.count(x))
        continue;
      types.push_back(x);
      for (auto p : perms)
        for (auto u : perms)
          for (auto v : perms)
            for (auto w : perms) {
              T y;
              for (int i = 0; i < 27; i++)
                y[i] =
                    x[u[Dg[i][p[0]]] + 3 * v[Dg[i][p[1]]] + 9 * w[Dg[i][p[2]]]];
              seen.insert(y);
            }
    }
}
int score(const T &t) {
  int s = 0;
  for (int a : t)
    s += a * (a - 1) / 2;
  return s;
}
struct Map4 {
  int x[81];
};
vector<Map4> all;
void initmaps() {
  V4 id = {0, 1, 2, 3};
  do {
    for (auto a : perms)
      for (auto b : perms)
        for (auto c : perms)
          for (auto d : perms) {
            Map4 g;
            for (int w = 0; w < 81; w++) {
              auto *s = Dg[w];
              g.x[w] = a[s[id[0]]] + 3 * b[s[id[1]]] + 9 * c[s[id[2]]] +
                       27 * d[s[id[3]]];
            }
            all.push_back(g);
          }
  } while (next_permutation(id.begin(), id.end()));
}
T profile(const Block &x, int j) {
  T y = {};
  for (int z = 0; z < 27; z++)
    for (int m = x[z]; m; m &= m - 1)
      y[O[z + 27 * low(m)][j]]++;
  return y;
}
vector<int> points(const Block &x) {
  vector<int> v;
  for (int z = 0; z < 27; z++)
    for (int m = x[z]; m; m &= m - 1)
      v.push_back(z + 27 * low(m));
  return v;
}
Block image(const vector<int> &X, const Map4 &g) {
  Block y = {};
  for (int w : X) {
    int v = g.x[w];
    y[v % 27] |= 1 << (v / 27);
  }
  return y;
}
// Pick one of the most repetitive ternary triples. The fourth column
// is specified by a set of colors at every cell of that triple.
struct Enum {
  T mat;
  int limit;
  int need[3][3][3], cnt[3][3], f[3][27], sc[3];
  Block x;
  vector<Block> result;
  vector<array<int, 27>> sym;
  int fix[6][8];
  void symmetry() {
    sym.clear();
    for (auto p : perms)
      for (auto a : perms)
        for (auto b : perms)
          for (auto c : perms) {
            array<int, 27> g;
            bool ok = true;
            for (int i = 0; i < 27; i++) {
              int z = a[Dg[i][p[0]]] + 3 * b[Dg[i][p[1]]] + 9 * c[Dg[i][p[2]]];
              if (mat[z] != mat[i]) {
                ok = false;
                break;
              }
              g[i] = z;
            }
            if (ok)
              sym.push_back(g);
          }
    for (int i = 0; i < 6; i++)
      for (int mask = 0; mask < 8; mask++) {
        int v = 0;
        for (int a = mask; a; a &= a - 1)
          v |= 1 << perms[i][low(a)];
        fix[i][mask] = v;
      }
  }
  // Discard only a prefix with a strictly smaller image that is already known.
  bool norm(int dep) {
    for (auto &g : sym) {
      int alive = 63;
      for (int j = 0; j < dep; j++) {
        if (g[j] >= dep)
          break;
        int m = x[g[j]], q = x[j];
        if ((m == 0 || m == 7))
          continue;
        for (int k = alive; k; k &= k - 1) {
          int p = low(k);
          int t = fix[p][m];
          if (t < q)
            return false;
          if (t > q)
            alive ^= 1 << p;
        }
        if (!alive)
          break;
      }
    }
    return true;
  }
  void go(int d) {
    if (d == 27) {
      if (norm(d)) {
        result.push_back(x);
      }
      return;
    }
    if ((d == 9 || d == 18) && !norm(d))
      return;
    int poss = 7, req = 0;
    for (int i = 0; i < 3; i++) {
      int a = Dg[d][i];
      int m = cnt[i][a] - mat[d];
      for (int r = 0; r < 3; r++) {
        if (!need[i][a][r])
          poss &= ~(1 << r);
        if (need[i][a][r] > m)
          req |= 1 << r;
      }
    }
    if ((req & poss) != req || pc(poss) < mat[d] || pc(req) > mat[d])
      return;
    for (int i = 0; i < 3; i++)
      cnt[i][Dg[d][i]] -= mat[d];
    for (int mask = poss;; mask = (mask - 1) & poss) {
      if ((mask & req) == req && pc(mask) == mat[d]) {
        x[d] = mask;
        bool ok = true;
        for (int i = 0; i < 3; i++)
          for (int b = mask; b; b &= b - 1) {
            int j = low(b);
            need[i][Dg[d][i]][j]--;
            sc[i] += f[i][O[d + j * 27][i]]++;
            if (sc[i] > limit)
              ok = false;
          }
        if (ok)
          go(d + 1);
        for (int i = 0; i < 3; i++)
          for (int b = mask; b; b &= b - 1) {
            int j = low(b);
            need[i][Dg[d][i]][j]++;
            sc[i] -= --f[i][O[d + j * 27][i]];
          }
      }
      if (!mask)
        break;
    }
    for (int i = 0; i < 3; i++)
      cnt[i][Dg[d][i]] += mat[d];
  }
  void gen(const T &t, int maxs = -1) {
    mat = t;
    limit = maxs >= 0 ? maxs : score(mat);
    symmetry();
    result.clear();
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
        cnt[i][j] = 3 * k;
        for (int v = 0; v < 3; v++)
          need[i][j][v] = k;
      }
    memset(f, 0, sizeof f);
    memset(sc, 0, sizeof sc);
    go(0);
  }
};

// Proper 3-coloring of a four-coordinate set with exact balance at
// each of the 12 coordinate levels. Colors are named at first use.
struct Colorer {
  U nb[63], levels[12];
  int quota[3][12], sz;
  int pos[63], labels[63];
  long long calls = 0;
  vector<vector<int>> sols;
  int cap; // 0 to enumerate, 1 to stop at a witness.
  void make(const Block &A) {
    auto P = points(A);
    sz = P.size();
    assert(sz % 9 == 0 && sz > 0 && sz <= 63);
    copy(P.begin(), P.end(), pos);
    for (int i = 0; i < 12; i++) {
      levels[i] = 0;
      for (int c = 0; c < 3; c++)
        quota[c][i] = sz / 9;
    }
    for (int i = 0; i < sz; i++) {
      int w = pos[i];
      nb[i] = 0;
      for (int j = 0; j < 4; j++) {
        levels[3 * j + Dg[w][j]] |= 1ULL << i;
        for (int h = 0; h < sz; h++)
          if (i != h && O[w][j] == O[pos[h]][j])
            nb[i] |= 1ULL << h;
      }
    }
    for (auto mask : levels)
      assert(__builtin_popcountll(mask) == sz / 3);
  }
  bool dfs(U free, U a, U b, U c, int used) {
    calls++;
    if (!free) {
      if (cap == 0)
        sols.emplace_back(labels, labels + sz);
      return cap == 1;
    }
    U work[3] = {a, b, c};
    U forced = 0;
    int color = -1;
    if ((a | b | c) != free)
      return false;
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 12; j++) {
        U v = work[i] & levels[j];
        int m = __builtin_popcountll(v), q = quota[i][j];
        if (m < q)
          return false;
        if (!q) {
          work[i] ^= v;
          continue;
        }
        if (m == q && !forced) {
          forced = v;
          color = i;
        }
      }
    }
    if ((work[0] | work[1] | work[2]) != free)
      return false;
    U opts = free &
             ~((work[0] & work[1]) | (work[0] & work[2]) | (work[1] & work[2]));
    int r = -1;
    if (forced)
      r = __builtin_ctzll(forced);
    else if (opts)
      r = __builtin_ctzll(opts);
    else {
      opts = free & ~(work[0] & work[1] & work[2]);
      if (!opts)
        opts = free;
      int m = -1;
      for (U v = opts; v; v &= v - 1) {
        int i = __builtin_ctzll(v), t = __builtin_popcountll(nb[i] & free);
        if (t > m) {
          r = i;
          m = t;
        }
      }
    }
    U b0 = 1ULL << r;
    for (int i = 0; i < 3 && i <= used; i++) {
      if (!(work[i] & b0) || (forced && i != color))
        continue;
      for (int j = 0; j < 4; j++)
        quota[i][3 * j + Dg[pos[r]][j]]--;
      labels[r] = i;
      U save = work[i];
      work[i] &= ~nb[r];
      if (dfs(free ^ b0, work[0] & ~b0, work[1] & ~b0, work[2] & ~b0,
              max(used, i + 1)))
        return true;
      work[i] = save;
      for (int j = 0; j < 4; j++)
        quota[i][3 * j + Dg[pos[r]][j]]++;
    }
    return false;
  }
  bool color(const Block &A, int lim = 1) {
    make(A);
    sols.clear();
    cap = lim;
    U free = (1ULL << sz) - 1;
    return dfs(free, free, free, free, 0);
  }
};
vector<Block> H[4];
// Generate the allowed hole shapes from their canonical representatives.
void holes() {
  H[0].push_back(Block());
  Block x[4] = {};
  for (int w = 0; w < 81; w++) {
    auto y = Dg[w];
    int s = y[0] + y[1] + y[2] + y[3];
    auto ins = [&](int i) { x[i][w % 27] |= 1 << (w / 27); };
    if ((y[0] + y[1] + y[2]) % 3 == 0 && (y[0] + 2 * y[1] + y[3]) % 3 == 0)
      ins(1);
    if ((s - y[0]) % 3 && (s - y[1]) % 3 && (s - y[2]) % 3 && (s - y[3]) % 3)
      ins(2);
    if (s % 3 == 0)
      ins(3);
  }
  for (int j = 1; j <= 3; j++) {
    auto a = points(x[j]);
    set<Block> v;
    for (auto &g : all)
      v.insert(image(a, g));
    H[j].assign(v.begin(), v.end());
  }
}
bool nextBlock(const Block &a, const Block &b, Block &c) {
  for (int j = 0; j < 27; j++) {
    if (a[j] & b[j])
      return false;
    c[j] = 7 ^ a[j] ^ b[j];
  }
  return true;
}

using Masks = array<array<int, 4>, 4>;
map<int, int> pids;
int FULL = (1 << 27) - 1;
int pr(const Block &x) {
  int m = 0;
  for (int i = 0; i < 27; i++)
    if (x[i])
      m |= 1 << i;
  return m;
}
int enc(int mask) {
  if (pc(mask) == 18 || pc(mask) == 27)
    mask = FULL ^ mask;
  if (!pids.count(mask)) {
    int x = pids.size();
    pids[mask] = x;
  }
  return 1 << pids.at(mask);
}
using Cell = vector<int>;
Cell gen(Colorer &C, const vector<int> &a) {
  Cell r;
  for (int i = 0; i < C.sz; i++)
    r.push_back(C.pos[i] + 81 * a[i]);
  return r;
}
Block projection(const Cell &x, int j) {
  Block p = {};
  for (int v : x) {
    int w = omit(v, j);
    p[w % 27] |= 1 << (w / 27);
  }
  return p;
}

Colorer c;
// Return possible three-coordinate footprints of a second hole block.
// A footprint and its complement have the same index, with sizes
// explicitly checked by the two sides of the adjacent pair.
Masks opts(const Cell &x, int h) {
  Masks v = {};
  for (int j = 0; j < 4; j++) {
    auto P = projection(x, j);
    for (int a = 0; a < 4; a++)
      if (h >> a & 1)
        for (auto &b : H[a]) {
          Block Y;
          int z = enc(pr(b));
          if (v[j][a] & z)
            continue;
          if (!nextBlock(P, b, Y))
            continue;
          if (!c.color(Y))
            continue;
          v[j][a] |= z;
        }
  }
  return v;
}
// The four neighboring holes must have complementary projections.
bool fit(const Masks &b, const Masks &a, array<int, 4> p) {
  do {
    int j = 0;
    for (; j < 4; j++)
      if (!(b[j][p[j]] & a[j][3 - p[j]]))
        break;
    if (j == 4)
      return true;
  } while (next_permutation(p.begin(), p.end()));
  return false;
}
int main() {
  init();
  initmaps();
  holes();

  Masks all;
  for (auto &v : all)
    for (int &x : v)
      x = -1;
  for (int k = 2; k <= 3; k++) {
    gettypes(k);
    Enum e;
    Colorer left, right;
    for (int h = 1; h <= 4 - k; h++) {
      vector<V4> P;
      if (h == 1)
        P.push_back({2, 2, 2, 2});
      if (k == 2 && h == 1)
        P.push_back({2, 2, 2, 3});
      if (k == 2 && h == 1)
        P.push_back({2, 2, 3, 3});
      if (k == 2 && h == 2)
        P = {{2, 2, 2, 2}, {2, 2, 2, 3}};
      int m = 0;
      for (auto p : P)
        for (int v : p)
          m |= 1 << v;
      int n = 0;
      for (auto p : P)
        for (int v : p)
          n |= 1 << (3 - v);
      long long groups = 0, nr = 0, nl = 0;
      long long nx[3] = {}, ny[3] = {};
      for (auto t : types) {
        e.gen(t);
        for (auto &U : e.result) {
          left.color(U, 0);

          if (left.sols.empty())
            continue;
          vector<Masks> L;
          bool loaded = false;
          for (auto &A : H[h]) {
            Block W;
            if (!nextBlock(U, A, W))
              continue;
            right.color(W, 0);
            if (right.sols.empty())
              continue;
            groups++;
            for (auto &t : right.sols) {
              nr++;
              auto Q = opts(gen(right, t), n);
              for (int i = 0; i < (int)P.size(); i++) {
                if (!fit(all, Q, P[i]))
                  continue;
                nx[i]++;
                if (!loaded) {
                  for (auto &r : left.sols) {
                    L.push_back(opts(gen(left, r), m));
                    nl++;
                  }
                  loaded = true;
                }
                for (auto &S : L)
                  if (fit(S, Q, P[i]))
                    ny[i]++;
              }
            }
          }
        }
      }
      cout << k << " " << h << " groups " << groups << " high " << nr << " low "
           << nl << " first";
      for (int i = 0; i < (int)P.size(); i++)
        cout << " " << nx[i];
      cout << " both";
      for (int i = 0; i < (int)P.size(); i++)
        cout << " " << ny[i];
      cout << " color nodes " << c.calls << endl;
      for (int i = 0; i < (int)P.size(); i++)
        if (ny[i]) {
          cerr << "compatible blocks found, no conclusion" << endl;
          return 2;
        }
    }
  }
}
