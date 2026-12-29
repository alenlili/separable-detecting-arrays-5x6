#ifdef NDEBUG
#error Keep assertions enabled.
#endif
// Four binary projections of a single 180-row slice.
// Ternary digits in positions 0,1,2,3 are in increasing powers of 3.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
// First choose a large zero-bit block A in one four-column slice.
namespace Corners {
using U = unsigned long long;
using Word = array<int, 4>;
int pw[] = {1, 3, 9, 27, 81};
int pc(unsigned a) { return __builtin_popcount(a); }
int low(unsigned a) { return __builtin_ctz(a); }
int c(int x, int i) { return x / pw[i] % 3; }

int L0;
vector<unsigned> pl[10];
void partial(int a, int i, int m) {
  if (i >= 9) {
    if (m >= 3)
      pl[m].push_back(a);
    return;
  }
  partial(a, i + 1, m);
  for (int j = 0; j < 3; j++) {
    bool ok = true;
    for (int k = 0; k < i; k++)
      if ((k % 3 == i % 3 || k / 3 == i / 3) && (a >> (9 * j + k) & 1))
        ok = false;
    if (ok)
      partial(a ^ (1 << (9 * j + i)), i + 1, m + 1);
  }
}

using R = array<int, 3>;
using Z = array<unsigned char, 27>;
using Triple = array<int, 3>;
struct Norm {
  unsigned rep;
  vector<Z> iso;
};
map<unsigned, Norm> catalog;
vector<unsigned> types[10];
int proj3(int x, int i) { return x % pw[i] + x / (pw[i] * 3) * pw[i]; }
unsigned turn(unsigned a, const Z &z) {
  unsigned r = 0;
  for (; a; a &= a - 1)
    r |= 1u << z[low(a)];
  return r;
}
bool good(int a) {
  int u = 0;
  for (; a; a &= a - 1) {
    int x = low(a);
    for (int k = 0; k < 3; k++)
      u |= 1 << (3 * k + c(x, k));
  }
  return u == 511;
}
void init() {
  partial(0, 0, 0);
  R id{0, 1, 2}, p = id, x = id, y = id, z = id;
  vector<Z> all;
  do {
    do {
      do {
        do {
          Z f;
          for (int w = 0; w < 27; w++)
            f[w] = x[c(w, p[0])] + 3 * y[c(w, p[1])] + 9 * z[c(w, p[2])];
          all.push_back(f);
        } while (next_permutation(z.begin(), z.end()));
      } while (next_permutation(y.begin(), y.end()));
    } while (next_permutation(x.begin(), x.end()));
  } while (next_permutation(p.begin(), p.end()));
  for (int m = 3; m <= 9; m++) {
    vector<unsigned> a;
    for (unsigned w : pl[m])
      if (good(w)) {
        a.push_back(w);
        if (m >= 6 && !catalog.count(w)) {
          types[m].push_back(w);
          for (auto f : all) {
            unsigned t = turn(w, f);
            auto &g = catalog[t];
            g.rep = w;
            Z inv;
            for (int j = 0; j < 27; j++)
              inv[f[j]] = j;
            g.iso.push_back(inv);
          }
        }
      }
    pl[m].swap(a);
    cout << "layer " << m << " size " << pl[m].size() << " types "
         << types[m].size() << endl;
  }
}
U pack(unsigned a, unsigned b) { return (U(max(a, b)) << 27) + min(a, b); }
int ncase[10];
vector<vector<int>> blocks;
void process(int mx, unsigned a) {
  unordered_set<U> seen;
  unsigned tab[4][3];
  for (int t = mx; t >= 3; t--)
    for (int d = t; d >= 3; d--)
      if (mx + t + d >= 18) {
        for (unsigned b : pl[t])
          if (!(a & b))
            for (unsigned e : pl[d]) {
              if ((a | b) & e)
                continue;
              unsigned x = 9 * 3 - mx - t - d;
              if (seen.count(pack(b, e)))
                continue;

              for (auto &r : tab)
                for (auto &p : r)
                  p = 0;
              int mask[3] = {};
              for (unsigned t = a | b | e; t; t &= t - 1) {
                int h = low(t);
                for (int j = 0; j < 3; j++)
                  mask[j] |= 1 << proj3(h, j);
              }
              if (mask[0] != 511 || mask[1] != 511 || mask[2] != 511)
                continue;
              vector<int> pts;
              int big = 0, k = 0;
              for (unsigned u : {a, b, e}) {
                for (; u; u &= u - 1) {
                  int h = low(u) + 27 * k;
                  pts.push_back(h);
                  for (int j = 0; j < 4; j++)
                    tab[j][c(h, j)] |= 1u << proj3(h, j);
                }
                k++;
              }
              for (auto &r : tab)
                for (auto p : r)
                  big = max(big, pc(p));
              if (big > mx)
                continue;
              for (int j = 0; j < 4; j++)
                for (int l = 0; l < 3; l++)
                  if (pc(tab[j][l]) == mx) {
                    auto &g = catalog.at(tab[j][l]);
                    if (g.rep != a)
                      continue;
                    for (auto &f : g.iso)
                      seen.insert(pack(turn(tab[j][(l + 1) % 3], f),
                                       turn(tab[j][(l + 2) % 3], f)));
                  }
              assert(seen.count(pack(b, e)));
              ncase[x]++;
              blocks.push_back(pts);
            }
      }
}
void generate() {
  init();
  for (int m = 9; m >= 6; m--) {
    for (unsigned a : types[m])
      process(m, a);
    cout << "m " << m << " counts";
    for (int n : ncase)
      cout << " " << n;
    cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
}
} // namespace Corners
using U = unsigned long long;
int digit(int x, int i) {
  return x / (i == 0 ? 1 : i == 1 ? 3 : i == 2 ? 9 : 27) % 3;
}
int pop(int x) { return __builtin_popcount(x); }
int low(int x) { return __builtin_ctz(x); }
int q[] = {1, 3, 9, 27};
int omit(int x, int i) { return x % q[i] + (x / (q[i] * 3)) * q[i]; }
int add(int x, int i, int a) {
  return x % q[i] + x / q[i] * q[i] * 3 + a * q[i];
}
int axis(int s) { return s & 1 ? 2 : 1; }
int two(int x, int y) { return x + 3 * y; }
int nA, nloss;
int mat[27];
struct Color {
  // A list of assigned (x0,x1,x2,x3) words with coordinate i the one bit.
  int w[9], count[3], id;
};
struct Pair {
  // three 3x3 sections for each of two unassigned coordinates
  int left, right; // missing masks encoded together
};
vector<Color> sing[4];

int pairs[3][3], tr[512], candidates[8][8][2], powers[10];
void init() {
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      pairs[i][j] = 1 << two(i, j);
  for (int z = 0; z < 512; z++)
    for (int k = 0; k < 9; k++)
      if (z >> k & 1)
        tr[z] |= pairs[k / 3][k % 3];
  for (int a = 0; a < 8; a++)
    for (int b = 0; b < 8; b++) {
      if (pop(a) == 2 && pop(b) == 2) {
        int i = low(a), j = low(b), u = low(a ^ (1 << i)),
            v = low(b ^ (1 << j));
        candidates[a][b][0] = pairs[i][j] | pairs[u][v];
        candidates[a][b][1] = pairs[i][v] | pairs[u][j];
      }
      if (pop(a) == 1 && pop(b) == 1)
        candidates[a][b][0] = pairs[low(a)][low(b)];
    }
  powers[0] = 1;
  for (int i = 1; i < 10; i++)
    powers[i] = 3 * powers[i - 1];
}

int holes[9];
using H = array<int, 3>;
H canB[27][3];
int nb[9];
long long visits;
void prep() {
  init();
  for (int w = 0; w < 27; w++)
    for (int x = 0; x < 3; x++)
      for (int j = 0; j < 3; j++) {
        int v = omit(w, j), a = v % 3, b = v / 3;
        for (int p = 0; p < 12; p++)
          if ((axis(p) * a + axis(p >> 1) * b + p / 4) % 3 != x)
            canB[w][x][j] |= 1 << p;
      }
}
int putB[9];
Color cur;
void dfsB(int i, int n, int colors, H used) {
  visits++;
  if (n == nloss) {
    cur.id = sing[i].size();
    sing[i].push_back(cur);
    return;
  }
  int m = holes[n], a = 7;
  for (int b = nb[n]; b; b &= b - 1)
    a &= ~(1 << putB[low(b)]);
  for (int y = 0; y < 3 && y <= colors; y++)
    if ((a >> y & 1) && cur.count[y] < 3) {
      H v = canB[m][y];
      for (int j = 0; j < 3; j++)
        v[j] &= used[j];
      if (!v[0] || !v[1] || !v[2])
        continue;
      putB[n] = y;
      cur.count[y]++;
      cur.w[n] = add(m, i, y);
      dfsB(i, n + 1, max(colors, y + 1), v);
      cur.count[y]--;
    }
}
void generateB(int i) {
  int z = (1 << 27) - 1;
  for (int k = 0; k < nA; k++)
    z ^= 1 << omit(mat[k], i);
  assert(pop(z) == nloss);
  for (int t = 0; z; z &= z - 1, t++) {
    int x = holes[t] = low(z);
    nb[t] = 0;
    for (int j = 0; j < t; j++)
      for (int k = 0; k < 3; k++)
        if (omit(x, k) == omit(holes[j], k))
          nb[t] |= 1 << j;
  }
  sing[i].clear();
  dfsB(i, 0, 0, H{4095, 4095, 4095});
}
struct Grid {
  int m[9];
};
vector<Grid> opts(int i, int k, int l, const Color &col) {
  int used[9] = {};
  for (int a = 0; a < nloss; a++) {
    int x = col.w[a];
    used[two(digit(x, k), digit(x, l))] |= 1 << digit(x, i);
  }
  vector<Grid> out;
  for (int s = 0; s < 12; s++) {
    Grid g;
    bool ok = true;
    for (int h = 0; h < 9; h++) {
      int y = (s / 4 + axis(s) * (h % 3) + axis(s >> 1) * (h / 3)) % 3;
      if (used[h] >> y & 1) {
        ok = false;
        break;
      }
      g.m[h] = 7 ^ (1 << y) ^ used[h];
    }
    if (ok)
      out.push_back(g);
  }
  return out;
}
int u[3], v[3], ms[9][2], nopt[9];
vector<Pair> *outp;
void fill(int h) {
  if (h == 9) {
    int x = 0, y = 0;
    for (int i = 0; i < 3; i++) {
      x |= (511 ^ u[i]) << (9 * i);
      y |= (511 ^ v[i]) << (9 * i);
    }
    for (int i = 0; i < 9; i++) {
      int m = (u[0] >> i & 1) + (u[1] >> i & 1) + (u[2] >> i & 1);
      if (!m)
        return;
    }
    outp->push_back({x, y});
    return;
  }
  int &a = u[h % 3], &b = v[h / 3];
  for (int i = 0; i < nopt[h]; i++) {
    int m = ms[h][i];
    if (m & (a | b))
      continue;
    a ^= m;
    b ^= m;
    fill(h + 1);
    a ^= m;
    b ^= m;
  }
}
long long cnt[10], tested[10], kept[10], volume[10], peak[10];
struct Flags {
  U x = 0, y = 0;
  void include(int w) {
    if (w < 64)
      x |= 1ULL << w;
    else
      y |= 1ULL << (w - 64);
  }
  Flags operator&(Flags a) const { return {x & a.x, y & a.y}; }
  bool empty() const { return !(x | y); }
  int first() const { return x ? __builtin_ctzll(x) : 64 + __builtin_ctzll(y); }
  void remove() {
    if (x)
      x &= x - 1;
    else
      y &= y - 1;
  }
};
Flags cross[4][4][96], all[4];
vector<Pair> adj[4][4][96][96];
int bi[4];
void per(int i, int j) {
  int ot = 15 ^ (1 << i) ^ (1 << j), k = low(ot), l = low(ot ^ (1 << k));
  for (auto &a : sing[i]) {
    cross[i][j][a.id] = {};
    for (auto &b : sing[j]) {
      auto X = opts(i, k, l, a), Y = opts(j, k, l, b);
      auto &f = adj[i][j][a.id][b.id];
      f.clear();
      outp = &f;
      for (auto &x : X)
        for (auto &y : Y) {
          for (int h = 0; h < 9; h++) {
            int xx = x.m[h], yy = y.m[h];
            assert(pop(xx) == pop(yy));
            nopt[h] = 1 + (pop(xx) == 2);
            for (int r = 0; r < nopt[h]; r++)
              ms[h][r] = candidates[xx][yy][r];
          }
          fill(0);
        }
      tested[nloss]++;
      if (!f.empty()) {
        sort(f.begin(), f.end(), [](Pair a, Pair b) {
          return a.left != b.left ? a.left < b.left : a.right < b.right;
        });
        f.erase(unique(f.begin(), f.end(),
                       [](Pair a, Pair b) {
                         return a.left == b.left && a.right == b.right;
                       }),
                f.end());
        kept[nloss]++;
        volume[nloss] += f.size();
        peak[nloss] = max(peak[nloss], (long long)f.size());
        cross[i][j][a.id].include(b.id);
      }
    }
  }
}
namespace Dlx {
const int p6[] = {1, 6, 36, 216, 1296};
int project(int x, int i) { return x % p6[i] + x / (6 * p6[i]) * p6[i]; }
int cd(int x, int i) { return x / p6[i] % 6; }
int tags(int x, int n) {
  int b = 0;
  for (int i = 0; i < n; i++)
    b |= (cd(x, i) / 3) << i;
  return b;
}
int idx6(int v, int b, int n) {
  int w = 0;
  for (int i = 0; i < n; i++) {
    w += (3 * (b >> i & 1) + v % 3) * p6[i];
    v /= 3;
  }
  return w;
}
bool plane(int x, int n, int r) {
  int sum = r >> (n - 1);
  for (int i = 0; i < n; i++, x /= 6)
    sum += (i == 0 ? 1 : 1 + (r >> (i - 1) & 1)) * (x % 6);
  return sum % 3 == 0;
}
struct Solver {
  static constexpr int LIM = 18000;
  int above[LIM], below[LIM], col[LIM], row[LIM], prior[LIM], next[LIM],
      sz[LIM];
  int total;
  long long nodes = 0;
  int chosen[200];
  void init(int need, int all) {
    total = all + 1;
    for (int i = 0; i <= all; i++) {
      above[i] = below[i] = i;
      prior[i] = i <= need ? i - 1 : i;
      next[i] = i <= need ? i + 1 : i;
      sz[i] = 0;
    }
    prior[0] = need;
    next[need] = 0;
  }
  void add(int r, const vector<int> &t) {
    int a = total;
    for (int c : t) {
      int x = total++;
      assert(x < LIM && c >= 1 && c < a);
      col[x] = c;
      row[x] = r;
      above[x] = above[c];
      below[x] = c;
      below[above[x]] = x;
      above[c] = x;
      sz[c]++;
      prior[x] = x - 1;
      next[x] = x + 1;
    }
    prior[a] = total - 1;
    next[total - 1] = a;
  }
  void cover(int c) {
    next[prior[c]] = next[c];
    prior[next[c]] = prior[c];
    for (int x = below[c]; x != c; x = below[x])
      for (int y = next[x]; y != x; y = next[y]) {
        below[above[y]] = below[y];
        above[below[y]] = above[y];
        sz[col[y]]--;
      }
  }
  void uncover(int c) {
    for (int x = above[c]; x != c; x = above[x])
      for (int y = prior[x]; y != x; y = prior[y]) {
        below[above[y]] = above[below[y]] = y;
        sz[col[y]]++;
      }
    next[prior[c]] = prior[next[c]] = c;
  }
  template <class Accept> bool dfs(int n, Accept &test) {
    nodes++;
    if (!next[0])
      return test(chosen, n);
    int c = next[0];
    for (int j = next[c]; j; j = next[j])
      if (sz[j] < sz[c]) {
        c = j;
        if (sz[c] <= 1)
          break;
      }
    if (!sz[c])
      return false;
    cover(c);
    for (int x = below[c]; x != c; x = below[x]) {
      for (int y = next[x]; y != x; y = next[y])
        cover(col[y]);
      int h = n;
      if (row[x] >= 0)
        chosen[h++] = row[x];
      if (dfs(h, test))
        return true;
      for (int y = prior[x]; y != x; y = prior[y])
        uncover(col[y]);
    }
    uncover(c);
    return false;
  }
  void real(int w, bool secondary) {
    vector<int> t;
    for (int i = 0; i < 4; i++)
      t.push_back(1 + 216 * i + project(w, i));
    assert(!secondary);
    add(w, t);
  }
  void planes(int *H) {
    for (int i = 0; i < 4; i++)
      for (int b = 0; b < 8; b++)
        if (__builtin_parity(b)) {
          int h = H ? H[i * 4 + b / 2] : 0;
          for (int r = 0; r < 12; r++) {
            if (H && ((r ^ h) & 3 || r == h))
              continue;
            vector<int> t = {865 + i * 4 + b / 2};
            for (int a = 0; a < 27; a++) {
              int v = idx6(a, b, 3);
              if (plane(v, 3, r))
                t.push_back(1 + 216 * i + v);
            }
            add(-1, t);
          }
        }
  }
};
} // namespace Dlx
namespace Proof {
using namespace Dlx;
Solver first;
int fulls[10];
set<string> records;
void verify(const int *rows, int n) {
  int gap[4][216] = {}, total = 0;
  for (int i = 0; i < n; i++) {
    int w = rows[i];
    total += tags(w, 4) == 0;
    for (int j = 0; j < 4; j++)
      assert(++gap[j][project(w, j)] == 1);
  }
  assert(total == 27 - nloss);
  for (auto &v : gap) {
    for (int a = 0; a < 216; a++)
      if (!v[a])
        assert(__builtin_parity(tags(a, 3)));
    for (int j = 0; j < 3; j++) {
      int occ[36] = {};
      for (int a = 0; a < 216; a++)
        if (v[a])
          occ[project(a, j)]++;
      for (int k : occ)
        assert(k == 5);
    }
  }
}
bool got(int *rows, int n) {
  assert(n == 180);
  fulls[nloss]++;
  int ordered[180];
  copy(rows, rows + n, ordered);
  sort(ordered, ordered + n);
  verify(ordered, n);
  string s;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < 4; j++)
      s += '0' + cd(ordered[i], j);
  records.insert(s);
  return false;
}
bool allowed(int w, const array<Pair, 6> &v) {
  int b = tags(w, 4), t = pop(b), a = 0;
  for (int i = 0; i < 4; i++)
    a += q[i] * (cd(w, i) % 3);
  if (t == 0)
    return find(mat, mat + nA, a) != mat + nA;
  if (t == 1) {
    auto &x = sing[low(b)][bi[low(b)]];
    return find(x.w, x.w + nloss, a) != x.w + nloss;
  }
  int m = 0;
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < j; i++, m++) {
      if (!(b >> i & 1) || !(b >> j & 1))
        continue;
      int z = cd(w, i) % 3 + 3 * (cd(w, j) % 3);
      int r = 0;
      for (int k = 0; k < 4; k++)
        if (k != i && k != j) {
          int mask = r++ ? v[m].right : v[m].left;
          if (!(b >> k & 1) && ((mask >> (z + 9 * cd(w, k))) & 1) != (t == 3))
            return false;
        }
    }
  return true;
}
void check(const array<Pair, 6> &v) {
  first.init(880, 880);
  first.planes(nullptr);
  for (int w = 0; w < 1296; w++)
    if (allowed(w, v))
      first.real(w, false);
  first.dfs(0, got);
}
} // namespace Proof
// D_q is the three-bit block with bit q zero.  The four-bit block is E.
// Each Triple stores a section of D_q, possible hole planes and projections.
struct Triple {
  int m, h;
};
vector<Triple> buckets[32768];
int keys[32768];
int vecH[12];
int ix(int m) {
  unsigned h = (unsigned(m) * 2654435761u) >> 17;
  while (keys[h] && keys[h] != m)
    h = (h + 1) & 32767;
  return h;
}
int m3[27][3];
int well(int x) {
  return ((x | x >> 3 | x >> 6) & 7) == 7 &&
         ((tr[x] | tr[x] >> 3 | tr[x] >> 6) & 7) == 7;
}
int totalT;
void gt(int m, int a, int b, int c, int u, int n) {
  if (n >= 3 && well(a) && well(b) && well(c)) {
    int k = a + (b << 9) + (c << 18);
    Triple t = {};
    t.m = m;
    for (int j = 0; j < 12; j++)
      if (!(m & vecH[j]))
        t.h |= 1 << j;
    if (t.h) {
      int z = ix(k);
      keys[z] = k;
      buckets[z].push_back(t);
      totalT++;
    }
  }
  if (n < 9)
    for (int j = u; j < 27; j++) {
      if ((a & m3[j][0]) || (b & m3[j][1]) || (c & m3[j][2]))
        continue;
      gt(m | 1 << j, a ^ m3[j][0], b ^ m3[j][1], c ^ m3[j][2], j + 1, n + 1);
    }
}
void prepare() {
  for (int j = 0; j < 27; j++) {
    int x = j % 3, y = j / 3 % 3, z = j / 9;
    m3[j][0] = pairs[x][y];
    m3[j][1] = pairs[x][z];
    m3[j][2] = pairs[y][z];
    for (int k = 0; k < 12; k++)
      if ((x + axis(k) * y + axis(k >> 1) * z + k / 4) % 3 == 0)
        vecH[k] |= 1 << j;
  }
  gt(0, 0, 0, 0, 0, 0);
}
U steps[10][10];
struct Projs {
  int n = 0, w[128];
  void push(int x) {
    for (int i = 0; i < n; i++)
      if (w[i] == x)
        return;
    assert(n < 128);
    w[n++] = x;
  }
};
int optsT(int a, int b, int c, Projs &e) {
  int v[3];
  e.n = 0;
  for (int j = 0; j < 3; j++) {
    int h = ((a & 511)) | ((b & 511) << 9) | ((c & 511) << 18);
    v[j] = ix(h);
    if (!keys[v[j]])
      return 0;
    a >>= 9;
    b >>= 9;
    c >>= 9;
  }
  for (auto &x : buckets[v[0]])
    for (auto &y : buckets[v[1]]) {

      if (!(x.h & y.h) || (x.m & y.m))
        continue;
      for (auto &z : buckets[v[2]]) {
        if (z.m & (x.m | y.m))
          continue;
        for (int m = x.h & y.h & z.h; m; m &= m - 1) {
          int used = x.m | y.m | z.m | vecH[low(m)];
          int miss = ((1 << 27) - 1) ^ used;
          assert(pop(miss) == 9 - nloss);
          e.push(miss);
        }
      }
    }
  return e.n;
}
bool fillE(int *ms, int h) {
  if (h == 0)
    return true;
  int u = low(ms[3]);
  for (int a = 0; a < 3; a++) {
    int q = u + a * 27, m[4];
    bool ok = true;
    for (int i = 0; i < 4; i++) {
      int b = omit(q, i);
      if (!(ms[i] >> b & 1)) {
        ok = false;
        break;
      }
      m[i] = ms[i] ^ (1 << b);
    }
    if (ok && fillE(m, h - 1))
      return true;
  }
  return false;
}
Projs Z[4];
bool checkE() {
  for (int i = 0; i < Z[0].n; i++)
    for (int j = 0; j < Z[1].n; j++)
      for (int k = 0; k < Z[2].n; k++)
        for (int l = 0; l < Z[3].n; l++) {
          int x[4] = {Z[0].w[i], Z[1].w[j], Z[2].w[k], Z[3].w[l]};
          if (fillE(x, 9 - nloss))
            return true;
        }
  return false;
}
vector<Pair> reps[4][4][96][96];
using Perm = array<int, 3>;
vector<Perm> Pg;
int trans[6][6][512];
int applyT(int x, int a, int b) {
  int *t = trans[a][b];
  return t[x & 511] | t[x >> 9 & 511] << 9 | t[x >> 18] << 18;
}
void setupPerms() {
  Perm p = {0, 1, 2};
  do {
    Pg.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      for (int u = 0; u < 512; u++) {
        int v = 0;
        for (int mask = u; mask; mask &= mask - 1) {
          int k = low(mask);
          v |= 1 << (Pg[i][k % 3] + 3 * Pg[j][k / 3]);
        }
        trans[i][j][u] = v;
      }
}
void reduce(int i, int j) {
  for (const auto &a : sing[i])
    for (const auto &b : sing[j]) {
      auto &v = reps[i][j][a.id][b.id];
      v.clear();
      set<U> seen;
      for (auto &s : adj[i][j][a.id][b.id]) {
        U key = (U(s.left) << 27) | s.right;
        if (seen.count(key))
          continue;
        v.push_back(s);
        for (int g = 0; g < (j == 1 ? 6 : 1); g++)
          for (int h = 0; h < 6; h++) {
            bool ok = true;
            for (int u = 0; u < 3; u++)
              if ((a.count[u] && Pg[g][u] != u) ||
                  (b.count[u] && Pg[h][u] != u))
                ok = false;
            if (ok)
              seen.insert((U(applyT(s.left, g, h)) << 27) |
                          applyT(s.right, g, h));
          }
      }
    }
}
void join6() {
  int t = nloss;
  auto &v = steps[t];
  auto &a = reps[0][1][bi[0]][bi[1]], &b = reps[0][2][bi[0]][bi[2]],
       &c = adj[1][2][bi[1]][bi[2]];
  auto &d = reps[0][3][bi[0]][bi[3]], &e = adj[1][3][bi[1]][bi[3]],
       &f = adj[2][3][bi[2]][bi[3]];
  for (auto &p : a)
    for (auto &q : b)
      for (auto &r : c) {
        v[0]++;
        if (!optsT(p.right, q.right, r.right, Z[3]))
          continue;
        v[1]++;
        for (auto &s : d)
          for (auto &u : e) {
            v[2]++;
            if (!optsT(p.left, s.right, u.right, Z[2]))
              continue;
            v[3]++;
            for (auto &w : f) {
              v[4]++;
              if (!optsT(q.left, s.left, w.right, Z[1]))
                continue;
              v[5]++;
              if (!optsT(r.left, u.left, w.left, Z[0]))
                continue;
              v[6]++;
              if (checkE()) {
                v[7]++;

                Proof::check({p, q, r, s, u, w});
              }
            }
          }
      }
}

void go6(int h) {
  if (h == 4) {
    cnt[nloss]++;
    join6();
    return;
  }
  Flags b = all[h];
  for (int i = 0; i < h; i++)
    b = b & cross[i][h][bi[i]];
  for (; !b.empty(); b.remove()) {
    bi[h] = b.first();
    go6(h + 1);
  }
}
void stage() {
  for (int i = 0; i < 4; i++) {
    generateB(i);
    if (sing[i].empty())
      return;
    assert(sing[i].size() <= 96);
    all[i] = {};
    for (auto &v : sing[i])
      all[i].include(v.id);
  }
  for (int i = 0; i < 4; i++)
    for (int j = i + 1; j < 4; j++) {
      auto v = kept[nloss];
      per(i, j);
      if (v == kept[nloss])
        return;
      if (i == 0)
        reduce(i, j);
    }
  go6(0);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  Corners::generate();
  prep();
  prepare();
  setupPerms();
  for (auto &p : Corners::blocks) {
    nA = int(p.size());
    nloss = 27 - nA;
    copy(p.begin(), p.end(), mat);
    stage();
  }
  for (int i = 0; i <= 9; i++) {
    cout << "loss " << i << " anchors " << Corners::ncase[i] << " tuples "
         << cnt[i] << " visits";
    for (int j = 0; j < 8; j++)
      cout << " " << steps[i][j];
    cout << " solutions " << Proof::fulls[i] << endl;
  }
  ofstream f(argv[1]);
  assert(f);
  int n = 0;
  for (auto &v : Proof::records)
    f << n++ << " 0 0 0 " << v << "\n";
  f.close();
  assert(f);
  cout << "distinct " << n << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
