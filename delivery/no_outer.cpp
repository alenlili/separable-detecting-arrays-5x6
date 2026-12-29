#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error This proof requires assertions.
#endif
// Exhaustive check of local five-cycle conditions. See outer.md.
// Words in k finite coordinates are base-5 integers, leftmost digit first.
using namespace std;
using U = unsigned long long;
using A3 = array<int, 3>;
using A4 = array<int, 4>;
using A5 = array<int, 5>;
int mod(int a) { return (a + 50) % 5; }
int pw5[] = {1, 5, 25, 125, 625, 3125};
int dig(int n, int y, int j) { return y / pw5[n - j - 1] % 5; }
int del(int n, int y, int j) {
  int p = pw5[n - j - 1];
  return y % p + y / (5 * p) * p;
}
int proj4[625][4], proj5[3125][5];
int xy[125];
struct Triangle {
  int f, du[3], mask;
};
vector<Triangle> tri;
vector<int> choices[5];
int patterns[2];
// Complete each 15-row subarray A, enforcing all three pair projections.
struct PLS {
  int need[3][25], count, shift;
  int orbit[25];
  int dx, dy, dz;
  void finish(int n) {
    int mask = 0;
    for (int i = 0; i < 25; i++)
      if (orbit[i])
        mask |= 1 << i;
    {
      assert(n == 15);
      for (int i = 0; i < 25; i++)
        if (orbit[i] != 0 && orbit[i] != 5) {
          cerr << "non-invariant bottom triangle\n";
          exit(3);
        }
      Triangle t = {};
      t.f = shift;
      t.du[0] = dx;
      t.du[1] = dy;
      t.du[2] = dz;
      t.mask = mask;
      choices[shift].push_back(tri.size());
      tri.push_back(t);
    }
    count++;
  }
  void fill(int w, int d) {
    while (w < 25 && !need[0][w])
      w++;
    if (w == 25) {
      finish(d);
      return;
    }
    int a = w / 5, b = w % 5;
    for (int c = 0; c < 5; c++)
      if (need[1][a * 5 + c] && need[2][b * 5 + c]) {
        int z = w * 5 + c;
        need[1][a * 5 + c] = need[2][b * 5 + c] = 0;
        orbit[xy[z]]++;
        fill(w + 1, d + 1);
        orbit[xy[z]]--;
        need[1][a * 5 + c] = need[2][b * 5 + c] = 1;
      }
  }
  void solve(int s, int x, int y, int z) {
    shift = s;
    dx = x;
    dy = y;
    dz = z;
    count = 0;
    int F[] = {0, 0, s}, G[] = {x, y, mod(s + z)};
    for (int j = 0; j < 3; j++)
      for (int w = 0; w < 25; w++) {
        int v = mod(w % 5 - w / 5);
        need[j][w] = v != G[j] && v != F[j];
      }
    memset(orbit, 0, sizeof orbit);
    fill(0, 0);
  }
};
void setup() {
  for (int w = 0; w < 625; w++)
    for (int j = 0; j < 4; j++)
      proj4[w][j] = del(4, w, j);
  for (int w = 0; w < 3125; w++)
    for (int j = 0; j < 5; j++)
      proj5[w][j] = del(5, w, j);
  for (int w = 0; w < 125; w++) {
    int a = w / 25, b = w / 5 % 5, c = w % 5;
    xy[w] = mod(b - a) * 5 + mod(c - a);
  }
  PLS t;
  for (int s = 0; s < 5; s++) {
    for (int x = 1; x <= 4; x++)
      for (int y = 1; y <= 4; y++)
        for (int z = 1; z <= 4; z++) {
          t.solve(s, x, y, z);
          assert(t.count <= 2);
          if (t.count)
            patterns[t.count - 1]++;
        }
  }
  cout << "triangle shifts ";
  for (auto &w : choices)
    cout << w.size() << " ";
  cout << "unique/double " << patterns[0] << "/" << patterns[1];
  cout << endl;
}
// Reused exact cover engine. A first-witness call may stop early and
// is always followed by a fresh init before the next search.
struct DLX {
  static const int MAX = 20000;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[2200], stack[520], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 2200);
    for (int i = 0; i <= m; i++) {
      up[i] = down[i] = i;
      size[i] = 0;
      left[i] = i - 1;
      right[i] = i + 1;
    }
    left[0] = m;
    right[m] = 0;
  }
  void add(int w, const int *c, int n) {
    int first = top + 1;
    for (int j = 0; j < n; j++) {
      int t = ++top, a = c[j];
      assert(t < MAX && a > 0);
      col[t] = a;
      code[t] = w;
      size[a]++;
      up[t] = up[a];
      down[t] = a;
      down[up[a]] = t;
      up[a] = t;
      left[t] = t - 1;
      right[t] = t + 1;
    }
    right[top] = first;
    left[first] = top;
  }
  void cover(int c) {
    right[left[c]] = right[c];
    left[right[c]] = left[c];
    for (int r = down[c]; r != c; r = down[r])
      for (int t = right[r]; t != r; t = right[t]) {
        down[up[t]] = down[t];
        up[down[t]] = up[t];
        size[col[t]]--;
      }
  }
  void restore(int c) {
    for (int r = up[c]; r != c; r = up[r])
      for (int t = left[r]; t != r; t = left[t]) {
        down[up[t]] = up[down[t]] = t;
        size[col[t]]++;
      }
    right[left[c]] = left[right[c]] = c;
  }
  template <class End> bool dfs(int n, End &emit) {
    ++nodes;
    int c = right[0];
    if (!c)
      return emit(stack, n);
    for (int t = right[c]; t; t = right[t])
      if (size[t] < size[c]) {
        c = t;
        if (size[c] <= 1)
          break;
      }
    if (!size[c])
      return false;
    cover(c);
    for (int r = down[c]; r != c; r = down[r]) {
      assert(n < 520);
      stack[n] = code[r];
      for (int j = right[r]; j != r; j = right[j])
        cover(col[j]);
      if (dfs(n + 1, emit))
        return true;
      for (int j = left[r]; j != r; j = left[j])
        restore(col[j]);
    }
    restore(c);
    return false;
  }
} dlx;

namespace Var {
using TriWords = array<int, 15>;
using BT = array<int, 20>;
A5 P[120];
int inv[120], mul[120][120];
int idp(A5 a) {
  int r = lower_bound(P, P + 120, a) - P;
  assert(r < 120 && P[r] == a);
  return r;
}
vector<int> cyc5, gens;
int subgroup[120];
A5 power[120];
int expn[120];
int comb(int a, int b, int c) { return mul[a][mul[b][c]]; }
struct Two {
  U a = 0, b = 0;
  void set(int i) {
    if (i < 64)
      a |= 1ULL << i;
    else
      b |= 1ULL << (i - 64);
  }
  void remove(Two x) {
    a &= ~x.a;
    b &= ~x.b;
  }
  int pop() {
    int x;
    if (a) {
      x = __builtin_ctzll(a);
      a &= a - 1;
    } else {
      x = 64 + __builtin_ctzll(b);
      b &= b - 1;
    }
    return x;
  }
  bool any() const { return a || b; }
  int count() const {
    return __builtin_popcountll(a) + __builtin_popcountll(b);
  }
};
// 20-row B arrays normalized to forbidden maps id, id, p.
struct BS {
  vector<BT> L;
  Two full, used[125];
  int left[5], right[5];
  BT w;
  void fill(int n, int t) {
    if (t == 25) {
      assert(n == 20 && L.size() < 128);
      int id = L.size();
      L.push_back(w);
      full.set(id);
      for (int x : w)
        used[x].set(id);
      return;
    }
    int a = t / 5, b = t % 5;
    if (a == b) {
      fill(n, t + 1);
      return;
    }
    for (int m = 31 ^ (left[a] | right[b]); m; m &= m - 1) {
      int q = m & -m;
      left[a] ^= q;
      right[b] ^= q;
      w[n] = 5 * t + __builtin_ctz(q);
      fill(n + 1, t + 1);
      left[a] ^= q;
      right[b] ^= q;
    }
  }
  void gen(int i) {
    for (int j = 0; j < 5; j++) {
      left[j] = 1 << j;
      right[j] = 1 << P[i][j];
    }
    fill(0, 0);
  }
} bs[120];
int toep[120][120][125];
void initperm() {
  A5 x = {0, 1, 2, 3, 4};
  int np = 0;
  do {
    P[np++] = x;
  } while (next_permutation(x.begin(), x.end()));
  for (int i = 0; i < 120; i++)
    for (int j = 0; j < 120; j++) {
      A5 w;
      for (int t = 0; t < 5; t++)
        w[t] = P[i][P[j][t]];
      if (!(mul[i][j] = idp(w)))
        inv[i] = j;
      for (int w = 0; w < 125; w++)
        toep[i][j][w] = w / 25 * 25 + 5 * P[i][w / 5 % 5] + P[j][w % 5];
    }
  for (int i = 0; i < 120; i++) {
    int a = 0;
    for (int j = 0; j < 5; j++) {
      power[i][j] = a;
      a = mul[a][i];
    }
    if (a == 0) {
      cyc5.push_back(i);
      if (i && !subgroup[i]) {
        gens.push_back(i);
        for (int j = 1; j <= 4; j++) {
          subgroup[power[i][j]] = i;
          expn[power[i][j]] = j;
        }
      }
    }
    bs[i].gen(i);
  }
  assert(cyc5.size() == 25 && gens.size() == 6);
}
struct Patch {
  TriWords A;
  int g[3], G;
};
struct Ren {
  A4 p, r;
  int im[4][72];
};
// Four finite coordinates. Index t names the omitted vertex of a triangle.
struct R {
  int f[4][4] = {};
  vector<Ren> group;
  vector<Patch> sets[4];
  map<TriWords, int> code[4];
  int d[4][3], other[4][3][2];
  int a[4], x[4], y[4], q[4];
  Two mask[4];
  void set(int i, int j, int k) {
    f[1][2] = i;
    f[1][3] = j;
    f[2][3] = k;
    for (int s = 0; s < 4; s++)
      for (int t = 0; t < s; t++)
        f[s][t] = inv[f[t][s]];
    for (int b = 0; b < 4; b++) {
      int n = 0;
      for (int e = 0; e < 4; e++)
        if (e != b)
          d[b][n++] = e;
    }
    for (int b = 0; b < 4; b++)
      for (int t = 0; t < 3; t++) {
        int l = d[b][2 - t], e = 0;
        while (d[l][2 - e] != b)
          e++;
        other[b][t][0] = l;
        other[b][t][1] = e;
      }
  }
  int num() const { return f[1][2] * 14400 + f[1][3] * 120 + f[2][3]; }
  bool canonical() {
    group.clear();
    A4 p = {0, 1, 2, 3};
    do {
      for (int i = 0; i < 120; i++) {
        Ren g{};
        g.p = p;
        for (int t = 0; t < 4; t++)
          g.r[t] = mul[i][f[p[t]][p[0]]];
        auto get = [&](int s, int t) {
          return comb(g.r[t], f[p[s]][p[t]], inv[g.r[s]]);
        };
        int u = get(1, 2) * 14400 + get(1, 3) * 120 + get(2, 3);
        if (u < num())
          return false;
        if (u == num())
          group.push_back(g);
      }
    } while (next_permutation(p.begin(), p.end()));
    return true;
  }
  void make() {
    for (int t = 0; t < 4; t++) {
      sets[t].clear();
      code[t].clear();
      int i = d[t][0], j = d[t][1], k = d[t][2];
      int w = comb(f[k][i], f[j][k], f[i][j]);
      for (int r : gens)
        if (!w || subgroup[w] == r) {
          int e[3];
          A5 h;
          for (int u = 0; u < 5; u++)
            h[u] = P[power[r][u]][0];
          e[0] = idp(h);
          e[1] = mul[f[i][j]][e[0]];
          e[2] = mul[f[i][k]][e[0]];
          for (int id : choices[expn[w]]) {
            const auto &b = tri[id];
            Patch a;
            a.G = r;
            for (int z = 0; z < 3; z++) {
              int o = z == 2 ? 1 : 0, l = z == 0 ? 1 : 2;
              int off = (z == 2 ? b.f : 0) + b.du[z];
              A5 tr;
              for (int s = 0; s < 5; s++)
                tr[s] = mod(s + off);
              a.g[z] = comb(e[l], idp(tr), inv[e[o]]);
            }
            int n = 0;
            for (int m = b.mask; m; m &= m - 1) {
              int z = __builtin_ctz(m);
              for (int x = 0; x < 5; x++)
                a.A[n++] = 25 * P[e[0]][x] + 5 * P[e[1]][mod(x + z / 5)] +
                           P[e[2]][mod(x + z % 5)];
            }
            sort(a.A.begin(), a.A.end());
            assert(!code[t].count(a.A));
            code[t][a.A] = sets[t].size();
            sets[t].push_back(a);
          }
        }
    }
    for (auto &g : group)
      for (int t = 0; t < 4; t++) {
        int u = g.p[t];
        for (int z = 0; z < (int)sets[u].size(); z++) {
          auto &v = sets[u][z];
          TriWords A;
          for (int k = 0; k < 15; k++) {
            int y = 0;
            for (int l = 0; l < 4; l++)
              if (l != t) {
                int old = g.p[l] - (g.p[l] > u);
                y = 5 * y + P[g.r[l]][dig(3, v.A[k], old)];
              }
            A[k] = y;
          }
          sort(A.begin(), A.end());
          auto it = code[t].find(A);
          assert(it != code[t].end());
          g.im[t][z] = it->second;
        }
      }
  }
  bool minrep() {
    for (const auto &g : group) {
      for (int i = 0; i < 4; i++) {
        int z = g.im[i][a[g.p[i]]];
        if (z < a[i])
          return false;
        if (z > a[i])
          break;
      }
    }
    return true;
  }
  bool aligned() {
    int g = sets[0][a[0]].G;
    for (int t = 1; t < 4; t++)
      if (sets[t][a[t]].G != g)
        return false;
    return true;
  }
  // Get the forbidden maps from three neighboring triangles, then screen B.
  bool patch(int j) {
    int xy[3];
    for (int t = 0; t < 3; t++) {
      int l = other[j][t][0];
      xy[t] = sets[l][a[l]].g[other[j][t][1]];
    }
    int u = x[j] = xy[0], v = y[j] = xy[1], p = q[j] = comb(inv[v], xy[2], u);
    Two m = bs[p].full;
    int *tr = toep[inv[u]][inv[v]];
    for (int w : sets[j][a[j]].A) {
      m.remove(bs[p].used[tr[w]]);
      if (!m.any())
        return false;
    }
    mask[j] = m;
    return true;
  }
  // Exact cover of 440 triples and one choice for each of four B arrays.
  template <class Emit> bool search(Emit &emit) {
    int cid[4][125] = {}, n = 0;
    for (int j = 0; j < 4; j++) {
      for (int w : sets[j][a[j]].A)
        cid[j][w] = -1;
      for (int w = 0; w < 125; w++)
        cid[j][w] = cid[j][w] < 0 ? 0 : ++n;
    }
    assert(n == 440);
    dlx.init(444);
    for (int w = 0; w < 625; w++) {
      int C[4], j = 0;
      for (; j < 4; j++)
        if (!(C[j] = cid[j][proj4[w][j]]))
          break;
      if (j == 4)
        dlx.add(w, C, 4);
    }
    for (int j = 0; j < 4; j++) {
      int *tr = toep[x[j]][y[j]];
      for (Two m = mask[j]; m.any();) {
        int h = m.pop();
        int c[21], b = 0;
        c[b++] = 441 + j;
        for (int w : bs[q[j]].L[h]) {
          int v = cid[j][tr[w]];
          assert(v);
          c[b++] = v;
        }
        dlx.add(625 + 128 * j + h, c, b);
      }
    }
    return dlx.dfs(0, emit);
  }
};
} // namespace Var
namespace Var {
struct LocalData {
  int F;
  Patch p;
};
vector<LocalData> table;
map<pair<int, TriWords>, int> indexT;
int renamed[120][480];
int idFor(int f, TriWords a) {
  sort(a.begin(), a.end());
  auto it = indexT.find({f, a});
  assert(it != indexT.end());
  return it->second;
}
void indexAll() {
  for (int h : cyc5) {
    R r;
    // Triangle 012 omits 3 within the four-vertex set.
    r.set(h, 0, 0);
    r.make();
    for (auto &t : r.sets[3]) {
      assert(!indexT.count({h, t.A}));
      indexT[{h, t.A}] = table.size();
      table.push_back({h, t});
    }
  }
  assert(table.size() == 480);
  for (int x = 0; x < 120; x++)
    for (int t = 0; t < 480; t++) {
      auto &z = table[t];
      TriWords l;
      for (int i = 0; i < 15; i++) {
        int w = z.p.A[i];
        l[i] = 25 * P[x][w / 25] + toep[x][x][w] % 25;
      }
      renamed[x][t] = idFor(comb(x, z.F, inv[x]), l);
    }
}
// Store ordered faces by the four normalized triangle identifiers.
using Key = uint64_t;
Key encode(const A4 &a) {
  Key x = 0;
  for (int i = 3; i >= 0; i--)
    x = x * 512 + a[i];
  return x;
}
A4 decode(Key x) {
  A4 a;
  for (int i = 0; i < 4; i++) {
    a[i] = x % 512;
    x >>= 9;
  }
  return a;
}
vector<Key> keys, starts;
void insertProfile(R &r) {
  A4 p = {0, 1, 2, 3};
  do {
    int lab[4], ids[4], first[4];
    for (int i = 0; i < 4; i++) {
      lab[i] = r.f[p[i]][p[0]];
    }
    for (int t = 0; t < 4; t++) {
      int take = p[t], a = p[r.d[t][0]], b = p[r.d[t][1]], c = p[r.d[t][2]];
      first[t] = lab[r.d[t][0]];
      int v = comb(r.f[c][a], r.f[b][c], r.f[a][b]);
      TriWords triSet;
      int n = 0;
      for (int z : r.sets[take][r.a[take]].A) {
        int x = dig(3, z, a - (a > take)), y = dig(3, z, b - (b > take)),
            w = dig(3, z, c - (c > take));
        triSet[n++] = 25 * x + P[r.f[b][a]][y] * 5 + P[r.f[c][a]][w];
      }
      ids[t] = idFor(v, triSet);
    }
    for (int h = 0; h < 120; h++) {
      A4 z;
      for (int i = 0; i < 4; i++)
        z[i] = renamed[mul[h][first[i]]][ids[i]];
      Key k = encode(z);
      keys.push_back(k);
      if (!h && p == A4{0, 1, 2, 3})
        starts.push_back(k);
    }
  } while (next_permutation(p.begin(), p.end()));
}
void finishProfiles() {
  sort(keys.begin(), keys.end());
  keys.erase(unique(keys.begin(), keys.end()), keys.end());
  cout << "profiles " << starts.size() << " labeled " << keys.size() << endl;
}
struct Shape {
  A4 local[5];
  int f[5][5], id[5][5];
  R block[5];
  void prepare() {
    memset(f, 0, sizeof f);
    for (int p = 1; p < 5; p++)
      for (int j = 0; j < 5; j++)
        if (j != p) {
          id[p][j] = id[j][p] = local[p][j - (j > p)];
        }
    for (int i = 1; i < 5; i++)
      for (int j = i + 1; j < 5; j++) {
        int q = 0, z[2];
        for (int b = 1; b < 5; b++)
          if (b != i && b != j)
            z[q++] = b;
        assert(q == 2);
        int x = id[z[0]][z[1]];
        f[i][j] = table[x].F;
        f[j][i] = inv[f[i][j]];
      }
  }
  bool close() {
    for (int j = 1; j < 5; j++)
      local[0][j - 1] = id[0][j];
    local[0][0] = renamed[f[2][1]][local[0][0]];
    return binary_search(keys.begin(), keys.end(), encode(local[0]));
  }
  void data() {
    for (int p = 0; p < 5; p++) {
      auto &r = block[p];
      r.set(0, 0, 0);
      for (int j = 0; j < 5; j++)
        if (j != p) {
          int t = j - (j > p);
          auto &src = table[id[p][j]];
          int s[3], n = 0;
          for (int k = 0; k < 5; k++)
            if (k != p && k != j)
              s[n++] = k;
          int x = f[s[0]][s[1]], y = f[s[0]][s[2]], z = f[s[1]][s[2]];
          assert(comb(inv[y], z, x) == src.F);
          Patch a = src.p;
          for (int &w : a.A)
            w = toep[x][y][w];
          a.g[0] = mul[x][a.g[0]];
          a.g[1] = mul[y][a.g[1]];
          a.g[2] = comb(y, a.g[2], inv[x]);
          r.sets[t].assign(1, a);
          r.a[t] = 0;
        }
      for (int t = 0; t < 4; t++) {
        bool b = r.patch(t);
        assert(b);
      }
    }
  }
} shape;
long long visits[6], closed, coherent;
void finishOne();
// Faces 4,3,2,1 include the global root 0. Face 0 needs a change of root.
void join(int dep) {
  if (dep == 0) {
    shape.prepare();
    visits[0]++;
    if (!shape.close())
      return;
    closed++;
    bool a = true;
    int q = table[shape.id[1][2]].p.G;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < i; j++)
        if (table[shape.id[j][i]].p.G != q)
          a = false;
    coherent += a;
    shape.data();
    finishOne();
    return;
  }
  A4 a = {};
  for (int j = dep + 1; j < 5; j++)
    a[j - 1] = shape.local[j][dep];
  Key lo = encode(a), hi = lo + (1ULL << (9 * dep));
  auto start = lower_bound(keys.begin(), keys.end(), lo);
  for (auto it = start; it != keys.end() && *it < hi; it++) {
    shape.local[dep] = decode(*it);
    visits[dep]++;
    join(dep - 1);
  }
}
void joinAll() {
  for (Key a : starts) {
    visits[4]++;
    shape.local[4] = decode(a);
    join(3);
  }
  cout << "visits ";
  for (int i = 4; i >= 0; i--)
    cout << visits[i] << " ";
  cout << "closed " << closed << " aligned " << coherent << " cpu "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
} // namespace Var
namespace Var {
int lpos(int p, int j) { return j - (j > p); }
struct Fragment {
  array<int, 90> rows;
  A5 b{};
};
using Cap = array<int, 105>;
vector<Fragment> Usel[5];
Fragment *selected[5];
struct Piece {
  Fragment *part;
  Cap cap;
};
vector<Piece> Csel[5];
Cap *chosen[5];
map<A5, vector<Fragment *>> classes[5];
vector<Fragment *> *active[5];
long long ncalls;
int ord[5];
long long maxpieces, maxCap, testsU, testsC, testsR, candR;
long long fullCount, compCount, rootCount;
void solveR() {
  candR++;
  bool busy[5][625] = {};
  int ix[5][625], n = 0;
  for (int p = 0; p < 5; p++) {
    for (int w : selected[p]->rows)
      busy[p][w] = true;
    for (int w : *chosen[p]) {
      assert(!busy[p][w]);
      busy[p][w] = true;
    }
    for (int w = 0; w < 625; w++)
      ix[p][w] = busy[p][w] ? 0 : ++n;
  }
  assert(n == 2150);
  dlx.init(n);
  for (int w = 0; w < 3125; w++) {
    int v[5], p = 0;
    for (; p < 5; p++)
      if (!(v[p] = ix[p][proj5[w][p]]))
        break;
    if (p == 5)
      dlx.add(w, v, 5);
  }
  auto done = [](int *, int n) -> bool {
    assert(n == 430);
    cerr << "Counterexample found." << endl;
    exit(2);
  };
  int degree0 = 0;
  for (int k = 1; k <= n; k++)
    degree0 += dlx.size[k] == 0;
  cout << "final empty columns " << degree0 << endl;
  long long pre = dlx.nodes;
  dlx.dfs(0, done);
  testsR += dlx.nodes - pre;
}
void selectC(int d) {
  if (d == 5) {
    solveR();
    return;
  }
  for (auto &x : Csel[d]) {
    chosen[d] = &x.cap;
    selected[d] = x.part;
    selectC(d + 1);
  }
}
// Reconstruct the all-finite part of H_p, avoiding the selected U_p.
void computeC(int p) {
  ncalls++;
  bool ban[4][125] = {}, busy[625] = {};
  int ix[4][125], n = 0;
  for (int w : selected[p]->rows)
    busy[w] = true;
  for (int j = 0; j < 5; j++)
    if (j != p) {
      auto &face = shape.block[j];
      int pos = lpos(j, p);
      int defect = face.q[pos];
      int b = selected[j]->b[p];
      for (int w : bs[defect].L[b]) {
        int y = toep[face.x[pos]][face.y[pos]][w];
        ban[lpos(p, j)][y] = true;
      }
    }
  for (int i = 0; i < 4; i++)
    for (int w = 0; w < 125; w++)
      ix[i][w] = ban[i][w] ? 0 : ++n;
  assert(n == 420);
  dlx.init(n);
  for (int w = 0; w < 625; w++)
    if (!busy[w]) {
      int v[4], i = 0;
      for (; i < 4; i++)
        if (!(v[i] = ix[i][proj4[w][i]]))
          break;
      if (i == 4)
        dlx.add(w, v, i);
    }
  auto save = [&](int *s, int n) {
    assert(n == 105);
    Cap c;
    copy(s, s + n, c.begin());
    Csel[p].push_back({selected[p], c});
    return false;
  };
  long long pre = dlx.nodes;
  dlx.dfs(0, save);
  testsC += dlx.nodes - pre;
  maxCap = max(maxCap, (long long)Csel[p].size());
}
// Within a fixed B signature the U,C pairs can be formed per face.
void selectU(int d) {
  if (d == 5) {
    compCount++;
    for (int i : ord) {
      Csel[i].clear();
      for (auto t : *active[i]) {
        selected[i] = t;
        computeC(i);
      }
      if (Csel[i].empty())
        return;
    }
    fullCount++;
    selectC(0);
    return;
  }
  for (auto &v : classes[d]) {
    active[d] = &v.second;
    selected[d] = v.second.front();
    selectU(d + 1);
  }
}
void finishOne() {
  for (int i = 0; i < 5; i++) {
    ord[i] = i;
    Usel[i].clear();
    auto save = [&](int *s, int n) {
      assert(n == 94);
      Fragment v;
      int cnt = 0;
      for (int j = 0; j < n; j++) {
        if (s[j] < 625)
          v.rows[cnt++] = s[j];
        else {
          int k = (s[j] - 625) / 128;
          v.b[k + (k >= i)] = (s[j] - 625) % 128;
        }
      }
      assert(cnt == 90);
      Usel[i].push_back(v);
      return false;
    };
    long long pre = dlx.nodes;
    shape.block[i].search(save);
    testsU += dlx.nodes - pre;
    assert(!Usel[i].empty());
    classes[i].clear();
    for (auto &v : Usel[i])
      classes[i][v.b].push_back(&v);
    maxpieces = max(maxpieces, (long long)Usel[i].size());
  }
  sort(ord, ord + 5,
       [](int i, int j) { return Usel[i].size() < Usel[j].size(); });
  rootCount++;
  selectU(0);
}
void endstats() {
  cout << "roots " << rootCount << " tuples " << compCount << " joint "
       << fullCount << " finite " << candR << " max " << maxpieces << "/"
       << maxCap << " nodes " << testsU << " " << testsC << " " << testsR
       << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
} // namespace Var

using namespace Var;
int main() {
  setup();
  initperm();
  indexAll();
  R r;
  int ct = 0, raw = 0;
  long long alignedN = 0, apass = 0, pass = 0, unaligned = 0, hit = 0;
  for (int x : cyc5)
    for (int y : cyc5)
      for (int z : cyc5) {
        int w = comb(inv[y], z, x);
        if (w && !subgroup[w])
          continue;
        raw++;
        r.set(x, y, z);
        if (!r.canonical())
          continue;
        ct++;
        r.make();
        long long n = 0, t = 0, h = 0, pa = 0, oa = 0;
        long long pre = dlx.nodes;
        for (r.a[0] = 0; r.a[0] < int(r.sets[0].size()); r.a[0]++)
          for (r.a[1] = 0; r.a[1] < int(r.sets[1].size()); r.a[1]++)
            for (r.a[2] = 0; r.a[2] < int(r.sets[2].size()); r.a[2]++)
              for (r.a[3] = 0; r.a[3] < int(r.sets[3].size()); r.a[3]++) {
                if (!r.minrep())
                  continue;
                bool a = r.aligned();
                if (a)
                  pa++;
                else
                  n++;
                if (!r.patch(0) || !r.patch(1) || !r.patch(2) || !r.patch(3))
                  continue;
                if (a)
                  oa++;
                else
                  t++;
                auto done = [](int *s, int n) {
                  assert(n == 94);
                  return true;
                };
                if (r.search(done)) {
                  h++;
                  insertProfile(r);
                }
              }
        alignedN += pa;
        apass += oa;
        unaligned += n;
        pass += t;
        hit += h;
        cout << ct << " f " << x << " " << y << " " << z << " group "
             << r.group.size() << " aligned " << pa << "/" << oa << " other "
             << n << "/" << t << " pass " << h << " nodes " << dlx.nodes - pre
             << " cpu " << double(clock()) / CLOCKS_PER_SEC << endl;
      }
  cout << "totals " << raw << " reps " << ct << " aligned " << alignedN
       << " other " << unaligned << " tests " << apass << "+" << pass << " sat "
       << hit << endl;
  finishProfiles();
  joinAll();
  endstats();
  cout << "No completion under the local five-cycle hypothesis." << endl;
}
