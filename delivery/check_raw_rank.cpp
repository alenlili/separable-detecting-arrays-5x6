// Test a common linear relation on the undifferenced P over F7.
// Internal value at 0 is h. The recorded entry for h>0 encodes P/h - 1.
// For h=0 record the unscaled boundary. Keep assertions enabled.
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using LL = long long;
using B = unsigned char;
using P = array<B, 6>;
using V = vector<int>;
using L = array<B, 7>;
const P id = {1, 2, 3, 4, 5, 6};
const P idx = {0, 1, 2, 3, 4, 5};
const L full = {0, 1, 2, 3, 4, 5, 6};
const int K = 144;
int low(U v) { return __builtin_ctzll(v); }
int pop(U v) { return __builtin_popcountll(v); }
struct Set {
  U v[3] = {};
  inline Set operator&(const Set &b) const {
    return {v[0] & b.v[0], v[1] & b.v[1], v[2] & b.v[2]};
  }
  inline Set operator|(const Set &b) const {
    return {v[0] | b.v[0], v[1] | b.v[1], v[2] | b.v[2]};
  }
  inline void add(int a) { v[a / 64] |= U(1) << (a % 64); }
  inline bool has(int a) const { return (v[a / 64] >> (a % 64)) & 1; }
  inline bool any() const { return (v[0] | v[1] | v[2]) != 0; }
  inline int size() const { return pop(v[0]) + pop(v[1]) + pop(v[2]); }
  int first() const {
    return v[0] ? low(v[0]) : v[1] ? 64 + low(v[1]) : 128 + low(v[2]);
  }
};
struct Box {
  Set a[7];
};
vector<P> types;
P relation;
int n;
P items[K];
int encode[117649];
int get(P p) {
  int x = 0;
  for (int a : p)
    x = x * 7 + a;
  return x;
}
void initTypes() {
  for (int i = 0; i < 117649; i++) {
    int a = i, sum = 0;
    P w;
    for (int j : idx) {
      w[j] = a % 7;
      a /= 7;
      sum += w[j];
    }
    if (sum % 7 == 1 && is_sorted(w.begin(), w.end()))
      types.push_back(w);
  }
  assert(types.size() == 132);
}
Set by[6], good[K][7], permit[7][7][K];
int inner, bdry;
L cur;
P trial;
vector<P> latin;
vector<L> line;
int offset[K + 1], second[117649];
P core[K];
LL nn, nl;
int value(int h, int i, int x) {
  return h ? (h * (1 + core[i][x])) % 7 : items[i][x];
}
void prepare(int it) {
  set<P> witness0 = {{1, 2, 3, 4, 5, 6}, {2, 1, 4, 3, 6, 5}, {2, 1, 5, 6, 4, 3},
                     {3, 5, 1, 6, 2, 4}, {3, 4, 1, 5, 6, 2}, {4, 6, 5, 1, 3, 2},
                     {4, 3, 6, 1, 2, 5}, {5, 4, 6, 2, 1, 3}, {5, 6, 2, 3, 1, 4},
                     {6, 3, 2, 5, 4, 1}, {6, 5, 4, 2, 3, 1}},
         witness1 = {{6, 2, 4, 1, 5, 3}, {2, 6, 1, 4, 3, 5}, {5, 3, 6, 1, 2, 4},
                     {2, 4, 1, 6, 5, 3}, {5, 4, 3, 2, 6, 1}, {3, 5, 4, 1, 2, 6},
                     {1, 6, 2, 5, 4, 3}, {6, 1, 2, 3, 4, 5}, {5, 3, 1, 4, 6, 2},
                     {1, 4, 5, 3, 2, 6}, {1, 3, 4, 6, 5, 2}, {2, 4, 6, 1, 3, 5},
                     {2, 1, 6, 4, 5, 3}, {1, 2, 4, 6, 3, 5}, {2, 3, 1, 5, 6, 4},
                     {1, 5, 2, 3, 4, 6}, {4, 6, 3, 1, 2, 5}, {4, 2, 3, 6, 1, 5},
                     {2, 1, 6, 5, 3, 4}, {5, 3, 2, 4, 1, 6}, {3, 6, 2, 1, 4, 5},
                     {2, 5, 4, 1, 6, 3}, {1, 2, 4, 3, 6, 5}, {5, 1, 4, 3, 2, 6},
                     {4, 6, 3, 1, 5, 2}, {4, 1, 6, 3, 2, 5}, {3, 4, 5, 6, 2, 1},
                     {1, 2, 5, 3, 4, 6}, {5, 2, 4, 1, 6, 3}, {5, 3, 4, 6, 2, 1},
                     {4, 6, 3, 2, 1, 5}, {1, 3, 6, 2, 4, 5}};
  bool toy = it == -1;
  relation = toy ? P{} : types[it];
  for (auto &v : by)
    v = {};
  fill_n(encode, 117649, -1);
  fill_n(second, 117649, -1);
  n = inner = bdry = 0;
  latin.clear();
  line.clear();
  nn = nl = 0;
  if (relation == P{6, 6, 6, 6, 6, 6})
    return;
  P p = id;
  do {
    int t = 0;
    for (int j : idx)
      t += p[j] * relation[j];
    if (toy ? bool(witness0.count(p)) : (t % 7 == 0)) {
      assert(bdry < K);
      encode[get(p)] = bdry;
      by[p[0] - 1].add(bdry);
      items[bdry++] = p;
    }
    if (toy ? bool(witness1.count(p)) : (t % 7 == 6)) {
      assert(inner < K);
      second[get(p)] = inner;
      core[inner++] = p;
    }
  } while (next_permutation(p.begin(), p.end()));
  assert(toy ? (bdry == 11 && inner == 32) : bdry + 6 * inner == 720);
  if (!bdry || !inner)
    return;
  n = max(bdry, inner);
  for (int i = 0; i < bdry; i++) {
    good[i][0] = {};
    for (int j = 0; j < bdry; j++) {
      bool valid = true;
      for (int x : idx)
        if (items[i][x] == items[j][x])
          valid = false;
      if (valid)
        good[i][0].add(j);
    }
  }
  for (int i : full)
    for (int j : id)
      if (i < j) {
        for (int x = 0; x < n; x++) {
          permit[i][j][x] = {};
          if (x >= (i ? inner : bdry))
            continue;
          for (int y = 0; y < inner; y++) {
            bool valid = true;
            for (int t : idx)
              if (value(i, x, t) == value(j, y, t))
                valid = false;
            if (valid)
              permit[i][j][x].add(y);
          }
        }
      }
}
void latins(int s, const Box &b) {
  nn++;
  if (s == 6) {
    latin.push_back(trial);
    return;
  }
  int i = 0;
  for (int g = 0; g < 3; g++)
    for (U v = b.a[s].v[g]; v; v &= v - 1) {
      i = g * 64 + low(v);
      Box z;
      bool ok = true;
      for (int t = s + 1; t < 6; t++) {
        z.a[t] = b.a[t] & good[i][0];
        if (!z.a[t].any()) {
          ok = false;
          break;
        }
      }
      if (ok) {
        trial[s] = i;
        latins(s + 1, z);
      }
    }
}
void lines(int s, const Box &b) {
  nl++;
  if (s == 7) {
    line.push_back(cur);
    return;
  }
  for (int g = 0; g < 3; g++)
    for (U v = b.a[s].v[g]; v; v &= v - 1) {
      int i = g * 64 + low(v);
      Box z;
      bool ok = true;
      for (int t = s + 1; t <= 6; t++) {
        z.a[t] = b.a[t] & permit[s][t][i];
        if (!z.a[t].any()) {
          ok = false;
          break;
        }
      }
      if (ok) {
        cur[s] = i;
        lines(s + 1, z);
      }
    }
}
void stats(int it) {
  prepare(it);
  Box b;
  for (int i : idx)
    b.a[i] = by[i];
  latins(0, b);
  int lo = n ? 100000000 : 0, hi = 0, used = 0, minline = n ? INT32_MAX : 0,
      maxline = 0;
  int seen[K] = {};
  for (auto &x : latin)
    for (int j : x)
      seen[j]++;
  for (int i = 0; i < n; i++) {
    offset[i] = line.size();
    cur[0] = i;
    for (int j : id)
      b.a[j] = permit[0][j][i];
    lines(1, b);
    int len = line.size() - offset[i];
    minline = min(minline, len);
    maxline = max(maxline, len);
    if (seen[i])
      used++;
    lo = min(lo, seen[i]);
    hi = max(hi, seen[i]);
  }
  offset[n] = line.size();
  printf("%2d ", it);
  for (int c : relation)
    printf("%d", c);
  printf(
      " n %d latins %lu [%d,%d] used %d lines %lu [%d,%d] nodes %lld t %.3f\n",
      n, (unsigned long)latin.size(), lo, hi, used, (unsigned long)line.size(),
      minline, maxline, nl, clock() / double(CLOCKS_PER_SEC));
  fflush(stdout);
}

struct Auto {
  B f[K], w[K];
  int s;
  L apply(const L &t) const {
    L a;
    for (int h : full)
      a[s * h % 7] = h ? w[t[h]] : f[t[h]];
    return a;
  }
};
vector<Auto> aut;
int orbitNum[K][K];
struct Couple {
  int i, j, stab, swap, cover;
  V list;
  vector<Auto> keep;
};
vector<Couple> plans;
vector<int> seq;
int pvt[K];
// Cover all Latin boundary sets by orbits of pairs. The score changes
// the order only. Every surviving boundary set must contain a tested pair.
void transform() {
  aut.clear();
  plans.clear();
  seq.clear();
  P p = idx;
  do {
    bool ok = false;
    for (int c : id) {
      bool good = true;
      for (int j : idx)
        if (c * relation[j] % 7 != relation[p[j]]) {
          good = false;
          break;
        }
      if (good) {
        ok = true;
        break;
      }
    }
    if (!ok)
      continue;
    for (int s : id) {
      if (relation == P{} && (p != idx || s != 1))
        continue;
      Auto z;
      z.s = s;
      for (int j = 0; j < n; j++)
        z.f[j] = z.w[j] = j;
      for (int j = 0; j < inner; j++) {
        P m;
        for (int k : idx)
          m[k] = core[j][p[k]];
        assert(second[get(m)] != -1);
        z.w[j] = second[get(m)];
      }
      for (int j = 0; j < bdry; j++) {
        P m;
        for (int k : idx)
          m[k] = s * items[j][p[k]] % 7;
        assert(encode[get(m)] != -1);
        z.f[j] = encode[get(m)];
      }
      aut.push_back(z);
    }
  } while (next_permutation(p.begin(), p.end()));
  assert(!aut.empty());
  for (int i = 0; i < n; i++)
    fill(orbitNum[i], orbitNum[i] + n, -1);
  vector<bool> used(latin.size());
  vector<vector<int>> belongs(latin.size());
  for (int t = 0; t < (int)latin.size(); t++) {
    auto &a = latin[t];
    for (int i : a)
      for (int j : a)
        if (i < j) {
          int e = orbitNum[i][j];
          if (e < 0) {
            e = plans.size();
            Couple c{i, j, 0, 0, 0};
            for (auto &f : aut) {
              int u = f.f[i], v = f.f[j];
              orbitNum[u][v] = orbitNum[v][u] = e;
              if (u == i && v == j)
                c.stab++, c.keep.push_back(f);
              if (u == j && v == i)
                c.swap++;
            }
            assert(c.stab > 0);
            plans.push_back(c);
          }
          auto &L = plans[e].list;
          if (L.empty() || L.back() != t) {
            L.push_back(t);
            belongs[t].push_back(e);
            plans[e].cover++;
          }
        }
  }
  int done = 0;
  LL size = 0;
  while (done < (int)latin.size()) {
    double best = 0;
    int v = -1;
    for (int t = 0; t < (int)plans.size(); t++) {
      auto &x = plans[t];
      if (!x.cover)
        continue;
      double z =
          double(x.cover) * (x.stab + x.swap) /
          ((offset[x.i + 1] - offset[x.i]) * (offset[x.j + 1] - offset[x.j]));
      if (z > best) {
        best = z;
        v = t;
      }
    }
    assert(v >= 0);
    auto &x = plans[v];
    for (int a : x.list)
      if (!used[a]) {
        used[a] = true;
        for (int u : belongs[a])
          plans[u].cover--;
        done++;
      }
    seq.push_back(v);
    size += LL(offset[x.i + 1] - offset[x.i]) *
            (offset[x.j + 1] - offset[x.j]) / (x.stab + x.swap);
  }
  printf("  aut %lu pairs %lu need %lu work %lld max",
         (unsigned long)aut.size(), (unsigned long)plans.size(),
         (unsigned long)seq.size(), size);
  for (int i = 0; i < min(5, int(seq.size())); i++) {
    auto &x = plans[seq[i]];
    int k = 0;
    for (auto &a : latin)
      if (find(a.begin(), a.end(), x.i) != a.end() &&
          find(a.begin(), a.end(), x.j) != a.end())
        k++;
    printf(" %d+%d/%d/%d", x.i, x.j, x.stab + x.swap, k);
  }
  puts("");
  fflush(stdout);
}

int pairid[7][7];
struct List {
  int off, len;
  int operator[](int i) const;
};
struct Bucket {
  Set boundary;
  int off, len;
  List with(int m) const;
};
Bucket joint[15][K][K];
V raw;
inline int List::operator[](int i) const { return raw[off + i]; }
List Bucket::with(int m) const {
  int i = off, r = off + len;
  while (i < r && line[raw[i]][0] < m)
    i++;
  assert(i < r && line[raw[i]][0] == m);
  int j = i + 1;
  while (j < r && line[raw[j]][0] == m)
    j++;
  return {i, j - i};
}
Bucket &table(int h, int k, int x, int y) {
  assert(h != k);
  return h < k ? joint[pairid[h][k]][x][y] : joint[pairid[k][h]][y][x];
}
Set mate[K][K];
int bit(int x) { return 1 << x; }
int first(int v) { return __builtin_ctz(v); }
void setup2() {
  int z = 0;
  raw.resize(15 * line.size());
  for (int i : id)
    for (int j : id)
      if (i < j) {
        int p = pairid[i][j] = z++;
        for (int a = 0; a < n; a++)
          for (int b = 0; b < n; b++)
            joint[p][a][b] = Bucket{};
        for (auto &r : line) {
          auto &u = joint[p][r[i]][r[j]];
          u.boundary.add(r[0]);
          u.len++;
        }
        int k = p * line.size();
        for (int a = 0; a < n; a++)
          for (int b = 0; b < n; b++) {
            auto &t = joint[p][a][b];
            t.off = k;
            k += t.len;
            t.len = 0;
          }
        assert(k == (p + 1) * (int)line.size());
        for (int s = 0; s < (int)line.size(); s++) {
          auto &r = line[s];
          auto &u = joint[p][r[i]][r[j]];
          raw[u.off + u.len++] = s;
        }
      }
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      mate[i][j] = Set{};
  for (auto &u : latin)
    for (int i : u)
      for (int j : u)
        if (i != j)
          for (int k : u)
            if (k != i && k != j)
              mate[i][j].add(k);
}
struct Count {
  LL bases, aligned, ca[7], ba[7], two, small[7], finish[7], filled, sol;
  void print(int t) {
    printf("done %d base %lld orient %lld b", t, bases, aligned);
    for (auto x : ba)
      printf(" %lld", x);
    printf(" two %lld small", two);
    for (auto x : small)
      printf(" %lld", x);
    printf(" finish");
    for (auto x : finish)
      printf(" %lld", x);
    printf(" filled %lld sols %lld time %.2f\n", filled, sol,
           clock() / double(CLOCKS_PER_SEC));
    fflush(stdout);
  }
} cnt;
// Once two rows and two columns are present, fill the residual 4-by-4
// grid. Retain actual line indices and h labels throughout.
struct Data {
  int x = 0, y = 0;
  int R[6], C[7], grid[6][7] = {};
  int rm[6], cm[7];
  int cols[4];
  List rows[6], colsPool[7];
  int freeRow(int r) { return 126 ^ rm[r]; }
  int freeCol(int c) { return 126 ^ cm[c]; }
  int possible(int r, int c) {
    int o = freeRow(r) & freeCol(c), v = 0;
    auto &a = line[R[r]], &b = line[C[c]];
    for (int t = o; t; t &= t - 1) {
      int j = first(t);
      if (a[j] == b[j])
        v |= bit(j);
    }
    return v;
  }
  void finish() {
    cnt.sol++;
    printf("answer\n");
    for (int r : idx) {
      for (int j : id) {
        int h = grid[r][j];
        assert(h && line[R[r]][h] == line[C[j]][h]);
        printf(" %d:%d", h, line[R[r]][h]);
      }
      puts("");
    }
    int count = 0, parts[4][4][6][6] = {}, freq[4][216] = {};
    printf("slice ");
    for (int r : idx)
      for (int c : id) {
        int h = grid[r][c], d = line[R[r]][h];
        for (int i : idx) {
          int y = value(h, d, i);
          if (!y)
            continue;
          int w[4] = {r, c - 1, i, y - 1};
          for (int j = 0; j < 4; j++) {
            int t = 0;
            for (int k = 0; k < 4; k++)
              if (k != j) {
                t = 6 * t + w[k];
                parts[j][k][w[j]][w[k]]++;
              }
            assert(!freq[j][t]);
            freq[j][t]++;
            printf("%d", w[j]);
          }
          count++;
        }
      }
    puts("");
    assert(count == 180);
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++)
        if (j != k)
          for (int i : idx)
            for (int l : idx)
              assert(parts[j][k][i][l] == 5);
    fflush(stdout);
    if (relation == P{})
      exit(0);
    exit(3);
  }
  void fill(int left) {
    cnt.filled++;
    if (!left)
      finish();
    int q = 7, c = -1, r = -1, o = 0;
    for (int i = 2; i < 6; i++)
      for (int j : cols)
        if (!grid[i][j]) {
          int z = possible(i, j);
          if (!z)
            return;
          if (pop(z) < q) {
            q = pop(z);
            o = z;
            c = j;
            r = i;
          }
        }
    assert(o);
    for (; o; o &= o - 1) {
      int j = first(o);
      grid[r][c] = j;
      rm[r] ^= bit(j);
      cm[c] ^= bit(j);
      fill(left - 1);
      rm[r] ^= bit(j);
      cm[c] ^= bit(j);
      grid[r][c] = 0;
    }
  }
  void endcols(int s) {
    if (s == 4) {
      fill(16);
      return;
    }
    int c = cols[s];
    List v = colsPool[c];
    for (int i = 0; i < v.len; i++) {
      C[c] = v[i];
      bool ok = true;
      for (int r = 2; r < 6; r++)
        if (!possible(r, c)) {
          ok = false;
          break;
        }
      if (ok)
        endcols(s + 1);
    }
  }
  void endrows(int r) {
    cnt.finish[r]++;
    if (r == 6) {
      endcols(0);
      return;
    }
    List v = rows[r];
    for (int i = 0; i < v.len; i++) {
      R[r] = v[i];
      bool ok = true;
      for (int c : cols) {
        List w = colsPool[c];
        bool found = false;
        for (int k = 0; k < w.len; k++) {
          C[c] = w[k];
          if (possible(r, c)) {
            found = true;
            break;
          }
        }
        if (!found) {
          ok = false;
          break;
        }
      }
      if (ok)
        endrows(r + 1);
    }
  }
} T;
// Match the four residual positions of two selected columns, choose
// distinct and disjoint row boundary permutations, then check all lines.
struct Small {
  int h[6], j[6];
  const Bucket *pair[6][7];
  Set available[6][7];
  int ca, cb;
  void dfs(int r, int left, Set domain) {
    cnt.small[r]++;
    if (r == 6) {
      T.endrows(2);
      return;
    }
    int a = h[r];
    for (int t = left; t; t &= t - 1) {
      int b = first(t);
      Set u = domain & available[r][b];
      if (!u.any())
        continue;
      T.grid[r][cb] = b;
      T.rm[r] = bit(a) | bit(b);
      for (int g = 0; g < 3; g++)
        for (U v = u.v[g]; v; v &= v - 1) {
          int m = 64 * g + low(v);
          T.rows[r] = pair[r][b]->with(m);
          dfs(r + 1, left ^ bit(b), domain & good[m][0]);
        }
    }
    T.grid[r][cb] = 0;
  }

  bool check_one(int q, int l) {
    for (int t = l; t; t &= t - 1) {
      int j = first(t);
      auto &dom = available[q][j];
      if (!dom.any())
        continue;
      auto &a = *pair[q][j];
      int open = 126 ^ bit(h[q]) ^ bit(j);
      int cs[4], u = 0;
      for (int c : T.cols)
        cs[u++] = c;
      for (int v = a.off; v < a.off + a.len; v++) {
        auto &r = line[raw[v]];
        if (!dom.has(r[0]))
          continue;
        int seen = 0;
        bool ok = true;
        for (int c : cs) {
          auto &z = T.colsPool[c];
          int opts = open & T.freeCol(c), m = 0;
          for (int y = z.off; y < z.off + z.len; y++) {
            auto &b = line[raw[y]];
            for (int x = opts; x; x &= x - 1) {
              int v = first(x);
              if (b[v] == r[v])
                m |= bit(v);
            }
          }
          if (!m) {
            ok = false;
            break;
          }
          seen |= m;
        }
        if (ok && seen == open)
          return true;
      }
    }
    return false;
  }
  void run(int c, int d, const Set &s) {
    cnt.two++;
    ca = c;
    cb = d;
    int f = T.freeCol(c), l = T.freeCol(d), q = 2, all = 0;
    const L &a = line[T.C[c]], &b = line[T.C[d]];
    for (int v = f; v; v &= v - 1) {
      int i = first(v);
      h[q] = i;
      int mask = 0;
      for (int t = l & ~bit(i); t; t &= t - 1) {
        int j = first(t);
        const Bucket &w = table(i, j, a[i], b[j]);
        pair[q][j] = &w;
        available[q][j] = w.boundary & s;
        if (available[q][j].any())
          mask |= bit(j);
      }
      available[q][i] = Set{};
      if (!mask)
        return;
      all |= mask;
      q++;
    }
    if (all != l)
      return;
    int cost = 100000, qmin = 0;
    for (int r = 2; r < 6; r++) {
      int z = 0;
      for (int v = l; v; v &= v - 1)
        z += available[r][first(v)].size();
      if (z < cost) {
        cost = z;
        qmin = r;
      }
    }
    if (!check_one(qmin, l))
      return;
    for (int r = 2; r < 6; r++)
      T.grid[r][ca] = h[r];
    dfs(2, l, s);
    for (int r = 2; r < 6; r++)
      T.grid[r][ca] = 0;
  }
} small;

using A4 = array<int, 4>;
struct Group {
  U cover;
  List lines;
};
// Every bit denotes one possible set of four remaining row boundaries.
// A group contains all column lines with the same boundary and same two
// entries in the starting rows. "cover" is the union of their masks.
struct Filter {
  Set boundary;
  int head, count;
  U cover;
};
Set allLine[7][K];
Filter linkb[15][K][K];
vector<Group> blocks;
U fit[7][K][4];
Set allowed[64], nextm[K], jointm[K][K];
int kLimit;
U coverAll;
int rankof(const Set &z, int i) {
  int n = i / 64;
  return (n >= 1 ? pop(z.v[0]) : 0) + (n >= 2 ? pop(z.v[1]) : 0) +
         pop(z.v[n] & ((U(1) << (i % 64)) - 1));
}
inline Filter &lookup(int i, int j, int a, int b) {
  return i < j ? linkb[pairid[i][j]][a][b] : linkb[pairid[j][i]][b][a];
}
// Boolean permanent for four rows, evaluated for every bit at once.
inline U choices(const U *a, const U *b, const U *c, const U *d) {
  return (((a[0] & b[1]) | (a[1] & b[0])) & ((c[2] & d[3]) | (c[3] & d[2]))) |
         (((a[0] & b[2]) | (a[2] & b[0])) & ((c[1] & d[3]) | (c[3] & d[1]))) |
         (((a[0] & b[3]) | (a[3] & b[0])) & ((c[1] & d[2]) | (c[2] & d[1]))) |
         (((a[1] & b[2]) | (a[2] & b[1])) & ((c[0] & d[3]) | (c[3] & d[0]))) |
         (((a[1] & b[3]) | (a[3] & b[1])) & ((c[0] & d[2]) | (c[2] & d[0]))) |
         (((a[2] & b[3]) | (a[3] & b[2])) & ((c[0] & d[1]) | (c[1] & d[0])));
}
inline U fits4(const L &r, const A4 &d) {
  return choices(fit[d[0]][r[d[0]]], fit[d[1]][r[d[1]]], fit[d[2]][r[d[2]]],
                 fit[d[3]][r[d[3]]]);
}
// Choose as row side the axis that has the earliest covered boundary
// pair of either axis. Thus earlier pair orbits are forbidden in both.
void filter(int pos) {
  int a = plans[seq[pos]].i, b = plans[seq[pos]].j;
  vector<int> priority(plans.size(), 100000);
  for (int h = 0; h < (int)seq.size(); h++)
    priority[seq[h]] = h;
  vector<A4> list;
  for (int i = 0; i < n; i++) {
    nextm[i] = Set{};
    for (int j = 0; j < n; j++)
      jointm[i][j] = Set{};
  }
  for (auto &u : latin) {
    int v = 100000;
    for (int i : u)
      for (int j : u)
        if (i < j)
          v = min(v, priority[orbitNum[i][j]]);
    assert(v < 100000);
    if (v < pos)
      continue;
    bool hasa = false, hasb = false;
    for (int i : u) {
      hasa |= i == a;
      hasb |= i == b;
      for (int j : u)
        if (i != j) {
          nextm[i].add(j);
          for (int g : u)
            if (i != g && j != g)
              jointm[i][j].add(g);
        }
    }
    if (hasa && hasb) {
      A4 x;
      int l = 0;
      for (int i : u)
        if (i != a && i != b)
          x[l++] = i;
      assert(l == 4);
      list.push_back(x);
    }
  }
  kLimit = list.size();
  assert(kLimit > 0 && kLimit <= 64);
  coverAll = (~U(0)) >> (64 - kLimit);
  for (int r = 0; r < kLimit; r++) {
    allowed[r] = Set{};
    for (int i : list[r])
      allowed[r].add(i);
  }
  for (int j : id)
    for (int i = 0; i < n; i++)
      allLine[j][i] = Set{};
  for (auto &x : line)
    for (int j : id)
      allLine[j][x[j]].add(x[0]);
  memset(fit, 0, sizeof fit);
  for (int h : id)
    for (int x = 0; x < n; x++) {
      for (int r = 0; r < kLimit; r++)
        for (int i = 0; i < 4; i++)
          if (allLine[h][x].has(list[r][i]))
            fit[h][x][i] |= U(1) << r;
    }
  blocks.clear();
  LL rows = 0, passed = 0;
  for (int i : id)
    for (int j : id)
      if (i < j) {
        int p = pairid[i][j];
        A4 d;
        int l = 0;
        for (int k : id)
          if (k != i && k != j)
            d[l++] = k;
        for (int x = 0; x < n; x++)
          for (int y = 0; y < n; y++) {
            auto &z = linkb[p][x][y];
            z = Filter{};
            auto &u = joint[p][x][y];
            if (!u.len)
              continue;
            if (!(allLine[i][x].has(a) && allLine[j][y].has(b)) &&
                !(allLine[i][x].has(b) && allLine[j][y].has(a)))
              continue;
            z.head = blocks.size();
            for (int t = u.off; t < u.off + u.len;) {
              int first = t, m = line[raw[t]][0];
              U v = 0;
              do {
                U check = fits4(line[raw[t]], d);
                rows++;
                passed += check != 0;
                v |= check;
                t++;
              } while (t < u.off + u.len && line[raw[t]][0] == m);
              if (v && nextm[m].any()) {
                blocks.push_back({v, {first, t - first}});
                z.boundary.add(m);
                z.cover |= v;
                z.count++;
              }
            }
          }
      }
  printf("filter %d remaining %d groups %lu rows %lld viable %lld time %.3f\n",
         pos, kLimit, (unsigned long)blocks.size(), rows, passed,
         clock() / double(CLOCKS_PER_SEC));
  fflush(stdout);
}
Set unionA(U a) {
  Set v;
  for (; a; a &= a - 1)
    v = v | allowed[low(a)];
  return v;
}

// Lossy bit filter: in an orbit representative of a pair of entries,
// give each possible full line a bit (indices modulo 64). Collisions
// only retain extra possibilities. An actual line survives every AND.
struct Image {
  const U *tag;
  const uint16_t *map;
};
constexpr int CY = 7 * K;
Image whereTag[CY][CY];
vector<array<uint16_t, CY>> back;
vector<U *> allocated;
int codepoint(int h, int x) { return h * K + x; }
void markAll() {
  for (auto p : allocated)
    delete[] p;
  allocated.clear();
  memset(whereTag, 0, sizeof whereTag);
  back.resize(aut.size());
  for (int i = 0; i < (int)aut.size(); i++) {
    auto &g = aut[i];
    for (int h : id)
      for (int p = 0; p < n; p++)
        back[i][codepoint(h * g.s % 7, g.w[p])] = codepoint(h, p);
  }
  for (int i : id)
    for (int j : id)
      if (i < j) {
        int p = pairid[i][j];
        for (int x = 0; x < n; x++)
          for (int y = 0; y < n; y++) {
            auto &b = joint[p][x][y];
            if (!b.len || whereTag[codepoint(i, x)][codepoint(j, y)].tag)
              continue;
            auto tab = new U[CY]();
            allocated.push_back(tab);
            for (int k = 0; k < b.len; k++) {
              U bit = U(1) << (k % 64);
              auto &v = line[raw[b.off + k]];
              for (int h : id)
                if (h != i && h != j)
                  tab[codepoint(h, v[h])] |= bit;
            }
            for (int r = 0; r < (int)aut.size(); r++) {
              auto &g = aut[r];
              int a = codepoint(i * g.s % 7, g.w[x]),
                  c = codepoint(j * g.s % 7, g.w[y]);
              assert(table(i * g.s % 7, j * g.s % 7, g.w[x], g.w[y]).len ==
                     b.len);
              whereTag[a][c] = whereTag[c][a] = {tab, back[r].data()};
            }
          }
      }
  printf("mark tables %lu\n", (unsigned long)allocated.size());
  fflush(stdout);
}
bool useMarks = false;
struct Probe {
  uint16_t data[4][2048];
  int weights[4];
  LL count = 0, pass = 0;
  bool safe;
  void collect() {
    safe = false;
    for (int p = 0; p < 4; p++) {
      int c = T.cols[p];
      auto &a = T.colsPool[c];
      int k = 0;
      if (a.len > 512)
        return;
      int o = T.freeCol(c);
      for (int v = a.off; v < a.off + a.len; v++) {
        auto &s = line[raw[v]];
        for (int f = o; f; f &= f - 1) {
          int j = first(f);
          data[p][k++] = codepoint(j, s[j]);
        }
      }
      weights[p] = k;
    }
    safe = true;
  }
  inline bool run(int alpha, int c) {
    count++;
    if (!safe)
      return true;
    auto &r = line[T.C[c]];
    for (int t = T.freeCol(c); t; t &= t - 1) {
      int b = first(t);
      auto &v = whereTag[alpha][codepoint(b, r[b])];
      if (!v.tag)
        continue;
      U left = ~U(0);
      auto a = v.tag;
      auto g = v.map;
      for (int p = 0; p < 4; p++) {
        U z = 0;
        auto q = data[p];
        int n = weights[p];
        for (int k = 0; k < n; k += 4)
          z |=
              (a[g[q[k]]] | a[g[q[k + 1]]]) | (a[g[q[k + 2]]] | a[g[q[k + 3]]]);
        left &= z;
        if (!left)
          break;
      }
      if (left) {
        pass++;
        return true;
      }
    }
    return false;
  }
} probe;

// Start with two lines on the row side. Use the order of h on the
// first for column numbering, and try every matching on the second.
struct Top {
  int f[7], order[7];
  const Filter *e[7][7], *use[7];
  Set a;
  L cvalues;
  Box opt, stack[6];
  void use2(U possible) {

    int c = 1, d = 2;
    auto &x = T.colsPool;
    if (x[d].len < x[c].len)
      swap(c, d);
    for (int i = 3; i <= 6; i++) {
      if (x[i].len < x[c].len) {
        d = c;
        c = i;
      } else if (x[i].len < x[d].len)
        d = i;
    }
    int k = 0;
    for (int h : id)
      if (h != c && h != d)
        T.cols[k++] = h;
    for (int i = 1; i < 4; i++) {
      int j = i;
      while (j > 0 && x[T.cols[j]].len < x[T.cols[j - 1]].len) {
        swap(T.cols[j], T.cols[j - 1]);
        j--;
      }
    }
    if (useMarks)
      probe.collect();
    for (int i = 0; i < x[c].len; i++) {
      T.C[c] = x[c][i];
      for (int j = 0; j < x[d].len; j++) {
        T.C[d] = x[d][j];
        if (!useMarks) {
          small.run(c, d, unionA(possible));
          continue;
        }
        int u = first(T.freeCol(c));
        if (!probe.run(codepoint(u, line[T.C[c]][u]), d))
          continue;
        bool ok = true;
        for (int z = T.freeCol(c) ^ bit(u); z; z &= z - 1) {
          u = first(z);
          if (!probe.run(codepoint(u, line[T.C[c]][u]), d)) {
            ok = false;
            break;
          }
        }
        if (ok)
          small.run(c, d, unionA(possible));
      }
    }
  }
  void assign(int pos, int free, const Box &b, U possible) {
    cnt.ba[pos]++;
    if (!free) {
      use2(possible);
      return;
    }
    int z = 200, c = -1;
    for (int v = free; v; v &= v - 1) {
      int i = first(v), q = b.a[i].size();
      if (q < z) {
        z = q;
        c = i;
      }
    }
    int rest = free ^ bit(c);
    for (int g = 0; g < 3; g++)
      for (U v = b.a[c].v[g]; v; v &= v - 1) {
        int m = g * 64 + low(v);
        const auto &d = *use[c];
        const auto &r = blocks[d.head + rankof(d.boundary, m)];
        U remaining = possible & r.cover;
        if (!remaining)
          continue;
        Box &w = stack[pos];
        auto mask = nextm[m];
        if (pos >= 1)
          mask = mask & jointm[m][cvalues[pos - 1]];
        bool ok = true;
        for (int t = rest; t; t &= t - 1) {
          int j = first(t);
          w.a[j] = b.a[j] & mask;
          if (!w.a[j].any()) {
            ok = false;
            break;
          }
        }
        if (ok) {
          cvalues[pos] = m;
          T.colsPool[c] = r.lines;
          assign(pos + 1, rest, w, remaining);
        }
      }
  }
  void orient(int pos, int free, U possible) {
    if (!free) {
      cnt.aligned++;
      assign(0, 126, opt, possible);
      return;
    }
    int i = order[pos];
    for (int t = f[i] & free; t; t &= t - 1) {
      int h = first(t);
      T.grid[1][i] = h;
      T.cm[i] = bit(i) | bit(h);
      use[i] = e[i][h];
      opt.a[i] = use[i]->boundary;
      if (U x = possible & use[i]->cover)
        orient(pos + 1, free ^ bit(h), x);
    }
  }
  void run(int r, int s) {
    cnt.bases++;
    auto &x = line[r], &y = line[s];
    int all = 0;
    for (int i : id) {
      int m = 0;
      for (int j : id)
        if (i != j) {
          const auto &p = lookup(i, j, x[i], y[j]);
          e[i][j] = &p;
          if (p.cover)
            m |= bit(j);
        }
      if (!m)
        return;
      f[i] = m;
      all |= m;
      T.grid[0][i] = i;
      int u = i - 1;
      while (u > 0 && pop(f[order[u - 1]]) > pop(m)) {
        order[u] = order[u - 1];
        u--;
      }
      order[u] = i;
    }
    if (all != 126)
      return;
    T.R[0] = r;
    T.R[1] = s;
    a = mate[x[0]][y[0]];
    orient(0, 126, coverAll);
  }
} top;

void execute(int lo, int hi) {
  setup2();
  if (useMarks)
    markAll();
  cnt = {};
  T = Data{};
  for (int pos = lo; pos < min(hi, int(seq.size())); pos++) {
    filter(pos);
    probe.count = probe.pass = 0;
    auto &u = plans[seq[pos]];
    int a = u.i, b = u.j;
    vector<Auto> exch;
    for (auto &f : aut)
      if (f.f[a] == b && f.f[b] == a)
        exch.push_back(f);
    for (int r = offset[a]; r < offset[a + 1]; r++) {
      if (n == 144 && (r - offset[a]) % 256 == 0) {
        printf("step %d row %d bases %lld time %.2f\n", pos, r - offset[a],
               cnt.bases, clock() / double(CLOCKS_PER_SEC));
        fflush(stdout);
      }
      vector<Auto> fix;
      bool ok = true;
      for (auto &f : u.keep) {
        auto x = f.apply(line[r]);
        if (x < line[r]) {
          ok = false;
          break;
        }
        if (x == line[r])
          fix.push_back(f);
      }
      if (!ok)
        continue;
      for (int s = offset[b]; s < offset[b + 1]; s++) {
        bool pass = true;
        if (fix.size() > 1)
          for (auto &f : fix)
            if (f.apply(line[s]) < line[s]) {
              pass = false;
              break;
            }
        if (pass)
          for (auto &f : exch) {
            auto v = f.apply(line[s]);
            if (v < line[r] || (v == line[r] && f.apply(line[r]) < line[s])) {
              pass = false;
              break;
            }
          }
        if (!pass)
          continue;
        top.run(r, s);
      }
    }
    cnt.print(pos);
  }
}

int main(int argc, char **argv) {
  initTypes();
  if (argc == 1) {
    for (int i = 0; i < 132; i++) {
      stats(i);
      if (!n || line.empty() || latin.empty())
        continue;
      transform();
      int mx = 0;
      for (int z : seq) {
        auto &u = plans[z];
        int t = 0;
        for (auto &l : latin)
          if (find(l.begin(), l.end(), u.i) != l.end() &&
              find(l.begin(), l.end(), u.j) != l.end())
            t++;
        mx = max(mx, t);
      }
      printf("profile %d boundary %d internal %d plans %lu maximum %d\n", i,
             bdry, inner, (unsigned long)seq.size(), mx);
    }
    return 0;
  }
  int t = atoi(argv[1]);
  assert(t >= -1 && t < 132);
  stats(t);
  if (!n || line.empty() || latin.empty())
    return 0;
  transform();
  useMarks = argc >= 5 ? atoi(argv[4]) : t == -1;
  int lo = argc > 2 ? atoi(argv[2]) : 0,
      hi = argc > 3 ? atoi(argv[3]) : int(seq.size());
  if (hi < 0)
    hi = seq.size();
  assert(0 <= lo && lo < hi && hi <= int(seq.size()));
  execute(lo, hi);
  assert(t != -1);
  printf("checked type %d plans [%d,%d) of %lu: no grid\n", t, lo, hi,
         (unsigned long)seq.size());
}
