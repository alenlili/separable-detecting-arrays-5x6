// One unordered pair of ordinary colors. In a fixed layer, four parity
// blocks are required to be order-three Latin squares.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
namespace Paint {
using LL = long long;
using T = array<int, 3>;
using Q = array<int, 4>;
using Layer6 = array<int, 6>;
constexpr Q q4 = {0, 1, 2, 3};
constexpr T q3 = {0, 1, 2};
constexpr int masks[] = {1, 2, 4, 7};
int number(T x) { return 9 * x[0] + 3 * x[1] + x[2]; }
T triple(int x) { return {x / 9, x / 3 % 3, x % 3}; }
vector<T> perms;
vector<Q> reorder;
int share(int i, int j) {
  assert(i != j);
  return __builtin_ctz(7 ^ (masks[i] ^ masks[j]));
}
vector<Layer6> pts;
vector<array<T, 3>> degreeL;
map<int, int> ids;
int relabel[2304][216];
int index3(int i, int j, int k) { return i * 36 + j * 6 + k; }
void collect(int u, int n, int p, int q0, int q1, int q2) {
  if (n == 6) {
    array<T, 3> d = {};
    Layer6 z;
    int w = p;
    for (int i = 0; i < 6; i++) {
      z[i] = __builtin_ctz(w);
      w &= w - 1;
      T y = triple(z[i]);
      for (int h : q3)
        d[h][y[h]]++;
    }
    for (auto &t : d)
      for (int k : t)
        if (!k)
          return;
    ids[p] = pts.size();
    pts.push_back(z);
    degreeL.push_back(d);
    return;
  }
  for (int i = u; i <= 27 - 6 + n; i++) {
    T y = triple(i);
    int a = 1 << (3 * y[1] + y[2]), b = 1 << (3 * y[0] + y[2]),
        c = 1 << (3 * y[0] + y[1]);
    if (!(q0 & a) && !(q1 & b) && !(q2 & c))
      collect(i + 1, n + 1, p | (1 << i), q0 | a, q1 | b, q2 | c);
  }
}
void init() {
  T a = q3;
  do {
    perms.push_back(a);
  } while (next_permutation(a.begin(), a.end()));
  Q b = q4;
  do {
    reorder.push_back(b);
  } while (next_permutation(b.begin(), b.end()));
  collect(0, 0, 0, 0, 0, 0);
  assert(pts.size() == 2304);
  for (int i = 0; i < 2304; i++)
    for (int j = 0; j < 216; j++) {
      int k = 0;
      for (int x : pts[i]) {
        auto z = triple(x);
        k |= 1 << number({perms[j / 36][z[0]], perms[j / 6 % 6][z[1]],
                          perms[j % 6][z[2]]});
      }
      relabel[i][j] = ids.at(k);
    }
}

// Support on a three-dimensional slice. The prescribed 24 points in
// the odd blocks occupy 72 distinct long lines, and each empty line
// needs a single star. Each even block has a Latin square of order 3.
using Point = T;
using Odd = array<T, 6>;
using Even = array<T, 9>;
T lines(T u) {
  return {u[1] * 7 + u[2], 49 + u[0] * 7 + u[2], 98 + u[0] * 7 + u[1]};
}
T lift(T u, int b) {
  for (int i : q3)
    u[i] += 3 * ((b >> i) & 1);
  return u;
}
Odd odd[4][2304];
Even even[4][12];
array<T, 108> star;
void grids() {
  int n = 0;
  for (int i : q3)
    for (int j = 0; j < 6; j++)
      for (int k = 0; k < 6; k++) {
        T p = {j, k, k};
        if (i == 0)
          p[1] = j;
        p[i] = 6;
        auto a = lines(p);
        swap(a[0], a[i]);
        star[n++] = a;
      }
  for (int j : q4) {
    for (int r = 0; r < (int)pts.size(); r++)
      for (int i = 0; i < 6; i++)
        odd[j][r][i] = lines(lift(triple(pts[r][i]), masks[j]));
    for (int s = 0; s < 12; s++)
      for (int x : q3)
        for (int y : q3) {
          int z = ((s / 6 + 1) * x + ((s / 3) % 2 + 1) * y + s % 3) % 3;
          even[j][s][3 * x + y] = lines(lift({x, y, z}, 7 ^ masks[j]));
        }
  }
}
struct Dsu {
  int root[60], count[60], par[60], trail[60], pos;
  void clear() {
    for (int i = 0; i < 60; i++) {
      root[i] = i;
      count[i] = 1;
      par[i] = 0;
    }
    pos = 0;
  }
  int find(int i, int &s) const {
    while (root[i] != i) {
      s ^= par[i];
      i = root[i];
    }
    return i;
  }
  bool link(int i, int j, int diff) {
    i = find(i, diff);
    j = find(j, diff);
    if (i == j)
      return !diff;
    if (count[i] > count[j])
      swap(i, j);
    trail[pos++] = i;
    root[i] = j;
    par[i] = diff;
    count[j] += count[i];
    return true;
  }
  void restore(int old) {
    while (pos > old) {
      int i = trail[--pos];
      count[root[i]] -= count[i];
      root[i] = i;
      par[i] = 0;
    }
  }
};
struct Layer {
  int val[147];
  Dsu d;
  bool prepare(const Q &a) {
    fill_n(val, 147, -1);
    d.clear();
    int n = 0;
    for (int i : q4)
      for (auto &v : odd[i][a[i]]) {
        for (int t : v) {
          assert(val[t] < 0);
          val[t] = n;
        }
        n++;
      }
    for (auto &x : star)
      if (val[x[0]] < 0) {
        assert(n < 60);
        val[x[0]] = n;
        for (int k : {x[1], x[2]}) {
          if (val[k] < 0)
            val[k] = n;
          else if (!d.link(n, val[k], 1))
            return false;
        }
        n++;
      }
    assert(n == 60);
    for (auto &x : star)
      for (int k : x)
        assert(0 <= val[k] && val[k] < 60);
    return true;
  }
  inline bool test(int e, int r) {
    for (auto &v : even[e][r]) {
      int k = val[v[0]];
      if (!d.link(k, val[v[1]], 0) || !d.link(k, val[v[2]], 0))
        return false;
    }
    return true;
  }
};

struct Profile {
  Q o, e;
  bool operator<(const Profile &b) const {
    return e != b.e ? e < b.e : o < b.o;
  }
};
int link_bit(int i, int j) {
  if (i < j)
    swap(i, j);
  return 1 << (i * (i - 1) / 2 + j);
}
struct Census {
  vector<Profile> all;
  Profile cur;
  LL steps[5] = {}, count = 0, won = 0;
  Layer L;
  vector<int> option[4];
  void set_even(int i) {
    steps[i]++;
    if (i == 4) {
      all.push_back(cur);
      return;
    }
    int k = L.d.pos;
    for (int j = 0; j < 12; j++) {
      if (L.test(i, j)) {
        cur.e[i] = j;
        set_even(i + 1);
      }
      L.d.restore(k);
    }
  }
  void set_odd(int i) {
    if (i == 4) {
      count++;
      if (L.prepare(cur.o)) {
        int n = all.size();
        set_even(0);
        won += n != (int)all.size();
      }
      return;
    }
    for (int p : option[i]) {
      cur.o[i] = p;
      set_odd(i + 1);
    }
  }
  void run() {
    set<int> marked;
    for (int bits = 0; bits < 64; bits++) {
      if (marked.count(bits))
        continue;
      for (Q p : reorder) {
        int z = 0;
        for (int i : q4)
          for (int j = 0; j < i; j++)
            if (bits & link_bit(i, j))
              z |= link_bit(p[i], p[j]);
        marked.insert(z);
      }
      cout << "base " << bits;
      for (int i : q4) {
        option[i].clear();
        T free = {};
        array<T, 3> want;
        for (int j : q4)
          if (i != j) {
            int k = share(i, j);
            if (bits & link_bit(i, j))
              want[k] = i < j ? T{1, 2, 3} : T{3, 2, 1};
            else {
              want[k] = {2, 2, 2};
              if (i < j)
                free[k] = 1;
            }
          }
        for (int n = 0; n < 2304; n++)
          if (degreeL[n] == want) {
            bool ok = true;
            for (int j = 0; j < 216; j++) {
              if ((!free[0] && j / 36) || (!free[1] && j / 6 % 6) ||
                  (!free[2] && j % 6))
                continue;
              if (relabel[n][j] < n) {
                ok = false;
                break;
              }
            }
            if (ok)
              option[i].push_back(n);
          }
        cout << " " << option[i].size();
      }
      set_odd(0);
      cout << " total " << count << " passing " << won << " found "
           << all.size() << " time " << clock() / double(CLOCKS_PER_SEC)
           << endl;
    }
    assert(marked.size() == 64);
  }
} census;

constexpr int NE = 12 * 12 * 12 * 12;
int ecode(Q a) { return a[0] * 1728 + a[1] * 144 + a[2] * 12 + a[3]; }
Q readE(int x) { return {x / 1728, x / 144 % 12, x / 12 % 12, x % 12}; }
int invLabel[2304][216], colO[6][2304], invO[6][2304];
int colE[6][12], labE[12][216];
struct Map {
  unsigned char image[4], q, lo[4], le[4];
  inline Q direct_e(Q e) const {
    Q a;
    for (int i : q4)
      a[i] = labE[colE[q][e[image[i]]]][le[i]];
    return a;
  }
  inline Q direct(Q o) const {
    Q a;
    for (int i : q4)
      a[i] = relabel[colO[q][o[image[i]]]][lo[i]];
    return a;
  }
  inline Q back(Q o) const {
    Q a;
    for (int i : q4)
      a[image[i]] = invO[q][invLabel[o[i]][lo[i]]];
    return a;
  }
};
int minE[NE];
vector<Map> group, to[NE];
set<Q> all[NE];
set<Profile> root;
int ecube(int s) {
  int b = 0;
  for (int x : q3)
    for (int y : q3) {
      int z = (x * (s / 6 + 1) + y * (s / 3 % 2 + 1) + s % 3) % 3;
      b |= 1 << (9 * x + 3 * y + z);
    }
  return b;
}
void initGroup() {
  map<int, int> es;
  for (int i = 0; i < 12; i++)
    es[ecube(i)] = i;
  for (int i = 0; i < 2304; i++) {
    for (int p = 0; p < 6; p++) {
      auto f = perms[p];
      int s = 0;
      for (int w : pts[i]) {
        auto x = triple(w);
        s |= 1 << number({x[f[0]], x[f[1]], x[f[2]]});
      }
      int j = ids.at(s);
      colO[p][i] = j;
      invO[p][j] = i;
    }
    for (int j = 0; j < 216; j++)
      invLabel[relabel[i][j]][j] = i;
  }
  for (int i = 0; i < 12; i++) {
    for (int p = 0; p < 6; p++) {
      int s = 0;
      auto f = perms[p];
      for (int b = ecube(i); b; b &= b - 1) {
        auto x = triple(__builtin_ctz(b));
        s |= 1 << number({x[f[0]], x[f[1]], x[f[2]]});
      }
      colE[p][i] = es.at(s);
    }
    for (int j = 0; j < 216; j++) {
      int s = 0;
      for (int b = ecube(i); b; b &= b - 1) {
        auto z = triple(__builtin_ctz(b));
        s |= 1 << number({perms[j / 36][z[0]], perms[j / 6 % 6][z[1]],
                          perms[j % 6][z[2]]});
      }
      labE[i][j] = es.at(s);
    }
  }
  group.reserve(1119744);
  for (int k = 0; k < 6; k++)
    for (int v : {0, 3, 5, 6}) {
      Map g = {};
      g.q = k;
      for (int i : q4) {
        int u = 0;
        for (int h : q3)
          u |= (((masks[i] ^ v) >> h) & 1) << perms[k][h];
        g.image[i] = find(begin(masks), end(masks), u) - begin(masks);
        assert(g.image[i] < 4);
      }
      for (int z = 0; z < 46656; z++) {
        int y = z, b[3][2];
        for (int h : q3)
          for (int t = 0; t < 2; t++)
            b[h][t] = y % 6, y /= 6;
        for (int i : q4) {
          int X = masks[i] & 1, Y = masks[i] >> 1 & 1, Z = masks[i] >> 2;
          g.lo[i] = index3(b[0][X], b[1][Y], b[2][Z]);
          g.le[i] = index3(b[0][X ^ 1], b[1][Y ^ 1], b[2][Z ^ 1]);
        }
        group.push_back(g);
      }
    }
  assert(group.size() == 1119744);
  int r = 0;
  for (int k = 0; k < NE; k++)
    if (to[k].empty()) {
      auto a = readE(k);
      r++;
      for (auto &g : group) {
        int j = ecode(g.direct_e(a));
        assert(j >= k && (to[j].empty() || minE[j] == k));
        minE[j] = k;
        to[j].push_back(g);
      }
      int s = to[k].size();
      cout << "fixed " << k << " size " << group.size() / s << " stabilizer "
           << s << endl;
    }
  cout << "orbits E " << r << endl;
}
void factor() {
  for (auto &p : census.all) {
    int v = ecode(p.e), m = minE[v];
    Q a = {9999, 0, 0, 0};
    for (auto &g : to[v]) {
      Q u = g.back(p.o);
      assert(g.direct(u) == p.o);
      all[m].insert(u);
      a = min(a, u);
    }
    root.insert({a, readE(m)});
  }
  LL sum = 0;
  for (int i = 0; i < NE; i++)
    if (!all[i].empty()) {
      int t = 0;
      for (auto &p : root)
        t += ecode(p.e) == i;
      cout << "profile E " << i << " first " << t << " all " << all[i].size()
           << endl;
      sum += LL(group.size() / to[i].size()) * all[i].size();
    }
  cout << "classes " << root.size() << " distinct " << sum << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}

struct Face4 {
  Profile s[3];
};
LL visit[6];
vector<Face4> out;
vector<Q> list_for(Q e) {
  int j = ecode(e);
  vector<Q> v;
  auto &g = to[j][0];
  for (auto u : all[minE[j]])
    v.push_back(g.direct(u));
  return v;
}

// Store component numbers and signs on the odd part and single-star points.
struct Shape {
  Q o;
  unsigned bit[7], sgn[7];
  int num;
  signed char c[216];
  void make(Q ord, Q e) {
    o = ord;
    fill_n(bit, 7, 0);
    fill_n(sgn, 7, 0);
    fill_n(c, 216, 0);
    Layer L;
    assert(L.prepare(o));
    for (int i : q4)
      assert(L.test(i, e[i]));
    int roots[60] = {};
    num = 0;
    auto add = [&](int u, int p) {
      int s = 0, r = L.d.find(p, s);
      if (roots[r] == 0)
        roots[r] = ++num;
      c[u] = s ? -roots[r] : roots[r];
      bit[u >> 5] |= 1u << (u % 32);
      if (s)
        sgn[u >> 5] |= 1u << (u % 32);
    };
    int n = 0;
    for (int i : q4)
      for (int x : pts[o[i]])
        add(i * 27 + x, n++);
    for (int j = 0; j < 108; j++)
      if (L.val[star[j][0]] >= 24)
        add(j + 108, n++);
    assert(n == 60);
  }
};
struct Parity {
  int p[180], s[180], h[180];
  void init(int n) {
    for (int k = 0; k < n; k++)
      p[k] = k, s[k] = 0, h[k] = 1;
  }
  int find(int i, int &d) {
    while (i != p[i])
      d ^= s[i], i = p[i];
    return i;
  }
  bool link(int a, int b, int off, int off2) {
    int d = 1 ^ (a < 0) ^ (b < 0);
    int i = find(off + abs(a) - 1, d), j = find(off2 + abs(b) - 1, d);
    if (i == j)
      return !d;
    if (h[i] > h[j])
      swap(i, j);
    p[i] = j;
    s[i] = d;
    h[j] += h[i];
    return true;
  }
  bool match(const Shape &a, const Shape &b, int off, int off2) {
    for (int i = 0; i < 7; i++)
      for (unsigned w = a.bit[i] & b.bit[i]; w; w &= w - 1) {
        int j = i * 32 + __builtin_ctz(w);
        if (!link(a.c[j], b.c[j], off, off2))
          return false;
      }
    return true;
  }
} parity;
bool fit(const Shape &a, const Shape &b) {
  if (a.num == 1 && b.num == 1) {
    unsigned x = 0, y = 0;
    for (int i = 0; i < 7; i++) {
      unsigned w = a.bit[i] & b.bit[i], v = a.sgn[i] ^ b.sgn[i];
      x |= w & v;
      y |= w & ~v;
    }
    return !x || !y;
  }
  parity.init(a.num + b.num);
  return parity.match(a, b, 0, a.num);
}
bool ternary(const Shape &a, const Shape &b, const Shape &c) {
  for (int i = 0; i < 7; i++)
    if (a.bit[i] & b.bit[i] & c.bit[i])
      return false;
  visit[4]++;
  parity.init(a.num + b.num + c.num);
  return parity.match(a, b, 0, a.num) && parity.match(a, c, 0, a.num + b.num) &&
         parity.match(b, c, a.num, a.num + b.num);
}
vector<Shape> getList(Q e) {
  auto v = list_for(e);
  vector<Shape> ret(v.size());
  for (int i = 0; i < (int)v.size(); i++)
    ret[i].make(v[i], e);
  return ret;
}
void mixed() {

  for (int z = 0; z < NE; z++)
    if (!all[z].empty()) {
      for (int mask = 0; mask < 16; mask++) {
        Face4 h;
        for (int t : q3) {
          h.s[t].e = readE(z);
          for (int i : q4) {
            int &d = h.s[t].e[i];
            d = d / 3 * 3 + (d + t * (1 + (mask >> i & 1))) % 3;
          }
        }
        auto v = getList(h.s[1].e), w = getList(h.s[2].e);
        for (const auto &p : root)
          if (ecode(p.e) == z) {
            Shape A;
            A.make(p.o, p.e);
            h.s[0] = p;
            vector<const Shape *> a, b;
            for (auto &s : v)
              if (fit(A, s))
                a.push_back(&s);
            for (auto &s : w)
              if (fit(A, s))
                b.push_back(&s);
            visit[0] += v.size();
            visit[1] += a.size();
            visit[2] += b.size();
            visit[3] += a.size() * b.size();
            for (auto x : a)
              for (auto y : b)
                if (ternary(A, *x, *y)) {
                  h.s[1].o = x->o;
                  h.s[2].o = y->o;
                  visit[5]++;
                  out.push_back(h);
                }
          }
        if (mask == 15) {
          cout << "mix " << z;
          for (auto v : visit)
            cout << " " << v;
          cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
        }
      }
    }
}

struct Direct {
  int flag[2401];
  vector<int> words;

  int put(int w) {
    assert(0 <= w && w < 2401 && flag[w] < 0);
    int id = words.size();
    assert(id < 288);
    words.push_back(w);
    flag[w] = id;
    return id;
  }
  int key(T s) { return 49 * s[0] + 7 * s[1] + s[2]; }
  bool check(const Face4 &u) {
    words.clear();
    fill_n(flag, 2401, -1);
    for (int t : q3) {
      auto &f = u.s[t];
      bool starHere[147] = {};
      for (int k : q4) {
        for (int p : pts[f.o[k]]) {
          T a = lift(triple(p), masks[k]);
          put(t * 343 + key(a));
          for (int l : lines(a)) {
            assert(!starHere[l]);
            starHere[l] = true;
          }
        }
        for (int mask = ecube(f.e[k]); mask; mask &= mask - 1)
          put(t * 343 + key(lift(triple(__builtin_ctz(mask)), 7 ^ masks[k])));
      }
      for (int k : q3)
        for (int x = 0; x < 6; x++)
          for (int y = 0; y < 6; y++) {
            if (!starHere[k * 49 + 7 * x + y]) {
              T p = {x, y, y};
              if (!k)
                p[1] = x;
              p[k] = 6;
              put(t * 343 + key(p));
            }
          }
      assert(int(words.size()) == 96 * (t + 1));
    }
    return true;
  }
} direct;

// Reconstruct the actual 288 points. Split the whole graph into components.
struct Splitter {
  int n[4][343], v[4][343], color[288], comp[288], cnt;
  vector<int> adj[288];
  void split(const Face4 &h) {
    assert(direct.check(h));
    for (auto &a : n)
      fill_n(a, 343, 0);
    for (auto &a : adj)
      a.clear();
    assert(direct.words.size() == 288);
    for (int i = 0; i < 288; i++) {
      int w = direct.words[i], s = 1;
      for (int k : q4) {
        int p = w % s + w / (s * 7) * s;
        if (++n[k][p] == 1)
          v[k][p] = i;
        else {
          assert(n[k][p] == 2);
          int j = v[k][p];
          adj[i].push_back(j);
          adj[j].push_back(i);
        }
        s *= 7;
      }
    }
    cnt = 0;
    fill_n(color, 288, -1);
    for (int i = 0; i < 288; i++)
      if (color[i] < 0) {
        int st[288], m = 0;
        st[m++] = i;
        color[i] = 0;
        while (m) {
          int j = st[--m];
          comp[j] = cnt;
          for (int k : adj[j]) {
            if (color[k] < 0) {
              color[k] = 1 - color[j];
              st[m++] = k;
            }
            assert(color[k] != color[j]);
          }
        }
        cnt++;
      }
    assert(cnt < 24);
  }
} split;

LL baseCount, coverNodes, latinCount, dfsCount, oneCount, twoCount;
using Comp = array<int, 343>;
vector<Comp> save;
// A color is one of three remaining ordinary symbols on the first axis.
struct CSP {
  int nb[343][6], deg[343], val[343];
  int trail[576], old[576], top;
  int arr[144];
  bool assign(int p, int c) {
    int next = top;
    trail[top] = p;
    old[top++] = val[p];
    val[p] = c;
    while (next < top) {
      int x = trail[next++], b = val[x];
      if ((b & (b - 1)) != 0)
        continue;
      for (int y : nb[x]) {
        if (!(val[y] & b))
          continue;
        if (val[y] == b)
          return false;
        trail[top] = y;
        old[top++] = val[y];
        val[y] ^= b;
      }
    }
    return true;
  }
  void dfs() {
    dfsCount++;
    int x = -1;
    for (int p = top - 1; p >= 0; p--) {
      int j = trail[p];
      if (val[j] & (val[j] - 1)) {
        x = j;
        break;
      }
    }
    if (x < 0) {
      for (int v : arr)
        if (val[v] == 7) {
          x = v;
          break;
        }
      if (x < 0) {
        Comp a = {};
        for (int v : arr)
          a[v] = 3 + __builtin_ctz(val[v]);
        save.push_back(a);
        return;
      }
    }
    int oldtop = top;
    for (int w = val[x]; w; w &= w - 1) {
      if (assign(x, w & -w))
        dfs();
      while (top > oldtop) {
        --top;
        val[trail[top]] = old[top];
      }
    }
  }
  T ind[343];
  int card[147], lineset[147][3];
  void fillGraph(int *source, int sz, bool *hole) {
    fill_n(card, 147, 0);
    int len = 0;
    for (int i = 0; i < sz; i++) {
      int j = source[i];
      if (hole[j])
        continue;
      arr[len++] = j;
      deg[j] = 0;
      val[j] = 7;
      for (int e : ind[j]) {
        assert(card[e] < 3);
        lineset[e][card[e]++] = j;
      }
    }
    assert(len == 144);
    for (int k = 0; k < 147; k++)
      if (card[k]) {
        assert(card[k] == 3);
        auto a = lineset[k];
        for (int i : q3) {
          int p = a[i];
          nb[p][deg[p]++] = a[(i + 1) % 3];
          nb[p][deg[p]++] = a[(i + 2) % 3];
        }
      }
    top = 0;
    int p = arr[0];
    if (assign(p, 1) && assign(nb[p][0], 2))
      dfs();
  }
} csp;
// The missing slice at the star must be a Latin square in the residual support.
struct Latin {
  int p[108][6], line[343][3], sign[343][3];
  int src[180], dom[108];
  bool fixed[108], hole[343], taken[343], allowed[343];
  void init() {
    for (int v = 0; v < 343; v++) {
      T a = {v / 49, v / 7 % 7, v % 7};
      int n = count(a.begin(), a.end(), 6);
      csp.ind[v] = lines(a);
      allowed[v] = n <= 1;
      if (n)
        continue;
      for (int k : q3) {
        int u = k * 36 + 6 * a[(k + 1) % 3] + a[(k + 2) % 3];
        p[u][a[k]] = v;
        line[v][k] = u;
        sign[v][k] = 1 << a[k];
      }
    }
  }
  void dfs(int rem) {
    coverNodes++;
    if (!rem) {
      latinCount++;
      int k = save.size();
      csp.fillGraph(src, 180, hole);
      for (int i = k; i < (int)save.size(); i++)
        for (int x = 0; x < 343; x++)
          if (hole[x])
            save[i][x] = 6;
      return;
    }
    int best = -1, num = 7, m = 0;
    for (int j = 0; j < 108; j++)
      if (!fixed[j]) {
        int u = dom[j];
        int n = __builtin_popcount(u);
        if (n < num) {
          if (!n)
            return;
          num = n;
          best = j;
          m = u;
          if (n == 1)
            break;
        }
      }
    assert(best >= 0);
    for (int b = m; b; b &= b - 1) {
      int x = p[best][__builtin_ctz(b)];
      int bk[18], pre[18], z = 0;
      for (int l : line[x]) {
        assert(!fixed[l]);
        fixed[l] = true;
      }
      hole[x] = true;
      for (int l : line[x])
        for (int f = dom[l]; f; f &= f - 1) {
          int r = p[l][__builtin_ctz(f)];
          if (r == x)
            continue;
          for (int k : q3)
            if (line[r][k] != l) {
              int j = line[r][k];
              assert(!fixed[j] && z < 18 && (dom[j] & sign[r][k]));
              bk[z] = j;
              pre[z++] = sign[r][k];
              dom[j] ^= sign[r][k];
            }
        }
      dfs(rem - 1);
      for (int i = 0; i < z; i++)
        dom[bk[i]] |= pre[i];
      hole[x] = false;
      for (int l : line[x])
        fixed[l] = false;
    }
  }
  void check(int g, int c) {
    baseCount++;
    fill_n(taken, 343, false);
    fill_n(hole, 343, false);
    fill_n(fixed, 108, false);
    for (int i = 0; i < 288; i++)
      if ((split.color[i] ^ (g >> split.comp[i] & 1)) == c) {
        int w = direct.words[i] % 343;
        assert(!taken[w]);
        taken[w] = true;
      }
    int n = 0;
    for (int j = 0; j < 343; j++)
      if (allowed[j] && !taken[j])
        src[n++] = j;
    assert(n == 180);
    for (int j = 0; j < 108; j++) {
      dom[j] = 0;
      for (int t = 0; t < 6; t++)
        if (!taken[p[j][t]])
          dom[j] |= 1 << t;
      int k = __builtin_popcount(dom[j]);
      assert(k == 3 || k == 4);
    }
    dfs(36);
  }
} latin;
struct Completion {
  bool used[2401];
  string code;
  void make(int g, int c, const Comp &v, T perm) {
    fill_n(used, 2401, false);
    int hit = 0;
    auto put = [&](int n) {
      assert(!used[n]);
      used[n] = true;
      hit++;
    };
    for (int i = 0; i < 288; i++)
      if ((split.color[i] ^ (g >> split.comp[i] & 1)) == c)
        put(direct.words[i]);
    for (int x = 0; x < 343; x++)
      if (v[x]) {
        int j = v[x] == 6 ? 6 : 3 + perm[v[x] - 3];
        put(j * 343 + x);
      }
    assert(hit == 324);
    int ct[4][343] = {};
    code.clear();
    for (int i = 0; i < 2401; i++)
      if (used[i]) {
        int z = i, s = 1;
        bool ok = true;
        for (int j : q4) {
          if (z % 7 == 6)
            ok = false;
          z /= 7;
          int key = i / (7 * s) * s + i % s;
          assert(++ct[j][key] == 1);
          s *= 7;
        }
        if (ok) {
          z = i;
          for (int k : {343, 49, 7, 1})
            code.push_back('0' + z / k % 7);
        }
      }
    assert(code.size() == 720);
  }
  bool disjoint(const Completion &v) {
    for (int i = 0; i < 2401; i++)
      if (used[i] && v.used[i])
        return false;
    return true;
  }
};
int run() {
  init();
  grids();
  census.run();
  initGroup();
  factor();
  mixed();
  latin.init();
  int n = 0;
  LL comps[24] = {}, orient = 0, examine = 0, valid = 0;
  auto stats = [&]() {
    cout << "processed " << n << " comps";
    for (auto x : comps)
      if (x)
        cout << " " << x;
    cout << " orient " << orient << " runs " << baseCount << " LS nodes "
         << coverNodes << " LS " << latinCount << " dfs " << dfsCount << " one "
         << oneCount << " two " << twoCount << " tested " << examine
         << " valid " << valid << " time " << clock() / double(CLOCKS_PER_SEC)
         << endl;
  };
  for (auto &h : out) {
    split.split(h);
    comps[split.cnt]++;
    for (int g = 0; g < (1 << split.cnt); g += 2) {
      orient++;
      vector<Comp> a, b;
      latin.check(g, 0);
      a.swap(save);
      if (a.empty())
        continue;
      oneCount++;
      latin.check(g, 1);
      b.swap(save);
      if (b.empty())
        continue;
      twoCount++;
      cout << "both " << n << " " << g << " completions " << a.size() << " "
           << b.size() << endl;
      for (auto &u : a) {
        Completion A;
        A.make(g, 0, u, q3);
        for (auto &v : b) {
          cout << "sliceA " << A.code << endl;
          cout << "overlap";
          for (auto p : perms) {
            Completion B;
            B.make(g, 1, v, p);
            examine++;
            int count = 0;
            for (int i = 0; i < 2401; i++)
              if (A.used[i] && B.used[i])
                count++;
            cout << " " << count;
            if (A.disjoint(B))
              valid++;
          }
          Completion B;
          B.make(g, 1, v, q3);
          cout << endl << "sliceB " << B.code << endl;
        }
      }
    }
    if (++n % 500 == 0)
      stats();
  }
  stats();
  assert(n == 9712 && twoCount == 2 && examine == 12 && valid == 0);
  return 0;
}
} // namespace Paint
int main() { return Paint::run(); }
