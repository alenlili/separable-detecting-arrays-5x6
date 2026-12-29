// g++ -std=c++14 -O3 check_support.cpp -o check_support
// Alphabet 0..5, star 6. No automorphism assumed.

#ifdef NDEBUG
#error keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;

#include <unordered_map>
using LL = long long;
using U = uint64_t;
using W = array<int, 5>;
using P = array<int, 7>;
using Hist = array<unsigned char, 7>;
const W I = {0, 1, 2, 3, 4};
const P J = {0, 1, 2, 3, 4, 5, 6};
int bits(int k) { return __builtin_popcount(unsigned(k)); }
int block[5][5], edge[7][7];

int card(W w) {
  int a = 0;
  for (int i : w)
    if (i < 7)
      a |= 1 << i;
  return bits(a);
}
struct DLX {
  static const int MAX = 64000;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[11200], stack[2300], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 11200);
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
      assert(n < 2300);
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

// A sector has two fixed occurrences of x. Its three other positions
// form a partial Latin square on the six letters different from x.
struct Range {
  bool possible = false;
  int low[128] = {}, high[128] = {};
  int one[7] = {}, two[7][7] = {}, rows = 0;
  int count = 0;
  void scan(int k) {
    int m[3][7][7] = {}, n = 0;
    for (int i = 0; i < 3; i++)
      for (int a = 1; a <= 6; a++)
        for (int b = 1; b <= 6; b++)
          if (edge[a][b] & k)
            m[i][a][b] = ++n;
    dlx.init(n);
    for (int a = 1; a <= 6; a++)
      for (int b = 1; b <= 6; b++)
        for (int c = 1; c <= 6; c++) {
          int col[] = {m[0][a][b], m[1][b][c], m[2][c][a]};
          if (col[0] && col[1] && col[2])
            dlx.add((1 << a) | (1 << b) | (1 << c), col, 3);
        }
    auto save = [&](int *row, int r) {
      int hist[128] = {}, h[7] = {}, p[7][7] = {};
      for (int i = 0; i < r; i++) {
        int w = row[i] | 1;
        hist[w]++;
        for (int a : J)
          if (w >> a & 1) {
            h[a]++;
            for (int b : J)
              if (w >> b & 1)
                p[a][b]++;
          }
      }
      for (int a : J) {
        if (count)
          assert(h[a] == one[a]);
        one[a] = h[a];
        for (int b : J) {
          if (count)
            assert(p[a][b] == two[a][b]);
          two[a][b] = p[a][b];
        }
      }
      for (int i = 0; i < 128; i++)
        if (bits(i) == 4) {
          low[i] = count ? min(low[i], hist[i]) : hist[i];
          high[i] = max(high[i], hist[i]);
        }
      assert(r == 2 * bits(k));
      rows = r;
      count++;
      return false;
    };
    dlx.dfs(0, save);
    possible = count > 0;
  }
};
map<int, Range> ranges;
void sectors() {
  int n = 0;
  for (int a = 0; a < 4; a++)
    for (int b = a + 1; b < 5; b++)
      block[a][b] = block[b][a] = n++;
  n = 0;
  for (int a = 1; a <= 6; a++)
    for (int b = a + 1; b <= 6; b++)
      edge[a][b] = edge[b][a] = 1 << n++;
  map<int, int> freq;
  for (int k = 0; k < 32768; k++) {
    Range r;
    r.scan(k);
    if (!r.possible)
      continue;
    freq[bits(k)]++;
    if (bits(k) < 7)
      continue;
    if (bits(k) == 10) {
      // A K_5 plus an isolated vertex leaves too few rows for the low part.
      int z = 0;
      for (int i = 1; i <= 6; i++) {
        int d = 0;
        for (int j = 1; j <= 6; j++)
          d += !!(edge[i][j] & k);
        assert(d == 0 || d == 4);
        z += !d;
      }
      assert(z == 1);
      continue;
    }
    ranges.emplace(k, r);
  }
  cout << "graphs";
  for (auto &v : freq)
    cout << " " << v.first << "/" << v.second;
  cout << " usable " << ranges.size() << endl;
}
struct Key {
  // The ten sector graphs consist of b copies of h and 10-b copies of k.
  int k, h, b;
  array<Hist, 6> hist;
  bool operator<(const Key &o) const {
    if (k != o.k)
      return k < o.k;
    if (h != o.h)
      return h < o.h;
    if (b != o.b)
      return b < o.b;
    return hist < o.hist;
  }
  Key rename(P p) const {
    assert(p[0] == 0 && p[6] == 6);
    Key r{};
    r.b = b;
    for (int i : J)
      for (int j : J) {
        if (edge[i][j] & k)
          r.k |= edge[p[i]][p[j]];
        if (edge[i][j] & h)
          r.h |= edge[p[i]][p[j]];
        if (i < 6)
          r.hist[p[i]][p[j]] = hist[i][j];
      }
    return r;
  }
  int irregular() const {
    int v = 0;
    for (int y = 1; y <= 4; y++)
      v += *max_element(hist[y].begin(), hist[y].end()) < 30;
    return v;
  }
};
struct Face {
  int s, t, y;
};
struct Row {
  array<int, 5> face;
  W w;
};
vector<Face> proj;
vector<Row> low;
void shapes() {
  map<W, int> ids;
  proj.push_back({-1, 0, 0});
  for (int z = 0; z < 16807; z++) {
    W w;
    int u = z;
    for (int i : I) {
      w[i] = u % 7;
      u /= 7;
    }
    if (count(w.begin(), w.end(), 0) < 2 || count(w.begin(), w.end(), 6) > 1 ||
        card(w) > 3)
      continue;
    Row q{};
    q.w = w;
    for (int i : I) {
      W a = w;
      a[i] = 7;
      int c = count(a.begin(), a.end(), 0);
      if (c < 2)
        continue;
      auto v = ids.emplace(a, int(proj.size()));
      q.face[i] = v.first->second;
      if (!v.second)
        continue;
      Face r{-1, 0, 0};
      if (c == 2) {
        int x = -1, y = -1, l = -1, m = -1;
        for (int j : I)
          if (a[j] == 0)
            (x < 0 ? x : y) = j;
          else if (a[j] < 7)
            (l < 0 ? l : m) = a[j];
        assert(x >= 0 && y >= 0 && l > 0 && m > 0);
        if (l == m)
          r.y = l;
        else {
          r.s = block[x][y];
          r.t = edge[l][m];
        }
      }
      proj.push_back(r);
    }
    low.push_back(q);
  }
  assert(proj.size() == 1 + 5 + 120 + 150 + 900);
}
LL exact = 0, systems = 0;
set<Key> catalogue;
void solve(int k, int h, int mask) {
  systems++;
  int m = 0, col[1200] = {};
  assert(proj.size() < 1200);
  for (int i = 1; i < int(proj.size()); i++) {
    auto &f = proj[i];
    if (f.s >= 0 && ((mask >> f.s & 1 ? h : k) & f.t))
      continue;
    col[i] = ++m;
  }
  dlx.init(m);
  for (int i = 0; i < int(low.size()); i++) {
    int c[5], a = 0;
    bool ok = true;
    for (int t : low[i].face)
      if (t) {
        if (!col[t])
          ok = false;
        c[a++] = col[t];
      }
    if (ok) {
      assert(a);
      dlx.add(i, c, a);
    }
  }
  auto save = [&](int *rows, int n) {
    Key temp{};
    temp.k = k;
    temp.h = h;
    temp.b = bits(mask);
    for (int i = 0; i < n; i++) {
      auto &r = low[rows[i]];
      for (int j : I) {
        int y = proj[r.face[j]].y;
        if (y)
          temp.hist[y][r.w[j]]++;
      }
    }
    for (int j = 1; j <= 5; j++)
      assert(accumulate(temp.hist[j].begin(), temp.hist[j].end(), 0) == 30);
    catalogue.insert(temp);
    exact++;
    return false;
  };
  dlx.dfs(0, save);
}
// An individual symbol has either one uniform graph or two graphs
// differing in one edge. In the latter case select the positions of each.
void lower() {
  shapes();
  for (auto &h : ranges)
    solve(h.first, h.first, 0);
  cout << "fixed systems " << systems << " covers " << exact << " keys "
       << catalogue.size() << endl;
  for (auto &x : ranges)
    for (auto &y : ranges)
      if (x.first < y.first && bits(x.first ^ y.first) == 1)
        for (int b = 1; b < 1023; b++)
          solve(x.first, y.first, b);
  cout << "total systems " << systems << " covers " << exact << " keys "
       << catalogue.size() << endl;
}
// Additive statistics of rows with exactly four distinct letters.
struct Stats {
  bool fixed;
  bool allow[7][7] = {};
  int f = 0, absent[7] = {}, both[7][7] = {}, lo[128] = {}, hi[128] = {};
  void build(int x, const Key &a) {
    P p = J;
    swap(p[0], p[x]);
    fixed = a.k == a.h;
    for (int i : J)
      for (int j : J)
        if (a.k & edge[i][j])
          allow[p[i]][p[j]] = true;
    for (int j : {0, 1}) {
      int mult = j ? a.b : 10 - a.b;
      const auto &h = ranges.at(j ? a.h : a.k);
      f += mult * h.rows;
      for (int u : J) {
        int i = p[u];
        absent[i] += mult * (h.rows - h.one[u]);
        for (int v : J) {
          int k = p[v];
          if (i < k)
            both[i][k] += mult * (h.rows - h.one[u] - h.one[v] + h.two[u][v]);
        }
      }
      for (int s = 0; s < 128; s++)
        if (bits(s) == 4) {
          int m = 0;
          for (int i : J)
            if (s >> i & 1)
              m |= 1 << p[i];
          lo[m] += mult * h.low[s];
          hi[m] += mult * h.high[s];
        }
    }
  }
};
struct State {
  Hist boundary{};
  int type;
  int tag[6];
  const Stats *s;
};
map<Hist, int> tags[6][6];
vector<State> states[6];
vector<int> roots;
map<array<int, 3>, Stats> cache[6];
unordered_map<U, vector<int>> lookup[6];
int tag(int x, int y, Hist a) {
  auto &h = tags[min(x, y)][max(x, y)];
  int t = int(h.size()) + 1;
  int i = h.emplace(a, t).first->second;
  assert(i < 4096);
  return i;
}
void add(int type, const Key &a) {
  for (int x = 0; x < 5; x++) {
    State t{};
    t.type = type;
    array<int, 3> k = {a.k, a.h, a.b};
    auto q = cache[x].emplace(k, Stats{});
    if (q.second)
      q.first->second.build(x, a);
    t.s = &q.first->second;
    P p = J;
    swap(p[0], p[x]);
    for (int y = 1; y < 6; y++) {
      Hist h{};
      for (int j : J)
        h[p[j]] = a.hist[y][j];
      t.tag[p[y]] = tag(x, p[y], h);
      if (p[y] == 5)
        t.boundary = h;
    }
    U key = 0;
    for (int j = 0; j < x; j++)
      key = (key << 12) | t.tag[j];
    lookup[x][key].push_back(int(states[x].size()));
    states[x].push_back(t);
  }
}
// The stabilizer of the first ordinary symbol also fixes the exceptional
// symbol X and the star. Pick a root of minimal orbit index.
void prepare() {
  vector<Key> keys(catalogue.begin(), catalogue.end());
  stable_sort(keys.begin(), keys.end(), [](const Key &a, const Key &b) {
    return a.irregular() > b.irregular();
  });
  set<Key> seen;
  for (auto &t : keys)
    if (!seen.count(t)) {
      roots.push_back(int(states[0].size()));
      // Choose a first representative with the most irregular pairs first.
      P q = J;
      stable_sort(q.begin() + 1, q.begin() + 5, [&](int i, int j) {
        auto u = t.hist[i], v = t.hist[j];
        return *max_element(u.begin(), u.end()) <
               *max_element(v.begin(), v.end());
      });
      P inv{};
      for (int j : J)
        inv[q[j]] = j;
      auto a = t.rename(inv);
      P p = J;
      do {
        auto b = a.rename(p);
        assert(catalogue.count(b));
        if (seen.insert(b).second)
          add(int(roots.size()) - 1, b);
      } while (next_permutation(p.begin() + 1, p.begin() + 5));
    }
  assert(states[0].size() == catalogue.size());
  cout << "classes " << roots.size() << " summaries " << cache[0].size()
       << endl;
}
const State *selected[6];
LL visits[7] = {}, passed[7] = {};
const int X = 5;
const int K[] = {0, 1, 2, 3, 4, 6};
LL finishers = 0, fullnodes = 0, fullhits = 0;
// For the residual cases the only undecided rank-three projections
// are specified by orientation choices on the ten pairs of positions.
struct Extension {
  int a[7][7], T[7][7];
  vector<W> perms;
  bool ban(W q, int v) {
    int y = -1;
    for (int i = 0; i < 6; i++)
      if (count(q.begin(), q.end(), i) == 2)
        y = i;
    if (y < 0)
      return false;
    int i = -1, j = -1;
    for (int l : I)
      if (q[l] != y && q[l] < 7)
        (i < 0 ? i : j) = l;
    assert(i >= 0 && j >= 0);
    if (y != X)
      return !selected[y]->s->allow[q[i]][q[j]];
    if (q[i] == 6 || q[j] == 6)
      return false;
    return perms[v >> block[i][j] & 1][q[i]] == q[j];
  }
  bool minTournament(int v) {
    W w = I;
    do {
      int t = 0;
      for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 5; j++) {
          int z = (v >> block[w[i]][w[j]] & 1) ^ (w[i] > w[j]);
          t |= z << block[i][j];
        }
      if (t < v)
        return false;
    } while (next_permutation(w.begin(), w.end()));
    return true;
  }
  int encode(W w) {
    int z = 0;
    for (int i : w)
      z = 8 * z + i;
    return z;
  }
  void solve(int v) {
    int idx[32768] = {};
    int n = 0;
    for (int j : I)
      for (int k = 0; k < 2401; k++) {
        W w;
        int u = k;
        for (int i : I)
          if (i == j)
            w[i] = 7;
          else {
            w[i] = u % 7;
            u /= 7;
          }
        if (count(w.begin(), w.end(), 6) > 1 || card(w) < 3 || ban(w, v))
          continue;
        idx[encode(w)] = ++n;
      }
    dlx.init(n);
    for (int k = 0; k < 16807; k++) {
      W w;
      int s = 127, u = k;
      for (int i : I) {
        w[i] = u % 7;
        u /= 7;
        s &= ~(1 << w[i]);
      }
      if (count(w.begin(), w.end(), 6) > 1 || bits(s) > 3)
        continue;
      if (bits(s) == 2) {
        int i = __builtin_ctz(s), j = __builtin_ctz(s ^ (1 << i));
        if (!a[i][j])
          continue;
      }
      int col[5], cnt = 0;
      for (int i : I) {
        W p = w;
        p[i] = 7;
        int id = idx[encode(p)];
        if (id)
          col[cnt++] = id;
      }
      if (cnt == 5)
        dlx.add(k, col, 5);
    }
    auto yes = [](int *, int) { return true; };
    LL old = dlx.nodes;
    bool hit = dlx.dfs(0, yes);
    finishers++;
    fullnodes += dlx.nodes - old;
    fullhits += hit;
  }
  void run() {
    for (int y : I) {
      assert(selected[y]->s->fixed);
      assert(selected[y]->boundary[X] == 0);
      for (int z : K)
        if (z != y)
          assert(!selected[y]->boundary[z]);
      assert(!T[y][6]);
    }
    W w = I;
    do {
      bool ok = true;
      for (int y : I)
        if (w[y] == y || !T[y][w[y]])
          ok = false;
      if (ok)
        perms.push_back(w);
    } while (next_permutation(w.begin(), w.end()));
    assert(perms.size() == 2);
    for (int i : I)
      assert(perms[1][perms[0][i]] == i);
    int n = 0;
    for (int v = 0; v < 1024; v++)
      if (minTournament(v)) {
        n++;
        solve(v);
      }
    assert(n == 12);
  }
};
// With symbol X left unrestricted, separate its unknown counts into
// a choice of d_y (rows X^4 y) and the variables W_yz = T_yz + d_y + d_z.
// T_yz counts rows X^3 y z. In the formulae below, w denotes the sum of d.
struct Relax {
  int u[7] = {}, v[7] = {}, h[7] = {}, d[7] = {}, j[7][7] = {}, m[7] = {};
  int f0 = 0, fs = 0;
  int alpha[7] = {}, c[7] = {}, beta[7][7] = {}, lo[7][7] = {}, hi[7][7] = {};
  int sn[7] = {}, sl[7] = {};
  int av(int i) {
    int k = 0;
    for (int x : I)
      k += selected[x]->s->absent[i];
    return k;
  }
  int bv(int i, int j) {
    int k = 0;
    if (i > j)
      swap(i, j);
    for (int x : I)
      k += selected[x]->s->both[i][j];
    return k;
  }
  void bounds(int s, int &l, int &u) {
    l = u = 0;
    for (int x : I) {
      l += selected[x]->s->lo[s];
      u += selected[x]->s->hi[s];
    }
  }
  bool start() {
    f0 = 140;
    for (int y : I) {
      auto &t = *selected[y];
      fs += t.s->f;
      u[y] = t.boundary[X] / 3;
      v[y] = t.boundary[y] / 3;
      f0 += 3 * u[y] + 2 * v[y];
      for (int z : K)
        if (z != y)
          j[y][z] = t.boundary[z];
    }
    if ((f0 + fs) % 5)
      return false;
    passed[0]++;
    for (int y : K) {
      h[y] = 120 + 3 * u[y];
      m[y] = 20 - 2 * u[y];
      for (int z : K)
        if (z != y)
          h[y] -= j[y][z] + j[z][y];
    }
    return true;
  }
  void trial(int w) {
    int f = f0 + 2 * w, g = (4200 - 2 * (fs + f)) / 5, tot = 0;
    for (int y : J) {
      int b = 1800 - 2 * av(y) - g - (y == X ? 0 : 2 * (f - h[y]));
      if (b % 4)
        return;
      c[y] = b / 4;
    }
    passed[1]++;
    for (int y : K) {
      int a = 600 - 2 * bv(X, y) - c[X] - c[y];
      if (a % 3 || a < 0 || a > 3 * (120 + w))
        return;
      alpha[y] = a / 3;
      tot += min({alpha[y], m[y] / 4, w});
      sl[y] = sn[y] = 0;
    }
    if (w > tot)
      return;
    passed[2]++;
    for (int y : K)
      for (int z : K)
        if (y < z) {
          int b = bv(y, z) + f - h[y] - h[z] + 60 - 2 * (j[y][z] + j[z][y]);
          int a = 600 - 2 * b - c[y] - c[z];
          if (a % 3 || a > 360)
            return;
          beta[y][z] = a / 3;
          int s = 127 ^ (1 << X) ^ (1 << y) ^ (1 << z), l, r;
          bounds(s, l, r);
          int n = 120 - alpha[y] - alpha[z] - beta[y][z];
          if (n % 2)
            return;
          int a1 = max({0, n / 2 - r, (-beta[y][z] - w + 1) / 2});
          int a2 =
              min({n / 2 - l, w + min(m[y], m[z]), (120 - beta[y][z]) / 2});
          if (a1 > a2)
            return;
          lo[y][z] = a1;
          hi[y][z] = a2;
          sl[y] += a1;
          sl[z] += a1;
          sn[y] += a2;
          sn[z] += a2;
        }
    passed[3]++;
    for (int y : K) {
      if (m[y] + w < sl[y] || m[y] + w > sn[y])
        return;
    }
    passed[4]++;
    for (int a : K)
      for (int b : K)
        for (int t : K)
          if (a < b && b < t) {
            int s = 127 ^ (1 << a) ^ (1 << b) ^ (1 << t), l, r;
            bounds(s, l, r);
            int base = (120 - beta[a][b] - beta[a][t] - beta[b][t]) / 2;
            if (base - lo[a][b] - lo[a][t] - lo[b][t] < l)
              return;
          }
    passed[5]++;
    split(0, w, w);
  }
  void split(int level, int left, int w) {
    if (level < 6) {
      int y = K[level];
      for (int i = 0; i <= min({left, alpha[y], m[y] / 4}); i++) {
        d[y] = i;
        split(level + 1, left - i, w);
      }
      return;
    }
    if (left)
      return;
    int L[7][7] = {}, H[7][7] = {};
    for (int y : K)
      for (int z : K)
        if (y < z) {
          int t = d[y] + d[z];
          L[y][z] = L[z][y] = max({lo[y][z], t, (-beta[y][z] - t + 1) / 2});
          H[y][z] = H[z][y] = min({hi[y][z], (120 - beta[y][z] - t) / 2,
                                   m[y] - 4 * d[y] + t, m[z] - 4 * d[z] + t});
          if (L[y][z] > H[y][z])
            return;
        }
    for (bool changed = true; changed;) {
      changed = false;
      for (int y : K) {
        int l = 0, h = 0, tot = m[y] + w;
        for (int z : K) {
          l += L[y][z];
          h += H[y][z];
        }
        if (l > tot || h < tot)
          return;
        for (int z : K)
          if (z != y) {
            int low = max(L[y][z], tot - h + H[y][z]),
                up = min(H[y][z], tot - l + L[y][z]);
            if (low > up)
              return;
            if (L[y][z] < low || H[y][z] > up)
              changed = true;
            L[y][z] = L[z][y] = low;
            H[y][z] = H[z][y] = up;
          }
      }
    }
    passed[6]++;
    assert(w == 5 && d[6] == 5);
    Extension e{};
    for (int y = 0; y < 7; y++)
      if (y != X) {
        e.a[X][y] = e.a[y][X] = alpha[y] - d[y];
        for (int z = y + 1; z < 7; z++)
          if (z != X) {
            assert(L[y][z] == H[y][z]);
            e.T[y][z] = e.T[z][y] = L[y][z] - d[y] - d[z];
            e.a[y][z] = e.a[z][y] = beta[y][z] + d[y] + d[z] + 2 * L[y][z];
          }
      }
    e.run();
  }
};
void check() {
  Relax r{};
  if (r.start())
    for (int w : {0, 5})
      r.trial(w);
}
void join(int x) {
  visits[x]++;
  if (x == 5) {
    check();
    return;
  }
  U key = 0;
  for (int i = 0; i < x; i++)
    key = (key << 12) | selected[i]->tag[x];
  auto v = lookup[x].find(key);
  if (v == lookup[x].end())
    return;
  for (int n : v->second) {
    auto &t = states[x][n];
    if (t.type < selected[0]->type)
      continue;
    selected[x] = &t;
    join(x + 1);
  }
}
void report(int n) {
  cout << "n " << n << " levels";
  for (int i = 1; i <= 5; i++)
    cout << " " << visits[i];
  cout << " pass";
  for (int i = 0; i < 7; i++)
    cout << " " << passed[i];
  cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
int main() {
  sectors();
  lower();
  prepare();
  int n = 0;
  for (int j : roots) {
    selected[0] = &states[0][j];
    join(1);
    n++;
    if (n % 100 == 0)
      report(n);
  }
  report(n);
  cout << "final trials " << finishers << " nodes " << fullnodes
       << " successes " << fullhits << endl;
  assert(!fullhits);
  return 0;
}
