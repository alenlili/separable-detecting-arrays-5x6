// Quotient of ordered quadruples by matching equalities and double
// transpositions. Compile with assertions enabled. See cross_ratio.md for the
// two input formats.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Deck {
using P = array<int, 6>;
using T = array<int, 3>;
using Four = array<int, 4>;
using U = uint64_t;
using LL = long long;
constexpr P I{0, 1, 2, 3, 4, 5};
constexpr T J{0, 1, 2};
int cr[6][6][6][6];
int term(Four v) { return cr[v[0]][v[1]][v[2]][v[3]]; }
vector<Four> sample;
struct Action {
  P p;
  int miss;
  array<pair<int, int>, 30> eq;
  U mask;
};
vector<Action> acts;
map<pair<P, int>, int> num;
using Test = array<int, 3>;
vector<Test> different;
void prep() {
  // The first element is minimal in one representative of each Klein orbit.
  for (int a : I)
    for (int b : I)
      for (int c : I)
        for (int d : I) {
          if (a == b || a == c || a == d || b == c || b == d || c == d)
            continue;
          if (min(min(a, b), min(c, d)) == a) {
            int i = sample.size();
            sample.push_back({a, b, c, d});
            cr[a][b][c][d] = cr[b][a][d][c] = cr[c][d][a][b] = cr[d][c][b][a] =
                i;
          }
        }
  assert(sample.size() == 90);
  set<Test> dis;
  for (int a : I)
    for (int b : I)
      for (int c : I)
        if (a != b && b != c && a != c) {
          Test t;
          int k = 0;
          for (int d : I)
            if (d != a && d != b && d != c)
              t[k++] = cr[a][b][c][d];
          sort(t.begin(), t.end());
          dis.insert(t);
        }
  different.assign(dis.begin(), dis.end());
  P p = I;
  do {
    for (int x : I) {
      Action g;
      g.p = p;
      g.miss = x;
      g.mask = 0;
      for (int i : I)
        if (i != x)
          g.mask |= U(1) << (6 * i + p[i]);
      int k = 0;
      for (auto a : sample)
        if (find(a.begin(), a.end(), x) == a.end()) {
          int r = term(a);
          for (int &i : a)
            i = p[i];
          g.eq[k++] = {r, 90 + term(a)};
        }
      assert(k == 30);
      num[{p, x}] = acts.size();
      acts.push_back(g);
    }
  } while (next_permutation(p.begin(), p.end()));
}
struct DS {
  int f[180], size;
  void clear() {
    for (int i = 0; i < 180; i++)
      f[i] = i;
    size = 180;
  }
  int root(int v) {
    while (f[v] != v)
      v = f[v] = f[f[v]];
    return v;
  }
  void add(int id) {
    for (auto g : acts[id].eq) {
      int a = root(g.first), b = root(g.second);
      if (a != b)
        f[max(a, b)] = min(a, b), size--;
    }
  }
  bool legal() {
    for (int i = 0; i < 180; i++)
      f[i] = root(i);
    for (int a : {0, 90})
      for (auto &t : different) {
        int x = f[a + t[0]], y = f[a + t[1]], z = f[a + t[2]];
        if (x == y || x == z || y == z)
          return false;
      }
    return true;
  }
  bool full(int id) const {
    const auto &g = acts[id];
    for (auto a : sample)
      if (find(a.begin(), a.end(), g.miss) != a.end()) {
        int j = term(a);
        for (int &x : a)
          x = g.p[x];
        if (f[j] != f[90 + term(a)])
          return false;
      }
    return true;
  }
};
P load(const string &s, int d) {
  int x = (d + 1) % 3, y = (d + 2) % 3;
  P p[6];
  for (auto &v : p)
    v.fill(6);
  for (int i = 0; i < 90; i += 3)
    p[s[i + d] - '0'][s[i + x] - '0'] = s[i + y] - '0';
  P r;
  U mask = 0;
  for (int k : I) {
    int a = 0, b = 15;
    while (a < 6 && p[k][a] != 6)
      a++;
    assert(a < 6);
    for (int t : p[k])
      if (t != 6)
        b -= t;
    p[k][a] = b;
    r[a] = num.at({p[k], a});
    U z = acts[r[a]].mask;
    assert(!(mask & z));
    mask |= z;
  }
  return r;
}

struct Strip {
  P sel;
  U missing;
  int tag;
};
using Record = array<unsigned char, 180>;
Record key(const DS &a) {
  Record x;
  copy(a.f, a.f + 180, x.begin());
  return x;
}

// Cache all equalities forced by selecting the first row and some columns.
struct Seed {
  P r;
  vector<DS> states;
  vector<Strip> options[6];
  map<Record, int> ids;
  map<pair<int, int>, int> cache;
  bool allFull(const DS &u) const {
    for (int t : r)
      if (!u.full(t))
        return false;
    return true;
  }
  int insert(const DS &u) {
    auto h = ids.emplace(key(u), ids.size());
    if (h.second)
      states.push_back(u);
    return h.first->second;
  }
  int merge(int a, int b) {
    if (a == b || b == 0)
      return a;
    if (a == 0)
      return b;
    if (a > b)
      swap(a, b);
    auto w = cache.emplace(make_pair(a, b), -1);
    if (!w.second)
      return w.first->second;
    DS t = states[a];
    auto &v = states[b];
    for (int i = 0; i < 180; i++)
      if (v.f[i] != i) {
        int x = t.root(i), y = t.root(v.f[i]);
        if (x != y)
          t.f[max(x, y)] = min(x, y), t.size--;
      }
    if (t.legal() && !allFull(t))
      w.first->second = insert(t);
    return w.first->second;
  }
};
LL nodes[7], cnt[7], trial, fail, countgrid, seen, solutions;
// A necessary test on two columns precedes the full simultaneous alignment.
struct Search {
  Seed *seed;
  P order;
  vector<int> valid[7][6];
  const Strip *choice[6];
  int sq[6][6];
  U occ[6];
  int a[6], b[6];

  bool testgrid(int layer, int r, int used) {
    cnt[layer]++;
    if (layer == 6) {
      solutions++;
      return true;
    }
    int x = order[layer];
    if (r == 6)
      return testgrid(layer + 1, 1, 0);
    if (r == 1)
      used = 1 << x;
    int av = 63 ^ used;
    av &= ~a[r];
    for (int m = av; m; m &= m - 1) {
      int k = __builtin_ctz(m);
      int p = choice[x]->sel[k];
      auto &g = acts[p];
      int y = g.p[k];
      if (occ[r] & g.mask || b[r] >> y & 1)
        continue;
      sq[r][x] = p;
      a[r] ^= 1 << k;
      b[r] ^= 1 << y;
      occ[r] ^= g.mask;
      if (testgrid(layer, r + 1, used ^ (1 << k)))
        return true;
      a[r] ^= 1 << k;
      b[r] ^= 1 << y;
      occ[r] ^= g.mask;
    }
    return false;
  }
  bool align() {
    countgrid++;
    int j = order[0], r = 0;
    for (int k : I)
      if (k != j) {
        int p = sq[++r][j] = choice[j]->sel[k];
        auto &g = acts[p];
        a[r] = 1 << k;
        b[r] = 1 << g.p[k];
        occ[r] = g.mask;
      }
    for (int k : I)
      sq[0][k] = seed->r[k];
    return testgrid(1, 1, 1 << order[1]);
  }

  static bool match(int *g, int need, int pool) {
    if (!need)
      return true;
    int low = 6, j = -1;
    for (int v = need; v; v &= v - 1) {
      int i = __builtin_ctz(v), n = __builtin_popcount(g[i] & pool);
      if (!n)
        return false;
      if (n < low)
        low = n, j = i;
    }
    for (int used = pool & g[j]; used; used &= used - 1) {
      if (match(g, need ^ (1 << j), pool ^ (used & -used)))
        return true;
    }
    return false;
  }
  static bool pairable(int x, const Strip &g, int y, const Strip &h) {
    int m[6] = {};
    for (int i : I)
      if (i != x) {
        auto &p = acts[g.sel[i]];
        for (int j : I)
          if (j != y && j != i) {
            auto &q = acts[h.sel[j]];
            if (p.p[i] != q.p[j] && !(p.mask & q.mask))
              m[i] |= 1 << j;
          }
        if (!m[i])
          return false;
      }
    return match(m, 63 ^ (1 << x), 63 ^ (1 << y));
  }

  void walk(int dep, int state, int left) {
    nodes[dep]++;
    if (!left) {
      assert(dep == 6);
      if (align()) {
        cout << "surviving grid";
        for (auto &q : sq)
          for (int x : q)
            cout << " " << x;
        cout << endl;
      }
      return;
    }
    int x = -1;
    for (int y : I)
      if ((left >> y & 1) &&
          (x < 0 || valid[dep][y].size() < valid[dep][x].size()))
        x = y;
    order[dep] = x;
    left ^= 1 << x;
    for (int id : valid[dep][x]) {
      auto &g = seed->options[x][id];
      int z = seed->merge(g.tag, state);
      assert(z >= 0);
      choice[x] = &g;
      bool ok = true;
      for (int y : I)
        if (left >> y & 1) {
          auto &v = valid[dep + 1][y];
          v.clear();
          for (int j : valid[dep][y]) {
            const auto &h = seed->options[y][j];
            if (g.missing & h.missing)
              continue;
            trial++;
            if (seed->merge(z, h.tag) < 0) {
              fail++;
              continue;
            }
            if (pairable(x, g, y, h))
              v.push_back(j);
          }
          if (v.empty()) {
            ok = false;
            break;
          }
        }
      if (ok)
        walk(dep + 1, z, left);
    }
  }
  void start(Seed &s) {
    seed = &s;
    for (int i : I) {
      valid[0][i].clear();
      for (int j = 0; j < (int)s.options[i].size(); j++)
        valid[0][i].push_back(j);
    }
    walk(0, 0, 63);
  }
};
struct W {
  vector<int> lists[6];
};
struct Column {
  P sel;
  Seed *seed;
  LL ways[7] = {}, tests = 0;
  int index;
  bool legal(DS &u, const W &w, int r) {
    tests++;
    u.add(r);
    return u.legal() && !seed->allFull(u);
  }
  void walk(int dep, int left, int ys, U used, const DS &u, const W &w) {
    ways[dep]++;
    if (dep == 6) {
      U missing = used ^ ((U(1) << 36) - 1);
      assert(__builtin_popcountll(missing) == 6);
      seed->options[index].push_back({sel, missing, seed->insert(u)});
      return;
    }
    int best = 1000, t = -1;
    for (int x : I)
      if ((left >> x) & 1) {
        int k = 0;
        for (int p : w.lists[x]) {
          auto &a = acts[p];
          k += !(ys >> a.p[x] & 1) && !(a.mask & used);
        }
        if (!k)
          return;
        if (k < best)
          best = k, t = x;
      }
    assert(t >= 0);
    for (int i : w.lists[t]) {
      auto &a = acts[i];
      if ((ys >> a.p[t] & 1) || (a.mask & used))
        continue;
      DS h = u;
      if (!legal(h, w, i))
        continue;
      sel[t] = i;
      int m = left ^ (1 << t), z = ys | (1 << a.p[t]);
      U v = used | a.mask;
      if (dep == 5) {
        walk(dep + 1, m, z, v, h, w);
        continue;
      }
      W g;
      bool ok = true;
      for (int x : I)
        if ((m >> x) & 1) {
          for (int j : w.lists[x]) {
            auto &b = acts[j];
            if ((z >> b.p[x] & 1) || (v & b.mask))
              continue;
            if (h.size == u.size)
              g.lists[x].push_back(j);
            else {
              DS f = h;
              if (legal(f, g, j))
                g.lists[x].push_back(j);
            }
          }
          if (g.lists[x].empty()) {
            ok = false;
            break;
          }
        }
      if (ok)
        walk(dep + 1, m, z, v, h, g);
    }
  }

  void start(const DS &u, Seed &s) {
    seed = &s;
    W w;
    for (int p = 0; p < 4320; p++) {
      DS v = u;
      if (legal(v, w, p))
        w.lists[acts[p].miss].push_back(p);
    }
    for (int i : I) {
      index = i;
      sel[i] = s.r[i];
      auto &a = acts[sel[i]];
      walk(1, 63 ^ (1 << i), 1 << a.p[i], a.mask, u, w);
    }
  }
};
void solve(string file) {
  ifstream f(file);
  assert(f);
  Column c;
  Search q;
  int n = 0, t;
  string s;
  while (f >> t >> s) {
    assert(s.size() == 90);
    for (int d : J) {
      Seed v;
      v.r = load(s, d);
      DS u;
      u.clear();
      for (int p : v.r)
        u.add(p);
      if (!u.legal() || v.allFull(u))
        continue;
      seen++;
      assert(v.insert(u) == 0);
      c.start(u, v);
      q.start(v);
      cout << n << " " << d << " classes " << u.size << " strips " << c.ways[6]
           << " packs " << countgrid << " found " << solutions << " trials "
           << trial << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
    }
    n++;
  }
  assert(n == 4260);
  cout << "viable " << seen << " column";
  for (auto n : c.ways)
    cout << " " << n;
  cout << " tests " << c.tests << endl;
  cout << "collections";
  for (auto n : nodes)
    cout << " " << n;
  cout << " grids";
  for (auto n : cnt)
    cout << " " << n;
  cout << " trials " << trial << " failures " << fail << " grids " << countgrid
       << " solutions " << solutions << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}

void controls(string file) {
  int n = 0;
  Seed s;
  DS u;
  u.clear();
  for (int x : I) {
    int v = 6 - x;
    P p{};
    for (int y : I)
      p[y] = y == x ? v - 1 : (y + 1 + v) % 7 - 1;
    s.r[x] = num.at({p, x});
    u.add(s.r[x]);
  }
  assert(u.legal());
  for (int i : s.r)
    assert(!u.full(i));
  assert(s.insert(u) == 0);
  Column c;
  c.start(u, s);
  for (int i : I) {
    bool yes = false;
    for (auto &w : s.options[i])
      yes |= w.sel == s.r;
    assert(yes);
  }
  ifstream f(file);
  assert(f);
  string b, z;
  while (f >> z)
    b = z;
  assert(b.size() == 720);
  Four perm{0, 1, 2, 3};
  do {
    P p[6][6];
    for (auto &row : p)
      for (auto &x : row)
        x.fill(6);
    for (int j = 0; j < 720; j += 4) {
      int x = b[j + perm[0]] - '0', y = b[j + perm[1]] - '0';
      int i = b[j + perm[2]] - '0', k = b[j + perm[3]] - '0';
      assert(p[i][k][x] == 6);
      p[i][k][x] = y;
    }
    int id[6][6];
    for (int i : I)
      for (int k : I) {
        int x = 0, t = 15;
        while (x < 6 && p[i][k][x] != 6)
          x++;
        assert(x < 6);
        for (int y : p[i][k])
          if (y != 6)
            t -= y;
        p[i][k][x] = t;
        id[i][k] = num.at({p[i][k], x});
      }
    for (int i : I) {
      Strip v[6];
      Seed a;
      Search q;
      q.seed = &a;
      q.order = I;
      U combined = 0;
      for (int k : I) {
        int l = id[i][k], x = acts[l].miss;
        a.r[x] = l;
        auto &w = v[x];
        q.choice[x] = &w;
        w.missing = (U(1) << 36) - 1;
        for (int j : I) {
          int h = id[j][k];
          auto &g = acts[h];
          w.sel[g.miss] = h;
          assert(!(g.mask & ~w.missing));
          w.missing ^= g.mask;
        }
        assert(!(w.missing & combined));
        combined |= w.missing;
      }
      assert(combined + 1 == U(1) << 36);
      for (int x : I)
        for (int y : I)
          if (x != y)
            assert(q.pairable(x, v[x], y, v[y]));
      for (int x : I) {
        rotate(q.order.begin(), q.order.begin() + 1, q.order.end());
        assert(q.align());
        n++;
      }
    }
  } while (next_permutation(perm.begin(), perm.end()));
  cout << "translation columns " << c.ways[6] << " alignments " << n
       << " recovered " << solutions << endl;
  assert(n == 864 && solutions == 864);
}
} // namespace Deck
int main(int argc, char **argv) {
  assert(argc == 2 || argc == 3);
  Deck::prep();
  if (argc == 2) {
    Deck::solve(argv[1]);
    if (Deck::solutions)
      return 2;
  } else {
    assert(string(argv[1]) == "control");
    Deck::controls(argv[2]);
  }
}
