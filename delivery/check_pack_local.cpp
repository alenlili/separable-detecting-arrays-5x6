// Local obstruction for balanced 30-point packings.
// U on 4 ordinary axes is cut into six 30-word layers.
// For a fixed choice of four Latin square boundaries, each layer
// is a partial Latin square on the three remaining axes.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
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
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using LL = long long;
using B = unsigned char;
using P = array<int, 6>;
using A = array<int, 4>;
using W = array<int, 3>;
using L = array<B, 36>;
using R = array<B, 30>;
using V = vector<int>;
const P id = {0, 1, 2, 3, 4, 5};
const A axes = {0, 1, 2, 3};
int low(U x) { return __builtin_ctzll(x); }
int key(int i, int j, int k) { return 36 * i + 6 * j + k; }
int number(A x) { return 216 * x[0] + key(x[1], x[2], x[3]); }
int key(W v) { return key(v[0], v[1], v[2]); }
W decode(int m) { return {m / 36, m / 6 % 6, m % 6}; }
P inv(P p) {
  P q;
  for (int i : id)
    q[p[i]] = i;
  return q;
}
P mul(P a, P b) {
  for (int &j : b)
    j = a[j];
  return b;
}
void put(L &f, int x, int y, int z) {
  assert(f[6 * x + y] == 6);
  f[6 * x + y] = z;
}
void check(L f) {
  for (int i : id) {
    int a = 0, b = 0;
    for (int j : id)
      a |= 1 << f[6 * i + j], b |= 1 << f[6 * j + i];
    assert(a == 63 && b == 63);
  }
}
struct Board {
  U a[4] = {};
  void add(int t) { a[t / 64] |= U(1) << (t % 64); }
  bool hit(const Board &b) const {
    return (a[0] & b.a[0]) | (a[1] & b.a[1]) | (a[2] & b.a[2]) |
           (a[3] & b.a[3]);
  }
  Board operator|(const Board &b) const {
    Board t;
    for (int i : axes)
      t.a[i] = a[i] | b.a[i];
    return t;
  }
};
struct Cube {
  Board d[6];
  void add(A x) { d[x[0]].add(number(x) % 216); }
};
vector<L> menu[4];
vector<Cube> forbidden;
struct Auto {
  A p;
  P u;
  V idx[4];
  bool keep(A t) const {
    for (int i : axes) {
      int v = idx[i][t[p[i]]];
      if (v != t[i])
        return v > t[i];
    }
    return true;
  }
  A apply(A x) const {
    A y;
    for (int i : axes)
      y[i] = u[x[p[i]]];
    return y;
  }
};
vector<Auto> aut;
int rankno[4][4];
void findAut() {
  for (int j : axes) {
    for (int i : axes)
      rankno[j][i] = i - (i > j);
    sort(menu[j].begin(), menu[j].end());
    menu[j].erase(unique(menu[j].begin(), menu[j].end()), menu[j].end());
  }
  aut.clear();
  A p = axes;
  do {
    P u = id;
    do {
      Auto g{p, u};
      bool ok = true;
      for (int i : axes) {
        auto &a = menu[p[i]], &b = menu[i];
        if (a.size() != b.size()) {
          ok = false;
          break;
        }
        W q;
        int m = 0;
        for (int j : axes)
          if (i != j)
            q[m++] = rankno[p[i]][p[j]];
        for (auto &s : a) {
          L t;
          t.fill(6);
          for (int x : id)
            for (int y : id) {
              W v = {x, y, s[6 * x + y]};
              put(t, u[v[q[0]]], u[v[q[1]]], u[v[q[2]]]);
            }
          auto h = lower_bound(b.begin(), b.end(), t);
          if (h == b.end() || *h != t) {
            ok = false;
            break;
          }
          g.idx[i].push_back(h - b.begin());
        }
        if (!ok)
          break;
      }
      if (ok)
        aut.push_back(g);
    } while (next_permutation(u.begin() + 1, u.end()));
  } while (next_permutation(p.begin(), p.end()));
  assert(!aut.empty());
}
int packed, pick, px;
void collect(string k, const vector<string> *data, int p, int x) {
  for (auto &a : menu)
    a.clear();
  forbidden.clear();
  pick = p;
  px = x;
  P label[5] = {};
  int z = 0;
  assert(k.size() == 150);
  for (int i = 0; i < 30; i++)
    if (k[5 * i + p] == '0' + x) {
      z++;
      for (int j = 0; j < 5; j++)
        if (j != p) {
          int &v = label[j][k[5 * i + j] - '0'];
          assert(!v);
          v = z;
        }
    }
  assert(z == 5);
  vector<A> bars;
  for (int j = 0; j < 5; j++)
    for (auto &u : data[j]) {
      assert(u.size() == 216);
      L f;
      f.fill(6);
      for (int r = 0; r < 216; r++) {
        W t = decode(r);
        A a = {t[0], t[1], t[2], u[r] - '0'}, b{};
        if (p != j && a[p - (p > j)] != x)
          continue;
        int h = 0;
        for (int i = 0; i < 5; i++)
          if (i != p && i != j)
            b[h++] = label[i][a[i - (i > j)]];
        if (p != j)
          put(f, b[0], b[1], b[2]);
        else
          bars.push_back(b);
      }
      if (p != j) {
        check(f);
        for (int q = 1; q < 6; q++)
          assert(f[7 * q] == q);
        menu[j - (j > p)].push_back(f);
      }
    }
  findAut();
  // The symmetries used here preserve the four local square menus.
  // For safety, enlarge the forbidden-cube menu by all their images.
  assert(bars.size() == 216 * data[p].size());
  for (const auto &g : aut)
    for (size_t r = 0; r < bars.size(); r += 216) {
      Cube h;
      for (int j = 0; j < 216; j++)
        h.add(g.apply(bars[r + j]));
      forbidden.push_back(h);
    }
  cout << "case " << packed << " p " << p << " x " << x << " menu";
  for (auto &a : menu)
    cout << " " << a.size();
  cout << " group " << aut.size() << " bars " << forbidden.size() << endl;
}
// Three perfect matchings are omitted: for one 30-point layer the three
// forbidden pairs have the form y=A(x), z=B(x), z=C(y). Relabel the
// three alphabets to obtain y=x, z=x, z=g(y), up to conjugation of g.
struct Pool {
  P g, row, col;
  vector<R> all;
  R current;
  int size;
  vector<U> ban[216];
  void rec(int a, int k) {
    if (a == 36) {
      assert(k == 30);
      all.push_back(current);
      return;
    }
    int x = a / 6, y = a % 6;
    if (x == y) {
      rec(a + 1, k);
      return;
    }
    for (int v = 63 & ~(row[x] | col[y]); v; v &= v - 1) {
      int b = v & -v;
      current[k] = key(x, y, __builtin_ctz(v));
      row[x] ^= b;
      col[y] ^= b;
      rec(a + 1, k + 1);
      row[x] ^= b;
      col[y] ^= b;
    }
  }
  void build(P v) {
    g = v;
    for (int x : id) {
      row[x] = 1 << x;
      col[x] = 1 << g[x];
    }
    rec(0, 0);
    size = (all.size() + 63) / 64;
    assert(0 < size && size <= 512);
    for (auto &x : ban)
      x.assign(size, 0);
    for (int i = 0; i < int(all.size()); i++)
      for (int t : all[i])
        ban[t][i >> 6] |= U(1) << (i & 63);
  }
};
struct Conj {
  P f;
  Pool *pool;
};
Pool group[11];
map<P, Conj> which;
void make() {
  P p = id;
  int n = 0;
  do {
    if (which.count(p))
      continue;
    auto &q = group[n++];
    q.build(p);
    P r = id;
    do {
      which[mul(r, mul(p, inv(r)))] = {r, &q};
    } while (next_permutation(r.begin(), r.end()));
  } while (next_permutation(p.begin(), p.end()));
  assert(n == 11 && which.size() == 720);
}
struct Convert {
  Pool *pool;
  int back[216], forward[216];
  void set(P a, P b, P c) {
    auto &v = which.at(mul(inv(b), mul(c, a)));
    P u = v.f, w = mul(a, u), z = mul(b, u);
    pool = v.pool;
    assert(mul(c, w) == mul(z, pool->g));
    for (int i : id)
      for (int j : id)
        for (int k : id) {
          int h = key(i, j, k), g = key(u[i], w[j], z[k]);
          back[g] = h;
          forward[h] = g;
        }
  }
  void list(const L &h, vector<Board> &out) const {
    int n = pool->size;
    U bad[512];
    const U *mask[36];
    for (int a = 0; a < 36; a++)
      mask[a] = pool->ban[back[6 * a + h[a]]].data();
    for (int i = 0; i < n; i++)
      bad[i] = mask[0][i] | mask[1][i] | mask[2][i] | mask[3][i];
    for (int t = 4; t < 36; t += 4) {
      const U *a = mask[t], *b = mask[t + 1], *c = mask[t + 2],
              *d = mask[t + 3];
      for (int i = 0; i < n; i++)
        bad[i] |= a[i] | b[i] | c[i] | d[i];
    }
    bad[n - 1] |= ~U(0) << ((pool->all.size() - 1) % 64) << 1;
    out.clear();
    for (int i = 0; i < n; i++)
      for (U v = ~bad[i]; v; v &= v - 1) {
        Board b;
        for (int w : pool->all[64 * i + low(v)])
          b.add(forward[w]);
        out.push_back(b);
      }
  }
};
P readRow(const L &s, int i) {
  P p;
  for (int a : id)
    p[a] = s[6 * i + a];
  return p;
}
A fields;
P order, sel;
Convert cv[6];
V options[7][6];
vector<Board> rows[6];
LL tot, canon, layers, vis[7], hit, survive[2], maxSize, entries;
bool live;
ofstream out;
void emit() {
  hit++;
  live = true;
  for (int j = 0; j < int(forbidden.size()); j++) {
    const auto &c = forbidden[j];
    bool ok = true;
    for (int i : id)
      if (c.d[i].hit(rows[i][sel[i]])) {
        ok = false;
        break;
      }
    if (ok) {
      survive[1]++;
      out << packed << " " << pick << " " << px;
      for (int x : fields)
        out << " " << x;
      out << " " << j;
      for (int i : id) {
        int n = 0;
        for (int g : axes)
          for (U v = rows[i][sel[i]].a[g]; v; v &= v - 1) {
            int w = 64 * g + low(v);
            assert(w < 216);
            out << " " << 216 * i + w;
            n++;
          }
        assert(n == 30);
      }
      out << endl;
      return;
    }
  }
}
void dfs(int d) {
  vis[d]++;
  if (d == 6) {
    emit();
    return;
  }
  int best = d;
  for (int i = d + 1; i < 6; i++)
    if (options[d][order[i]].size() < options[d][order[best]].size())
      best = i;
  swap(order[d], order[best]);
  int k = order[d];
  for (int x : options[d][k]) {
    const auto &b = rows[k][x];
    sel[k] = x;
    int j = d + 1;
    for (; j < 6; j++) {
      int q = order[j];
      auto &a = options[d][q], &c = options[d + 1][q];
      c.clear();
      for (int m : a)
        if (!b.hit(rows[q][m]))
          c.push_back(m);
      if (c.empty())
        break;
    }
    if (j == 6)
      dfs(d + 1);
  }
  swap(order[d], order[best]);
}
void stats() {
  cout << "seen " << tot << " canonical " << canon << " layers " << layers
       << " rows " << entries << " max " << maxSize << " visits";
  for (LL x : vis)
    cout << " " << x;
  cout << " fill " << hit << " active " << survive[0] << " disjoint "
       << survive[1] << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
void solve() {
  tot = canon = layers = hit = entries = maxSize = survive[0] = survive[1] = 0;
  fill(vis, vis + 7, 0LL);
  for (int a = 0; a < int(menu[1].size()); a++) {
    for (int b = 0; b < int(menu[2].size()); b++)
      for (int c = 0; c < int(menu[3].size()); c++) {
        for (int q : id)
          cv[q].set(readRow(menu[3][c], q), readRow(menu[2][b], q),
                    readRow(menu[1][a], q));
        for (int h = 0; h < int(menu[0].size()); h++) {
          fields = {h, a, b, c};
          tot++;
          bool ok = true;
          for (auto &g : aut)
            if (!g.keep(fields)) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
          canon++;
          for (int q : id) {
            cv[q].list(menu[0][h], rows[q]);
            layers++;
            if (rows[q].empty()) {
              ok = false;
              break;
            }
            auto &v = options[0][q];
            v.clear();
            for (int i = 0; i < int(rows[q].size()); i++)
              v.push_back(i);
            entries += v.size();
            maxSize = max(maxSize, LL(v.size()));
          }
          if (!ok)
            continue;
          order = id;
          live = false;
          dfs(0);
          if (live)
            survive[0]++;
        }
      }
    if (!(a % 8))
      stats();
  }
  stats();
}
int main(int argc, char **argv) {
  assert(argc >= 3);
  ifstream in(argv[1]);
  assert(in);
  out.open(argv[2]);
  assert(out);
  make();
  int n;
  string t, k;
  while (in >> n >> t >> k) {
    assert(n == 30);
    packed++;
    vector<string> data[5];
    for (auto &v : data) {
      int m;
      in >> m;
      assert(m > 0);
      v.resize(m);
      for (auto &s : v)
        in >> s;
      assert(in);
    }
    if (argc > 3 && atoi(argv[3]) != packed)
      continue;
    int p = (packed == 1 || packed == 5) ? 0 : 3;
    int x = p ? 1 : 0;
    if (argc > 4)
      p = atoi(argv[4]);
    if (argc > 5)
      x = atoi(argv[5]);
    collect(k, data, p, x);
    solve();
  }
  assert(in.eof());
  return 0;
}

