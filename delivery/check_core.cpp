// Exact integer check for a 648-row subarray in the ternary sum plane.
#ifdef NDEBUG
#error Keep assertions enabled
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
namespace Stars {
using U = uint32_t;
using LL = long long;
using Five = array<int, 5>;
constexpr Five I = {0, 1, 2, 3, 4};
int wt(U x) { return __builtin_popcount(x); }
int fi(U x) { return __builtin_ctz(x); }
int take(U &x) {
  int t = fi(x);
  x &= x - 1;
  return t;
}
U one(int v) { return U(1) << v; }
int b(int x) { return 1 << x; }
U move1(U v, int i) {
  constexpr U mask[] = {0x55555555u, 0x33333333u, 0x0f0f0f0fu, 0x00ff00ffu,
                        0x0000ffffu};
  return (v & mask[i]) << b(i) | (v & ~mask[i]) >> b(i);
}
U project(U v, int i) { return v | move1(v, i); }
U expand(U m) {
  U u = m;
  for (int i : I)
    u |= move1(m, i);
  return u;
}
int rmax(U v) {
  if (!v)
    return 0;
  int j = take(v);
  U m = 0;
  for (int i : I)
    m |= one(j ^ b(i));
  if (!(v & m))
    return 1 + rmax(v);
  return max(rmax(v), 1 + rmax(v & ~m));
}
struct Op {
  Five p;
  int d;
  int tab[32];
  void init(Five a, int g) {
    p = a;
    d = g;
    for (int x = 0; x < 32; x++) {
      int t = d;
      for (int i : I)
        if (x & b(i))
          t ^= b(p[i]);
      tab[x] = t;
    }
  }
  U apply(U x) const {
    U v = 0;
    for (; x; x &= x - 1)
      v |= one(tab[fi(x)]);
    return v;
  }
};
vector<Op> ops;
struct A {
  int i, id, t;
  U m;
  int c[32], f[5];
  vector<U> blocks;
};
map<U, int> blocks;
map<U, int> idx[5];
vector<A> av[5];
map<U, int> typeID;
int nr;
struct R {
  array<U, 4> v;
};
using Tri = array<int, 4>;
Tri negsum(Tri a, Tri d) {
  for (int i = 0; i < 4; i++)
    a[i] = -a[i] - d[i];
  return a;
}
map<Tri, int> ix;
vector<Tri> vtr;
int omit[40][40];
int ptype[40];

constexpr int templates[7][8] = {
    {0, 3, 5, 6, 24, 27, 29, 30},  {0, 3, 5, 6, 25, 26, 28, 31},
    {0, 3, 5, 9, 22, 26, 28, 31},  {0, 3, 5, 10, 20, 27, 29, 30},
    {0, 3, 5, 10, 22, 25, 28, 31}, {0, 3, 5, 14, 22, 24, 27, 29},
    {0, 3, 12, 15, 21, 22, 25, 26}};
U rep[7];
int zeroCases = 0;
void checkAll(int n, U possible, U used) {
  if (n == 8) {
    for (int i : I) {
      int a = 0;
      for (U v = used; v; v &= v - 1)
        a += !!(fi(v) & b(i));
      if (a != 4)
        return;
    }
    assert(blocks.count(used));
    zeroCases++;
    return;
  }
  for (; possible;) {
    int j = take(possible);
    U t = possible;
    for (int i : I)
      t &= ~one(j ^ b(i));
    checkAll(n + 1, t, used | one(j));
  }
}

void init() {
  Five t = I;
  do {
    for (int m = 0; m < 32; m++) {
      Op h;
      h.init(t, m);
      ops.push_back(h);
    }
  } while (next_permutation(t.begin(), t.end()));
  for (int k = 0; k < 7; k++) {
    U v = 0;
    for (int j : templates[k])
      v |= one(j);
    rep[k] = v;
    for (auto &h : ops) {
      U u = h.apply(v);
      blocks[u] = k;
    }
  }
  assert(blocks.size() == 1100);
  checkAll(1, ~expand(one(0)), one(0));
  assert(zeroCases == 275);
  for (auto &r : blocks)
    for (int i : I) {
      U a = project(r.first, i);
      idx[i].emplace(a, -1);
    }
  for (int i : I) {
    for (auto &v : idx[i]) {
      U u = v.first;
      A x{};
      x.i = i;
      x.m = u;
      x.id = v.second = av[i].size();
      U mn = ~0u;
      for (auto &h : ops)
        if (h.p[i] == 4 && h.d < 16)
          mn = min(mn, h.apply(u));
      x.t = typeID.emplace(mn, typeID.size()).first->second;
      for (int j = 0; j < 32; j++) {
        int w = 16;
        for (U q = u; q; q &= q - 1)
          if (wt(fi(q) & j) % 2)
            w -= 2;
        assert(w % 8 == 0);
        x.c[j] = w / 8;
      }
      for (int j : I)
        if (j != i) {
          int a = 31 ^ b(i) ^ b(j);
          Tri q;
          int h = 0;
          for (int l : I)
            if (a & b(l))
              q[h++] = x.c[a ^ b(l)];
          q[3] = x.c[a];
          assert(h == 3);
          auto e = ix.emplace(q, ix.size());
          x.f[j] = e.first->second;
          if (e.second)
            vtr.push_back(q);
        }
      av[i].push_back(x);
    }
    for (auto &r : blocks)
      av[i][idx[i].at(project(r.first, i))].blocks.push_back(r.first);
  }
  nr = av[0].size();
  assert(nr <= 256);
  assert(ix.size() <= 40);
  for (int i : I)
    assert(int(av[i].size()) == nr);
  for (auto &x : ix) {
    int z = 0;
    for (int l = 0; l < 3; l++)
      z += abs(x.first[l]);
    ptype[x.second] = 10 * z + abs(x.first[3]);
    for (auto &y : ix) {
      auto it = ix.find(negsum(x.first, y.first));
      omit[x.second][y.second] = it == ix.end() ? -1 : it->second;
    }
  }
  cout << "blocks " << blocks.size() << " options " << nr << " types "
       << typeID.size() << " signatures " << ix.size() << endl;
  for (auto &t : typeID) {
    auto &a = av[4][idx[4].at(t.first)];
    int u[7] = {}, k = 0;
    for (auto &v : av[4])
      k += v.t == a.t;
    for (U x : a.blocks)
      u[blocks.at(x)]++;
    cout << "orbit " << a.t << " " << k << " " << a.m << " :";
    for (int i : u)
      cout << " " << i;
    cout << endl;
  }
}
} // namespace Stars

namespace Stars {
struct Bits {
  U val[8];
  void add(int i) { val[i / 32] |= one(i % 32); }
  Bits &operator&=(const Bits &y) {
    for (int i = 0; i < 8; i++)
      val[i] &= y.val[i];
    return *this;
  }
};

Bits mate[5][256][5];
Bits triple[5][32][5];

extern int tr[3840][5][256];
using Id = array<unsigned char, 5>;
using Orbit = vector<int>;
LL visited[6]{}, raw[6]{}, report[40]{}, countS = 0;

Id choice{};
void lookup() {
  for (int i : I) {
    for (auto &v : av[i]) {
      for (int j : I)
        if (i != j)
          for (auto &t : av[j])
            if (omit[v.f[j]][t.f[i]] >= 0)
              mate[i][v.id][j].add(t.id);
      for (int p = 0; p < 32; p++)
        if (wt(p) == 2 && !(b(i) & p))
          triple[i][p][2 + v.c[p]].add(v.id);
    }
  }
}
vector<Id> stars;
void accept(U z) {
  int c = rmax(z);
  assert(c <= 4);
  report[c]++;
  stars.push_back(choice);
}
struct Group {
  int num;
  int code[3840];
};
Group grp[6];
int invv[3840][5];

void walk(int k, U z) {
  visited[k]++;
  if (k == 5) {
    accept(z);
    return;
  }
  Bits v;
  for (int i = 0; i < 8; i++)
    v.val[i] = ~0u;
  for (int i = 0; i < k; i++)
    v &= mate[i][choice[i]][k];
  for (int i = 0; i < k; i++)
    for (int j = 0; j < i; j++) {
      int p = 31 ^ b(k) ^ b(i) ^ b(j);
      int d = 2 - av[i][choice[i]].c[p] - av[j][choice[j]].c[p];
      if (d < 0 || d > 4)
        return;
      v &= triple[k][p][d];
    }
  for (int w = 0; w < 8; w++)
    for (U t = v.val[w]; t; t &= t - 1) {
      int h = w * 32 + fi(t);
      if (h >= nr)
        continue;
      raw[k]++;
      choice[k] = h;
      auto &from = grp[k];
      auto &to = grp[k + 1];
      to.num = 0;
      bool ok = true;
      for (int l = 0; l < from.num; l++) {
        int r = from.code[l];
        int i = invv[r][k];
        if (i > k) {
          // Cannot compare at this position before source i is set.
          to.code[to.num++] = r;
          continue;
        }
        bool keep = true;
        for (int j = 0; j <= k; j++) {
          int a = invv[r][j];
          if (a > k)
            break;
          int g = tr[r][a][choice[a]];
          if (g < choice[j]) {
            ok = false;
            break;
          }
          if (g > choice[j]) {
            keep = false;
            break;
          }
        }
        if (!ok)
          break;
        if (keep)
          to.code[to.num++] = r;
      }
      if (!ok)
        continue;
      walk(k + 1, z & ~av[k][h].m);
    }
}
} // namespace Stars

namespace Stars {

using Id = array<unsigned char, 5>;
using Key = array<int, 6>; // type; four projections in normalized order; extra
                           // 16-bit set
struct Trans {
  int i, r;
};
vector<int> maps[5][256];
int tr[3840][5][256];
int fixid[9];
vector<int> stab[9];
void setup() {
  for (int i : I)
    for (auto &a : av[i]) {
      int r = 0;
      for (auto &h : ops) {
        int b = tr[r][i][a.id] = idx[h.p[i]].at(h.apply(a.m));
        if (h.p[i] == 4 && h.d < 16 && typeID.count(av[4][b].m)) {
          maps[i][a.id].push_back(r);
          fixid[a.t] = b;
          if (i == 4 && a.id == b)
            stab[a.t].push_back(r);
        }
        r++;
      }
    }
}
using State = array<int, 7>;
struct Table {
  map<Key, int> id;
  vector<Key> keys;
  vector<State> rows;

  int index(const Key &q) {
    auto it = id.emplace(q, keys.size());
    if (it.second)
      keys.push_back(q);
    return it.first->second;
  }
} central, satellite;
int idC[7][65536];
void build_center() {

  for (int k = 0; k < 7; k++) {

    U u = rep[k];
    U v = ~expand(u);
    vector<int> keep;
    for (int j = 0; j < int(ops.size()); j++)
      if (ops[j].apply(u) == u)
        keep.push_back(j);
    int c0 = central.rows.size();
    for (U z = v;; z = (z - 1) & v) {
      bool ok = true;
      for (int i : I)
        if (move1(z, i) & z)
          ok = false;
      if (ok)
        for (int h : keep)
          if (ops[h].apply(z) < z)
            ok = false;
      if (ok) {
        State line;
        line[0] = k;
        line[1] = wt(z);
        for (int i : I) {
          int j = idx[i].at(project(u, i));
          A &a = av[i][j];
          int m = 65536;
          for (int h : maps[i][j])
            m = min(m, int(ops[h].apply(project(z, i)) & 65535));
          line[i + 2] = central.index({a.t, 0, 0, 0, 0, m});
        }
        central.rows.push_back(line);
      }
      if (!z)
        break;
    }
    cout << "center kind " << k << " count " << central.rows.size() - c0
         << endl;
  }
  for (auto &a : idC)
    fill_n(a, 65536, -1);
  for (auto &e : central.id) {
    auto &a = e.first;
    for (int h : stab[a[0]])
      idC[a[0]][ops[h].apply(a[5]) & 65535] = e.second;
  }
}

Key convert(int i, const Id &ix, U v, int r) {
  auto &h = ops[r];
  Key g;
  assert(h.p[i] == 4);
  g[0] = av[i][ix[i]].t;
  for (int j : I)
    if (j != i) {
      int u = tr[r][j][ix[j]];
      g[1 + h.p[j]] = av[h.p[j]][u].f[4];
    }
  g[5] = h.apply(project(v, i)) & 65535;

  return g;
}
Key shift(Key k, int r) {
  auto &h = ops[r];
  assert(h.p[4] == 4 && h.d < 16);
  Key g{};
  g[0] = k[0];
  g[5] = h.apply(k[5]);
  for (int j = 0; j < 4; j++) {
    auto q = vtr[k[j + 1]];
    Tri v;
    int pos[4] = {};
    int n = 0;
    for (int l = 0; l < 4; l++)
      if (l != h.p[j])
        pos[l] = n++;
    n = 0;
    for (int l = 0; l < 4; l++)
      if (l != j) {
        int s = wt(h.d & (15 ^ b(h.p[j]) ^ b(h.p[l]))) % 2 ? -1 : 1;
        v[pos[h.p[l]]] = q[n++] * s;
      }
    v[3] = q[3] * (wt(h.d & (15 ^ b(h.p[j]))) % 2 ? -1 : 1);
    g[1 + h.p[j]] = ix.at(v);
  }
  return g;
}
void build_satellite() {

  int c = 0;
  for (const auto &ix : stars) {
    U m = ~0u;
    for (int i : I)
      m &= ~av[i][ix[i]].m;
    for (U sub = m;; sub = (sub - 1) & m) {
      bool ok = true;
      for (int i : I)
        if (move1(sub, i) & sub)
          ok = false;
      if (ok) {
        State t;
        t[0] = c;
        t[1] = wt(sub);
        for (int i : I) {
          auto &u = maps[i][ix[i]];
          assert(!u.empty());
          auto a = convert(i, ix, sub, u[0]);
          Key g = a;
          for (int r : u)
            g = min(g, convert(i, ix, sub, r));
          {
            Key z = a;
            for (int r : stab[a[0]])
              z = min(z, shift(a, r));
            assert(z == g);
          }
          t[i + 2] = satellite.index(g);
        }
        satellite.rows.push_back(t);
      }
      if (!sub)
        break;
    }
    c++;
  }
  assert(c == 4630);
}
using Rule = array<int, 3>;
set<Rule> conn;
bool okhole[65536];
void pairup() {
  for (U m = 0; m < 65536; m++) {
    okhole[m] = true;
    for (int j = 0; j < 4; j++)
      if (m & move1(m, j))
        okhole[m] = false;
  }
  map<Key, vector<pair<int, int>>> inv;
  for (auto &e : satellite.id) {
    auto &u = e.first;
    set<Key> seen;
    for (int r : stab[u[0]]) {
      Key v = shift(u, r);
      if (!seen.insert(v).second)
        continue;
      int h = v[5];
      v[5] = 0;
      inv[v].emplace_back(e.second, h);
    }
  }
  cout << "groups " << inv.size() << " signatures " << satellite.id.size()
       << endl;
  for (auto &e : satellite.id) {
    Key u = e.first;
    int t = u[0], a = u[5];
    u[5] = 0;
    auto &base = av[4][fixid[t]];
    for (int j = 0; j < 4; j++) {
      int q = omit[u[j + 1]][base.f[j]];
      assert(q >= 0);
      u[j + 1] = q;
    }
    auto it = inv.find(u);
    if (it == inv.end())
      continue;
    for (auto &q : it->second) {
      if (q.first < e.second)
        continue;
      int b = q.second;
      if (a & b)
        continue;
      U left = (~base.m & 65535) ^ (a | b);
      for (U v = left;; v = (v - 1) & left) {
        int c = idC[t][v];
        if (c >= 0 && okhole[left ^ v])
          conn.insert({c, e.second, q.first});
        if (!v)
          break;
      }
    }
  }
}
using Z = long long;
int code(int i, int j, int k) {
  if (j > k)
    swap(j, k);
  return 100 * i + 10 * j + k;
}
bool possible[900]{};
Z label[900]{};
int ca[256]{}, sa[1000]{};
Z readz(istream &f) {
  Z x;
  assert(bool(f >> x));
  assert(-1000000 < x && x < 1000000);
  return x;
}
void check(string path) {
  ifstream file(path);
  assert(file);
  Z scale = readz(file), c0 = readz(file), c1 = readz(file),
    offset = readz(file);
  assert(scale > 0);
  int nc = readz(file), ns = readz(file), ng = readz(file);
  assert(nc == (int)central.keys.size() && nc <= 256);
  assert(ns == (int)satellite.keys.size() && ns <= 1000);
  vector<Z> cost[2];
  for (int i = 0; i < 2; i++) {
    auto &tab = i ? satellite : central;
    int n = tab.keys.size();
    vector<bool> seen(n);
    cost[i].resize(n);
    for (int j = 0; j < n; j++) {
      Key k;
      for (int &x : k)
        x = readz(file);
      auto it = tab.id.find(k);
      assert(it != tab.id.end());
      int id = it->second;
      assert(!seen[id]);
      seen[id] = true;
      cost[i][id] = readz(file);
    }
    for (auto &r : tab.rows) {
      Z l = (i ? c1 : c0) + r[1] * offset;
      Z p = 3 * r[1] - 16;
      for (int t = 2; t < 7; t++) {
        int j = r[t];
        l += cost[i][j];
        assert(wt(tab.keys[j][5]) == r[1]);
        (i ? sa : ca)[j] = r[1];
      }
      assert(l <= scale * (i ? -18 * r[1] * r[1] : p * p));
    }
  }
  for (int i = 0; i < ng; i++) {
    int j = readz(file);
    assert(0 <= j && j < 900 && !possible[j]);
    possible[j] = true;
    label[j] = readz(file);
  }
  string extra;
  assert(!(file >> extra));
  set<int> checked;
  for (auto &r : conn) {
    int i = r[0], j = r[1], k = r[2];
    int z = code(ca[i], sa[j], sa[k]);
    assert(possible[z]);
    assert(cost[0][i] + cost[1][j] + cost[1][k] >= 4 * label[z]);
    checked.insert(z);
  }
  assert((int)checked.size() == ng);
  set<array<int, 6>> patterns;
  // Sorted diagonal, then all six off-diagonal entries in row order.
  for (int i = 0; i <= 8; i++)
    for (int j = i; j <= 8; j++)
      for (int k = j; k <= 8 && i + j + k <= 16; k++)
        for (int a = 0; a <= 4; a++)
          for (int b = 0; b <= 4; b++)
            if (possible[code(i, a, b)])
              for (int d = 0; d <= 4; d++)
                for (int e = 0; e <= 4; e++)
                  if (possible[code(j, d, e)])
                    for (int g = 0; g <= 4; g++) {
                      int h = 16 - i - j - k - a - b - d - e - g;
                      if (h < 0 || h > 4)
                        continue;
                      array<int, 6> t = {code(i, a, b), code(j, d, e),
                                         code(k, g, h), code(i, d, g),
                                         code(j, a, h), code(k, b, e)};
                      bool ok = true;
                      Z sum = 0;
                      for (int u : t) {
                        if (!possible[u])
                          ok = false;
                        sum += label[u];
                      }
                      if (!ok)
                        continue;
                      assert(sum >= 0);
                      sort(t.begin(), t.end());
                      patterns.insert(t);
                    }
  Z total = 81 * c0 + 162 * c1 + 432 * offset;
  assert(total > 0);
  cout << "local rows " << central.rows.size() << " " << satellite.rows.size()
       << " labels " << nc << " " << ns << endl;
  cout << "couplings " << conn.size() << " profiles " << ng << " grids "
       << patterns.size() << endl;
  cout << "scale " << scale << " lower bound " << total << endl;
}
} // namespace Stars
int main(int argc, char **argv) {
  using namespace Stars;
  assert(argc == 2);
  init();
  setup();
  lookup();
  for (int r = 0; r < int(ops.size()); r++) {
    grp[0].code[grp[0].num++] = r;
    for (int i : I)
      invv[r][ops[r].p[i]] = i;
  }
  walk(0, ~0u);
  cout << "neighborhoods " << stars.size() << " by capacity";
  for (int i = 0; i <= 4; i++)
    cout << " " << report[i];
  cout << endl;
  build_center();
  build_satellite();
  pairup();
  check(argv[1]);
}
