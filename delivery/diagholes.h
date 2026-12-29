#ifdef NDEBUG
#error Keep assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
namespace Cycles {
using LL = long long;
using U = uint64_t;
using W = array<int, 4>;
using V = array<int, 3>;
using L = array<int, 6>;
using Sq = array<unsigned char, 12>;
using List = array<int, 648>;
constexpr W I{0, 1, 2, 3};
constexpr V J{0, 1, 2};
constexpr L F{0, 1, 2, 3, 4, 5};
int shift(int a, int n) { return (a < 3 ? 0 : 3) + (a + n) % 3; }
int idx(int a, int b, int c) { return 36 * a + 6 * b + c; }
U key(Sq h) {
  U v = 0;
  for (int x : h)
    v = (v << 3) | x;
  return v;
}
unordered_map<U, int> which;
vector<Sq> squares;
vector<L> cg;
V slots[4];
int get(const Sq &h, int a, int b) {
  int d = 3 - a % 3;
  return shift(h[6 * (a / 3) + shift(b, d)], a % 3);
}
int occ[2][6];
Sq h;
void latin(int i) {
  if (i == 12) {
    for (int x : F) {
      int k = 0, l = 0;
      for (int y : F)
        k |= 1 << get(h, x, y), l |= 1 << get(h, y, x);
      assert(k == 63 && l == 63);
    }
    assert(!which.count(key(h)));
    which[key(h)] = squares.size();
    squares.push_back(h);
    return;
  }
  int a = i < 6 ? 0 : 3, b = i % 6;
  for (int z : F)
    if (!(occ[0][a] >> z & 1) && !(occ[1][b] >> z & 1)) {
      h[i] = z;
      for (int k : J)
        occ[0][a + k] ^= 1 << shift(z, k),
            occ[1][shift(b, k)] ^= 1 << shift(z, k);
      latin(i + 1);
      for (int k : J)
        occ[0][a + k] ^= 1 << shift(z, k),
            occ[1][shift(b, k)] ^= 1 << shift(z, k);
    }
}
struct Order {
  W p = I;
  L f[4] = {F, F, F, F};
  int act(int t, int w) const {
    Sq v{};
    const auto &a = squares[w];
    int u = p[t];
    for (int j = 0; j < 12; j++) {
      W x{};
      x[slots[u][0]] = 3 * (j / 6);
      x[slots[u][1]] = j % 6;
      x[slots[u][2]] = a[j];
      auto label = [&](int i) {
        int b = slots[t][i];
        return f[b][x[p[b]]];
      };
      int e = label(0), k = 3 - e % 3;
      v[(e / 3) * 6 + shift(label(1), k)] = shift(label(2), k);
    }
    return which.at(key(v));
  }
};
int parent[648], back[648];
vector<int> reps;
vector<Order> lift;
vector<int> weight;
struct Root {
  int a, b, id, wt;
  vector<Order> fix;
};
vector<Root> roots;
int pairtype[648][648];
struct Reorder {
  W p;
  List t[2];
};
vector<Reorder> orders;
void pairs() {
  latin(0);
  assert(squares.size() == 648);
  for (int i : I) {
    int k = 0;
    for (int j : I)
      if (j != i)
        slots[i][k++] = j;
  }
  for (int e : {1, 2})
    for (int x : F)
      for (int y : F)
        if (x / 3 != y / 3)
          cg.push_back({x, shift(x, e), shift(x, 2 * e), y, shift(y, e),
                        shift(y, 2 * e)});
  assert(cg.size() == 36 && cg[0] == F);
  fill(parent, parent + 648, -1);
  for (int u = 0; u < 648; u++)
    if (parent[u] < 0) {
      int id = reps.size();
      reps.push_back(u);
      weight.push_back(0);
      vector<Order> stabilizer;
      for (int j : {0, 1})
        for (int e : {0, 18})
          for (int x = 0; x < 18; x++)
            for (int y = 0; y < 18; y++)
              for (int z = 0; z < 18; z++) {
                Order g;
                g.f[1] = cg[e + x];
                g.f[2] = cg[e + y];
                g.f[3] = cg[e + z];
                if (j)
                  swap(g.p[2], g.p[3]);
                int r = g.act(0, u);
                if (r == u)
                  for (int a = e; a < e + 18; a++) {
                    g.f[0] = cg[a];
                    stabilizer.push_back(g);
                  }
                if (parent[r] < 0 && !j && !e) {
                  parent[r] = id;
                  weight[id]++;
                  Order b;
                  for (int i : I)
                    for (int k : F)
                      b.f[i][g.f[i][k]] = k;
                  // Coordinate 0 is absent from the first square, and can be
                  // fixed.
                  b.f[0] = F;
                  assert(b.act(0, r) == u);
                  back[r] = lift.size();
                  lift.push_back(b);
                }
              }
      assert(stabilizer.size() * weight[id] == 4LL * 18 * 18 * 18 * 18);
      List who;
      who.fill(-1);
      int before = roots.size();
      for (int x = 0; x < 648; x++)
        if (who[x] < 0) {
          Root r{u, x, (int)roots.size(), 0, {}};
          for (const Order &b : stabilizer) {
            int y = b.act(1, x);
            if (y == x)
              r.fix.push_back(b);
            if (who[y] < 0) {
              who[y] = r.id;
              r.wt++;
            }
            assert(who[y] == r.id);
          }
          assert(r.wt * r.fix.size() == stabilizer.size());
          r.wt *= weight[id];
          roots.push_back(move(r));
        }
      for (int i = 0; i < 648; i++)
        if (parent[i] == id)
          for (int x = 0; x < 648; x++)
            pairtype[i][x] = who[lift[back[i]].act(1, x)];
      cout << "first " << u << " size " << weight[id] << " stabilizer "
           << stabilizer.size() << " pair classes "
           << int(roots.size()) - before << endl;
    }
  assert(lift.size() == 648);
  for (int i : I)
    for (int j : I)
      if (i != j) {
        Order a;
        a.p[0] = i;
        a.p[1] = j;
        int k = 2;
        for (int l : I)
          if (l != i && l != j)
            a.p[k++] = l;
        Reorder z;
        z.p = a.p;
        for (int t : {0, 1})
          for (int x = 0; x < 648; x++)
            z.t[t][x] = a.act(t, x);
        orders.push_back(move(z));
      }
}
int need(int id, W x) {
  const auto &w = squares[id];
  return get(w, x[0], x[1]) == x[2];
}
int eqmultiplicity(const W &v, int first) {
  int t = 0;
  for (auto &z : orders) {
    int a = pairtype[z.t[0][v[z.p[0]]]][z.t[1][v[z.p[1]]]];
    if (a < first)
      return 0;
    t += a == first;
  }
  assert(t);
  return t;
}
LL total = 0, raw = 0, keep = 0, pre = 0, weighted = 0;
struct Action {
  List z[2];
  bool sw;
  Action(const Order &g) {
    sw = g.p[2] == 3;
    for (int i = 0; i < 648; i++)
      for (int t : {0, 1})
        z[t][i] = g.act(2 + t, i);
  }
};
template <class Check> void orbit(Check &emit) {
  for (const auto &r : roots) {
    vector<Action> stabilizer;
    for (const auto &g : r.fix)
      stabilizer.emplace_back(g);
    vector<int> seen(648 * 648, -1);
    for (int i = 0; i < 648; i++)
      for (int j = 0; j < 648; j++) {
        if (seen[648 * i + j] >= 0)
          continue;
        int m = eqmultiplicity({r.a, r.b, i, j}, r.id);
        int w = 0;
        for (auto &g : stabilizer) {
          int a = g.z[0][g.sw ? j : i], b = g.z[1][g.sw ? i : j];
          int &k = seen[648 * a + b];
          if (k < 0)
            k = 648 * i + j, w++;
          assert(k == 648 * i + j);
        }
        assert(w && r.fix.size() % w == 0);
        raw += LL(r.wt) * w;
        pre++;
        if (!m)
          continue;
        weighted += LL(r.wt) * w * (27720 / m);
        emit(keep, {r.a, r.b, i, j});
        keep++;
      }
  }
  LL exp = 648LL * 648 * 648 * 648;
  cout << "raw " << raw << " preliminary " << pre << " chosen " << keep
       << " scaled " << weighted << endl;
  assert(raw == exp && weighted == exp * 2310);
}
} // namespace Cycles
