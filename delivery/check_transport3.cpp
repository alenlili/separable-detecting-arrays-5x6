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
struct Action {
  P p;
  int miss;
  U mask;
};
vector<Action> acts;
map<pair<P, int>, int> num;
void prep() {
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

      num[{p, x}] = acts.size();
      acts.push_back(g);
    }
  } while (next_permutation(p.begin(), p.end()));
}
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
    for (int t : p[k])
      if (t != 6)
        b -= t;
    assert(a < 6 && 0 <= b && b < 6);
    p[k][a] = b;
    r[a] = num.at({p[k], a});
    U z = acts[r[a]].mask;
    assert(!(mask & z));
    mask |= z;
  }
  return r;
}

using L = array<int, 20>;
using U3 = array<int, 3>;
using Sig = pair<L, L>;
U3 tri[20];
int index3[64];
P perm[720];
int target[720][20], spot[720][20][3], odd[720][20];
void base() {
  int k = 0;
  for (int i : I)
    for (int j : I)
      if (i < j)
        for (int l : I)
          if (j < l) {
            index3[(1 << i) | (1 << j) | (1 << l)] = k;
            tri[k++] = {i, j, l};
          }
  assert(k == 20);
  P p = I;
  k = 0;
  do {
    perm[k] = p;
    for (int h = 0; h < 20; h++) {
      int m = 0;
      for (int j : tri[h])
        m |= 1 << p[j];
      int idx = target[k][h] = index3[m];
      for (int j : J) {
        int v = p[tri[h][j]];
        spot[k][h][j] =
            find(tri[idx].begin(), tri[idx].end(), v) - tri[idx].begin();
      }
      odd[k][h] = (spot[k][h][1] + 3 - spot[k][h][0]) % 3 == 2;
    }
    k++;
  } while (next_permutation(p.begin(), p.end()));
}
int weight(int a, int k, int h, int t) {
  if (a == 0)
    return t;
  if (a == 1)
    return odd[k][h] ^ t;
  return spot[k][h][t];
}
L canon(int a, const L &w) {
  L v, b;
  b.fill(3);
  for (int k = 0; k < 720; k++) {
    for (int i = 0; i < 20; i++)
      v[target[k][i]] = weight(a, k, i, w[i]);
    b = min(b, v);
  }
  return b;
}
Sig canonical(int type, L l, L r) {
  l = canon(type, l);
  r = canon(type, r);
  auto a = make_pair(min(l, r), max(l, r));
  if (type < 2) {
    for (auto &i : l)
      i ^= 1;
    for (auto &i : r)
      i ^= 1;
    l = canon(type, l);
    r = canon(type, r);
    a = min(a, make_pair(min(l, r), max(l, r)));
  }
  return a;
}
// Transfer a binary mark, a cyclic orientation, or a distinguished vertex along
// each edge.
struct Constraints {
  int t;
  vector<pair<int, int>> edges[40];
  int val[40];
  bool has;
  int width;
  set<Sig> *out;
  bool impose(int x, int v) {
    if (val[x] >= 0)
      return v == val[x];
    val[x] = v;
    for (auto &e : edges[x]) {
      int y = e.first, id = e.second;
      int k = id >= 0 ? id : (-id - 1);
      int h = x % 20;
      int w;
      if (id >= 0)
        w = weight(t, k, h, v);
      else {
        int i = 0;
        while (i < width && weight(t, k, y, i) != v)
          i++;
        assert(i < width);
        w = i;
      }
      if (!impose(id >= 0 ? 20 + y : y, w))
        return false;
    }
    return true;
  }
  void walk(int start) {
    int i = start;
    while (i < 40 && val[i] != -1)
      i++;
    if (i == 40) {
      bool constant = true;
      for (int k = 1; k < 40; k++)
        if (val[k] != val[0])
          constant = false;
      if (t == 0 && constant)
        return;
      L a, b;
      copy_n(val, 20, a.begin());
      copy_n(val + 20, 20, b.begin());
      out->insert(canonical(t, a, b));
      has = true;
      return;
    }
    int hold[40];
    copy_n(val, 40, hold);
    for (int j = 0; j < width; j++) {
      if (impose(i, j))
        walk(i + 1);
      copy_n(hold, 40, val);
    }
  }
  void solve(const P &seed, int type, set<Sig> &keep) {
    t = type;
    out = &keep;
    has = false;
    for (auto &e : edges)
      e.clear();
    for (int p : seed) {
      int x = acts[p].miss, k = p / 6;
      for (int h = 0; h < 20; h++)
        if (find(tri[h].begin(), tri[h].end(), x) == tri[h].end()) {
          int j = target[k][h];
          edges[h].push_back({j, k});
          edges[20 + j].push_back({h, -k - 1});
        }
    }
    width = t == 2 ? 3 : 2;
    fill_n(val, 40, -1);
    walk(0);
  }
};

// Six compatible matchings indexed by their omitted input form one row.
struct Family {
  vector<int> lists[6];
  vector<P> good;
  P sel;
  LL nodes = 0;
  void walk(int x, int ys, U mask) {
    nodes++;
    if (x == 6) {
      good.push_back(sel);
      return;
    }
    for (int v : lists[x]) {
      const auto &p = acts[v];
      if ((p.mask & mask) || (ys >> p.p[x] & 1))
        continue;
      sel[x] = v;
      walk(x + 1, ys | (1 << p.p[x]), mask | p.mask);
    }
  }
  void init(int type, const Sig &r) {
    for (auto &v : lists)
      v.clear();
    for (int p = 0; p < 4320; p++) {
      auto &v = acts[p];
      bool ok = true;
      int k = p / 6;
      for (int h = 0; h < 20 && ok; h++) {
        if (find(tri[h].begin(), tri[h].end(), v.miss) != tri[h].end())
          continue;
        if (weight(type, k, h, r.first[h]) != r.second[target[k][h]])
          ok = false;
      }
      if (ok)
        lists[v.miss].push_back(p);
    }
    good.clear();
    nodes = 0;
    walk(0, 0, 0);
  }
};

bool preserves(const Sig &s, int type, int id) {
  for (int h = 0; h < 20; h++)
    if (weight(type, id / 6, h, s.first[h]) != s.second[target[id / 6][h]])
      return false;
  return true;
}
struct Part {
  LL packs = 0, visits = 0;
  vector<U> key[6];
  U mask[6];
  bool walk(int i, U used) {
    visits++;
    if (i == 6) {
      packs++;
      return true;
    }
    for (U v : key[i])
      if (!(v & used)) {
        mask[i] = v;
        if (walk(i + 1, v | used))
          return true;
      }
    return false;
  }
  int classify(const Family &a, int t, const Sig &s) {
    set<int> any, full;
    map<U, int> prim, other;
    for (auto &r : a.good) {
      U used = 0;
      bool all = true;
      for (auto id : r) {
        any.insert(id);
        if (preserves(s, t, id))
          full.insert(id);
        else
          all = false;
        used |= acts[id].mask;
      }
      U v = ((U(1) << 36) - 1) ^ used;
      prim[v]++;
      if (!all)
        other[v]++;
    }
    for (auto &g : prim)
      key[__builtin_ctzll(g.first)].push_back(g.first);
    bool ok = walk(0, 0);
    cout << " edges " << any.size() << " partial " << any.size() - full.size()
         << " misses " << prim.size() << " non " << other.size() << " packs "
         << ok << " work " << visits;
    return ok && any.size() > full.size();
  }
};

struct Entry {
  P v;
  U gap;
};
// Choose a top row and a crossing column. The remaining rows have fixed first
// entries.
struct Grid {
  using A = vector<Entry>;
  vector<int> tags;
  vector<P> r;
  vector<U> gap;
  int remap[4320];
  vector<int> thru[4320];
  A choices[4320];
  vector<int> live[7][6];
  int h[6], x;
  P order;
  Entry chosen[6];
  vector<vector<bool>> edge;
  vector<int> aut;
  int t;
  bool found = false, control = false;
  LL tops = 0, columns = 0, calls[7] = {}, checks = 0, rows = 0;
  bool complete(const P &p) const {
    for (int id : p)
      if (!full[id])
        return false;
    return true;
  }
  bool full[4320] = {};
  void prepare(const Family &a, int type, const Sig &s) {
    t = type;
    assert(s.first == s.second);
    for (int i = 0; i < 720; i++)
      if (preserves(s, t, i * 6))
        aut.push_back(i);
    set<int> all;
    for (auto &row : a.good)
      all.insert(row.begin(), row.end());
    for (int i : all) {
      remap[i] = tags.size();
      tags.push_back(i);
      full[i] = preserves(s, t, i);
    }
    edge.resize(tags.size(), vector<bool>(tags.size()));
    r = a.good;
    gap.resize(r.size());
    for (int k = 0; k < (int)r.size(); k++) {
      U z = (U(1) << 36) - 1;
      for (int p : r[k]) {
        thru[p].push_back(k);
        z ^= acts[p].mask;
        for (int j : r[k])
          if (j != p)
            edge[remap[p]][remap[j]] = true;
      }
      gap[k] = z;
    }
  }
  bool minimal(int k) const {
    P p = r[k], q;
    for (int a : aut)
      for (int b : aut) {
        for (int j : I) {
          auto &g = acts[p[j]];
          P s;
          for (int z : I)
            s[perm[a][z]] = perm[b][g.p[z]];
          int y = perm[a][j];
          q[y] = num.at({s, y});
        }
        if (q < p)
          return false;
      }
    return true;
  }
  bool okay(int a, int b) const { return edge[remap[a]][remap[b]]; }
  void gen(A &dst, const P &src, Entry &u, int d, int used) {
    if (d == 6) {
      dst.push_back(u);
      return;
    }
    int y = order[d];
    for (int m = 63 ^ used; m; m &= m - 1) {
      int z = __builtin_ctz(m);
      if (!okay(src[z], chosen[0].v[y]))
        continue;
      u.v[y] = src[z];
      gen(dst, src, u, d + 1, used | (1 << z));
    }
  }
  void walk(int dep, int left) {
    calls[dep]++;
    if (!left) {
      found = true;
      if (control)
        return;
      cout << "GRID";
      for (auto &u : chosen)
        for (auto p : u.v)
          cout << " " << p;
      cout << endl;
      return;
    }
    int i = -1;
    for (int j : I)
      if ((left >> j & 1) &&
          (i < 0 || live[dep][j].size() < live[dep][i].size()))
        i = j;
    left ^= 1 << i;
    for (int a : live[dep][i]) {
      auto &u = choices[h[i]][a];
      bool ok = true;
      for (int j : I)
        if (left >> j & 1) {
          auto &q = live[dep + 1][j];
          q.clear();
          auto &w = choices[h[j]];
          for (int z : live[dep][j]) {
            auto &p = w[z];
            checks++;
            if (p.gap & u.gap)
              continue;
            bool keep = true;
            for (int d = 1; d < 6; d++) {
              int y = order[d];
              if (!okay(p.v[y], u.v[y])) {
                keep = false;
                break;
              }
            }
            if (keep)
              q.push_back(z);
          }
          if (q.empty()) {
            ok = false;
            break;
          }
        }
      if (ok) {
        chosen[dep] = u;
        walk(dep + 1, left);
        if (found)
          return;
      }
    }
  }
  void start(int k) {
    tops++;
    chosen[0] = {r[k], gap[k]};
    x = 0;
    for (int j : I)
      if (thru[r[k][j]].size() < thru[r[k][x]].size())
        x = j;
    order = I;
    swap(order[0], order[x]);
    int a = r[k][x];
    for (int p : tags)
      if (okay(a, p)) {
        auto &w = choices[p];
        w.clear();
        Entry u;
        u.v[x] = p;
        for (int l : thru[p])
          if (!(gap[l] & gap[k])) {
            u.gap = gap[l];
            gen(w, r[l], u, 1, 1 << acts[p].miss);
          }
        rows += w.size();
      }
    for (int l : thru[a]) {
      bool ok = true;
      for (int i : I)
        if (i != x) {
          h[i] = r[l][i];
          auto &w = live[1][i];
          int n = choices[h[i]].size();
          if (!n) {
            ok = false;
            break;
          }
          w.resize(n);
          for (int j = 0; j < n; j++)
            w[j] = j;
        }
      if (ok) {
        columns++;
        walk(1, 63 ^ (1 << x));
        if (found)
          return;
      }
    }
  }
  void search() {
    cout << " aut " << aut.size() << endl;
    for (int k = 0; k < (int)r.size(); k++)
      if (!complete(r[k]) && minimal(k)) {
        start(k);
        if (found)
          return;
        if (tops % 50 == 0)
          show();
      }
  }
  void show() {
    cout << "tops " << tops << " rows " << rows << " columns " << columns
         << " nodes";
    for (auto i : calls)
      cout << " " << i;
    cout << " checks " << checks << " hits " << found << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};

// Independent graph check on every initial row.
int components(const vector<P> &rows) {
  int f[432];
  int count = 240;
  for (int j = 0; j < 432; j++)
    f[j] = j;
  auto root = [&](int i) {
    while (f[i] != i)
      i = f[i];
    return i;
  };
  for (auto &r : rows)
    for (int k : r) {
      auto &g = acts[k];
      auto &p = g.p;
      for (int i : I)
        if (i != g.miss)
          for (int j : I)
            if (j != i && j != g.miss)
              for (int l : I)
                if (l != i && l != j && l != g.miss) {
                  int u = root(36 * i + 6 * j + l),
                      v = root(216 + 36 * p[i] + 6 * p[j] + p[l]);
                  if (u != v)
                    f[max(u, v)] = min(u, v), count--;
                }
    }
  return count;
}
void test(string file) {
  ifstream f(file);
  assert(f);
  string raw, z;
  while (f >> z)
    raw = z;
  assert(raw.size() == 720);
  Four p{0, 1, 2, 3};
  int found = 0;
  do {
    Family a;
    for (int c : {2, 3})
      for (int u : I) {
        string s;
        for (int i = 0; i < 720; i += 4)
          if (raw[i + p[c]] == u + '0') {
            for (int b : {5 - c, 0, 1})
              s += raw[i + p[b]];
          }
        assert(s.size() == 90);
        a.good.push_back(load(s, 0));
      }
    assert(components(a.good) == 1);
    Grid *g = new Grid;
    Sig constant{};
    g->control = true;
    g->prepare(a, 0, constant);
    for (int i = 0; i < 12; i++) {
      g->found = false;
      g->start(i);
      assert(g->found);
      found++;
      U all = 0;
      for (int j : I) {
        auto &q = g->chosen[j];
        U used = 0;
        int xm = 0, ym = 0;
        for (int id : q.v) {
          auto &w = acts[id];
          assert(!(used & w.mask));
          used |= w.mask;
          xm |= 1 << w.miss;
          ym |= 1 << w.p[w.miss];
        }
        assert(xm == 63 && ym == 63 && (used ^ q.gap) + 1 == U(1) << 36 &&
               !(all & q.gap));
        all |= q.gap;
      }
      for (int j : I) {
        U used = 0;
        int xm = 0, ym = 0;
        for (auto &q : g->chosen) {
          auto &w = acts[q.v[j]];
          assert(!(used & w.mask));
          used |= w.mask;
          xm |= 1 << w.miss;
          ym |= 1 << w.p[w.miss];
        }
        assert(xm == 63 && ym == 63);
      }
    }
    delete g;
  } while (next_permutation(p.begin(), p.end()));
  cout << "positive " << found << endl;
  assert(found == 288);
}
int run(int argc, char **argv) {
  assert(argc == 3);
  prep();
  base();
  if (string(argv[1]) == "control") {
    test(argv[2]);
    return 0;
  }
  ifstream f(argv[1]);
  ofstream dst(argv[2]);
  assert(f && dst);
  int t, n = 0, dis = 0;
  string s;
  set<Sig> keep[3];
  while (f >> t >> s) {
    assert(s.size() == 90);
    for (int d : J) {
      auto r = load(s, d);
      Constraints c;
      bool flag = false;
      for (int u : J) {
        c.solve(r, u, keep[u]);
        flag |= c.has;
      }
      assert((components({r}) > 1) == flag);
      dis += flag;
    }
    n++;
  }
  assert(n == 4260);
  cout << "rows " << 3 * n << " disconnected " << dis << endl;
  int sets = 0, hit = 0, packed = 0, entered = 0;
  for (int t : J) {
    cout << "type " << t << " count " << keep[t].size() << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    int j = 0;
    for (auto &v : keep[t]) {
      sets++;
      Family a;
      a.init(t, v);
      assert(!a.good.empty());
      dst << t << " " << j << " ";
      for (int x : v.first)
        dst << x;
      dst << " ";
      for (int x : v.second)
        dst << x;
      dst << " " << a.good.size() << endl;
      cout << t << " " << j++ << " count " << a.good.size();
      Part b;
      bool ok = b.classify(a, t, v);
      packed += b.packs > 0;
      if (ok) {
        entered++;
        auto g = new Grid;
        g->prepare(a, t, v);
        g->search();
        g->show();
        hit += g->found;
        delete g;
      } else
        cout << endl;
    }
  }
  cout << "sets " << sets << " packed " << packed << " tested " << entered
       << " hits " << hit << endl;
  return hit ? 2 : 0;
}
} // namespace Deck
int main(int argc, char **argv) { return Deck::run(argc, argv); }
