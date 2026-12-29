// Two different 30-row sections cannot both occur five times.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using A = array<int, 6>;
const A J{0, 1, 2, 3, 4, 5};
using P = array<int, 3>;
const P I{0, 1, 2};
using B = unsigned char;
using T = array<B, 36>;
T current;
A col{}, row{};
vector<T> all;
void gen(int a) {
  if (a == 36) {
    all.push_back(current);
    return;
  }
  int i = a / 6, j = a % 6;
  if (i == j) {
    current[a] = i;
    gen(a + 1);
    return;
  }
  int m = 63 ^ ((1 << i) | (1 << j) | row[i] | col[j]);
  for (; m; m &= m - 1) {
    row[i] ^= m & -m;
    col[j] ^= m & -m;
    current[a] = __builtin_ctz(m);
    gen(a + 1);
    row[i] ^= m & -m;
    col[j] ^= m & -m;
  }
}
T transform(const T &t, P p, A q) {
  T y;
  for (int i : J)
    for (int j : J) {
      P x{q[i], q[j], q[t[i * 6 + j]]};
      y[x[p[0]] * 6 + x[p[1]]] = x[p[2]];
    }
  return y;
}
bool compatible(const T &a, const T &b) {
  for (int i = 0; i < 36; i++)
    if (i % 7 && a[i] == b[i])
      return false;
  return true;
}

#include <cstdint>
#include <cstring>
#include <ctime>
#include <numeric>
using U = uint64_t;
using LL = long long;
struct Set {
  array<U, 4> a{};
  void add(int k) { a[k / 64] |= U(1) << (k % 64); }
  bool operator&(const Set &y) const {
    for (int k = 0; k < 4; k++)
      if (a[k] & y.a[k])
        return true;
    return false;
  }
  Set operator|(const Set &y) const {
    Set r;
    for (int k = 0; k < 4; k++)
      r.a[k] = a[k] | y.a[k];
    return r;
  }
};
struct Frame {
  A y, z;
  Set diag;
  array<U, 3> pr;
  int phys[36][6];
  void init(A p, A q) {
    y = p;
    z = q;
    pr = {};
    diag = {};
    for (int i : J) {
      int j = y[i], k = z[i];
      diag.add(36 * i + 6 * j + k);
      pr[0] |= U(1) << (i * 6 + j);
      pr[1] |= U(1) << (i * 6 + k);
      pr[2] |= U(1) << (j * 6 + k);
    }
    for (int i : J)
      for (int j : J)
        for (int k : J)
          phys[i * 6 + j][k] = 36 * i + 6 * y[j] + z[k];
  }
  bool conflict(const Frame &f) const {
    for (int i : I)
      if (pr[i] & f.pr[i])
        return true;
    return false;
  }
  Set tail(const T &t) const {
    Set r;
    for (int i = 0; i < 36; i++)
      if (i % 7)
        r.add(phys[i][t[i]]);
    return r;
  }
};
vector<Frame> frames;
vector<vector<int>> other;
map<T, int> idx;
void init() {
  gen(0);
  other.resize(all.size());
  for (int i = 0; i < int(all.size()); i++) {
    idx[all[i]] = i;
    for (int j = 0; j < int(all.size()); j++)
      if (compatible(all[i], all[j]))
        other[i].push_back(j);
  }
  Frame a;
  a.init(J, J);
  frames.push_back(a);
  vector<A> der;
  A p = J;
  do {
    bool ok = true;
    for (int i : J)
      if (p[i] == i)
        ok = false;
    if (ok)
      der.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (auto &y : der)
    for (auto &z : der) {
      bool ok = true;
      for (int i : J)
        if (y[i] == z[i])
          ok = false;
      if (ok) {
        a.init(y, z);
        frames.push_back(a);
      }
    }
  cout << "order " << all.size() << " frames " << frames.size() << endl;
}
struct Case {
  int i, j, k;
  Set v, L, b;
};
struct Gen {
  vector<Case> pool;
  Case root;
  int id;
  LL tested = 0, ok = 0, listed = 0, alt = 0;
  void fillpool() {
    tested = ok = listed = alt = 0;
    pool.clear();
    Set allban = root.L | root.b;
    for (int k = 1; k < int(frames.size()); k++) {
      auto &h = frames[k];
      if (root.L & h.diag)
        continue;
      ok++;
      B can[36][6] = {}, sec[36][6] = {};
      for (int i = 0; i < 36; i++)
        for (int z : J) {
          int p = h.phys[i][z];
          can[i][z] = i % 7 ? (allban.a[p / 64] >> (p % 64) & 1) : 0;
          sec[i][z] = i % 7 ? (root.v.a[p / 64] >> (p % 64) & 1) : 0;
        }
      for (int n = 0; n < int(all.size()); n++) {
        tested++;
        auto &t = all[n];
        bool pass = true;
        for (int i = 1; i < 36; i++)
          if (can[i][t[i]]) {
            pass = false;
            break;
          }
        if (!pass)
          continue;
        listed++;
        Set a = h.tail(t);
        assert(!(a & allban));
        for (int q : other[n]) {
          auto &u = all[q];
          int j = 1;
          while (j < 36 && !sec[j][u[j]])
            j++;
          if (j != 36)
            continue;
          auto b = h.tail(u);
          assert(!(b & root.v));
          alt++;
          pool.push_back({n, q, k, a, a | h.diag, b});
        }
      }
    }
  }
};
bool pairwise(const Case &a, const Case &b) {
  if (frames[a.k].conflict(frames[b.k]))
    return false;
  return !(a.L & b.L) && !(a.b & b.v) && !(b.b & a.v);
}

using Pair = pair<int, int>;
map<Pair, int> names;
vector<Case> roots;
void classes() {
  init();
  for (int i = 0; i < int(all.size()); i++)
    for (int j : other[i]) {
      if (names.count({i, j}))
        continue;
      auto &f = frames[0];
      int r = roots.size();
      Set a = f.tail(all[i]);
      roots.push_back({i, j, 0, a, a | f.diag, f.tail(all[j])});
      P p = I;
      do {
        A g = J;
        do {
          int u = idx.at(transform(all[i], p, g)),
              v = idx.at(transform(all[j], p, g));
          auto t = names.emplace(Pair{u, v}, r);
          assert(t.first->second == r);
        } while (next_permutation(g.begin(), g.end()));
      } while (next_permutation(p.begin(), p.end()));
    }
  size_t s = 0;
  for (auto &b : other)
    s += b.size();
  assert(names.size() == s);
  cout << "ordered pairs " << s << " classes " << roots.size() << endl;
}
struct DLX {
  static const int MAX = 2048;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[512], stack[100], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 512);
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
      assert(n < 100);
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

struct Data {
  int id, t;
  Case cases[3];
  Set off;
  U masks[3];
  int n, points[343], val[343], line[144][6];
  P cols[240];
  void make(int r) {
    auto &w = cases[r];
    off = w.L | w.b;
    fill(masks, masks + 3, 0);
    for (int l = 0; l < t; l++) {
      auto &u = cases[l];
      off = off | u.v;
      for (int d : I)
        masks[d] |= frames[u.k].pr[d];
    }
    n = 0;
    int m[144] = {};
    memset(val, -1, sizeof val);
    for (int i = 0; i < 343; i++) {
      P a{i / 49, i / 7 % 7, i % 7};
      int s = count(a.begin(), a.end(), 6);
      if (s > 1)
        continue;
      if (!s) {
        int j = 36 * a[0] + 6 * a[1] + a[2];
        if (off.a[j / 64] >> (j % 64) & 1)
          continue;
      } else {
        int x = -1, y = -1, z = -1;
        for (int j : I)
          if (a[j] == 6)
            z = j;
          else
            (x < 0 ? x : y) = a[j];
        if (masks[2 - z] >> (6 * x + y) & 1)
          continue;
      }
      assert(n < 240);
      points[n] = i;
      val[i] = n;
      for (int j : I) {
        int h = 48 * j + 7 * a[(j + 1) % 3] + a[(j + 2) % 3];
        cols[n][j] = h;
        assert(m[h] < 6);
        line[h][m[h]++] = n;
      }
      n++;
    }
    assert(n == 48 * (6 - t));
    for (int j : m)
      assert(j == 6 - t);
  }
};

using V = array<U, 6>;
using Quad = array<V, 4>;
bool has(const V &a, int p) { return (a[p / 64] >> (p % 64)) & 1; }
void setbit(V &a, int p) { a[p / 64] |= U(1) << (p % 64); }
bool meet(const V &a, const V &b) {
  for (int i = 0; i < 6; i++)
    if (a[i] & b[i])
      return true;
  return false;
}
V uni(V a, const V &b) {
  for (int i = 0; i < 6; i++)
    a[i] |= b[i];
  return a;
}
V xors(V a, const V &b) {
  for (int i = 0; i < 6; i++)
    a[i] ^= b[i];
  return a;
}
int card(V a) {
  int k = 0;
  for (auto w : a)
    k += __builtin_popcountll(w);
  return k;
}
P xyz(int t) { return {t / 49, t / 7 % 7, t % 7}; }
int ix(P a) { return a[0] * 49 + a[1] * 7 + a[2]; }
V convert(Set p) {
  V v{};
  for (int i = 0; i < 216; i++)
    if (p.a[i / 64] >> (i % 64) & 1)
      setbit(v, ix({i / 36, i / 6 % 6, i % 6}));
  return v;
}
V augment(Case c, bool twin) {
  V v = convert(twin ? c.b : c.v);
  auto &f = frames[c.k];
  for (int i : J) {
    P a{i, f.y[i], f.z[i]};
    for (int j : I) {
      auto b = a;
      b[j] = 6;
      setbit(v, ix(b));
    }
  }
  assert(card(v) == 48);
  return v;
}
const int lsz = 144;
struct Part {
  vector<Quad> packs;
  set<V> opt;
  V united{};
  int m = 0;
  LL nodes = 0;
  void load(Data &d, int s) {
    d.make(s);
    opt.clear();
    packs.clear();
    united = {};
    dlx.init(lsz);
    for (int i = 0; i < d.n; i++) {
      int col[3];
      for (int j : I)
        col[j] = 1 + d.cols[i][j];
      dlx.add(d.points[i], col, 3);
      setbit(united, d.points[i]);
    }
    vector<V> sol;
    int ord[4] = {0, 1, 2, 3};
    vector<int> g[4];
    auto f = [&](int *a, int n) {
      assert(n == 48);
      V t{};
      for (int i = 0; i < 48; i++)
        setbit(t, a[i]);
      int group = -1;
      for (int i = 0; i < 4; i++)
        if (has(t, d.points[d.line[0][i]]))
          group = i;
      assert(group >= 0);
      g[group].push_back(sol.size());
      sol.push_back(t);
      return false;
    };
    LL old = dlx.nodes;
    dlx.dfs(0, f);
    nodes = dlx.nodes - old;
    m = sol.size();
    sort(ord, ord + 4, [&](int a, int b) { return g[a].size() < g[b].size(); });
    for (int i : g[ord[0]]) {
      auto &a = sol[i];
      vector<int> e[2];
      bool ok = true;
      for (int l = 0; l < 2; l++) {
        for (int j : g[ord[l + 1]])
          if (!meet(a, sol[j]))
            e[l].push_back(j);
        if (!e[l].size()) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      for (int j : e[0])
        for (int k : e[1])
          if (!meet(sol[j], sol[k])) {
            V z = xors(united, uni(a, uni(sol[j], sol[k])));
            auto &h = g[ord[3]];
            assert(
                any_of(h.begin(), h.end(), [&](int t) { return sol[t] == z; }));
            packs.push_back({a, sol[j], sol[k], z});
            for (auto &v : packs.back())
              opt.insert(v);
          }
    }
  }
};
struct Residue {
  int co[343][3];
  int lines[144][2];
  V world;
  void init() {
    world = {};
    for (int i = 0; i < 343; i++) {
      P a = xyz(i);
      if (count(a.begin(), a.end(), 6) > 1)
        continue;
      setbit(world, i);
      for (int j : I)
        co[i][j] = 48 * j + 7 * a[(j + 1) % 3] + a[(j + 2) % 3];
    }
    assert(card(world) == 324);
  }
  bool bip(const V &w) {
    int deg[144] = {};
    vector<int> all;
    for (int i = 0; i < 343; i++)
      if (has(w, i)) {
        all.push_back(i);
        for (int h : co[i]) {
          assert(deg[h] < 2);
          lines[h][deg[h]++] = i;
        }
      }
    assert(all.size() == 96);
    for (int d : deg)
      assert(d == 2);
    int col[343] = {}, stack[96], n = 0;
    for (int i : all)
      if (!col[i]) {
        col[i] = 1;
        stack[n++] = i;
        while (n) {
          int x = stack[--n];
          for (int h : co[x]) {
            int j = lines[h][0] ^ lines[h][1] ^ x;
            if (col[j] == col[x])
              return false;
            if (!col[j]) {
              col[j] = -col[x];
              stack[n++] = j;
            }
          }
        }
      }
    return true;
  }
  LL examined = 0, rows = 0, cubes = 0, survive = 0;
  vector<V> holes;
  bool check(const V &omit, const V &avoid) {
    assert(card(omit) == 4 * 48);
    examined++;
    V r = xors(world, omit);
    dlx.init(108);
    holes.clear();
    for (int i = 0; i < 343; i++)
      if (has(r, i) && !has(avoid, i)) {
        P v = xyz(i);
        if (count(v.begin(), v.end(), 6))
          continue;
        int c[3];
        for (int j : I)
          c[j] = 1 + 36 * j + 6 * v[(j + 1) % 3] + v[(j + 2) % 3];
        dlx.add(i, c, 3);
      }
    auto f = [&](int *a, int n) {
      assert(n == 36);
      cubes++;
      V h{};
      for (int j = 0; j < 36; j++)
        setbit(h, a[j]);
      if (bip(xors(r, h)))
        holes.push_back(h);
      return false;
    };
    LL z = dlx.nodes;
    dlx.dfs(0, f);
    rows += dlx.nodes - z;
    if (!holes.empty())
      survive++;
    return !holes.empty();
  }
} remn;
struct Item : Data {
  int id0;
  Part pa[2];
  bool check() {
    remn.examined = remn.cubes = remn.survive = remn.rows = 0;
    V base{}, avoid{};
    for (int i : {0, 1}) {
      auto &c = cases[i];
      auto &h = pa[i];
      h.load(*this, i);
      assert(!h.packs.empty());
      base = uni(base, augment(c, false));
      avoid = uni(avoid, convert(c.L));
    }
    assert(card(base) == 96 && card(avoid) == 72);
    bool ok = false;
    int shared = 0;
    vector<V> everything;
    for (auto &v : pa[0].opt)
      for (auto &w : pa[1].opt) {
        shared += v == w;
        if (meet(v, w))
          continue;
        if (remn.check(uni(base, uni(v, w)), avoid)) {
          for (auto &t : remn.holes) {
            for (auto &q : everything)
              if (!meet(q, t))
                ok = true;
            everything.push_back(t);
          }
        }
      }
    assert(shared > 0);
    cout << "id " << id0 << " type " << id << " singles " << pa[0].m << " "
         << pa[1].m << " packs " << pa[0].packs.size() << " "
         << pa[1].packs.size() << " shared " << shared << " same "
         << (pa[0].united == pa[1].united) << " tests " << remn.examined
         << " nodes " << remn.rows << " holes " << remn.cubes << " pass "
         << remn.survive << " h " << everything.size() << " ok " << ok
         << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
    return ok;
  }
};

// Separate exact cover structure for the second, nested search.
DLX reduced, shared;
struct Common : Data {
  V mask[2]{}, inter{};
  LL raw = 0, nz = 0, tested = 0, pass[2] = {}, bipchecks = 0;
  bool inner(int side, const V &v) {
    auto w = xors(mask[side], v);
    reduced.init(144);
    int anchor = -1;
    for (int i = 0; i < 343; i++)
      if (has(w, i)) {
        if (anchor < 0)
          anchor = i;
        bool ok = true;
        int c[3];
        for (int j : I) {
          c[j] = 1 + remn.co[i][j];
          if (i != anchor && remn.co[i][j] == remn.co[anchor][j])
            ok = false;
        }
        if (ok)
          reduced.add(i, c, 3);
      }
    auto check = [&](int *a, int n) {
      assert(n == 48);
      V t{};
      for (int i = 0; i < n; i++)
        setbit(t, a[i]);
      bipchecks++;
      return remn.bip(xors(w, t));
    };
    return reduced.dfs(0, check);
  }
  bool solve() {
    raw++;
    for (int i = 0; i < 2; i++) {
      make(i);
      mask[i].fill(0);
      for (int j = 0; j < n; j++)
        setbit(mask[i], points[j]);
    }
    for (int i : J)
      inter[i] = mask[0][i] & mask[1][i];
    shared.init(144);
    for (int i = 0; i < 343; i++)
      if (has(inter, i)) {
        int c[3];
        for (int j : I)
          c[j] = 1 + remn.co[i][j];
        shared.add(i, c, 3);
      }
    bool any = false;
    auto f = [&](int *a, int n) {
      assert(n == 48);
      tested++;
      any = true;
      V t{};
      for (int i = 0; i < n; i++)
        setbit(t, a[i]);
      if (!inner(0, t))
        return false;
      pass[0]++;
      if (!inner(1, t))
        return false;
      pass[1]++;
      return true;
    };
    bool ok = shared.dfs(0, f);
    nz += any;
    return ok;
  }
};
int main() {
  classes();
  remn.init();
  Common s;
  Item x;
  s.t = x.t = 2;
  Gen g;
  int raw = 0, seen = 0, remain = 0;
  for (int i = 0; i < int(roots.size()); i++) {
    g.root = roots[i];
    g.fillpool();
    for (auto &w : g.pool) {
      assert(pairwise(g.root, w));
      raw++;
      int j = names.at({w.i, w.j});
      if (j < i)
        continue;
      s.id = i;
      s.cases[0] = g.root;
      s.cases[1] = w;
      seen++;
      if (!s.solve())
        continue;
      x.cases[0] = g.root;
      x.cases[1] = w;
      x.id = i;
      x.id0 = raw - 1;
      remain += x.check();
    }
    cout << "through " << i << " pairs " << raw << " checked " << seen
         << " left " << s.pass[1] << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  cout << "joint " << s.nz << " tested " << s.tested << " passes " << s.pass[0]
       << " " << s.pass[1] << " bipartite tests " << s.bipchecks << " nodes "
       << shared.nodes << " " << reduced.nodes << " remaining " << remain
       << endl;
  assert(!remain);
  return 0;
}
