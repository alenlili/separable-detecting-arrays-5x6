// Excludes exactly 16 ordinary tables. Uses check_repeated.cpp for the
// multiplicity-five bound. Smaller numbers are covered by check_diversity.cpp.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using B = unsigned char;
using LL = long long;
using U = uint64_t;
using P = array<int, 6>;
const P J{0, 1, 2, 3, 4, 5};
using Grid = array<P, 6>;
int pc(int x) { return __builtin_popcount(x); }
int bt(int x) { return __builtin_ctz(x); }
namespace Six {
Grid g;
int col[6];
set<Grid> reps, seen;
int count = 0;
void handle() {
  count++;
  Grid f = g;
  sort(f.begin(), f.end());
  if (seen.count(f))
    return;
  P q = J;
  do {
    for (int inv = 0; inv < 2; inv++) {
      Grid h;
      for (int i : J)
        for (int j : J) {
          int a = q[j], b = q[f[i][j]];
          if (inv)
            swap(a, b);
          h[i][a] = b;
        }
      sort(h.begin(), h.end());
      seen.insert(h);
    }
  } while (next_permutation(q.begin(), q.begin() + 5));
  reps.insert(f);
}
void dfs(int n) {
  if (n == 6) {
    handle();
    return;
  }
  P q = J;
  swap(q[n], q[0]);
  sort(q.begin() + 1, q.end());
  do {
    int i = 0;
    while (i < 6 && !(col[i] >> q[i] & 1))
      i++;
    if (i != 6)
      continue;
    for (int j : J)
      col[j] |= 1 << q[j];
    g[n] = q;
    dfs(n + 1);
    for (int j : J)
      col[j] ^= 1 << q[j];
  } while (next_permutation(q.begin() + 1, q.end()));
}
void init() {
  g[0] = J;
  for (int i : J)
    col[i] = 1 << i;
  dfs(1);
  assert(count == 9408);
  cout << "grids " << count << " reps " << reps.size() << " seen "
       << seen.size() << endl;
}
} // namespace Six
struct Part {
  int a, b, m;
  bool disjoint(Part q) const { return !(a & q.a) && !(b & q.b); }
};

namespace Unmarked {
set<Grid> seen, reps;
void init() {
  for (auto &f : Six::seen)
    if (!seen.count(f)) {
      for (int k : J) {
        P inv{};
        for (int i : J)
          inv[f[k][i]] = i;
        P q = J;
        do {
          for (int tr = 0; tr < 2; tr++) {
            Grid h;
            for (int i : J)
              for (int j : J) {
                int a = q[j], b = q[inv[f[i][j]]];
                if (tr)
                  swap(a, b);
                h[i][a] = b;
              }
            sort(h.begin(), h.end());
            seen.insert(h);
          }
        } while (next_permutation(q.begin(), q.end()));
      }
      reps.insert(f);
    }
  cout << "unmarked " << reps.size() << " seen " << seen.size() << endl;
}
} // namespace Unmarked
const int cap = 20;
struct Layout {
  int sz, mask[3];
};
vector<Layout> layout[9][64];
int singles[9] = {1, 0, 2, 0, 1, 3, 0, 2, 4};
map<int, int> code = {{51, 0},   {42, 1},  {411, 2},  {33, 3},   {321, 4},
                      {3111, 5}, {222, 6}, {2211, 7}, {21111, 8}};
void setup() {
  for (int i = 0; i < 64; i++) {
    int s = 63 ^ i;
    int l = pc(i);
    if (l == 1) {
      layout[0][i].push_back({1, {s}});
      for (int j = s; j; j = (j - 1) & s)
        if (pc(j) == 2)
          layout[4][i].push_back({2, {j, s ^ j}});
    }
    if (l == 2) {
      layout[2][i].push_back({1, {s}});
      for (int j = s; j; j = (j - 1) & s)
        if (pc(j) == 2 && j < (s ^ j))
          layout[7][i].push_back({2, {j, s ^ j}});
    }
    if (l == 4)
      layout[8][i].push_back({1, {s}});
    if (l == 3)
      layout[5][i].push_back({1, {s}});
    if (!l) {
      for (int y = 1; y < 64; y++)
        if (pc(y) == 2) {
          layout[1][i].push_back({2, {y, s ^ y}});
          for (int z = y + 1; z < 64; z++)
            if (pc(z) == 2 && !(y & z) && z < (s ^ y ^ z))
              layout[6][i].push_back({3, {y, z, s ^ y ^ z}});
        } else if (pc(y) == 3 && y < 32)
          layout[3][i].push_back({2, {y, s ^ y}});
    }
  }
}
struct Core {
  int n = 0, u[cap], v[cap], w[cap];
  int pack[6], classMask[6], freeWith[cap], none[6], inrow[6], incol[6];
  int owner[cap];
  int pos[6][6];
  Grid g;
  int image[6][64];
  void put(int p, int s) {
    int x = image[p][s], a = pc(s);
    u[n] = s;
    v[n] = x;
    w[n] = a;
    owner[n] = p;
    int b = 1 << n;
    classMask[a] |= b;
    pack[p] |= b;
    for (int q = s; q; q &= q - 1) {
      int i = bt(q), j = g[p][i];
      inrow[i] |= b;
      incol[j] |= b;
    }
    n++;
  }
  void drop() {
    n--;
    int b = 1 << n;
    classMask[w[n]] ^= b;
    int p = owner[n];
    pack[p] ^= b;
    for (int q = u[n]; q; q &= q - 1) {
      int i = bt(q), j = g[p][i];
      inrow[i] ^= b;
      incol[j] ^= b;
    }
  }
  void init() {
    n = 0;
    fill(inrow, inrow + 6, 0);
    fill(incol, incol + 6, 0);
    fill(pack, pack + 6, 0);
    fill(classMask, classMask + 6, 0);
    for (int p : J)
      for (int s = 0; s < 64; s++) {
        int a = 0;
        for (int j : J)
          if (s >> j & 1)
            a |= 1 << g[p][j];
        image[p][s] = a;
      }
  }
  void prepare(int bits) {
    for (int q = bits; q; q &= q - 1) {
      int i = bt(q);
      int t = 0;
      for (int s = u[i]; s; s &= s - 1)
        t |= inrow[bt(s)] | incol[g[owner[i]][bt(s)]];
      freeWith[i] = bits & ~t;
    }
  }
  bool tile_low(int mask) {
    if (!mask)
      return true;
    if (mask & classMask[2]) {
      int i = bt(mask & classMask[2]), allowed = freeWith[i] & mask;
      for (int q = allowed & classMask[2]; q; q &= q - 1) {
        int j = bt(q);
        for (int r = allowed & classMask[1] & freeWith[j]; r; r &= r - 1)
          if (tile_low(mask ^ (1 << i) ^ (1 << j) ^ (r & -r)))
            return true;
      }
      if (pc(allowed & classMask[1]) < 3)
        return false;
      return singles_only(mask ^ (1 << i), allowed & classMask[1], 3);
    }
    if (pc(mask) < 5)
      return false;
    int h = bt(mask);
    return singles_only(mask ^ (1 << h), freeWith[h] & mask, 4);
  }
  bool singles_only(int mask, int sel, int lim) {
    if (!lim)
      return tile_low(mask);
    while (sel) {
      int b = sel & -sel;
      sel -= b;
      if (singles_only(mask ^ b, sel & freeWith[bt(b)], lim - 1))
        return true;
    }
    return false;
  }
  bool tile(int mask) {
    if (mask & classMask[4]) {
      int j = bt(mask & classMask[4]), h = freeWith[j] & mask & classMask[1];
      for (; h; h &= h - 1)
        if (tile(mask ^ (1 << j) ^ (h & -h)))
          return true;
      return false;
    }
    if (mask & classMask[3]) {
      int j = bt(mask & classMask[3]), h = freeWith[j] & mask;
      for (int t = h & classMask[2]; t; t &= t - 1)
        if (tile(mask ^ (1 << j) ^ (t & -t)))
          return true;
      for (int t = h & classMask[1]; t; t &= t - 1) {
        int k = bt(t);
        for (int q = (t & (t - 1)) & freeWith[k]; q; q &= q - 1)
          if (tile(mask ^ (1 << j) ^ (1 << k) ^ (q & -q)))
            return true;
      }
      return false;
    }
    return tile_low(mask);
  }
  bool feasible(int mask) {
    prepare(mask);
    return tile(mask & ~classMask[5]);
  }
  int common[cap], allbits;
  vector<int> partitions[cap], stars;
  void gen(int todo, int chosen, int remaining) {
    if (remaining <= 1) {
      if (remaining == 1) {
        partitions[0].push_back(chosen);
        for (int a = chosen; a; a &= a - 1)
          common[bt(a)] &= chosen;
      } else
        stars.push_back(chosen);
      if (!remaining)
        return;
    }
    while (todo) {
      int b = todo & -todo, i = bt(b);
      todo ^= b;
      if (w[i] <= remaining)
        gen(todo & freeWith[i], chosen | b, remaining - w[i]);
    }
  }
  bool separate() {
    allbits = (1 << n) - 1;
    prepare(allbits);
    fill(common, common + n, allbits);
    stars.clear();
    partitions[0].clear();
    gen(allbits, 0, 6);
    for (int i = 0; i < n; i++)
      if (common[i] != (1 << i))
        return false;
    return true;
  }
};

// Enumerate the sizes in each of the six star matchings.
using Bag = array<int, 6>;
const int types[] = {51, 42, 411, 33, 321, 3111, 222, 2211, 21111, 111111};
const int mini[] = {5, 41, 32, 311, 221, 2111, 11111};
void take(Bag &x, int t, int d) {
  while (t) {
    x[t % 10] += d;
    t /= 10;
  }
}
bool by_fives(Bag t) {
  int b = 5;
  while (b && !t[b])
    b--;
  if (!b)
    return true;
  for (int a : mini) {
    Bag s = t;
    take(s, a, -1);
    if (s[b] < t[b] && *min_element(s.begin(), s.end()) >= 0 && by_fives(s))
      return true;
  }
  return false;
}
vector<vector<int>> profiles;
void build(vector<int> q, int start, Bag t) {
  if (t[5] > 1 || t[3] + t[4] + t[5] > 7 ||
      accumulate(t.begin(), t.end(), 0) > 16)
    return;
  if (q.size() == 6) {
    if (accumulate(t.begin(), t.end(), 0) != 16)
      return;
    if (t[4] && t[1] <= t[4])
      return;
    for (int v : q) {
      auto r = t;
      take(r, v, -1);
      if (!by_fives(r))
        return;
    }
    for (int v : q)
      assert(code.count(v));
    profiles.push_back(q);
    return;
  }
  for (int i = start; i < 10; i++) {
    q.push_back(types[i]);
    auto r = t;
    take(r, types[i], 1);
    build(q, i, r);
    q.pop_back();
  }
}

// One bit for each of the 6 * C(6,3) possible classes of weight three.
struct PairSet {
  U a = 0, b = 0;
  void add(int p) {
    if (p < 64)
      a |= U(1) << p;
    else
      b |= U(1) << (p - 64);
  }
  PairSet operator&(PairSet x) const { return {a & x.a, b & x.b}; }
  PairSet operator|(PairSet x) const { return {a | x.a, b | x.b}; }
  bool subset(PairSet x) const { return !(a & ~x.a) && !(b & ~x.b); }
};
// Upper bounds for the sets receiving one and two different partners.
struct Credits {
  PairSet one, two;
  Credits extra(PairSet a) const { return {one | a, two | (one & a)}; }
  PairSet combined(Credits x) const { return two | x.two | (one & x.one); }
};
struct Option {
  PairSet give, need;
};
struct Family {
  int n;
  Option o[15];
  PairSet largest;
};
Family fam[6][9][64];
PairSet anypair[64][64];
struct Action {
  P p;
  int img[6][64];
};
// Stabilizer inside one of the two kinds of Latin square orbits.
struct Record {
  Grid g;
  vector<Action> group;
  void load(Grid w, bool p5) {
    g = w;
    for (int first = 0; first < (p5 ? 1 : 6); first++) {
      P inv;
      for (int j : J)
        inv[g[first][j]] = j;
      P q = J;
      do {
        for (bool tr : {false, true}) {
          P a;
          bool ok = true;
          for (int i : J) {
            P t;
            for (int j : J) {
              int x = q[j], y = q[inv[g[i][j]]];
              if (tr)
                swap(x, y);
              t[x] = y;
            }
            auto it = find(g.begin(), g.end(), t);
            if (it == g.end()) {
              ok = false;
              break;
            }
            a[i] = it - g.begin();
          }
          if (!ok)
            continue;
          group.emplace_back();
          Action &s = group.back();
          s.p = a;
          for (int i : J)
            for (int u = 0; u < 64; u++) {
              int v = 0;
              for (int j : J)
                if (u >> j & 1)
                  v |= 1 << (tr ? q[inv[g[i][j]]] : q[j]);
              s.img[i][u] = v;
            }
        }
      } while (next_permutation(q.begin(), q.end() - int(p5)));
    }
    assert(group.size());
  }
};
vector<Record> records[2];
LL stats[12];
LL hist[7];
int pId, rId, noaut;
const int MAXBIT = 1 << 16;
struct Judge : Core {
  using Parts = array<int, 6>;
  vector<Parts> ways[MAXBIT], grids;
  vector<int> by[cap], okStars;
  int used[MAXBIT];
  Parts scratch;
  // A line with one star matching and six ordinary matchings.
  void fill5(int star, int d, int rem) {
    if (!rem) {
      assert(d == 6);
      ways[star].push_back(scratch);
      return;
    }
    for (int g : by[bt(rem)])
      if (!(g & ~rem)) {
        scratch[d] = g;
        fill5(star, d + 1, rem ^ g);
      }
  }
  void fill6(int d, int rem) {
    if (!rem) {
      assert(d == 6);
      grids.push_back(scratch);
      return;
    }
    for (int g : okStars)
      if ((g & (rem & -rem)) && !(g & ~rem)) {
        scratch[d] = g;
        fill6(d + 1, rem ^ g);
      }
  }
  bool match(const Parts &set, int mask) {
    if (!mask)
      return true;
    int g = set[pc(mask) - 1];
    for (int t = used[g] & mask; t; t &= t - 1)
      if (match(set, mask ^ (t & -t)))
        return true;
    return false;
  }
  void mark(const Parts &q) {
    for (int a : partitions[0])
      used[a] = 0;
    for (int j : J)
      for (auto &v : ways[q[j]])
        for (int a : v)
          used[a] |= 1 << j;
  }
  bool separate2() {
    fill(common, common + n, allbits);
    for (int a : partitions[0])
      if (used[a])
        for (int h = a; h; h &= h - 1)
          common[bt(h)] &= a;
    for (int i = 0; i < n; i++)
      if (common[i] != (1 << i))
        return false;
    return true;
  }

  // Exact cover for one plane, with fixed row and column star matchings.
  struct Node {
    int prev, next, col;
  };
  struct Link {
    int l, r;
  };
  static const int maxcol = 1 + 36 + 12 * 18;
  vector<Node> nodes;
  vector<Link> across;
  vector<int> icon;

  int sz[maxcol];
  void reset() {
    int nc = 36 + 12 * n;
    nodes.clear();
    nodes.resize(nc + 1);
    across.clear();
    across.resize(nc + 1);
    icon.clear();
    icon.resize(nc + 1);
    for (int i = 0; i <= nc; i++) {
      nodes[i] = {i, i, i};
      across[i] = {i - 1, i + 1};
      sz[i] = 0;
    }
    across[nc].r = 0;
    across[0].l = nc;
  }
  void hide(int j) {
    auto x = across[j];
    across[x.l].r = x.r;
    across[x.r].l = x.l;
  }
  void show(int j) {
    auto x = across[j];
    across[x.l].r = j;
    across[x.r].l = j;
  }
  void on(int j) {
    hide(j);
    for (int r = nodes[j].next; r != j; r = nodes[r].next)
      for (int h = across[r].r; h != r; h = across[h].r) {
        Node v = nodes[h];
        nodes[v.prev].next = v.next;
        nodes[v.next].prev = v.prev;
        --sz[v.col];
      }
  }
  void off(int j) {
    for (int r = nodes[j].prev; r != j; r = nodes[r].prev)
      for (int h = across[r].l; h != r; h = across[h].l) {
        Node v = nodes[h];
        nodes[v.prev].next = nodes[v.next].prev = h;
        ++sz[v.col];
      }
    show(j);
  }
  void add(int i, int j, int g) {
    int a = nodes.size();
    auto put = [&](int k) {
      int y = nodes[k].prev, d = nodes.size();
      nodes.push_back({y, k, k});
      across.push_back({d - 1, d + 1});
      icon.push_back(g);
      assert(d < (1 << 18));
      rc[d] = i * 6 + j;
      nodes[k].prev = nodes[y].next = d;
      sz[k]++;
    };
    put(1 + 6 * i + j);
    for (int t = g; t; t &= t - 1) {
      int h = bt(t);
      put(37 + i * n + h);
      put(37 + (j + 6) * n + h);
    }
    across[a].l = (int)nodes.size() - 1;
    across.back().r = a;
  }

  using Block = array<int, 48>;
  Block box;
  int rc[1 << 18], nsol = 0;

  vector<Block> units;
  using Data = array<int, 6>;
  map<Data, int> tileIndex;
  struct Corners {
    Data r, c;
  };
  vector<Corners> pairId;
  int tile(Data t) {
    sort(t.begin(), t.end());
    int i = tileIndex.size();
    return tileIndex.emplace(t, i).first->second;
  }
  void found() {
    nsol++;
    units.push_back(box);
    Corners f;
    for (int i : J) {
      Data r, c;
      for (int j : J) {
        r[j] = box[6 * i + j];
        c[j] = box[6 * j + i];
      }
      int a = box[36 + i], b = box[42 + i];
      for (int k : J) {
        assert(!(a & r[k]) && !(b & c[k]));
        a |= r[k];
        b |= c[k];
      }
      assert(a == allbits && b == allbits);
      f.r[i] = tile(r);
      f.c[i] = tile(c);
    }
    pairId.push_back(f);
  }
  using Graph = map<int, set<int>>;
  map<int, Graph> g;
  vector<int> left, ne;

  // A plane used in a solution needs a triangle at each cell.
  bool triangle(int h) {
    auto &s = units[h];
    auto &a = pairId[h];
    for (int i : J)
      for (int j : J) {
        auto &v = g.at(s[i * 6 + j]);
        auto &x = v.at(a.r[i]);
        auto &y = v.at(a.c[j]);
        bool hit = false;
        for (int m : x)
          if (y.count(m)) {
            hit = true;
            break;
          }
        if (!hit)
          return false;
      }
    return true;
  }
  void filter() {
    left.clear();
    for (int h = 0; h < nsol; h++)
      left.push_back(h);
    while (left.size()) {
      g.clear();
      for (int h : left) {
        auto &s = units[h];
        auto &a = pairId[h];
        for (int i : J)
          for (int j : J) {
            auto &v = g[s[i * 6 + j]];
            v[a.r[i]].insert(a.c[j]);
            v[a.c[j]].insert(a.r[i]);
          }
      }
      ne.clear();
      for (int h : left)
        if (triangle(h))
          ne.push_back(h);
      if (ne.size() == left.size())
        break;
      ne.swap(left);
    }
  }

  LL work = 0;
  void solve() {
    ++work;
    int j = across[0].r;
    if (!j) {
      found();
      return;
    }
    for (int k = across[j].r; k; k = across[k].r)
      if (sz[k] < sz[j])
        j = k;
    if (sz[j] == 0)
      return;
    on(j);
    for (int r = nodes[j].next; r != j; r = nodes[r].next) {
      for (int h = across[r].r; h != r; h = across[h].r)
        on(nodes[h].col);
      box[rc[r]] = icon[r];
      solve();
      for (int h = across[r].l; h != r; h = across[h].l)
        off(nodes[h].col);
    }
    off(j);
  }
  void joint(const Parts &p, const Parts &q) {
    reset();
    for (int i : J) {
      for (int a = p[i]; a; a &= a - 1)
        hide(37 + i * n + bt(a));
      for (int a = q[i]; a; a &= a - 1)
        hide(37 + (6 + i) * n + bt(a));
      for (auto &v : ways[p[i]])
        for (int g : v)
          if (used[g] > 0) {
            int t = used[g];
            used[g] = -t;
            for (; t; t &= t - 1)
              add(i, bt(t), g);
          }
      for (auto &v : ways[p[i]])
        for (int g : v)
          if (used[g] < 0)
            used[g] = -used[g];
    }
    for (int i : J) {
      box[36 + i] = p[i];
      box[42 + i] = q[i];
    }
    solve();
  }
  bool matched;
  LL totalU = 0, maxU = 0;
  LL tested = 0;
  int run(const Core &c) {
    n = c.n;
    assert(n <= 16);
    allbits = c.allbits;
    stars = c.stars;
    partitions[0] = c.partitions[0];
    for (int i = 0; i < n; i++)
      by[i].clear();
    for (int a : partitions[0]) {
      used[a] = 0;
      for (int x = a; x; x &= x - 1)
        by[bt(x)].push_back(a);
    }
    grids.clear();
    okStars.clear();
    for (int s : stars) {
      ways[s].clear();
      fill5(s, 0, allbits ^ s);
      if (ways[s].size())
        okStars.push_back(s);
    }
    fill6(0, allbits);
    assert(!grids.empty());
    for (auto &p : grids)
      for (int s : p)
        for (auto &way : ways[s])
          for (int a : way)
            used[a] = 1;
    if (!separate2())
      return 1;
    matched = false;
    nsol = 0;
    units.clear();
    pairId.clear();
    tileIndex.clear();
    for (auto &q : grids) {
      mark(q);
      for (auto &p : grids) {
        bool go = true;
        for (int s : p) {
          bool hit = false;
          for (auto &t : ways[s])
            if (match(t, 63)) {
              hit = true;
              break;
            }
          if (!hit) {
            go = false;
            break;
          }
        }
        if (go) {
          matched = true;
          joint(p, q);
        }
      }
    }
    if (!matched)
      return 2;
    if (!nsol)
      return 3;
    totalU += nsol;
    maxU = max<long long>(maxU, nsol);
    fill(common, common + n, allbits);
    for (auto &u : units)
      for (int k = 0; k < 36; k++) {
        int t = u[k];
        for (int q = t; q; q &= q - 1)
          common[bt(q)] &= t;
      }
    for (int i = 0; i < n; i++)
      if (common[i] != (1 << i))
        return 4;
    tested += nsol;
    filter();
    return 5 + !left.empty();
  }
} judge;

struct Explore : Core {
  int tag[6];
  P order, Z;
  vector<const Action *> sym;
  PairSet forced[6];
  Family *a[6];
  Credits R[7];
  int ns;
  void precompute() {
    PairSet th[6][64]{};
    for (auto &v : anypair)
      fill(v, v + 64, PairSet{});
    int d = 0;
    for (int p : J)
      for (int y = 1; y < 64; y++)
        if (pc(y) == 3) {
          int x = 63 ^ y, z = 63 ^ image[p][y];
          th[p][y].add(d);
          for (int r = x; r; r = (r - 1) & x)
            if (pc(r) == 2)
              for (int c = z; c; c = (c - 1) & z)
                if (pc(c) == 2)
                  anypair[r][c].add(d);
          d++;
        }
    assert(d == 120);
    for (int p : J)
      for (int t = 0; t < 9; t++)
        for (int z = 0; z < 64; z++) {
          auto &f = fam[p][t][z];
          f.n = 0;
          f.largest = {};
          for (auto &r : layout[t][z]) {
            Option v{};
            for (int j = 0; j < r.sz; j++) {
              int u = r.mask[j];
              if (pc(u) == 2)
                v.give = v.give | anypair[u][image[p][u]];
              if (pc(u) == 3)
                v.need = v.need | th[p][u];
            }
            f.largest = f.largest | v.give;
            assert(f.n < 15);
            f.o[f.n++] = v;
          }
        }
  }
  bool minimal(const Record &w) {
    sym.clear();
    if (noaut)
      return true;
    for (auto &s : w.group) {
      P t;
      for (int i : J)
        t[s.p[i]] = tag[i];
      int c = 0;
      while (c < 6 && t[c] == tag[c])
        c++;
      if (c < 6) {
        if (t[c] < tag[c])
          return false;
        continue;
      }
      sym.push_back(&s);
    }
    return true;
  }
  void record() {
    stats[2]++;
    int mask = (1 << n) - 1;
    for (int d = 0; d < 5; d++)
      if (!feasible(mask ^ pack[order[d]]))
        return;
    stats[3]++;
    if (!separate())
      return;
    stats[4]++;
    assert(n == 16);
    hist[judge.run(*this)]++;
  }
  void fillall(int d, Credits c, PairSet need) {
    if (d == 6) {
      record();
      return;
    }
    int p = order[d];
    Family &f = *a[d];
    if (d == 5) {
      stats[0]++;
      if (!feasible(((1 << n) - 1) ^ pack[p]))
        return;
      stats[1]++;
    }
    PairSet maxnow = c.combined(R[d]);
    for (int j = 0; j < f.n; j++) {
      auto t = f.o[j];
      if (!t.need.subset(maxnow))
        continue;
      auto x = c.extra(t.give);
      auto y = need | t.need;
      if (!y.subset(x.combined(R[d + 1])))
        continue;
      auto &b = layout[tag[p]][Z[p]][j];
      for (int k = 0; k < b.sz; k++)
        put(p, b.mask[k]);
      fillall(d + 1, x, y);
      for (int k = 0; k < b.sz; k++)
        drop();
    }
  }
  // A 4+2 group forces two crossed singletons at the two unused endpoints.
  void cross(int d, Credits c) {
    if (d == 6 || tag[order[d]] != 1) {
      stats[6]++;
      R[6] = {};
      for (int i = 5; i >= d; i--) {
        int p = order[i];
        a[i] = &fam[p][tag[p]][Z[p]];
        assert(a[i]->n);
        R[i] = R[i + 1].extra(a[i]->largest);
      }
      if (d == 6) {
        record();
        return;
      }
      auto z = c.combined(R[d]);
      for (int i = d; i < 6; i++) {
        int p = order[i];
        if (tag[p] != 3 && tag[p] != 4 && tag[p] != 5)
          continue;
        auto &f = *a[i];
        int j = 0;
        while (j < f.n && !f.o[j].need.subset(z))
          j++;
        if (j == f.n)
          return;
      }
      stats[7]++;
      fillall(d, c, {});
      return;
    }
    int i = order[d];
    for (int j = 0; j < ns; j++)
      for (int k = 0; k < j; k++) {
        if (image[i][u[j]] != v[k] || image[i][u[k]] != v[j])
          continue;
        int q = u[j] | u[k];
        assert(pc(q) == 2);
        put(i, q);
        put(i, 63 ^ q);
        cross(d + 1, c.extra(anypair[q][image[i][q]]));
        drop();
        drop();
      }
  }
  void choose(int p) {
    if (p == 6) {
      for (auto s : sym) {
        P t;
        for (int i : J)
          t[s->p[i]] = s->img[i][Z[i]];
        if (t < Z)
          return;
      }
      ns = n;
      stats[5]++;
      Credits c{};
      for (int j = 0; j < n; j++)
        for (int k = 0; k < j; k++) {
          int a = u[j] | u[k], b = v[j] | v[k];
          if (pc(a) == 2 && pc(b) == 2)
            c = c.extra(anypair[a][b]);
        }
      cross(0, c);
      return;
    }
    int d = singles[tag[p]];
    if (!d) {
      Z[p] = 0;
      choose(p + 1);
      return;
    }
    if (tag[p] == 0) {
      Z[p] = 32;
      put(p, 32);
      choose(p + 1);
      drop();
      return;
    }
    for (int q = 1; q < 64; q++)
      if (pc(q) == d) {
        Z[p] = q;
        for (int b = q; b; b &= b - 1)
          put(p, b & -b);
        choose(p + 1);
        for (int h = 0; h < d; h++)
          drop();
      }
  }
  void run(const vector<int> &v) {
    P t;
    for (int i : J)
      t[i] = code.at(v[i]);
    sort(t.begin(), t.end());
    bool p5 = !t[0];
    auto &family = records[p5];
    for (rId = 0; rId < (int)family.size(); rId++) {
      auto &w = family[rId];
      g = w.g;
      init();
      precompute();
      do {
        copy(t.begin(), t.end(), tag);
        if (!minimal(w))
          continue;
        order = J;
        int cost[] = {1, 0, 1, 10, 11, 1, 15, 3, 1};
        stable_sort(order.begin(), order.end(),
                    [&](int i, int j) { return cost[tag[i]] < cost[tag[j]]; });
        choose(0);
        assert(!n);
      } while (next_permutation(t.begin() + p5, t.end()));
    }
  }
};
int main(int argc, char **argv) {
  Six::init();
  Unmarked::init();
  setup();
  build({}, 0, Bag{});
  for (bool marked : {false, true})
    for (auto &w : marked ? Six::reps : Unmarked::reps) {
      records[marked].emplace_back();
      records[marked].back().load(w, marked);
    }
  assert(profiles.size() == 77);
  int lo = argc > 1 ? atoi(argv[1]) : 0, hi = argc > 2 ? atoi(argv[2]) : 77;
  assert(0 <= lo && lo <= hi && hi <= 77);
  noaut = argc > 3 ? atoi(argv[3]) : 0;
  for (pId = lo; pId < hi; pId++) {
    Explore e;
    e.run(profiles[pId]);
    cout << pId << " stats";
    for (int i = 0; i < 8; i++)
      cout << " " << stats[i];
    cout << " hist";
    for (int j = 1; j <= 6; j++)
      cout << " " << hist[j];
    cout << " nodes " << judge.work << " units " << judge.totalU << " peak "
         << judge.maxU << " triangle " << judge.tested << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  assert(accumulate(hist + 1, hist + 7, LL(0)) == stats[4]);
  if (hist[6])
    return 1;
  return 0;
}
