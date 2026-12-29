// Depends only on the bound of one class of size 5 proved in
// check_repeated.cpp.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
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
vector<Layout> layout[8][64];
int singles[8] = {1, 0, 2, 0, 1, 3, 0, 2};
map<int, int> code = {{51, 0},  {42, 1},   {411, 2}, {33, 3},
                      {321, 4}, {3111, 5}, {222, 6}, {2211, 7}};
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

// At a fixed pair of suffix coordinates one sees a weight-6 matching
// at the star, then six weight-5 matchings, covering all classes once.
using Parts = vector<int>;
struct Fine : Core {
  vector<Parts> completions[1 << 15];
  vector<int> by[cap], admissible, used;
  Parts scratch, one;
  int count = 0;
  void fill5(int p, int rem) {
    if (!rem) {
      assert(scratch.size() == 6);
      completions[p].push_back(scratch);
      return;
    }
    for (int a : by[bt(rem)])
      if ((a & rem) == a) {
        scratch.push_back(a);
        fill5(p, rem ^ a);
        scratch.pop_back();
      }
  }
  void fill6(int rem) {
    if (!rem) {
      assert(scratch.size() == 6);
      one = scratch;
      count++;
      return;
    }
    int q = rem & -rem;
    for (int x : admissible)
      if ((x & q) && !(x & ~rem)) {
        scratch.push_back(x);
        fill6(rem ^ x);
        scratch.pop_back();
      }
  }
  bool match(const Parts &a, int m) {
    if (!m)
      return true;
    int k = a[pc(m) - 1];
    for (int j = m; j; j &= j - 1)
      if (used[k] >> (bt(j)) & 1)
        if (match(a, m ^ (j & -j)))
          return true;
    return false;
  }
  int test(Core &c) {
    n = c.n;
    allbits = (1 << n) - 1;
    assert(n <= 15);
    copy(c.w, c.w + n, w);
    copy(c.freeWith, c.freeWith + n, freeWith);
    stars.clear();
    admissible.clear();
    count = 0;
    for (int i = 0; i < n; i++)
      by[i].clear();
    for (int b : c.stars)
      completions[b].clear();
    used.assign(1 << n, 0);
    for (int b : c.partitions[0])
      for (int q = b; q; q &= q - 1)
        by[bt(q)].push_back(b);
    for (int b : c.stars) {
      fill5(b, allbits ^ b);
      if (completions[b].size())
        admissible.push_back(b);
    }
    fill6(allbits);
    assert(count == 1);
    fill(common, common + n, allbits);
    for (int i = 0; i < 6; i++)
      for (auto &z : completions[one[i]])
        for (int b : z) {
          for (int j = b; j; j &= j - 1)
            common[bt(j)] &= b;
          used[b] |= 1 << i;
        }
    for (int i = 0; i < n; i++)
      if (common[i] != (1 << i))
        return 0;
    for (int b : one) {
      bool possible = false;
      for (auto &z : completions[b])
        possible |= match(z, 63);
      if (!possible)
        return 1;
    }
    return 2;
  }
} last;

struct Explore : Core {
  LL stats[10] = {};
  int tag[6], z[6], ns, md;
  vector<int> order;

  bool selected[6];
  void leaf() {
    stats[2]++;
    int mask = (1 << n) - 1;
    for (int j = 0; j < 5; j++)
      if (!feasible(mask ^ pack[order[j]]))
        return;
    stats[3]++;
    if (!separate())
      return;
    stats[4]++;
    stats[5 + last.test(*this)]++;
  }
  void finish(int d) {
    if (d == 6) {
      leaf();
      return;
    }
    int p = order[d];
    if (d == 5) {
      stats[0]++;
      if (!feasible(((1 << n) - 1) ^ pack[p]))
        return;
      stats[1]++;
    }
    for (auto &a : layout[tag[p]][z[p]]) {
      for (int h = 0; h < a.sz; h++)
        put(p, a.mask[h]);
      finish(d + 1);
      for (int h = 0; h < a.sz; h++)
        drop();
    }
  }
  void cross(int d) {
    if (d == 6 || tag[order[d]] != 1) {
      finish(d);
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
        cross(d + 1);
        drop();
        drop();
      }
  }
  void choose(int p) {
    if (p == 6) {
      ns = n;
      cross(0);
      return;
    }
    int d = singles[tag[p]];
    if (!d) {
      z[p] = 0;
      choose(p + 1);
      return;
    }
    if (tag[p] == 0) {
      z[p] = 32;
      put(p, 32);
      choose(p + 1);
      drop();
      return;
    }
    for (int q = 1; q < 64; q++)
      if (pc(q) == d) {
        z[p] = q;
        for (int b = q; b; b &= b - 1)
          put(p, b & -b);
        choose(p + 1);
        for (int i = 0; i < d; i++)
          drop();
      }
  }
  void run(vector<int> type) {
    fill(stats, stats + 10, 0);
    for (int &v : type)
      v = code.at(v);
    sort(type.begin(), type.end());
    assert(type.size() == 6);
    bool p5 = type[0] == 0;
    for (auto &w : p5 ? Six::reps : Unmarked::reps) {

      g = w;
      init();
      do {
        copy(type.begin(), type.end(), tag);
        order = {0, 1, 2, 3, 4, 5};
        int cost[] = {1, 0, 1, 10, 10, 1, 15, 3};
        stable_sort(order.begin(), order.end(),
                    [&](int a, int b) { return cost[tag[a]] < cost[tag[b]]; });
        choose(0);
        assert(!n);
      } while (next_permutation(type.begin() + p5, type.end()));
    }
    cout << "type";
    for (int v : type)
      cout << " " << v;
    cout << " levels";
    for (int i = 0; i < 8; i++)
      cout << " " << stats[i];
    cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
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
      accumulate(t.begin(), t.end(), 0) > 15)
    return;
  if (q.size() == 6) {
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
int main() {
  Six::init();
  Unmarked::init();
  setup();
  build({}, 0, Bag{});
  cout << "profiles " << profiles.size() << endl;
  LL result[8] = {};
  for (auto &q : profiles) {
    Explore e;
    e.run(q);
    for (int i = 0; i < 8; i++)
      result[i] += e.stats[i];
  }
  cout << "totals";
  for (auto x : result)
    cout << " " << x;
  cout << endl;
  assert(result[7] == 0);
}
