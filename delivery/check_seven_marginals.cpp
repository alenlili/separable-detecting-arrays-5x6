#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error keep assertions on
#endif
namespace Algo {
struct DLX {
  static const int MAX = 20000;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[2200], stack[520], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 2200);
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
      assert(n < 520);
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
};

} // namespace Algo

// The two nonfinite letters of a word are 5 (ordinary) and 6 (star).
// A Face contains one word per cyclic orbit with two or three finite positions.
namespace Boundary {
using namespace std;
using Algo::DLX;
using L = long long;
using S = unsigned short;
using B = unsigned char;
using P = array<int, 5>;
const P I{0, 1, 2, 3, 4}, Centre{5, 5, 5, 5, 5};

using Face = array<S, 68>;
using Tri = array<S, 23>;
using W = vector<P>;
int code(P a, int n = 5) {
  int k = 0;
  for (int i = 0; i < n; i++)
    k = 7 * k + a[i];
  return k;
}
P decode(int w, int n = 5) {
  P r = Centre;
  while (n)
    r[--n] = w % 7, w /= 7;
  return r;
}
P shift(P w, int t) {
  for (int &x : w)
    if (x < 5)
      x = (x + t) % 5;
  return w;
}
P normal(P w) {
  for (int i : w)
    if (i < 5)
      return shift(w, 5 - i);
  assert(false);
  return {};
}
struct Act {
  P p, offset;
  int m;
  P operator()(const P &w) const {
    P r;
    for (int i : I)
      r[i] = w[p[i]] < 5 ? (m * w[p[i]] + offset[i]) % 5 : w[p[i]];
    return r;
  }
};
// Edges of the ordinary two-finite layer determine the shifts to use when
// permuting columns. The first finite coordinate can then be normalized to 0.
struct Edges {
  int val[5][5];
  Edges(const W &v) {
    memset(val, -1, sizeof val);
    for (auto &w : v) {
      int x = -1, y = -1;
      for (int j : I)
        if (w[j] < 5) {
          if (x < 0)
            x = j;
          else if (y < 0)
            y = j;
          else {
            x = -1;
            break;
          }
        } else if (w[j] == 6) {
          x = -1;
          break;
        }
      if (x < 0 || y < 0)
        continue;
      val[x][y] = (w[y] + 5 - w[x]) % 5;
      val[y][x] = (w[x] + 5 - w[y]) % 5;
    }
  }
  Act act(P p, int n, int m) {
    Act r{p, {}, m};
    for (int j = 1; j < n; j++) {
      int a = val[p[0]][p[j]];
      assert(a >= 0);
      r.offset[j] = (5 - a) * m % 5;
    }
    return r;
  }
};
W transform(const W &v, const Act &f) {
  W z;
  z.reserve(v.size());
  for (auto &w : v)
    z.push_back(normal(f(w)));
  return z;
}
template <size_t N> array<S, N> words(const W &v) {
  assert(v.size() == N);
  array<S, N> t;
  int j = 0;
  for (auto &w : v)
    t[j++] = code(w);
  sort(t.begin(), t.end());
  assert(adjacent_find(t.begin(), t.end()) == t.end());
  return t;
}
W expand(const Face &x) {
  W v;
  v.reserve(345);
  for (int j : I) {
    P w = Centre;
    w[j] = 6;
    v.push_back(w);
  }
  for (auto q : x) {
    P w = decode(q);
    for (int j : I)
      v.push_back(shift(w, j));
  }
  return v;
}
struct Group {
  set<Face> data[2];
};
map<Tri, Group> groups;
map<Tri, vector<Act>> axes;
vector<Act> &canonical(const W &v) {
  Tri tr = words<23>(v);
  auto it = axes.find(tr);
  if (it != axes.end())
    return it->second;
  auto &res = axes[tr];
  Edges e(v);
  Tri best;
  best.fill(65535);
  P p = I;
  do {
    for (int m = 1; m < 5; m++) {
      Act f = e.act(p, 3, m);
      auto k = words<23>(transform(v, f));
      if (k < best) {
        best = k;
        res.clear();
      }
      if (k == best)
        res.push_back(f);
    }
  } while (next_permutation(p.begin() + 3, p.end()) ||
           next_permutation(p.begin(), p.begin() + 3));
  return res;
}
// Choose the third non-shared coordinate and align the common triple.
// Preserve every alignment that attains its canonical representative.
void feed(const W &v) {
  Edges e(v);
  for (int x = 0; x < 4; x++) {
    P p = I;
    swap(p[x], p[3]);
    W z = transform(v, e.act(p, 4, 1)), t;
    for (auto &w : z)
      if (w[3] >= 5)
        t.push_back(w);
    for (auto &f : canonical(t)) {
      auto &g = groups[words<23>(transform(t, f))];
      auto y = transform(z, f);
      int c = f.p[4] == 3;
      for (auto &w : y)
        assert(w[4 - c] >= 5);
      g.data[c].insert(words<68>(y));
    }
  }
}

struct Pairs {
  vector<Face> data[2];
};
vector<Pairs> input;
void finish() {
  L pre = 0, total = 0, peak = 0;
  for (auto &g : groups) {
    auto &d = g.second.data;
    L a = d[0].size(), b = d[1].size();
    pre += a + b;
    total += a * b;
    peak = max(peak, a * b);
    if (a * b > 0) {
      input.emplace_back();
      for (int j : {0, 1}) {
        input.back().data[j].assign(d[j].begin(), d[j].end());
        d[j].clear();
      }
    }
  }
  cout << "groups " << groups.size() << " total " << pre << " live "
       << input.size() << " pairs " << total << " max " << peak << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  assert(pre == 551819 && total == 69579209 && input.size() == 1114);
  groups.clear();
  axes.clear();
}
} // namespace Boundary
// The two lower layers are determined independently at an omitted coordinate.
// Candidates must be extensible to a full ordinary slice. We allow any
// compatible lower part of the star slice, without assuming it extends.
namespace Lower {
using Algo::DLX;
using V = array<int, 4>;
const V I{0, 1, 2, 3};
V digits(int x) { return {x / 343, x / 49 % 7, x / 7 % 7, x % 7}; }
int code(V x) { return 343 * x[0] + 49 * x[1] + 7 * x[2] + x[3]; }
V nextV(V a, int n) {
  for (int &x : a)
    if (x < 5)
      x = (x + n) % 5;
  return a;
}
int norm(V a) {
  for (int j : a)
    if (j < 5)
      return code(nextV(a, 5 - j));
  return -1;
}
struct Item {
  int k, star, finite;
  V a, b, r;
};
vector<Item> opt;
int fx[4][4];

int initF(int v) {
  fx[1][2] = v / 25;
  fx[1][3] = v / 5 % 5;
  fx[2][3] = v % 5;
  for (int i = 1; i < 4; i++)
    for (int j = 0; j < i; j++)
      fx[i][j] = (5 - fx[j][i]) % 5;
  V p = I;
  int stab = 0;
  do {
    for (int u = 1; u < 5; u++) {
      int a = 0;
      for (int i = 1; i < 4; i++)
        for (int j = i + 1; j < 4; j++) {
          int b = fx[p[0]][p[i]] + fx[p[i]][p[j]] + fx[p[j]][p[0]];
          a = a * 5 + (u * b) % 5;
        }
      if (a < v)
        return 0;
      stab += a == v;
    }
  } while (next_permutation(p.begin(), p.end()));
  return stab;
}
void init() {
  map<int, int> u, q;
  for (int t = 0; t < 2401; t++) {
    V a = digits(t);
    if (norm(a) != t)
      continue;
    int s = count(a.begin(), a.end(), 6),
        f = 4 - s - count(a.begin(), a.end(), 5);
    if (s > 1 || f < 2)
      continue;
    Item r{t, s, f, a, {}, {}};
    for (int j : I) {
      V b = a;
      b[j] = 6;
      int x = 2401 * j + norm(b);
      int k = u.size() + 1;
      r.b[j] = u.emplace(x, k).first->second;
      if (!s) {
        k = q.size() + 1;
        r.r[j] = q.emplace(x, k).first->second;
      }
    }
    opt.push_back(r);
  }
  assert(u.size() == 256 && q.size() == 172);
  cout << "options " << opt.size() << endl;
}

DLX top1, lowU, lowH;
using Low = array<int, 46>;
long long nt = 0, nz = 0, non = 0, all = 0;

int line(V a, int j) {
  int p = 0;
  for (int k : I)
    if (j != k)
      p = p * 5 + a[k];
  return 125 * j + p + 1;
}
vector<V> high;
int f4(V a) {
  int n = 0;
  for (int i : a)
    n += i < 5;
  return n;
}
void project(DLX &d, int *s, int n) {
  int skip[501] = {};
  for (int i = 0; i < n; i++) {
    V w = digits(s[i]);
    if (f4(w) == 2)
      continue;
    for (int k : I)
      if (w[k] >= 5) {
        for (int a = 0; a < 5; a++) {
          int r = line(nextV(w, a), k);
          assert(!skip[r]);
          skip[r] = -1;
        }
      }
  }
  int count = 0;
  for (int j = 1; j <= 500; j++)
    if (!skip[j])
      skip[j] = ++count;
  assert(n == 46 && count == 360);
  d.init(count);
  for (auto &w : high) {
    int c[4], m = 0;
    for (int j : I) {
      int r = skip[line(w, j)];
      if (r < 0)
        break;
      c[m++] = r;
    }
    if (m == 4)
      d.add(code(w), c, 4);
  }
}
long long big = 0;
bool emitU(int *s, int n) {
  assert(n == 46);
  nt++;
  Low u;
  copy(s, s + n, u.begin());
  sort(u.begin(), u.end());
  project(top1, s, n);
  int actual = 0;
  auto on = [&](int *, int h) {
    assert(h == 90);
    actual++;

    return false;
  };
  top1.dfs(0, on);
  if (!actual)
    return false;
  nz++;
  all += actual;
  big = max(big, (long long)actual);
  int used[2401] = {};
  for (int k : u)
    used[k]++;
  // Fully finite projections are secondary columns (at most once).
  lowH.init(172);
  for (auto &r : opt)
    if (!r.star && r.finite < 4 && !used[r.k])
      lowH.add(r.k, r.r.data(), 4);
  for (auto &r : opt)
    if (!r.star && r.finite == 3)
      for (int i : I)
        if (r.a[i] >= 5) {
          int c = r.r[i];
          if (lowH.right[c] != c) {
            lowH.right[lowH.left[c]] = lowH.right[c];
            lowH.left[lowH.right[c]] = lowH.left[c];
            lowH.left[c] = lowH.right[c] = c;
          }
        }
  auto storeH = [&](int *w, int h) {
    assert(h == 22);
    non++;
    Boundary::W a;
    a.reserve(68);
    for (int t : u)
      a.push_back(Boundary::decode(t, 4));
    for (int j = 0; j < h; j++) {
      auto z = Boundary::decode(w[j], 4);
      z[4] = 6;
      a.push_back(z);
    }
    Boundary::feed(a);
    return false;
  };
  lowH.dfs(0, storeH);
  return false;
}
void detail(int f) {
  cout << "f " << f << " tests " << nt << " pass " << nz << " lower-pairs "
       << non << " solutions " << all << " max " << big << " calls "
       << lowU.nodes << " " << top1.nodes << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
void tryU(int f) {
  // The same secondary-column convention applies in the ordinary slice.
  lowU.init(256);
  for (auto &r : opt) {
    if (r.finite == 4)
      continue;
    bool ok = true;
    if (!r.star && r.finite == 2)
      for (int i : I)
        for (int j : I)
          if (r.a[i] < 5 && r.a[j] < 5 && (r.a[i] + fx[i][j]) % 5 != r.a[j])
            ok = false;
    if (ok)
      lowU.add(r.k, r.b.data(), 4);
  }
  for (auto &r : opt)
    if (r.finite == 3)
      for (int i : I)
        if (r.a[i] >= 5) {
          int c = r.b[i];
          if (lowU.right[c] != c) {
            lowU.right[lowU.left[c]] = lowU.right[c];
            lowU.left[lowU.right[c]] = lowU.left[c];
            lowU.left[c] = lowU.right[c] = c;
          }
        }
  lowU.dfs(0, emitU);
  detail(f);
}

void run() {
  init();
  for (int k = 0; k < 2401; k++)
    if (f4(digits(k)) == 4)
      high.push_back(digits(k));
  assert(high.size() == 625);
  for (int f = 0; f < 125; f++)
    if (initF(f))
      tryU(f);
  assert(nt == 54670 && nz == 695 && all == 2028 && non == 389560);
  Boundary::finish();
}
} // namespace Lower
namespace Boundary {
// At k=5 in a shared coordinate k, the remaining finite choices in the
// last two axes give two 7 by 7 tables of five-bit masks.
using Grid = array<B, 49>;
const int full = 31;
Grid emptyGrid() {
  Grid g;
  g.fill(full);
  g[48] = 0;
  return g;
}
Grid mask(const W &v, int t, int k, int value) {
  Grid g = emptyGrid();
  int x = k ? 0 : 1, y = k == 2 ? 1 : 2;
  for (auto &w : v)
    if (w[k] == value && w[3 + t] < 5) {
      int p = w[x] * 7 + w[y];
      int h = 1 << w[3 + t];
      assert(g[p] & h);
      g[p] ^= h;
    }
  return g;
}
L compress(const Grid &g) {
  L m = 0;
  for (int i = 0; i < 9; i++)
    m = m * 32 + g[i < 7 ? i : i == 7 ? 35 : 42];
  return m;
}
int rotate(int w, int t) { return ((w << t) | (w >> (5 - t))) & 31; }
Grid unpack(L q) {
  Grid g = emptyGrid();
  for (int k = 8; k >= 0; k--) {
    int a = k < 7 ? 0 : k - 2, b = k < 7 ? k : 0, m = q % 32;
    q /= 32;
    for (int i = 0; i < 5; i++) {
      int x = a < 5 ? (a + i) % 5 : a, y = b < 5 ? (b + i) % 5 : b;
      g[7 * x + y] = rotate(m, i);
    }
  }
  return g;
}
using Choice = array<int, 40>;
struct Profile {
  Grid g;
  Choice action;
};
map<L, int> ids;
vector<Profile> profiles;
int id(const Grid &g) {
  L w = compress(g);
  auto it = ids.find(w);
  if (it != ids.end())
    return it->second;
  assert(unpack(w) == g);
  int x = profiles.size();
  ids[w] = x;
  profiles.push_back({g, {}});
  return x;
}
Grid moveMask(const Grid &g, int q) {
  Grid h;
  bool flip = q >= 20;
  assert(__builtin_popcount(full ^ g[flip ? 42 : 6]) == 1);
  int m = q / 5 % 4 + 1, d = q % 5, u = __builtin_ctz(full ^ g[flip ? 42 : 6]);
  assert(u < 5);
  for (int i = 0; i < 49; i++) {
    int x = i / 7, y = i % 7;
    if (flip)
      swap(x, y);
    int a = x < 5 ? x * m % 5 : x, b = y < 5 ? (y * m + d) % 5 : y;
    B s = 0;
    for (int z : I)
      if (g[i] >> z & 1)
        s |= 1 << ((z + 5 - u) * m % 5);
    h[7 * a + b] = s;
  }
  return h;
}
using Triple = array<int, 3>;
struct G {
  vector<Triple> data[2];
};
vector<G> profilesOfGroups;
void prepare() {
  for (auto &g : input) {
    G h;
    for (int t : {0, 1})
      for (auto &w : g.data[t]) {
        W v = expand(w);
        Triple ids{};
        for (int j = 0; j < 3; j++)
          ids[j] = id(mask(v, t, j, 5));
        h.data[t].push_back(ids);
      }
    profilesOfGroups.push_back(move(h));
  }
  int first = profiles.size();
  for (int i = 0; i < first; i++) {
    Grid g = profiles[i].g;
    Choice a;
    for (int j = 0; j < 40; j++)
      a[j] = id(moveMask(g, j));
    profiles[i].action = a;
  }
  cout << "profiles " << first << " total " << profiles.size() << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
using Code = pair<int, int>;
Code pairCode(int u, int v) {
  auto &a = profiles[u].action;
  auto &b = profiles[v].action;
  Code t{10000000, 10000000};
  for (int i = 0; i < 40; i++) {
    int m = a[i], n = b[i];
    if (m > n)
      swap(m, n);
    if (m <= t.first)
      t = min(t, make_pair(m, n));
  }
  return t;
}
using C4 = array<int, 4>;

using Completion = array<S, 175>;
// Branch on the four sets of three-coordinate requirements of these slices.
// Each solution consists of 175 words whose last two symbols are finite.
struct Fit {
  static const int N = 840;
  struct Word {
    S item[4];
    B bit[4];
  };
  Word rec[1225];
  S choices[N][7];
  using Config = array<B, N>;
  alignas(32) Config state[176];
  S queue[N], path[175];
  Grid s, t;
  vector<Completion> sol;
  L calls = 0, nodes = 0, visited = 0;
  int maxSize = 0;
  void init() {
    for (int x = 0; x < 7; x++)
      for (int y = 0; y < 7; y++)
        for (int a : I)
          for (int b : I) {
            int r = 7 * x + y, k = 25 * r + 5 * a + b;
            C4 pos = {5 * r + a, 245 + 5 * r + b, 490 + 25 * x + 5 * a + b,
                      665 + 25 * y + 5 * a + b};
            C4 value = {b, a, y, x};
            for (int j = 0; j < 4; j++) {
              choices[pos[j]][value[j]] = k;
              rec[k].bit[j] = 1u << value[j];
              rec[k].item[j] = pos[j];
            }
          }
  }
  bool select(Config &r, int k, int &n, int &pair) {
    auto &w = rec[k];
    for (int j = 0; j < 4; j++) {
      int c = w.item[j];
      if (!(r[c] & w.bit[j]))
        return false;
      unsigned rem = r[c] ^ w.bit[j];
      r[c] = 0;
      for (; rem; rem &= rem - 1) {
        auto &v = rec[choices[c][__builtin_ctz(rem)]];
        for (int h = 0; h < 4; h++)
          if (h != j) {
            int p = v.item[h];
            B &z = r[p];
            assert(z & v.bit[h]);
            z ^= v.bit[h];
            if (!z)
              return false;
            if (!(z & (z - 1))) {
              assert(n < N);
              queue[n++] = p;
            } else if (__builtin_popcount(z) == 2)
              pair = p;
          }
      }
    }
    return true;
  }
  void solution() {
    int rem[N] = {};
    Completion z{};
    for (int j = 0; j < 175; j++) {
      int k = path[j];
      assert(k >= 0 && k < 1225);
      for (int c : rec[k].item)
        assert(++rem[c] == 1);
      int r = k / 25;
      assert((s[r] >> (k / 5 % 5) & 1) && (t[r] >> (k % 5) & 1));
      z[j] = k;
    }
    for (int i = 490; i < N; i++)
      assert(rem[i]);
    sol.push_back(z);
  }
  void run(int d, int n, int pair) {
    nodes++;
    visited++;
    Config &a = state[d];
    int p = d;
    while (n) {
      int c = queue[--n];
      if (!a[c])
        continue;
      assert(!(a[c] & (a[c] - 1)));
      int k = choices[c][__builtin_ctz(a[c])];
      path[p++] = k;
      if (!select(a, k, n, pair))
        return;
    }
    if (p == 175) {
      solution();
      return;
    }
    if (pair < 0 || !a[pair]) {
      int k = 8;
      pair = -1;
      for (int j = 0; j < N; j++)
        if (a[j]) {
          int t = __builtin_popcount(a[j]);
          if (t < k) {
            pair = j;
            k = t;
            if (k == 2)
              break;
          }
        }
      assert(pair >= 0 && k >= 2);
    }
    for (unsigned m = a[pair]; m;) {
      int pos = 31 - __builtin_clz(m);
      m ^= 1u << pos;
      int k = choices[pair][pos];
      path[p] = k;
      auto &b = state[p + 1];
      b = a;
      int q = -1;
      n = 0;
      if (select(b, k, n, q))
        run(p + 1, n, q);
    }
  }
  void solve(const Grid &g, const Grid &h) {
    s = g;
    t = h;
    sol.clear();
    calls++;
    nodes = 0;
    auto &a = state[0];
    a.fill(0);
    int r = 0;
    for (int i = 0; i < 49; i++) {
      assert(__builtin_popcount(s[i]) == __builtin_popcount(t[i]));
      r += __builtin_popcount(s[i]);
      for (int x : I)
        if (s[i] >> x & 1)
          for (int y : I)
            if (t[i] >> y & 1) {
              auto &w = rec[25 * i + 5 * x + y];
              for (int j = 0; j < 4; j++)
                a[w.item[j]] |= w.bit[j];
            }
    }
    assert(r == 175);
    int n = 0;
    for (int i = 0; i < N; i++) {
      if (!a[i]) {
        if (i >= 490)
          return;
        continue;
      }
      if (!(a[i] & (a[i] - 1)))
        queue[n++] = i;
    }
    run(0, n, -1);
    maxSize = max(maxSize, int(sol.size()));
  }
} fit;
int multishift(int v, int s) {
  int m = 0;
  for (; v; v &= v - 1) {
    int k = __builtin_ctz(v);
    m |= 1u << (5 * ((k / 5 + s) % 5) + (k + s) % 5);
  }
  return m;
}

struct Solution {
  vector<Completion> words;
};
map<Code, Solution> reg;
void calculate() {
  fit.init();
  set<Code> usage;
  for (auto &g : profilesOfGroups)
    for (int j = 0; j < 3; j++) {
      set<int> d[2];
      for (int k = 0; k < 2; k++)
        for (auto &w : g.data[k])
          d[k].insert(w[j]);
      for (int x : d[0])
        for (int y : d[1])
          usage.insert(pairCode(x, y));
    }
  cout << "slice problems " << usage.size() << endl;
  assert(usage.size() == 16502);
  L pos = 0, count = 0;
  for (auto &k : usage) {
    fit.solve(profiles[k.first].g, profiles[k.second].g);
    if (!fit.sol.empty())
      pos++;
    count += fit.sol.size();
    reg[k].words = fit.sol;
    if (fit.calls % 2000 == 0)
      cout << "completed " << fit.calls << " positive " << pos << " ways "
           << count << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  cout << "slice check " << fit.calls << " positive " << pos << " ways "
       << count << " max " << fit.maxSize << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  assert(pos == 629 && count == 4011 && fit.maxSize == 884);
}
using Section = array<unsigned, 7>;
// Undo the isomorphism that was used to solve one representative of a pair
// of masks and read the intersections with the other two slices.
struct Match {
  int flip, exchange, d, m, u, v;
  Solution *r;
  bool init(int i, int j) {
    Code x = pairCode(i, j);
    r = &reg.at(x);
    if (r->words.empty())
      return false;
    int q = 0;
    for (; q < 40; q++) {
      Code y{profiles[i].action[q], profiles[j].action[q]};
      exchange = y.first > y.second;
      if (exchange)
        swap(y.first, y.second);
      if (x == y)
        break;
    }
    assert(q < 40);
    flip = q >= 20;
    d = q % 5;
    m = q / 5 % 4 + 1;
    int p = flip ? 42 : 6;
    u = __builtin_ctz(full ^ profiles[i].g[p]);
    v = __builtin_ctz(full ^ profiles[j].g[p]);
    return true;
  }
  int inverse(int k) const {
    const int inv[] = {0, 1, 3, 2, 4};
    int w = inv[m], x = k / 175, y = k / 25 % 7, a = k / 5 % 5, b = k % 5;
    if (x < 5)
      x = x * w % 5;
    if (y < 5)
      y = (y + 5 - d) * w % 5;
    if (flip)
      swap(x, y);
    if (exchange)
      swap(a, b);
    a = (a * w + u) % 5;
    b = (b * w + v) % 5;
    return ((7 * x + y) * 5 + a) * 5 + b;
  }
  Completion decode(int n) const {
    auto w = r->words[n];
    for (auto &k : w)
      k = inverse(k);
    sort(w.begin(), w.end());
    return w;
  }
  pair<Section, Section> arcs(int n) const {
    Section a{}, b{};
    for (auto k : r->words[n]) {
      if (k / 175 != 5 && k / 25 % 7 != 5)
        continue;
      int z = inverse(k), x = z / 175, y = z / 25 % 7;
      assert(x == 5 || y == 5);
      if (x == 5)
        b[y] |= 1u << (z % 25);
      if (y == 5)
        a[x] |= 1u << (z % 25);
    }
    assert(a[5] == b[5]);
    for (auto *w : {&a, &b}) {
      int s = 0;
      for (auto m : *w)
        s += __builtin_popcount(m);
      assert(s == 25 && __builtin_popcount((*w)[5]) == 5 &&
             __builtin_popcount((*w)[6]) == 5);
    }
    return {a, b};
  }
};
bool cyclic(const Section &a) {
  for (int i = 1; i < 5; i++)
    if (int(a[i]) != multishift(a[0], i))
      return false;
  return true;
}
// Join three sets of slice solutions on the three common sections.
// When all three ordinary triples are cyclic, the existing ten-triple
// obstruction in no_outer.cpp already applies.
struct Cases {
  using Key = array<int, 3>;
  map<Section, int> sec;
  vector<bool> ok;
  using Arc = pair<int, int>;
  using Graph = map<Arc, vector<int>>;
  Graph g[3];
  Match m[3];
  vector<Key> triples;
  int id(const Section &s) {
    int v = sec.size();
    auto r = sec.emplace(s, v);
    if (r.second)
      ok.push_back(cyclic(s));
    return r.first->second;
  }
  L joined = 0, asym = 0;
  L reach[4] = {};
  bool init(const Triple &a, const Triple &b) {
    reach[0]++;
    for (int i = 0; i < 3; i++) {
      if (!m[i].init(a[i], b[i]))
        return false;
      reach[i + 1]++;
    }
    triples.clear();
    sec.clear();
    ok.clear();
    for (int i = 0; i < 3; i++) {
      g[i].clear();
      for (int j = 0; j < int(m[i].r->words.size()); j++) {
        auto p = m[i].arcs(j);
        int u = id(p.first), v = id(p.second);
        g[i][{u, v}].push_back(j);
      }
    }
    for (auto &x : g[0])
      for (auto &y : g[1]) {
        int i = x.first.first, j = x.first.second, k = y.first.first;
        if (y.first.second != j || !g[2].count({k, i}))
          continue;
        joined++;
        if (ok[i] && ok[j] && ok[k])
          continue;
        asym++;
        triples.push_back({k, i, j});
      }
    return !triples.empty();
  }
  L combinations = 0;
  L highest = 0;
  L total() {
    L n = 0;
    for (auto &v : triples)
      n += g[0].at({v[1], v[2]}).size() * g[1].at({v[0], v[2]}).size() *
           g[2].at({v[0], v[1]}).size();
    combinations += n;
    highest = max(highest, n);
    return n;
  }
  void stats() {
    cout << "pass";
    for (auto x : reach)
      cout << " " << x;
    cout << " joined " << joined << " asymmetric " << asym << " combinations "
         << combinations << " max " << highest << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
};

} // namespace Boundary

namespace Boundary {
using Options = map<W, vector<W>>;
Options options(const Match &m, const vector<int> &ids, int i) {
  Options opt;
  int x = i ? 0 : 1, y = i == 2 ? 1 : 2;
  for (int id : ids) {
    W lo, hi;
    for (int k : m.decode(id)) {
      P w = Centre;
      w[x] = k / 175;
      w[y] = k / 25 % 7;
      w[3] = k / 5 % 5;
      w[4] = k % 5;
      (w[x] < 5 && w[y] < 5 ? hi : lo).push_back(w);
    }
    assert(hi.size() == 90 && lo.size() == 85);
    opt[move(lo)].push_back(move(hi));
  }
  return opt;
}
int proj3(const P &w, int i, int j) {
  int x = 0;
  for (int k : I)
    if (k != i && k != j)
      x = 5 * x + w[k];
  return x + 125 * (j - (j > i));
}
int proj4(const P &w, int i) {
  int x = 0;
  for (int k : I)
    if (k != i)
      x = 5 * x + w[k];
  return x;
}
P point(int h, int i) {
  P w = Centre;
  for (int j = 4; j >= 0; j--)
    if (i != j) {
      w[j] = h % 5;
      h /= 5;
    }
  return w;
}
int shadow(const P &w, int i) {
  int x = 0;
  for (int k : I)
    if (k != i)
      x = x * 7 + w[k];
  return x;
}
struct LowerCheck {
  bool seen[16807], occupied[5][2401];
  W v;
  DLX dlx;
  L calls = 0;
  void init(const W &base, const W &a, const W &b, const W &c) {
    memset(seen, 0, sizeof seen);
    memset(occupied, 0, sizeof occupied);
    v.clear();
    for (auto *p : {&base, &a, &b, &c})
      for (auto &w : *p) {
        int r = code(w);
        if (seen[r])
          continue;
        assert(count(w.begin(), w.end(), 6) <= 1);
        assert(count_if(w.begin(), w.end(), [](int x) { return x < 5; }) <= 3);
        seen[r] = true;
        v.push_back(w);
        for (int i : I) {
          auto &b = occupied[i][shadow(w, i)];
          assert(!b);
          b = true;
        }
      }
    assert(v.size() == 755);
  }
  bool tryAxis(int i, const vector<W> &choices) {
    // For a star at i, 80 of the 500 finite projections are already used.
    int line[500] = {};
    for (auto &w : v)
      if (w[i] == 6) {
        int other = -1;
        for (int j : I)
          if (j != i && w[j] == 5) {
            if (other >= 0) {
              other = -1;
              break;
            }
            other = j;
          }
        if (other >= 0) {
          int k = proj3(w, i, other);
          assert(!line[k]);
          line[k] = -1;
        }
      }
    int n = 0;
    for (int &z : line)
      if (!z)
        z = ++n;
    assert(n == 420);
    vector<array<int, 5>> rows;
    for (int z = 0; z < 625; z++) {
      auto w = point(z, i);
      array<int, 5> r{z};
      int m = 1;
      for (int j : I)
        if (j != i) {
          int a = line[proj3(w, i, j)];
          if (a < 0)
            break;
          r[m++] = a;
        }
      if (m == 5)
        rows.push_back(r);
    }
    for (auto &u : choices) {
      calls++;
      bool used[625] = {};
      for (auto &w : u) {
        assert(w[i] == 5);
        for (int j : I)
          assert(!occupied[j][shadow(w, j)]);
        used[proj4(w, i)] = true;
      }
      dlx.init(n);
      for (auto &r : rows)
        if (!used[r[0]])
          dlx.add(r[0], r.data() + 1, 4);
      auto emit = [](int *, int m) {
        assert(m == 105);
        return true;
      };
      if (dlx.dfs(0, emit))
        return true;
    }
    return false;
  }
} lc;
// Group equal lower parts before doing the last three independent tests.
struct Screen {
  Cases test;
  L pairCount = 0, lowerCount = 0, stages[4] = {};
  void show() {
    test.stats();
    cout << "boundary pairs " << pairCount << " lower combinations "
         << lowerCount << " passed";
    for (L z : stages)
      cout << " " << z;
    cout << " hole search " << lc.calls << " nodes " << lc.dlx.nodes << endl;
  }
  void apply(const Face &a, const Face &b) {
    W base = expand(a), v = expand(b);
    base.insert(base.end(), v.begin(), v.end());
    pairCount++;
    test.total();
    for (auto &s : test.triples) {
      Options x = options(test.m[0], test.g[0].at({s[1], s[2]}), 0);
      Options y = options(test.m[1], test.g[1].at({s[0], s[2]}), 1);
      Options z = options(test.m[2], test.g[2].at({s[0], s[1]}), 2);
      for (auto &a : x)
        for (auto &b : y)
          for (auto &c : z) {
            lowerCount++;
            lc.init(base, a.first, b.first, c.first);
            stages[0]++;
            if (!lc.tryAxis(0, a.second))
              continue;
            stages[1]++;
            if (!lc.tryAxis(1, b.second))
              continue;
            stages[2]++;
            if (!lc.tryAxis(2, c.second))
              continue;
            stages[3]++;
          }
    }
  }
  void run() {
    for (int i = 0; i < int(input.size()); i++) {
      auto &g = profilesOfGroups[i];
      for (int u = 0; u < int(g.data[0].size()); u++)
        for (int v = 0; v < int(g.data[1].size()); v++) {
          if (test.init(g.data[0][u], g.data[1][v]))
            apply(input[i].data[0][u], input[i].data[1][v]);
        }
      if (i % 250 == 249)
        show();
    }
    show();
  }
};
} // namespace Boundary

int main() {
  Lower::run();
  Boundary::prepare();
  Boundary::calculate();
  Boundary::Screen s;
  s.run();
  assert(s.test.reach[0] == 69579209 && s.test.reach[3] == 72401);
  assert(s.test.joined == 83195 && s.test.asym == 30400);
  assert(s.test.combinations == 4724230 && s.pairCount == 2658);
  assert(s.lowerCount == 31120 && s.stages[1] == 2450 && !s.stages[2] &&
         !s.stages[3]);
  cout << "No completion with seven cyclic triple marginals." << endl;
}
