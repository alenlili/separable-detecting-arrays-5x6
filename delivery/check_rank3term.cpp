#ifdef NDEBUG
#error Do not turn off assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>

#include <iostream>
#include <vector>
using namespace std;
#include <map>
#include <set>
#include <string>
namespace Extend {
using U = uint64_t;
using Three = array<int, 3>;
using Perm = array<unsigned char, 7>;
using Row = array<unsigned short, 48>;
struct Mask {
  array<U, 6> a{};
  void set(int w) { a[w / 64] |= 1ULL << (w % 64); }
  bool test(int w) const { return a[w / 64] >> (w % 64) & 1; }
  bool hits(const Mask &b) const {
    return (a[0] & b.a[0]) || (a[1] & b.a[1]) || (a[2] & b.a[2]) ||
           (a[3] & b.a[3]) || (a[4] & b.a[4]) || (a[5] & b.a[5]);
  }
  Mask operator|(const Mask &b) const {
    Mask r;
    for (int i = 0; i < 6; i++)
      r.a[i] = a[i] | b.a[i];
    return r;
  }
};
const Perm id = {0, 1, 2, 3, 4, 5, 6};

vector<int> allowed;
int covers[343][3];
void setup() {
  for (int i = 0; i < 343; i++) {
    int a = i / 49, b = i / 7 % 7, c = i % 7;
    if ((!a) + (!b) + (!c) > 1)
      continue;
    allowed.push_back(i);
    covers[i][0] = 7 * a + b;
    covers[i][1] = 48 + 7 * a + c;
    covers[i][2] = 96 + 7 * b + c;
  }
  assert(allowed.size() == 324);
}
struct DLX {
  static const int MAX = 1500;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[200], stack[64], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 200);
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

} solver[6];
long long calls[7], checks[7];
Mask busy[7];
Row s[6];
int force[6];
bool fill(int d) {
  calls[d]++;
  if (d == 6)
    return true;
  auto &L = solver[d];
  L.init(144);
  for (int w : allowed)
    if (!busy[d].test(w)) {
      if (w / 7 == 1 && w % 7 != force[d])
        continue;
      L.add(w, covers[w], 3);
    }
  auto got = [&](int *a, int n) {
    assert(n == 48);
    checks[d]++;
    busy[d + 1] = busy[d];
    for (int j = 0; j < 48; j++) {
      s[d][j] = a[j];
      busy[d + 1].set(a[j]);
    }
    return fill(d + 1);
  };
  return L.dfs(0, got);
}

long long distinct, hit, found;
map<array<U, 6>, bool> memo;
// The complement of b has to contain three disjoint Latin squares with
// the common corner removed. Only the union of the first three matters.
int depth = 3;
inline bool possible(Mask b) {
  auto pv = memo.emplace(b.a, false);
  if (!pv.second) {
    hit++;
    return pv.first->second;
  }
  distinct++;
  int k = depth;
  for (int z = 1; z <= 6; z++)
    if (!b.test(7 + z))
      force[k++] = z;
  assert(k == 6);
  busy[depth] = b;
  bool ans = fill(depth);
  if (ans)
    found++;
  pv.first->second = ans;
  return ans;
}
} // namespace Extend

namespace Planes {
using U = uint64_t;
using Perm = array<int, 7>;
using Square = array<Perm, 7>;
constexpr Perm Id = {0, 1, 2, 3, 4, 5, 6};
int scalar;
bool star;
int mix(int x, int y) { return ((8 - scalar) * x + scalar * y) % 7; }
int maskof(Perm v) {
  int z = 0;
  for (int h : v)
    z |= 1 << h;
  return z;
}
vector<Perm> full, border;
U allowed[7][7];
int agree[90][90];
struct State {
  U may[2][7];
};
int index[2][7], used[2][7], which[2];
Perm fixed[2];
int cells[7][7], row[7], col[7];
Square L[3];
long long tested, layouts, functions, visited, usable, types[4], nodes,
    deep[13], points;

bool cyclic(Square v) {
  Square w;
  for (int i : Id)
    for (int j : Id)
      w[v[i][0]][v[0][j]] = v[i][j];
  for (int x : Id)
    for (int y : Id)
      for (int z : Id)
        if (w[w[x][y]][z] != w[x][w[y][z]])
          return false;
  return true;
}
void emit() {
  functions++;
  int ct = 0;
  Extend::Mask b;
  for (int k = 0; k < 3; k++) {
    if (k == 2 && star) {
      for (int x = 1; x <= 6; x++)
        for (int y = 1; y <= 6; y++) {
          int v = L[k][x][y];
          assert(v > 0);
          b.set(49 * x + 7 * y + v);
        }
    } else {
      ct += cyclic(L[k]);
      for (int i : Id) {
        assert(maskof(L[k][i]) == 127);
        int f = 0;
        for (int j : Id)
          f |= 1 << L[k][j][i];
        assert(f == 127);
      }
      for (int i : Id)
        for (int j : Id)
          if (i || j)
            b.set(49 * i + 7 * j + L[k][i][j]);
    }
  }
  types[ct]++;
  if (Extend::possible(b)) {
    usable++;
    cerr << "An affine triple extended." << endl;
    exit(3);
  }
}
void fill(int left) {
  nodes++;
  if (!left) {
    emit();
    return;
  }
  int best = 8, ri = -1, cj = -1, choices = 0;
  for (int i = 1; i <= 6; i++)
    for (int j = 1; j <= 6; j++)
      if (cells[i][j]) {
        int x = cells[i][j] & ~(row[i] | col[j]);
        if (!x)
          return;
        int n = __builtin_popcount(x);
        if (n < best) {
          best = n;
          ri = i;
          cj = j;
          choices = x;
        }
      }
  assert(ri > 0 && cj > 0);
  int cache = cells[ri][cj];
  cells[ri][cj] = 0;
  for (int v = choices; v; v &= v - 1) {
    int w = v & -v, x = __builtin_ctz(w);
    row[ri] |= w;
    col[cj] |= w;
    L[0][ri][cj] = x;
    L[1][ri][cj] = full[index[0][ri]][x];
    L[2][ri][cj] = mix(x, L[1][ri][cj]);
    fill(left - 1);
    row[ri] ^= w;
    col[cj] ^= w;
  }
  cells[ri][cj] = cache;
}
void complete() {
  layouts++;
  int z[7][7] = {};
  for (int x : Id) {
    z[x][fixed[0][x]]++;
    z[x][fixed[1][x]]--;
    for (int i = 1; i <= 6; i++) {
      z[x][full[index[0][i]][x]]++;
      z[x][full[index[1][i]][x]]--;
    }
    for (int a : Id)
      if (z[x][a])
        return;
  }
  points++;
  for (int i = 1; i <= 6; i++) {
    row[i] = col[i] = 1 << i;
    for (int j = 1; j <= 6; j++) {
      cells[i][j] = agree[index[0][i]][index[1][j]] & ~((1 << i) | (1 << j));
      assert(cells[i][j]);
    }
  }
  fill(36);
}
bool latinable(int side, int p, int c) {
  int has = 1 << p;
  for (int i = 1; i <= 6; i++)
    if (used[1 - side][i]) {
      int opts = agree[c][index[1 - side][i]] & ~(1 << i);
      if (!(opts & ~(1 << p)))
        return false;
      if (__builtin_popcount(opts & ~(1 << p)) == 1) {
        if (!(opts & ~has))
          return false;
        has |= opts;
      }
    }
  return true;
}
void dfs(int depth, const State &s) {
  deep[depth]++;
  if (depth == 12) {
    complete();
    return;
  }
  int best = 100, a = -1, k = -1;
  for (int side = 0; side < 2; side++)
    for (int i = 1; i <= 6; i++)
      if (!used[side][i]) {
        int ct = __builtin_popcountll(s.may[side][i]);
        if (ct < best) {
          a = side;
          k = i;
          best = ct;
        }
      }
  if (!best)
    return;
  int b = 1 - a;
  for (U v = s.may[a][k]; v; v &= v - 1) {
    int c = __builtin_ctzll(v);
    if (!latinable(a, k, c))
      continue;
    index[a][k] = c;
    used[a][k] = 1;
    State t = s;
    bool ok = true;
    for (int j = 1; j <= 6; j++) {
      if (used[b][j]) {
        if (!latinable(b, j, index[b][j])) {
          ok = false;
          break;
        }
      } else {
        U m = 0;
        for (U f = t.may[b][j]; f; f &= f - 1) {
          int r = __builtin_ctzll(f);
          if (!latinable(b, j, r))
            continue;
          m |= 1ULL << r;
        }
        if (!m) {
          ok = false;
          break;
        }
        t.may[b][j] = m;
      }
    }
    if (ok)
      dfs(depth + 1, t);
    used[a][k] = 0;
  }
}
void run(int a, int mode) {
  scalar = a;
  star = mode;
  full.clear();
  border.clear();
  memset(allowed, 0, sizeof allowed);
  memset(types, 0, sizeof types);
  memset(deep, 0, sizeof deep);
  layouts = functions = nodes = points = usable = 0;
  Extend::depth = 3 - mode;
  Extend::memo.clear();
  Extend::distinct = Extend::found = Extend::hit = 0;
  Perm p = Id;
  do {
    int fixed = 0, good = 0;
    for (int i : Id) {
      if (p[i] == i)
        fixed |= 1 << i;
      good |= 1 << mix(i, p[i]);
    }
    if (good == 127 && !fixed)
      full.push_back(p);
    if (fixed == 1 && good == (star ? 1 : 127))
      border.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  assert(full.size() <= 64);
  for (int j = 0; j < int(full.size()); j++) {
    for (int i : Id)
      allowed[i][full[j][i]] |= 1ULL << j;
    for (int k = 0; k < int(full.size()); k++) {
      int m = 0;
      for (int i : Id)
        if (full[j][i] == full[k][i])
          m |= 1 << i;
      agree[j][k] = m;
    }
  }
  cout << "a " << scalar << " star " << star << " ordinary " << full.size()
       << " boundary " << border.size() << endl;
  for (auto u : border)
    for (auto v : border) {
      fixed[0] = u;
      fixed[1] = v;
      State z = {};
      for (int i : Id) {
        z.may[0][i] = allowed[i][v[i]];
        z.may[1][i] = allowed[i][u[i]];
        L[0][i][0] = L[0][0][i] = i;
        L[1][i][0] = v[i];
        L[1][0][i] = u[i];
        L[2][i][0] = mix(i, v[i]);
        L[2][0][i] = mix(i, u[i]);
      }
      dfs(0, z);
    }
  cout << "depth ";
  for (auto z : deep)
    cout << z << " ";
  cout << " layouts " << layouts << " balanced " << points << " fill " << nodes
       << " functions " << functions << " cyclic ";
  for (auto z : types)
    cout << z << " ";
  cout << "survive " << usable << " tested " << Extend::distinct << " valid "
       << Extend::found << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Planes
int main() {
  using namespace Planes;
  Extend::setup();
  for (int a = 2; a <= 3; a++)
    run(a, 0);
  for (int a = 2; a <= 4; a++)
    run(a, 1);
}
