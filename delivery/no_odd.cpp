// An exhaustive check for a common odd parity rule in the five hole sets.
// g++ -O3 -std=c++14 -mpopcnt no_odd.cpp -o no_odd
// A word is written little-endian, with the first coordinate least significant.
// A ternary value x with bit b uses the alphabet symbol x+3*b.
// For the mathematics and scope of this test, see odd.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using namespace std;
// First choose a large zero-bit block A in one four-column slice.
namespace Corners {
using U = unsigned long long;
using Word = array<int, 4>;
int pw[] = {1, 3, 9, 27, 81};
int pc(unsigned a) { return __builtin_popcount(a); }
int low(unsigned a) { return __builtin_ctz(a); }
int c(int x, int i) { return x / pw[i] % 3; }

int L0;
vector<unsigned> pl[10];
void partial(int a, int i, int m) {
  if (i >= 9) {
    if (m >= 5)
      pl[m].push_back(a);
    return;
  }
  partial(a, i + 1, m);
  for (int j = 0; j < 3; j++) {
    bool ok = true;
    for (int k = 0; k < i; k++)
      if ((k % 3 == i % 3 || k / 3 == i / 3) && (a >> (9 * j + k) & 1))
        ok = false;
    if (ok)
      partial(a ^ (1 << (9 * j + i)), i + 1, m + 1);
  }
}
set<U> seen;
int proj3(int x, int i) { return x % pw[i] + x / (pw[i] * 3) * pw[i]; }
U pack(unsigned y, unsigned z) { return U(y) << 27 | z; }
int ncases[5];

void orbit(vector<int> &X, int maxi) {
  // Transform any maximum plane of X to layer 0, at most one omitted cell.
  for (int k = 0; k < 4; k++)
    for (int t = 0; t < 3; t++) {
      int L = 0;
      for (int x : X)
        if (c(x, k) == t)
          L |= 1 << proj3(x, k);
      if (pc(L) != maxi)
        continue;
      array<int, 3> I;
      int b = 0;
      for (int i = 0; i < 4; i++)
        if (i != k)
          I[b++] = i;
      // Functions taking that plane to x+y+z=0, with the missing point at 000.
      int norm[3] = {};
      int miss = -1;
      for (int x : pl[9])
        if ((x & L) == L) {
          if (x != L)
            miss = low(x ^ L);
          for (int s = 0; s < 4; s++) {
            int a = 1, d = (s & 1) + 1, e = 1 + (s >> 1);
            int v = low(x), z = (a * c(v, 0) + d * c(v, 1) + e * c(v, 2)) % 3;
            bool ok = true;
            for (int h = x; h; h &= h - 1) {
              int u = low(h);
              if ((a * c(u, 0) + d * c(u, 1) + e * c(u, 2)) % 3 != z) {
                ok = false;
                break;
              }
            }
            if (ok) {
              norm[0] = a;
              norm[1] = d;
              norm[2] = e;
            }
          }
          break;
        }
      assert(norm[0]);
      for (int a = 0; a < 3; a++)
        for (int d = 0; d < 3; d++) {
          if (miss >= 0 && (a != c(miss, 0) || d != c(miss, 1)))
            continue;
          int z = low(L), e = (c(z, 2) +
                               norm[2] * (norm[0] * (c(z, 0) - a) +
                                          norm[1] * (c(z, 1) - d)) +
                               30) %
                              3;
          int off[3] = {a, d, e};
          for (int u = 1; u <= 2; u++) {
            int ord[3] = {0, 1, 2};
            do {
              int Y[3] = {};
              for (int x : X) {
                int r = (c(x, k) - t + 3) % 3;
                if (r == 0)
                  continue;
                int b = 0;
                for (int j : ord)
                  b = b * 3 + (u * norm[j] * (c(x, I[j]) - off[j]) + 12) % 3;
                Y[r] |= 1 << b;
              }
              seen.insert(pack(Y[1], Y[2]));
              seen.insert(pack(Y[2], Y[1]));
            } while (next_permutation(ord, ord + 3));
          }
        }
    }
}
vector<vector<int>> generate() {
  vector<vector<int>> result;
  partial(0, 0, 0);
  L0 = 0;
  for (int i = 0; i < 27; i++)
    if ((c(i, 0) + c(i, 1) + c(i, 2)) % 3 == 0)
      L0 |= 1 << i;
  for (int mx = 9; mx >= 8; mx--) {
    seen.clear();
    for (int t = 0; t <= 4; t++)
      for (int j = 5; j <= mx; j++) {
        int l = 27 - t - mx - j;
        if (l < 5 || l > mx || l > j)
          continue;
        int A = mx == 9 ? L0 : L0 ^ 1;
        for (int B : pl[j])
          if (!(B & A))
            for (int C : pl[l])
              if (!((B | A) & C)) {
                if (seen.count(pack(B, C)))
                  continue;
                vector<int> x;
                for (int a = 0; a < 27; a++) {
                  if (A >> a & 1)
                    x.push_back(a);
                  if (B >> a & 1)
                    x.push_back(27 + a);
                  if (C >> a & 1)
                    x.push_back(54 + a);
                }
                int actual = mx;
                for (int k = 0; k < 3; k++) {
                  int f[3] = {};
                  for (int v : x)
                    actual = max(actual, ++f[c(v, k)]);
                }
                if (actual > mx)
                  continue;
                orbit(x, mx);
                assert(seen.count(pack(B, C)));
                sort(x.begin(), x.end());
                result.push_back(x);
                ncases[t]++;
              }
      }
  }
  cout << "corner counts";
  for (int a : ncases)
    cout << " " << a;
  cout << endl;
  return result;
}
} // namespace Corners
// B_i are the one-bit blocks.  C_ij are the two-bit blocks.
using U = unsigned long long;
int digit(int x, int i) {
  return x / (i == 0 ? 1 : i == 1 ? 3 : i == 2 ? 9 : 27) % 3;
}
int pop(int x) { return __builtin_popcount(x); }
int low(int x) { return __builtin_ctz(x); }
int q[] = {1, 3, 9, 27};
int omit(int x, int i) { return x % q[i] + (x / (q[i] * 3)) * q[i]; }
int add(int x, int i, int a) {
  return x % q[i] + x / q[i] * q[i] * 3 + a * q[i];
}
int axis(int s) { return s & 1 ? 2 : 1; }
int two(int x, int y) { return x + 3 * y; }
int nA, nloss;
int mat[27];
struct Color {
  // A list of assigned (x0,x1,x2,x3) words with coordinate i the one bit.
  int w[4], count[3], id;
};
struct Pair {
  // three 3x3 sections for each of two unassigned coordinates
  int left, right; // missing masks encoded together
};
vector<Color> sing[4];
vector<Pair> adj[4][4][15][15];
unsigned long long cross[4][4][15];

int pairs[3][3], tr[512], candidates[8][8][2], powers[10];
void init() {
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      pairs[i][j] = 1 << two(i, j);
  for (int z = 0; z < 512; z++)
    for (int k = 0; k < 9; k++)
      if (z >> k & 1)
        tr[z] |= pairs[k / 3][k % 3];
  for (int a = 0; a < 8; a++)
    for (int b = 0; b < 8; b++) {
      if (pop(a) == 2 && pop(b) == 2) {
        int i = low(a), j = low(b), u = low(a ^ (1 << i)),
            v = low(b ^ (1 << j));
        candidates[a][b][0] = pairs[i][j] | pairs[u][v];
        candidates[a][b][1] = pairs[i][v] | pairs[u][j];
      }
      if (pop(a) == 1 && pop(b) == 1)
        candidates[a][b][0] = pairs[low(a)][low(b)];
    }
  powers[0] = 1;
  for (int i = 1; i < 10; i++)
    powers[i] = 3 * powers[i - 1];
}
bool planeB(Color &c) {
  for (int r = 0; r < 8; r++) {
    int hit = 0;
    for (int i = 0; i < nloss; i++) {
      int v = c.w[i], y = digit(v, 3);
      for (int d = 0; d < 3; d++)
        y += axis(r >> d) * digit(v, d);
      hit |= 1 << (y % 3);
    }
    if (hit != 7)
      return true;
  }
  return false;
}
void ones() {
  for (int i = 0; i < 4; i++) {
    sing[i].clear();
    int z = (1 << 27) - 1;
    for (int t = 0; t < nA; t++)
      z &= ~(1 << omit(mat[t], i));
    assert(pop(z) == nloss);
    for (int w = 0; w < powers[nloss]; w++) {
      bool ok = true;
      int fm = 0;
      Color y = {};
      for (int b = z, d = 0; b; b &= b - 1, d++) {
        int x = digit(w, d);
        if (x > fm) {
          ok = false;
          break;
        }
        fm = max(fm, x + 1);
        if (++y.count[x] > 3) {
          ok = false;
          break;
        }
        y.w[d] = add(low(b), i, x);
        for (int k = 0; k < d; k++) {
          int diff = 0;
          for (int j = 0; j < 4; j++)
            diff += digit(y.w[d], j) != digit(y.w[k], j);
          if (diff < 2)
            ok = false;
        }
      }
      if (ok && planeB(y)) {
        y.id = sing[i].size();
        sing[i].push_back(y);
      }
    }
    assert(sing[i].size() <= 14);
  }
}
struct Grid {
  int m[9];
};
vector<Grid> opts(int i, int k, int l, const Color &col) {
  int used[9] = {};
  for (int a = 0; a < nloss; a++) {
    int x = col.w[a];
    used[two(digit(x, k), digit(x, l))] |= 1 << digit(x, i);
  }
  vector<Grid> out;
  for (int s = 0; s < 12; s++) {
    Grid g;
    bool ok = true;
    for (int h = 0; h < 9; h++) {
      int y = (s / 4 + axis(s) * (h % 3) + axis(s >> 1) * (h / 3)) % 3;
      if (used[h] >> y & 1) {
        ok = false;
        break;
      }
      g.m[h] = 7 ^ (1 << y) ^ used[h];
    }
    if (ok)
      out.push_back(g);
  }
  return out;
}
int u[3], v[3], ms[9][2], nopt[9];
vector<Pair> *outp;
void fill(int h) {
  if (h == 9) {
    int x = 0, y = 0;
    for (int i = 0; i < 3; i++) {
      x |= (511 ^ u[i]) << (9 * i);
      y |= (511 ^ v[i]) << (9 * i);
    }
    for (int i = 0; i < 9; i++) {
      int m = (u[0] >> i & 1) + (u[1] >> i & 1) + (u[2] >> i & 1);
      if (!m)
        return;
    }
    outp->push_back({x, y});
    return;
  }
  int &a = u[h % 3], &b = v[h / 3];
  for (int i = 0; i < nopt[h]; i++) {
    int m = ms[h][i];
    if (m & (a | b))
      continue;
    a ^= m;
    b ^= m;
    fill(h + 1);
    a ^= m;
    b ^= m;
  }
}
long long cnt[5];
void per(int i, int j) {
  int ot = 15 ^ (1 << i) ^ (1 << j), k = low(ot), l = low(ot ^ (1 << k));
  for (auto &a : sing[i]) {
    cross[i][j][a.id] = 0;
    for (auto &b : sing[j]) {
      auto X = opts(i, k, l, a), Y = opts(j, k, l, b);
      auto &f = adj[i][j][a.id][b.id];
      f.clear();
      outp = &f;
      for (auto &x : X)
        for (auto &y : Y) {
          for (int h = 0; h < 9; h++) {
            int xx = x.m[h], yy = y.m[h];
            assert(pop(xx) == pop(yy));
            nopt[h] = 1 + (pop(xx) == 2);
            for (int r = 0; r < nopt[h]; r++)
              ms[h][r] = candidates[xx][yy][r];
          }
          fill(0);
        }
      if (f.size())
        cross[i][j][a.id] |= 1ULL << b.id;
    }
  }
}
int bi[4];

// A dancing-links solver for one whole slice, with optional secondary columns.
namespace Dlx {
const int p6[] = {1, 6, 36, 216, 1296};
int project(int x, int i) { return x % p6[i] + x / (6 * p6[i]) * p6[i]; }
int cd(int x, int i) { return x / p6[i] % 6; }
int tags(int x, int n) {
  int b = 0;
  for (int i = 0; i < n; i++)
    b |= (cd(x, i) / 3) << i;
  return b;
}
int idx6(int v, int b, int n) {
  int w = 0;
  for (int i = 0; i < n; i++) {
    w += (3 * (b >> i & 1) + v % 3) * p6[i];
    v /= 3;
  }
  return w;
}
bool plane(int x, int n, int r) {
  int sum = r >> (n - 1);
  for (int i = 0; i < n; i++, x /= 6)
    sum += (i == 0 ? 1 : 1 + (r >> (i - 1) & 1)) * (x % 6);
  return sum % 3 == 0;
}
struct Solver {
  static constexpr int LIM = 18000;
  int above[LIM], below[LIM], col[LIM], row[LIM], prior[LIM], next[LIM],
      sz[LIM];
  int total;
  long long nodes = 0;
  int chosen[200];
  void init(int need, int all) {
    total = all + 1;
    for (int i = 0; i <= all; i++) {
      above[i] = below[i] = i;
      prior[i] = i <= need ? i - 1 : i;
      next[i] = i <= need ? i + 1 : i;
      sz[i] = 0;
    }
    prior[0] = need;
    next[need] = 0;
  }
  void add(int r, const vector<int> &t) {
    int a = total;
    for (int c : t) {
      int x = total++;
      assert(x < LIM && c >= 1 && c < a);
      col[x] = c;
      row[x] = r;
      above[x] = above[c];
      below[x] = c;
      below[above[x]] = x;
      above[c] = x;
      sz[c]++;
      prior[x] = x - 1;
      next[x] = x + 1;
    }
    prior[a] = total - 1;
    next[total - 1] = a;
  }
  void cover(int c) {
    next[prior[c]] = next[c];
    prior[next[c]] = prior[c];
    for (int x = below[c]; x != c; x = below[x])
      for (int y = next[x]; y != x; y = next[y]) {
        below[above[y]] = below[y];
        above[below[y]] = above[y];
        sz[col[y]]--;
      }
  }
  void uncover(int c) {
    for (int x = above[c]; x != c; x = above[x])
      for (int y = prior[x]; y != x; y = prior[y]) {
        below[above[y]] = above[below[y]] = y;
        sz[col[y]]++;
      }
    next[prior[c]] = prior[next[c]] = c;
  }
  template <class Accept> bool dfs(int n, Accept &test) {
    nodes++;
    if (!next[0])
      return test(chosen, n);
    int c = next[0];
    for (int j = next[c]; j; j = next[j])
      if (sz[j] < sz[c]) {
        c = j;
        if (sz[c] <= 1)
          break;
      }
    if (!sz[c])
      return false;
    cover(c);
    for (int x = below[c]; x != c; x = below[x]) {
      for (int y = next[x]; y != x; y = next[y])
        cover(col[y]);
      int h = n;
      if (row[x] >= 0)
        chosen[h++] = row[x];
      if (dfs(h, test))
        return true;
      for (int y = prior[x]; y != x; y = prior[y])
        uncover(col[y]);
    }
    uncover(c);
    return false;
  }
  void real(int w, bool secondary) {
    vector<int> t;
    for (int i = 0; i < 4; i++)
      t.push_back(1 + 216 * i + project(w, i));
    if (secondary)
      t.push_back(889 + w);
    add(w, t);
  }
  void planes(int *H) {
    for (int i = 0; i < 4; i++)
      for (int b = 0; b < 8; b++)
        if (__builtin_parity(b)) {
          int h = H ? H[i * 4 + b / 2] : 0;
          for (int r = 0; r < 12; r++) {
            if (H && ((r ^ h) & 3 || r == h))
              continue;
            vector<int> t = {865 + i * 4 + b / 2};
            for (int a = 0; a < 27; a++) {
              int v = idx6(a, b, 3);
              if (plane(v, 3, r))
                t.push_back(1 + 216 * i + v);
            }
            add(-1, t);
          }
        }
  }
};
Solver second;
long long calls;
bool extend(int *words, int n) {
  assert(n == 180);
  calls++;
  bool occ[1296] = {}, pres[4][216] = {};
  for (int j = 0; j < n; j++) {
    int w = words[j];
    occ[w] = true;
    for (int i = 0; i < 4; i++) {
      assert(!pres[i][project(w, i)]);
      pres[i][project(w, i)] = true;
    }
  }
  int holes[16] = {};
  for (int i = 0; i < 4; i++)
    for (int b = 0; b < 8; b++)
      if (__builtin_parity(b)) {
        int found = 0;
        for (int r = 0; r < 12; r++) {
          bool ok = true;
          for (int a = 0; a < 27; a++) {
            int v = idx6(a, b, 3);
            if (pres[i][v] == plane(v, 3, r)) {
              ok = false;
              break;
            }
          }
          if (ok) {
            holes[i * 4 + b / 2] = r;
            found++;
          }
        }
        assert(found == 1);
      }
  second.init(888, 888 + 1296);
  for (int b = 0; b < 16; b++)
    if (__builtin_parity(b)) {
      bool have = false;
      for (int r = 0; r < 24; r++) {
        bool ok = true;
        vector<int> t = {881 + b / 2};
        for (int a = 0; a < 81; a++) {
          int w = idx6(a, b, 4);
          if (plane(w, 4, r)) {
            if (occ[w]) {
              ok = false;
              break;
            }
            t.push_back(889 + w);
          }
        }
        if (ok) {
          second.add(-1, t);
          have = true;
        }
      }
      if (!have)
        return false;
    }
  second.planes(holes);
  for (int w = 0; w < 1296; w++)
    if (!occ[w])
      second.real(w, true);
  auto test = [](int *, int n) {
    assert(n == 180);
    return true;
  };
  return second.dfs(0, test);
}
} // namespace Dlx
// Recover all first slices from projection data, then seek one more slice.
namespace Proof {
using namespace Dlx;
using Codes = array<int, 180>;
using Map = array<array<int, 6>, 4>;
Solver first;
set<Codes> seen;
int fulls;
Codes canon(Codes a) {
  int perm[] = {0, 1, 2, 3}, sgn[] = {1, 1, 1, 2};
  vector<int> A;
  for (int w : a)
    if (tags(w, 4) == 0)
      A.push_back(w);
  sort(a.begin(), a.end());
  Codes best = a;
  do {
    for (int u : {1, 2})
      for (int b = 0; b < 27; b++) {
        Map t;
        int offset[4] = {b % 3, b / 3 % 3, b / 9,
                         (b % 3 + b / 3 % 3 + b / 9) % 3};
        for (int i = 0; i < 4; i++)
          for (int x = 0; x < 3; x++)
            t[i][x] = (sgn[i] * sgn[perm[i]] * u * x + offset[i]) % 3;
        bool good = true;
        auto apply = [&](int w) {
          int y = 0;
          for (int i = 3; i >= 0; i--)
            y = y * 6 + t[i][cd(w, perm[i])];
          return y;
        };
        for (int w : A)
          if (!binary_search(a.begin(), a.end(), apply(w))) {
            good = false;
            break;
          }
        if (!good)
          continue;
        int free = 0;
        for (int i = 0; i < 4; i++)
          for (int z = 3; z < 6; z++)
            t[i][z] = z;
        for (int i = 0; i < 4; i++) {
          vector<pair<int, int>> order;
          for (int w : a)
            if (tags(w, 4) == (1 << perm[i]))
              order.push_back({project(apply(w), i), cd(w, perm[i])});
          sort(order.begin(), order.end());
          int c = 3;
          for (int z = 3; z < 6; z++)
            t[i][z] = -1;
          for (auto z : order)
            if (t[i][z.second] == -1)
              t[i][z.second] = c++;
          if (c <= 4)
            free |= 1 << i;
          for (int z = 3; z < 6; z++)
            if (t[i][z] < 0)
              t[i][z] = c++;
        }
        for (int mask = free;; mask = (mask - 1) & free) {
          Map save = t;
          for (int i = 0; i < 4; i++)
            if (mask >> i & 1)
              for (int z = 3; z < 6; z++)
                if (t[i][z] >= 4)
                  t[i][z] = 9 - t[i][z];
          Codes k;
          for (int j = 0; j < 180; j++)
            k[j] = apply(a[j]);
          sort(k.begin(), k.end());
          best = min(k, best);
          t = save;
          if (mask == 0)
            break;
        }
      }
  } while (next_permutation(perm, perm + 4));
  return best;
}
bool got(int *rows, int n) {
  assert(n == 180);
  Codes a;
  copy(rows, rows + n, a.begin());
  sort(a.begin(), a.end());
  static set<Codes> exact;
  if (!exact.insert(a).second)
    return false;
  fulls++;
  if (!seen.insert(canon(a)).second)
    return false;
  if (extend(rows, n)) {
    cerr << "Unexpected pair of slices. No conclusion." << endl;
    exit(2);
  }
  return false;
}
bool allowed(int w, const array<Pair, 6> &v) {
  int b = tags(w, 4), t = pop(b), a = 0;
  for (int i = 0; i < 4; i++)
    a += q[i] * (cd(w, i) % 3);
  if (t == 0)
    return find(mat, mat + nA, a) != mat + nA;
  if (t == 1) {
    auto &x = sing[low(b)][bi[low(b)]];
    return find(x.w, x.w + nloss, a) != x.w + nloss;
  }
  int m = 0;
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < j; i++, m++) {
      if (!(b >> i & 1) || !(b >> j & 1))
        continue;
      int z = cd(w, i) % 3 + 3 * (cd(w, j) % 3);
      int r = 0;
      for (int k = 0; k < 4; k++)
        if (k != i && k != j) {
          int mask = r++ ? v[m].right : v[m].left;
          if (!(b >> k & 1) && ((mask >> (z + 9 * cd(w, k))) & 1) != (t == 3))
            return false;
        }
    }
  return true;
}
void check(const array<Pair, 6> &v) {
  first.init(880, 880);
  first.planes(nullptr);
  for (int w = 0; w < 1296; w++)
    if (allowed(w, v))
      first.real(w, false);
  first.dfs(0, got);
}
} // namespace Proof
// D_q is the three-bit block with bit q zero.  The four-bit block is E.
// Each Triple stores a section of D_q, possible hole planes and projections.
struct Triple {
  int m, h, p[3];
};
vector<Triple> buckets[32768];
int keys[32768];
int vecH[12], vecP[24][3];
int ix(int m) {
  unsigned h = (unsigned(m) * 2654435761u) >> 17;
  while (keys[h] && keys[h] != m)
    h = (h + 1) & 32767;
  return h;
}
int m3[27][3];
int well(int x) {
  return ((x | x >> 3 | x >> 6) & 7) == 7 &&
         ((tr[x] | tr[x] >> 3 | tr[x] >> 6) & 7) == 7;
}
int totalT;
void gt(int m, int a, int b, int c, int u, int n) {
  if (n >= 3 && well(a) && well(b) && well(c)) {
    int k = a + (b << 9) + (c << 18);
    Triple t = {};
    t.m = m;
    for (int j = 0; j < 12; j++)
      if (!(m & vecH[j]))
        t.h |= 1 << j;
    for (int j = 0; j < 24; j++)
      for (int y = 0; y < 3; y++)
        if (!(m & vecP[j][y]))
          t.p[y] |= 1 << j;
    if (t.h) {
      int z = ix(k);
      keys[z] = k;
      buckets[z].push_back(t);
      totalT++;
    }
  }
  if (n < 7)
    for (int j = u; j < 27; j++) {
      if ((a & m3[j][0]) || (b & m3[j][1]) || (c & m3[j][2]))
        continue;
      gt(m | 1 << j, a ^ m3[j][0], b ^ m3[j][1], c ^ m3[j][2], j + 1, n + 1);
    }
}
void prepare() {
  for (int j = 0; j < 27; j++) {
    int x = j % 3, y = j / 3 % 3, z = j / 9;
    m3[j][0] = pairs[x][y];
    m3[j][1] = pairs[x][z];
    m3[j][2] = pairs[y][z];
    for (int k = 0; k < 12; k++)
      if ((x + axis(k) * y + axis(k >> 1) * z + k / 4) % 3 == 0)
        vecH[k] |= 1 << j;
    for (int k = 0; k < 24; k++)
      for (int t = 0; t < 3; t++)
        if ((x + axis(k) * y + axis(k >> 1) * z + k / 8 + axis(k >> 2) * t) %
                3 ==
            0)
          vecP[k][t] |= 1 << j;
  }
  gt(0, 0, 0, 0, 0, 0);
}
U steps[5][10];
struct Projs {
  int n = 0, w[128];
  void push(int x) {
    for (int i = 0; i < n; i++)
      if (w[i] == x)
        return;
    assert(n < 128);
    w[n++] = x;
  }
};
int optsT(int a, int b, int c, Projs &e) {
  int v[3];
  e.n = 0;
  for (int j = 0; j < 3; j++) {
    int h = ((a & 511)) | ((b & 511) << 9) | ((c & 511) << 18);
    v[j] = ix(h);
    if (!keys[v[j]])
      return 0;
    a >>= 9;
    b >>= 9;
    c >>= 9;
  }
  for (auto &x : buckets[v[0]])
    for (auto &y : buckets[v[1]]) {
      int hp = x.p[0] & y.p[1];
      if (!hp || !(x.h & y.h) || (x.m & y.m))
        continue;
      for (auto &z : buckets[v[2]]) {
        if ((z.m & (x.m | y.m)) || !(hp & z.p[2]))
          continue;
        for (int m = x.h & y.h & z.h; m; m &= m - 1) {
          int used = x.m | y.m | z.m | vecH[low(m)];
          int miss = ((1 << 27) - 1) ^ used;
          assert(pop(miss) == 9 - nloss);
          e.push(miss);
        }
      }
    }
  return e.n;
}
bool fillE(int *ms, int h) {
  if (h == 0)
    return true;
  int u = low(ms[3]);
  for (int a = 0; a < 3; a++) {
    int q = u + a * 27, m[4];
    bool ok = true;
    for (int i = 0; i < 4; i++) {
      int b = omit(q, i);
      if (!(ms[i] >> b & 1)) {
        ok = false;
        break;
      }
      m[i] = ms[i] ^ (1 << b);
    }
    if (ok && fillE(m, h - 1))
      return true;
  }
  return false;
}
Projs Z[4];
bool checkE() {
  for (int i = 0; i < Z[0].n; i++)
    for (int j = 0; j < Z[1].n; j++)
      for (int k = 0; k < Z[2].n; k++)
        for (int l = 0; l < Z[3].n; l++) {
          int x[4] = {Z[0].w[i], Z[1].w[j], Z[2].w[k], Z[3].w[l]};
          if (fillE(x, 9 - nloss))
            return true;
        }
  return false;
}
vector<Pair> reps[4][4][15][15];
using Perm = array<int, 3>;
vector<Perm> Pg;
int trans[6][6][512], fixed[4][15];
int applyT(int x, int a, int b) {
  int *t = trans[a][b];
  return t[x & 511] | t[x >> 9 & 511] << 9 | t[x >> 18] << 18;
}
void setupPerms() {
  Perm p = {0, 1, 2};
  do {
    Pg.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      for (int u = 0; u < 512; u++) {
        int v = 0;
        for (int mask = u; mask; mask &= mask - 1) {
          int k = low(mask);
          v |= 1 << (Pg[i][k % 3] + 3 * Pg[j][k / 3]);
        }
        trans[i][j][u] = v;
      }
}
void reduce(int i, int j) {
  for (const auto &a : sing[i])
    for (const auto &b : sing[j]) {
      auto &v = reps[i][j][a.id][b.id];
      v.clear();
      set<U> seen;
      for (auto &s : adj[i][j][a.id][b.id]) {
        U key = (U(s.left) << 27) | s.right;
        if (seen.count(key))
          continue;
        v.push_back(s);
        for (int g = 0; g < (j == 1 ? 6 : 1); g++)
          for (int h = 0; h < 6; h++) {
            bool ok = true;
            for (int u = 0; u < 3; u++)
              if ((a.count[u] && Pg[g][u] != u) ||
                  (b.count[u] && Pg[h][u] != u))
                ok = false;
            if (ok)
              seen.insert((U(applyT(s.left, g, h)) << 27) |
                          applyT(s.right, g, h));
          }
      }
    }
}
void join6() {
  int t = nloss;
  auto &v = steps[t];
  auto &a = reps[0][1][bi[0]][bi[1]], &b = reps[0][2][bi[0]][bi[2]],
       &c = adj[1][2][bi[1]][bi[2]];
  auto &d = reps[0][3][bi[0]][bi[3]], &e = adj[1][3][bi[1]][bi[3]],
       &f = adj[2][3][bi[2]][bi[3]];
  for (auto &p : a)
    for (auto &q : b)
      for (auto &r : c) {
        v[0]++;
        if (!optsT(p.right, q.right, r.right, Z[3]))
          continue;
        v[1]++;
        for (auto &s : d)
          for (auto &u : e) {
            v[2]++;
            if (!optsT(p.left, s.right, u.right, Z[2]))
              continue;
            v[3]++;
            for (auto &w : f) {
              v[4]++;
              if (!optsT(q.left, s.left, w.right, Z[1]))
                continue;
              v[5]++;
              if (!optsT(r.left, u.left, w.left, Z[0]))
                continue;
              v[6]++;
              if (checkE()) {
                v[7]++;

                Proof::check({p, q, r, s, u, w});
              }
            }
          }
      }
}
void go6(int h) {
  if (h == 4) {
    cnt[nloss]++;
    join6();
    return;
  }
  int m = (1 << sing[h].size()) - 1;
  for (int j = 0; j < h; j++)
    m &= cross[j][h][bi[j]];
  for (; m; m &= m - 1) {
    bi[h] = low(m);
    go6(h + 1);
  }
}

int main() {
  init();
  prepare();
  setupPerms();
  for (const auto &a : Corners::generate()) {
    nA = a.size();
    nloss = 27 - nA;
    copy(a.begin(), a.end(), mat);
    ones();
    for (int i = 0; i < 4; i++)
      for (int j = i + 1; j < 4; j++) {
        per(i, j);
        if (i == 0)
          reduce(i, j);
      }
    go6(0);
  }
  for (int i = 0; i <= 4; i++)
    cout << "s=" << i << " tuples of B: " << cnt[i]
         << " complete projection choices: " << steps[i][7] << endl;
  cout << "first slices: " << Proof::fulls
       << ", representatives: " << Proof::seen.size() << endl;
  cout << "DLX nodes: " << Proof::first.nodes << " + " << Dlx::second.nodes
       << endl;
  cout << "No solution with odd binary holes." << endl;
  return 0;
}
