#ifdef NDEBUG
#error Compile with assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
using namespace std;
namespace Local {
using B = unsigned char;
using P = array<int, 6>;
using Q = array<int, 4>;
using H = array<B, 216>;
constexpr P X{0, 1, 2, 3, 4, 5};
constexpr Q I{0, 1, 2, 3};
inline int idx(int i, int j, int k) { return (6 * i + j) * 6 + k; }
inline int col(int j, Q p) {
  int a = j;
  for (int k : I)
    if (k != j)
      a = 6 * a + p[k];
  return a;
}
struct Target {
  uint16_t v[4];
  B bit[4];
};
alignas(64) Target row[1296];
uint16_t by[864][6];
void init() {
  for (int k = 0; k < 1296; k++) {
    Q p{k / 216, k / 36 % 6, k / 6 % 6, k % 6};
    for (int i : I) {
      row[k].v[i] = col(i, p);
      row[k].bit[i] = 1 << p[i];
      by[row[k].v[i]][p[i]] = k;
    }
  }
}
struct alignas(32) State {
  B a[864];
};
struct Solver {
  State st[181];
  int path[180];
  long long nodes = 0;
  int forced[2400];
  // Tuple (u,a,b,c,d), first entry fixed. The four blocks of 216 masks
  // describe allowed extensions in a,b,c,d respectively. A missing
  // four-letter projection is represented by an empty mask.
  void setup(const H &h, int u) {
    auto &a = st[0].a;
    B inv[3][216];
    for (int i : X)
      for (int j : X)
        for (int k : X) {
          int z = h[idx(i, j, k)];
          inv[0][idx(j, k, z)] = 1 << i;
          inv[1][idx(i, k, z)] = 1 << j;
          inv[2][idx(i, j, z)] = 1 << k;
        }
    for (int i : X)
      for (int j : X)
        for (int k : X) {
          int t = idx(i, j, k), r = idx(j, k, u), s = idx(k, u, i),
              d = idx(u, i, j);
          a[t] = (h[t] == u ? 0 : 63) &
                 ~(inv[0][t] | (1 << h[r]) | inv[2][s] | inv[1][d]);
          a[t + 216] = (h[r] == i ? 0 : 63) &
                       ~(inv[1][t] | inv[0][r] | (1 << h[s]) | inv[2][d]);
          a[t + 432] = (h[s] == j ? 0 : 63) &
                       ~(inv[2][t] | inv[1][r] | inv[0][s] | (1 << h[d]));
          a[t + 648] = (h[d] == k ? 0 : 63) &
                       ~((1 << h[t]) | inv[2][r] | inv[1][s] | inv[0][d]);
        }
  }
  void check() const {
    int count = 0;
    auto &a = st[0].a;
    for (int i = 0; i < 864; i++) {
      if (a[i]) {
        count++;
        assert(__builtin_popcount(a[i]) >= 2);
      }
    }
    assert(count == 720);
    for (auto &t : row) {
      int z = 0;
      for (int i : I)
        z += bool(a[t.v[i]] & t.bit[i]);
      assert(z == 0 || z == 4);
    }
  }
  void verify() const {
    B seen[864] = {};
    for (int w : path)
      for (int j : I) {
        int k = row[w].v[j];
        assert(!seen[k]);
        seen[k] = 1;
        assert(st[0].a[k] & row[w].bit[j]);
      }
    for (int i = 0; i < 864; i++)
      assert(bool(seen[i]) == bool(st[0].a[i]));
  }
  bool visit(int depth = 0, int high = 0, int start = 0, int shortcut = -1) {
    nodes++;
    if (depth == 180)
      return true;
    const auto &a = st[depth].a;
    while (high && !a[forced[high - 1]])
      high--;
    int k = high ? forced[--high] : shortcut;
    if (k < 0) {
      int best = 7;
      for (int j = start; j < 864; j++)
        if (a[j]) {
          int m = __builtin_popcount(a[j]);
          if (m < best) {
            best = m;
            k = j;
            if (m <= 2)
              break;
          }
        }
      assert(k >= 0);
    }
    assert(a[k]);
    for (unsigned val = a[k]; val; val &= val - 1) {
      // Competing rows differ from the chosen row in one of four
      // coordinates. Remove the other three incidences of each.
      int w = by[k][__builtin_ctz(val)];
      const auto &q = row[w];
      auto &b = st[depth + 1].a;
      memcpy(b, a, sizeof(b));
      int nx = high, pair = -1;
      bool ok = true;
      for (int i : I) {
        int v = q.v[i];
        b[v] = 0;
        for (unsigned r = a[v] ^ q.bit[i]; r; r &= r - 1) {
          auto &p = row[by[v][__builtin_ctz(r)]];
          for (int s : I)
            if (s != i) {
              int h = p.v[s];
              unsigned m = b[h] ^ p.bit[s];
              if (!m) {
                ok = false;
                break;
              }
              b[h] = m;
              if (!(m & (m - 1)))
                forced[nx++] = h;
              else if (__builtin_popcount(m) == 2)
                pair = h;
            }
          if (!ok)
            break;
        }
        if (!ok)
          break;
      }
      if (!ok)
        continue;
      path[depth] = w;
      int low = start;
      while (low < 864 && !b[low])
        low++;
      if (visit(depth + 1, nx, low, pair))
        return true;
    }
    return false;
  }
} fast;
} // namespace Local
