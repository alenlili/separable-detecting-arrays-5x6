#ifdef NDEBUG
#error assert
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
#include <vector>
using namespace std;
namespace Omega {
using U = uint64_t;
using LL = long long;
using V = array<int, 6>;
using T = array<int, 3>;
using W = array<int, 4>;
constexpr V J = {0, 1, 2, 3, 4, 5};
constexpr T I = {0, 1, 2};
struct Pair {
  V y, z;
  U m[3];
  void load(const V &a, const V &b) {
    y = a;
    z = b;
    fill_n(m, 3, 0);
    for (int i : J) {
      m[0] |= U(1) << (i * 6 + y[i]);
      m[1] |= U(1) << (i * 6 + z[i]);
      m[2] |= U(1) << (y[i] * 6 + z[i]);
    }
  }
  bool avoids(const Pair &b) const {
    return !((m[0] & b.m[0]) | (m[1] & b.m[1]) | (m[2] & b.m[2]));
  }
};

using L = array<V, 6>;
struct F {
  L s[6];
  vector<Pair> transv[6];
  V y, z;
  void get(int h, int i = 0, int a = 63, int b = 63) {
    if (i == 6) {
      Pair p;
      p.load(y, z);
      transv[h].push_back(p);
      return;
    }
    for (int d = a; d; d &= d - 1) {
      int j = __builtin_ctz(d), k = s[h][i][j];
      if (!(b >> k & 1))
        continue;
      y[i] = j;
      z[i] = k;
      get(h, i + 1, a ^ (1 << j), b ^ (1 << k));
    }
  }
  void read(const char *buf, int axis) {
    for (int i = 0; i < 216; i++) {
      W w{i / 36, i / 6 % 6, i % 6, buf[i] - '0'};
      assert(unsigned(w[3]) < 6);
      int v = w[axis];
      w[axis] = w[3];
      s[v][w[0]][w[1]] = w[2];
    }
    for (int i : J) {
      transv[i].clear();
      get(i);
      assert(transv[i].size() <= 255);
    }
  }
};

struct Color {
  unsigned char allow[90], amount[18][3];
};
struct Packing {
  T faces[90];
  int n[108], line[108][3], root, degree[90], nb[90][6], size;
  LL visits = 0;
  void point(int x, int y, int z) {
    int i = size++;
    faces[i] = T{x, 6 + y, 12 + z};
    for (int k : {6 * x + y, 36 + 6 * x + z, 72 + 6 * y + z}) {
      assert(n[k] < 3);
      line[k][n[k]++] = i;
    }
  }
  // Assign one point, then propagate all newly forced colors.
  bool commit(Color &c, int i, int flag) {
    if (!(c.allow[i] & flag))
      return false;
    if (c.allow[i] == flag)
      return true;
    c.allow[i] = flag;
    int q[90], sz = 1;
    q[0] = i;
    for (int r = 0; r < sz; r++) {
      int a = q[r], f = c.allow[a], b = __builtin_ctz(f);
      for (int plane : faces[a])
        if (++c.amount[plane][b] > 5)
          return false;
      for (int j = 0; j < degree[a]; j++) {
        int v = nb[a][j];
        if (!(c.allow[v] & f))
          continue;
        int h = c.allow[v] ^ f;
        if (!h)
          return false;
        c.allow[v] = h;
        if (!(h & (h - 1)))
          q[sz++] = v;
      }
    }
    return true;
  }
  bool dfs(const Color &c) {
    visits++;
    int a = -1;
    for (int i = 0; i < 90; i++) {
      int w = c.allow[i];
      if (w & (w - 1)) {
        a = i;
        if (w < 7)
          break;
      }
    }
    if (a < 0) {
      for (auto &v : c.amount)
        for (unsigned char h : v)
          assert(h == 5);
      return true;
    }
    for (int u = c.allow[a]; u; u &= u - 1) {
      Color d = c;
      if (commit(d, a, u & -u) && dfs(d))
        return true;
    }
    return false;
  }
  bool test(const L &x, const L &y, const Pair *t[3]) {
    fill_n(n, 108, 0);
    fill_n(degree, 90, 0);
    size = 0;
    for (int h : I)
      for (int i : J)
        point(i, t[h]->y[i], t[h]->z[i]);
    for (int i : J)
      for (int j : J) {
        point(i, j, x[i][j]);
        point(i, j, y[i][j]);
      }
    assert(size == 90);
    for (int k = 0; k < 108; k++) {
      assert(n[k] >= 2);
      for (int j = 0; j < n[k]; j++) {
        int a = line[k][j];
        for (int r = 0; r < n[k]; r++)
          if (j != r)
            nb[a][degree[a]++] = line[k][r];
      }
    }
    Color c{};
    fill_n(c.allow, 90, 7);
    root = t[0]->y[0];
    assert(n[root] == 3);
    for (int h : I)
      if (!commit(c, line[root][h], 1 << h))
        return false;
    return dfs(c);
  }
} work;
LL seen[4], full, single, both, all, hist[4], slot[3];
void visit(const F &f, int bound, int start, int mask, const Pair *t[3]) {
  if (bound == 3) {
    T other{};
    int k = 0;
    for (int h : J)
      if (!(mask >> h & 1))
        other[k++] = h;
    assert(k == 3);
    int good = 0;
    for (int d : I) {
      bool pass =
          work.test(f.s[other[(d + 1) % 3]], f.s[other[(d + 2) % 3]], t);
      good += pass;
      slot[d] += pass;
    }
    hist[good]++;
    single += good;
    both += good >= 2;
    all += good == 3;
    return;
  }
  for (int h = start; h <= 3 + bound; h++) {
    for (const Pair &v : f.transv[h]) {
      bool ok = true;
      for (int i = 0; i < bound; i++)
        if (!t[i]->avoids(v))
          ok = false;
      if (!ok)
        continue;
      t[bound] = &v;
      seen[bound + 1]++;
      visit(f, bound + 1, h + 1, mask | (1 << h), t);
    }
  }
}
void validate(const char *buf) {
  int counts[4][216]{};
  for (int i = 0; i < 216; i++) {
    W w{i / 36, i / 6 % 6, i % 6, buf[i] - '0'};
    assert(unsigned(w[3]) < 6);
    for (int j = 0; j < 4; j++) {
      int key = 0;
      for (int k = 0; k < 4; k++)
        if (k != j)
          key = 6 * key + w[k];
      assert(++counts[j][key] == 1);
    }
  }
}
int run(string cube) {
  ifstream in(cube, ios::binary);
  assert(in);
  F f;
  int n = 0;
  char buf[216];
  const Pair *t[3];
  while (in.read(buf, 216)) {
    validate(buf);
    n++;
    for (int d = 0; d < 4; d++) {
      f.read(buf, d);
      int nonempty = 0;
      for (auto &u : f.transv)
        nonempty += !u.empty();
      if (nonempty < 3)
        continue;
      seen[0]++;
      LL a[4] = {1};
      for (auto &u : f.transv)
        for (int k = 3; k > 0; k--)
          a[k] += a[k - 1] * u.size();
      full += a[3];
      visit(f, 0, 0, 0, t);
    }
    if (n % 10000 == 0)
      cout << n << " choices " << seen[3] << " single " << single << " both "
           << both << endl;
  }
  assert(in.eof() && in.gcount() == 0 && n == 264248);
  cout << n << " full " << full << " nodes";
  for (LL x : seen)
    cout << " " << x;
  cout << " single " << single << " both " << both << endl;
  cout << "slot";
  for (LL x : slot)
    cout << " " << x;
  cout << " histogram";
  for (LL x : hist)
    cout << " " << x;
  cout << " visits " << work.visits << endl;
  assert(full == 11519798272LL && seen[3] == 594851 && all == 0);
  return 0;
}
} // namespace Omega
int main(int argc, char **argv) {
  assert(argc == 2);
  return Omega::run(argv[1]);
}
