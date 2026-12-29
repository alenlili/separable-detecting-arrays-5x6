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

struct Record {
  int id;
  unsigned char axis, mask, t[4];
};
static_assert(sizeof(Record) == 12, "size");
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

using A = array<int, 18>;

struct Test {
  int p[60][3];
  int parent[60];
  A diff[60];
  int top(int i) { return parent[i] == i ? i : parent[i] = top(parent[i]); }
  vector<A> coeff;
  bool ok(int k, A value) {
    if (k == int(coeff.size()))
      return value == A{};
    for (int sign : {1, -1}) {
      A w = value;
      for (int j = 0; j < 18; j++)
        w[j] += sign * coeff[k][j];
      if (ok(k + 1, w))
        return true;
      if (k == 0)
        break;
    }
    return false;
  }
  // The first 24 points are marked. The other 36 are on a whole Latin square.
  bool test(const L &l, const Pair *t[4]) {
    int n = 0;
    for (int k = 0; k < 4; k++)
      for (int i : J) {
        p[n][0] = i;
        p[n][1] = t[k]->y[i];
        p[n++][2] = t[k]->z[i];
      }
    for (int i : J)
      for (int j : J) {
        p[n][0] = i;
        p[n][1] = j;
        p[n++][2] = l[i][j];
      }
    for (int i = 0; i < 60; i++) {
      parent[i] = i;
      diff[i].fill(0);
    }
    for (int i = 0; i < 24; i++) {
      int hits = 0;
      for (int j = 24; j < 60; j++) {
        int same = 0;
        for (int k : I)
          same += p[i][k] == p[j][k];
        assert(same < 3);
        if (same == 2) {
          parent[top(i)] = top(j);
          hits++;
        }
      }
      assert(hits == 3);
    }
    for (int i = 0; i < 60; i++)
      for (int k : I)
        diff[top(i)][6 * k + p[i][k]] += (i < 24 ? 1 : -1);
    coeff.clear();
    for (auto &w : diff)
      if (w != A{})
        coeff.push_back(w);
    return ok(0, A{});
  }
} tester;
LL seen[5], full, single, both;
void visit(const F &f, int bound, int start, int mask, const Pair *t[4]) {
  if (bound == 4) {
    int good = 0;
    for (int h : J)
      if (!(mask >> h & 1))
        good += tester.test(f.s[h], t);
    single += good;
    both += (good == 2);
    return;
  }
  for (int h = start; h <= 2 + bound; h++) {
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
  const Pair *t[4];
  while (in.read(buf, 216)) {
    validate(buf);
    n++;
    for (int d = 0; d < 4; d++) {
      f.read(buf, d);
      int nonempty = 0;
      for (auto &u : f.transv)
        nonempty += !u.empty();
      if (nonempty < 4)
        continue;
      seen[0]++;
      LL a[5] = {1};
      for (auto &u : f.transv)
        for (int k = 4; k > 0; k--)
          a[k] += a[k - 1] * u.size();
      full += a[4];
      visit(f, 0, 0, 0, t);
    }
    if (n % 50000 == 0)
      cout << n << " choices " << seen[4] << " single " << single << " both "
           << both << endl;
  }
  assert(in.eof() && in.gcount() == 0 && n == 264248);
  cout << n << " full " << full << " nodes";
  for (LL x : seen)
    cout << " " << x;
  cout << " single " << single << " both " << both << endl;
  assert(full == 168624709632LL && seen[4] == 5349 && single == 0 && both == 0);
  return 0;
}
} // namespace Omega
int main(int argc, char **argv) {
  assert(argc == 2);
  return Omega::run(argv[1]);
}
