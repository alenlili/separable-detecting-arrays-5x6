// Finite lemma for the lower bound on the number of nonempty intersections.
// One 216-byte cube per record. Independent of the cached transversal lists.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Count = long long;
using P = array<int, 6>;
using L = array<P, 6>;
using T = array<int, 3>;
constexpr P I = {0, 1, 2, 3, 4, 5};
constexpr T J = {0, 1, 2};
Bits bit(int a, int b) { return Bits(1) << (6 * a + b); }
int low(Bits m) { return __builtin_ctzll(m); }
struct Trans {
  P col, sym;
  Bits xy = 0, xz = 0, yz = 0;
  void add(int i, int j, int k) {
    col[i] = j;
    sym[i] = k;
    xy |= bit(i, j);
    xz |= bit(i, k);
    yz |= bit(j, k);
  }
  bool disjoint(const Trans &v) const {
    return !((xy & v.xy) | (xz & v.xz) | (yz & v.yz));
  }
};

// In a reduced square the first row and column are fixed and the last
// row and column are forced. The interior 4 x 4 is a complete key.
struct Book {
  unordered_map<Bits, vector<P>> data;
  void get(const L &a, vector<Trans> &out) {
    P r, c, ri, ci;
    int shift = 6 - a[0][0];
    for (int x : I) {
      r[x] = (a[x][0] + shift) % 6;
      c[x] = (a[0][x] + shift) % 6;
      ri[r[x]] = x;
      ci[c[x]] = x;
    }
    Bits key = 0;
    for (int i = 1; i < 5; i++)
      for (int j = 1; j < 5; j++)
        key = (key << 3) | ((a[ri[i]][ci[j]] + shift) % 6);
    auto pos = data.find(key);
    if (pos == data.end()) {
      vector<P> trans;
      P p = I;
      do {
        int used = 0;
        for (int i : I)
          used |= 1 << a[ri[i]][ci[p[i]]];
        if (used == 63)
          trans.push_back(p);
      } while (next_permutation(p.begin(), p.end()));
      pos = data.emplace(key, move(trans)).first;
    }
    out.clear();
    for (auto &p : pos->second) {
      Trans v;
      int mask = 0;
      for (int i : I) {
        int j = ci[p[r[i]]], z = a[i][j];
        mask |= 1 << z;
        v.add(i, j, z);
      }
      assert(mask == 63);
      out.push_back(v);
    }
  }
} book;
struct Face {
  L z, y, x;
  // A bit identifies one of the 36 cells in this Latin square.
  void build() {
    for (int i : I)
      for (int j : I) {
        int k = z[i][j];
        y[i][k] = j;
        x[j][k] = i;
      }
  }
  Bits neighbors(int i, int j, int k) const {
    return bit(i, j) | bit(i, y[i][k]) | bit(x[j][k], j);
  }
  Bits blocked(const Trans &t) const {
    Bits m = 0;
    for (int i : I)
      m |= neighbors(i, t.col[i], t.sym[i]);
    assert(__builtin_popcountll(m) == 18);
    return m;
  }
};
struct Verify {
  Face g[6];
  vector<Trans> tab[6];
  Count triples = 0, selections = 0, pass = 0, three = 0, good = 0, axes = 0;
  Count histogram[7] = {};
  // R is the forced part outside the proposed 30-point table.
  bool check(const Face &d, const Trans &q, int take, Bits R) {
    assert(__builtin_popcount(take) == 3 && __builtin_popcountll(R) == 9);
    int count[3][6] = {};
    for (int i : I)
      if (take >> i & 1) {
        count[0][i]++;
        count[1][q.col[i]]++;
        count[2][q.sym[i]]++;
      }
    for (int i : I)
      for (int j : I)
        if (!(R & bit(i, j))) {
          count[0][i]++;
          count[1][j]++;
          count[2][d.z[i][j]]++;
        }
    for (auto &row : count)
      for (int v : row)
        if (v != 5)
          return false;
    return true;
  }
  void test(const Face &d, const Trans &q, Bits blocked) {
    selections++;
    Bits patch[6];
    int allowed = 0;
    for (int i : I) {
      patch[i] = d.neighbors(i, q.col[i], q.sym[i]);
      assert(__builtin_popcountll(patch[i]) == 3);
      if (!(patch[i] & blocked))
        allowed |= 1 << i;
    }
    int k = __builtin_popcount(allowed);
    histogram[k]++;
    if (k < 3)
      return;
    pass++;
    for (int w = allowed; w; w = (w - 1) & allowed)
      if (__builtin_popcount(w) == 3) {
        three++;
        Bits rem = 0;
        for (int t = w; t; t &= t - 1)
          rem |= patch[low(t)];
        if (check(d, q, w, rem))
          good++;
      }
  }
  void cases(int i, int j, int k, const Trans &a, const Trans &b,
             const Trans &c) {
    triples++;
    for (int t : I)
      if (t != i && t != j && t != k) {
        auto &d = g[t];
        Bits ma = d.blocked(a), mb = d.blocked(b), mc = d.blocked(c);
        test(d, a, mb | mc);
        test(d, b, ma | mc);
        test(d, c, ma | mb);
      }
  }
  void run() {
    axes++;
    for (int i : I) {
      g[i].build();
      book.get(g[i].z, tab[i]);
    }
    for (int i = 0; i < 4; i++)
      for (int j = i + 1; j < 5; j++)
        for (int k = j + 1; k < 6; k++)
          for (auto &a : tab[i])
            for (auto &b : tab[j])
              if (a.disjoint(b))
                for (auto &c : tab[k])
                  if (a.disjoint(c) && b.disjoint(c))
                    cases(i, j, k, a, b, c);
  }
  void read(const char *p) {
    int seen[4][216] = {};
    for (int m = 0; m < 216; m++) {
      int a[4] = {m / 36, m / 6 % 6, m % 6, p[m] - '0'};
      assert(a[3] >= 0 && a[3] < 6);
      for (int u = 0; u < 4; u++) {
        int key = 0;
        for (int i = 0; i < 4; i++)
          if (u != i)
            key = key * 6 + a[i];
        assert(!seen[u][key]++);
      }
    }
    for (int u = 0; u < 4; u++) {
      for (int m = 0; m < 216; m++) {
        int a[4] = {m / 36, m / 6 % 6, m % 6, p[m] - '0'};
        int f = a[u];
        a[u] = a[3];
        g[f].z[a[0]][a[1]] = a[2];
      }
      run();
    }
  }
  void report(int n) {
    cout << "cubes " << n << " axes " << axes << " triples " << triples
         << " marked " << selections << " eligible";
    for (auto x : histogram)
      cout << " " << x;
    cout << " sets " << pass << " halves " << three << " good " << good
         << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
} test;
// Local positive and negative controls for the last test, without imposing
// the extra two transversals. Use Z2 x Z3 for the Latin square.
void controls() {
  Face d;
  Trans q;
  for (int i : I) {
    for (int j : I)
      d.z[i][j] = 3 * (1 ^ (i / 3) ^ (j / 3)) + (12 - i % 3 - j % 3) % 3;
    q.add(i, i, i < 3 ? i : 3 + (i + 1) % 3);
  }
  d.build();
  assert(__builtin_popcountll(d.blocked(q)) == 18);
  auto verify = [&](int m) {
    Bits R = 0;
    for (int i : I)
      if (m >> i & 1)
        R |= d.neighbors(i, q.col[i], q.sym[i]);
    return test.check(d, q, m, R);
  };
  assert(verify(7) && !verify(11));
}

int main(int argc, char **argv) {
  assert(argc == 2);
  controls();
  ifstream f(argv[1], ios::binary);
  assert(f);
  char p[216];
  int n = 0;
  while (f.read(p, 216)) {
    test.read(p);
    n++;
    if (n % 50000 == 0)
      test.report(n);
  }
  test.report(n);
  assert(f.eof() && f.gcount() == 0 && n == 264248);
  assert(test.axes == 1056992 && test.triples == 594851 &&
         test.selections == 9 * test.triples);
  const Count eligible[7] = {5037469, 302818, 12776, 596, 0, 0, 0};
  for (int k = 0; k < 7; k++)
    assert(test.histogram[k] == eligible[k]);
  assert(test.pass == 596 && test.three == 596 && test.good == 0);
  cout << "verified" << endl;
}
