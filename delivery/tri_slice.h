#pragma once
#ifdef NDEBUG
#error Keep assertions enabled
#endif
// Ordered ordinary rows come first, then the 36 missing triples per direction.
// Index group[0..47] consists precisely of permutations preserving the
// partition.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Stacking {
using U = uint64_t;
using V = array<int, 6>;
using W = array<int, 4>;
using R = array<int, 7>;
const V J = {0, 1, 2, 3, 4, 5};
const W I = {0, 1, 2, 3};
struct Slice {
  int z[7][7][7], m[6][6][2];
  W cells[324];
  int id, k, h, deg;
  int v[4][216];
  int n;
  void set(const W &x) {
    cells[n++] = x;
    assert(z[x[0]][x[1]][x[2]] == -1);
    z[x[0]][x[1]][x[2]] = x[3];
    if (x[2] == 6)
      m[x[0]][x[1]][0] = x[3];
    if (x[3] == 6)
      m[x[0]][x[1]][1] = x[2];
  }
  void build(int a, int b, int c, int d, const string &s) {
    assert(s.size() == 720);
    id = a;
    k = b;
    h = c;
    deg = d;
    for (auto &x : z)
      for (auto &y : x)
        for (auto &w : y)
          w = -1;
    n = 0;
    for (int i = 0; i < 180; i++) {
      W t;
      for (int j : I)
        t[j] = s[4 * i + j] - '0';
      set(t);
    }
    for (int i : I) {
      bool seen[216] = {};
      int cnt = 0;
      for (int j = 0; j < 180; j++) {
        int p = 0;
        for (int l : I)
          if (l != i)
            p = 6 * p + cells[j][l];
        assert(!seen[p]);
        seen[p] = true;
      }
      for (int p = 0; p < 216; p++)
        if (!seen[p]) {
          W t;
          int z = p;
          for (int j = 3; j >= 0; j--)
            if (j == i)
              t[j] = 6;
            else {
              t[j] = z % 6;
              z /= 6;
            }
          set(t);
          cnt++;
        }
      assert(cnt == 36);
    }
    assert(n == 324);
  }
  void reorder(const Slice &s, W p) {
    for (auto &x : z)
      for (auto &y : x)
        for (auto &w : y)
          w = -1;
    n = 0;
    id = s.id;
    k = s.k;
    h = s.h;
    deg = s.deg;
    for (auto &x : s.cells) {
      W v;
      for (int j : I)
        v[j] = x[p[j]];
      set(v);
    }
  }
};
vector<Slice> all;
vector<R> group;
int idx[46656];
int comp[720][720], inv[720];
int tnum(const V &p) {
  int z = 0;
  for (int i : p)
    z = 6 * z + i;
  return z;
}
int num(const V &p) { return idx[tnum(p)]; }
int canon(const R &p) {
  V q;
  copy(p.begin(), p.begin() + 6, q.begin());
  return num(q);
}
int paired;
void init(string file) {
  ifstream f(file);
  assert(f);
  int a, b, c, d;
  string s;
  while (f >> a >> b >> c >> d >> s) {
    assert(a == int(all.size()));
    Slice r;
    r.build(a, b, c, d, s);
    all.push_back(r);
  }
  V p = J;
  for (int pass = 1; pass >= 0; pass--)
    do {
      bool ok = true;
      for (int i = 0; i < 3; i++)
        if (p[i] % 3 != p[i + 3] % 3)
          ok = false;
      if (ok != pass)
        continue;
      idx[tnum(p)] = group.size();
      R q;
      copy(p.begin(), p.end(), q.begin());
      q[6] = 6;
      group.push_back(q);
      if (pass)
        paired = group.size();
    } while (next_permutation(p.begin(), p.end()));
  assert(group.size() == 720 && paired == 48);
  for (int i = 0; i < 720; i++)
    for (int j = 0; j < 720; j++) {
      V q;
      for (int t : J)
        q[t] = group[i][group[j][t]];
      comp[i][j] = num(q);
      if (!comp[i][j])
        inv[j] = i;
    }
}
struct Pair {
  int a, b;
  W p, h;
  Slice v;
  bool read(istream &f) {
    if (!(f >> a >> b))
      return false;
    for (int &i : p)
      if (!(f >> i))
        return false;
    for (int &i : h)
      if (!(f >> i))
        return false;
    assert(a >= 0 && b >= a && size_t(b) < all.size());
    expand();
    return true;
  }
  void expand() {
    v.n = 0;
    for (auto &x : v.z)
      for (auto &w : x)
        for (auto &t : w)
          t = -1;
    for (auto &r : all[b].cells) {
      W t;
      for (int i : I)
        t[i] = group[h[i]][r[p[i]]];
      assert(all[a].z[t[0]][t[1]][t[2]] != t[3]);
      v.set(t);
    }
  }
};

} // namespace Stacking
