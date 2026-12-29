// Canonical 30-row triple tables, in the order used in the sign checks.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using LL = long long;
using P = array<int, 6>;
using A = array<int, 5>;
using Part = array<int, 6>;
using Sig = array<int, 10>;
const P id = {0, 1, 2, 3, 4, 5};
const A ord = {0, 1, 2, 3, 4};
constexpr int n = 30, e = 0;
int g;
LL regular, arr;

int low(U a) { return __builtin_ctz(a); }
int pop(U a) { return __builtin_popcount(a); }
U all;
FILE *out;
P inv(P p) {
  P q;
  for (int a : id)
    q[p[a]] = a;
  return q;
}
P mul(P a, P b) {
  for (int &v : b)
    v = a[v];
  return b;
}
struct Conj {
  int g;
  P s;
};
vector<P> perms, reps;
vector<vector<P>> aut;
map<P, Conj> type;
void init() {
  P p = id;
  do {
    perms.push_back(p);
  } while (next_permutation(p.begin() + e, p.end()));
  for (auto v : perms)
    if (!type.count(v)) {
      int t = reps.size();
      reps.push_back(v);
      aut.emplace_back();
      for (auto s : perms) {
        P w = mul(inv(s), mul(v, s));
        type[w] = {t, s};
        if (w == v)
          aut[t].push_back(s);
      }
    }
  assert(type.size() == perms.size());
}
A pts[31];
P miss[5][5];
struct Iso {
  A pi;
  P f[3];
};
vector<Iso> stab;
int positions[6][6], sym[31];
void automorph() {
  A pi = ord;
  stab.clear();
  do {
    int i = pi[0], j = pi[1], k = pi[2];
    P rel = mul(miss[k][i], mul(miss[j][k], miss[i][j]));
    Conj cc = type.at(rel);
    assert(cc.g == g);
    for (auto p : aut[g]) {
      Iso a;
      a.pi = pi;
      for (int t = 0; t < 3; t++)
        a.f[t] = mul(p, mul(cc.s, miss[pi[t]][i]));
      stab.push_back(a);
    }
  } while (next_permutation(pi.begin(), pi.begin() + 3));
}
bool minimal() {
  int c[31];
  for (const auto &a : stab) {
    for (int i = 0; i < n; i++) {
      int x = a.f[0][pts[i][a.pi[0]]], y = a.f[1][pts[i][a.pi[1]]],
          z = a.f[2][pts[i][a.pi[2]]];
      int h = positions[x][y];
      assert(h >= 0);
      c[h] = z;
    }
    if (lexicographical_compare(c, c + n, sym, sym + n))
      return false;
  }
  return true;
}
P row, col;
void latin(int i) {
  if (i == n) {
    regular++;
    if (!minimal())
      return;
    arr++;
    fprintf(out, "%d ", g);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < 3; j++)
        fputc(48 + pts[i][j], out);
    fputc(10, out);
    return;
  }
  int x = pts[i][0], y = pts[i][1];
  for (int m = 63 & ~(row[x] | col[y]); m; m &= m - 1) {
    int b = m & -m;
    row[x] ^= b;
    col[y] ^= b;
    pts[i][2] = sym[i] = low(b);
    latin(i + 1);
    row[x] ^= b;
    col[y] ^= b;
  }
}
void group(int j) {
  g = j;
  row = col = P{};
  miss[0][1] = miss[1][0] = miss[0][2] = miss[2][0] = id;
  miss[1][2] = reps[j];
  miss[2][1] = inv(reps[j]);

  automorph();
  for (int k = e; k < 6; k++) {
    row[k] = 1 << k;
    col[k] = 1 << reps[j][k];
  }
  latin(0);
  printf("type %d triples %lld representatives %lld\n", j, regular, arr);
  fflush(out);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  out = fopen(argv[1], "w");
  assert(out);
  init();
  all = (1u << n) - 1;
  int r = 0;
  for (int i : ord)
    miss[i][i] = id;
  for (int i : id)
    for (int j : id) {
      if (i == j && i >= e) {
        positions[i][j] = -1;
        continue;
      }
      positions[i][j] = r;
      pts[r][0] = i;
      pts[r][1] = j;
      r++;
    }
  assert(r == n);
  for (int j = 0; j < int(reps.size()); j++)
    group(j);
  assert(regular == 240096 && arr == 4260 && !ferror(out));
  assert(fclose(out) == 0);
}
