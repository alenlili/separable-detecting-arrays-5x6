// Balanced packings used in the seven-symbol completion problem.
// Run with 30 or 31. A 31-packing has heavy symbol 0 in every column.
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
int n, e;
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
void pairs(int k) {
  for (int j = 0; j < k; j++) {
    P masks{};
    for (int r = 0; r < n; r++) {
      int x = pts[r][j], y = pts[r][k];
      assert((masks[x] & (1 << y)) == 0);
      masks[x] |= 1 << y;
    }
    for (int x : id) {
      int b = 63 ^ masks[x];
      if (x < e) {
        assert(!b);
        miss[j][k][x] = 0;
      } else {
        assert(pop(b) == 1 && low(b) >= e);
        miss[j][k][x] = low(b);
      }
    }
    miss[k][j] = inv(miss[j][k]);
  }
}
int kind[5][5][5];
void colors(int k) {
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++) {
      int t = type.at(mul(miss[k][i], mul(miss[j][k], miss[i][j]))).g;
      kind[i][j][k] = kind[i][k][j] = kind[k][i][j] = kind[j][i][k] =
          kind[j][k][i] = kind[k][j][i] = t;
    }
}
Sig key(A p) {
  Sig a;
  int v = 0;
  for (int k = 2; k < 5; k++)
    for (int j = 1; j < k; j++)
      for (int i = 0; i < j; i++)
        a[v++] = kind[p[i]][p[j]][p[k]];
  return a;
}
using Pack = array<int, 31>;
set<Pack> found;
LL regular, arr, parts, pairsOK, pass, checked, fullcycles, hits;
int g;
void result() {
  pairsOK++;
  pairs(4);
  colors(4);
  Sig base = key(ord);
  if (*min_element(base.begin(), base.end()) < g)
    return;
  pass++;
  A p = ord;
  Sig least = base;
  do {
    Sig z = key(p);
    if (z < least)
      least = z;
  } while (next_permutation(p.begin(), p.end()));
  Pack best{};
  best.fill(7777);
  do {
    if (key(p) != least)
      continue;
    int i = p[0], j = p[1], k = p[2];
    P rel = mul(miss[k][i], mul(miss[j][k], miss[i][j]));
    Conj cc = type.at(rel);
    assert(cc.g == g);
    P roots[5];
    for (int t : ord)
      roots[t] = mul(cc.s, miss[p[t]][i]);
    for (auto s : aut[g]) {
      Pack a{};
      for (int r = 0; r < n; r++) {
        int w = 0;
        for (int t : ord)
          w = w * 6 + s[roots[t][pts[r][p[t]]]];
        a[r] = w;
      }
      sort(a.begin(), a.begin() + n);
      best = min(best, a);
      checked++;
    }
  } while (next_permutation(p.begin(), p.end()));
  if (!found.insert(best).second)
    return;
  fprintf(out, "%d ", n);
  for (int t : least)
    fprintf(out, "%c", 'A' + t);
  fprintf(out, " ");
  for (int i = 0; i < n; i++) {
    int a = best[i], s[5];
    for (int j = 4; j >= 0; j--, a /= 6)
      s[j] = a % 6;
    for (int x : s)
      fputc('0' + x, out);
  }
  fprintf(out, "\n");
  if (found.size() % 1000 == 0)
    fflush(out);
}
vector<U> sets;
vector<int> thru[31], extra;
vector<Part> list;
U nexts[31];
void independent(U a, U m, int k) {
  if (k >= 5) {
    int j = sets.size();
    sets.push_back(m);
    if (k == 6)
      extra.push_back(j);
    else
      for (U v = m; v; v &= v - 1)
        thru[low(v)].push_back(j);
    if (k == 6 || !e)
      return;
  }
  while (pop(a) >= 5 - k + (k == 5)) {
    int i = low(a);
    a &= a - 1;
    independent(nexts[i] & a, m | (1u << i), k + 1);
  }
}
Part path;
LL nodes;
void search(U rem, int h) {
  nodes++;
  if (h == 6) {
    assert(!rem);
    list.push_back(path);
    return;
  }
  int z = low(rem);
  for (int j : thru[z])
    if (!(sets[j] & ~rem)) {
      path[h] = j;
      search(rem ^ sets[j], h + 1);
    }
}
void apply(Part p, int k) {
  for (int j : id)
    for (U m = sets[p[j]]; m; m &= m - 1)
      pts[low(m)][k] = j;
}
void solve() {
  arr++;
  for (int i = 0; i < n; i++) {
    nexts[i] = 0;
    for (int j = i + 1; j < n; j++) {
      bool good = true;
      for (int x = 0; x < 3; x++)
        if (pts[i][x] == pts[j][x])
          good = false;
      if (good)
        nexts[i] |= 1u << j;
    }
  }
  sets.clear();
  extra.clear();
  list.clear();
  for (auto &v : thru)
    v.clear();
  independent(all, 0, 0);
  hits += sets.size();
  fullcycles += extra.size();
  if (!e)
    search(all, 0);
  else
    for (int i : extra) {
      path[0] = i;
      search(all ^ sets[i], 1);
    }
  int L = list.size();
  parts += L;
  // Two partitions give the last two columns exactly when no pair
  // of classes, one from each partition, contains two common rows.
  for (int i = 0; i < L; i++) {
    apply(list[i], 3);
    pairs(3);
    colors(3);
    for (int j = i + 1; j < L; j++) {
      bool ok = true;
      for (int x : list[i]) {
        for (int y : list[j])
          if (pop(sets[x] & sets[y]) > 1) {
            ok = false;
            break;
          }
        if (!ok)
          break;
      }
      if (ok) {
        apply(list[j], 4);
        result();
      }
    }
  }
}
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
    solve();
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
  colors(2);
  automorph();
  for (int k = e; k < 6; k++) {
    row[k] = 1 << k;
    col[k] = 1 << reps[j][k];
  }
  latin(0);
  printf("type %d ", j);
  for (int x : reps[j])
    printf("%d", x);
  printf(
      " stabilizer %lu triples %lld min %lld trans %lld full %lld nodes %lld "
      "arrays4 %lld pairs5 %lld pass %lld checked %lld outputs %lu time %.3f\n",
      (unsigned long)stab.size(), regular, arr, hits, fullcycles, nodes, parts,
      pairsOK, pass, checked, (unsigned long)found.size(),
      clock() / double(CLOCKS_PER_SEC));
  fflush(stdout);
  fflush(out);
}
int main(int argc, char **argv) {
  assert(argc >= 3);
  n = atoi(argv[1]);
  e = n - 30;
  assert(e == 0 || e == 1);
  out = fopen(argv[2], "w");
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
  fclose(out);
}
