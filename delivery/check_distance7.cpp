// Difference two from a Latin four-cube of order seven.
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
LL regular, arr, parts, fullcycles, hits, interCount, modified;
int g;
bool paired = false;
vector<U> sets;
vector<int> thru[31], extra;
vector<Part> list;
U nexts[31];
void independent(U a, U m, int k) {
  // In the modified four rows, force one copy of each of the two
  // repeated triples (bits 0 and 2) to share one color.
  if (paired) {
    if ((m & 1) && !(m & 4) && !(a & 4))
      return;
    if ((m & 4) && !(m & 1))
      return;
  }
  if (k >= 5 && (!paired || !(m & 5) || ((m & 5) == 5))) {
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
LL reach[12], emitcount[4];
using Rows = vector<A>;
int dist(const A &a, const A &b) {
  int d = 0;
  for (int i : ord)
    d += a[i] != b[i];
  return d;
}
void emit(int k, Rows b, A c, A d) {
  assert(int(b.size()) == n + 2 && dist(c, d) == (k == 0 ? 2 : 3));
  for (auto &t : b)
    if (c == t || d == t)
      return;
  for (int x = 0; x < int(b.size()); x++)
    for (int y = 0; y < x; y++)
      if (dist(b[x], b[y]) < 2)
        return;
  for (int p : ord)
    for (int q : ord)
      if (p < q) {
        int f[6][6] = {};
        for (auto &v : b)
          f[v[p]][v[q]]++;
        f[c[p]][c[q]]--;
        f[d[p]][d[q]]--;
        for (auto &r : f)
          for (int g : r)
            if (g < 0 || g > 1)
              return;
        for (int h = q + 1; h < 5; h++) {
          int t[6][6][6] = {};
          for (auto &v : b)
            t[v[p]][v[q]][v[h]]++;
          t[c[p]][c[q]][c[h]]--;
          t[d[p]][d[q]][d[h]]--;
          for (auto &r : t)
            for (auto &y : r)
              for (int g : y)
                if (g < 0 || g > 1)
                  return;
        }
      }
  emitcount[k]++;
  fprintf(out, "%d ", k);
  for (auto &w : {c, d})
    for (int i : w)
      fputc('0' + i, out);
  fprintf(out, " ");
  for (auto &w : b)
    for (int i : w)
      fputc('0' + i, out);
  fprintf(out, "\n");
}
A join3(int row, int u, int v) {
  A z = pts[row];
  z[3] = u;
  z[4] = v;
  return z;
}
void four(int p, int q, int r, int t) {
  // The corners of the two disjoint pairs are at distance one from
  // rows p,r respectively. Each other row takes complementary entries.
  auto a = pts[p], b = pts[q], c = pts[r], d = pts[t];
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      if (i != j) {
        A z = a;
        z[i] = b[i];
        A w = c;
        w[j] = d[j];
        bool ok = true;
        for (int h = 0; h < 3; h++)
          if (z[h] != w[h])
            ok = false;
        if (!ok)
          continue;
        reach[4]++;
        Rows B(pts, pts + n);
        A l = z, o = w;
        l[3] = w[3];
        o[3] = z[3];
        B.push_back(l);
        B.push_back(o);
        emit(0, B, z, w);
      }
}
void scanpairs() {
  // Cases I and II use ordinary color classes on the projection.
  int L = list.size();
  for (int i = 0; i < L; i++) {
    apply(list[i], 3);
    for (int j = i + 1; j < L; j++) {
      int mat[6][6] = {};
      U common[6][6];
      int extras = 0, trip = 0;
      int x[4], y[4], u = -1, v = -1;
      for (int a : id)
        for (int b : id) {
          U mask = sets[list[i][a]] & sets[list[j][b]];
          int k = pop(mask);
          if (k > 3)
            goto next;
          mat[a][b] = k;
          common[a][b] = mask;
          if (k == 2) {
            if (extras >= 2)
              goto next;
            x[extras] = a;
            y[extras++] = b;
          }
          if (k == 3) {
            if (trip)
              goto next;
            trip++;
            u = a;
            v = b;
          }
        }
      apply(list[j], 4);
      if (!trip && extras == 2) {
        reach[0]++;
        if (mat[x[0]][y[1]] || mat[x[1]][y[0]])
          goto next;
        U z = common[x[0]][y[0]], w = common[x[1]][y[1]];
        int a = low(z), b = low(z & (z - 1)), c = low(w), d = low(w & (w - 1));
        reach[1]++;
        four(a, b, c, d);
        four(a, b, d, c);
        four(b, a, c, d);
        four(b, a, d, c);
      }
      if (trip) {
        reach[2]++;

        int cand[31], sz = 0;
        for (int k = 0; k < n; k++) {
          auto &a = pts[k];
          if (a[3] == u || a[4] == v || mat[u][a[4]] || mat[a[3]][v])
            continue;
          bool ok = true;
          for (U m = common[u][v]; m; m &= m - 1) {
            auto &b = pts[low(m)];
            int cnt = 0;
            for (int t = 0; t < 3; t++)
              cnt += a[t] == b[t];
            if (cnt != 1)
              ok = false;
          }
          if (ok)
            cand[sz++] = k;
        }
        for (int a = 0; a < sz; a++)
          for (int b = 0; b < a; b++) {
            int h = cand[a], l = cand[b];
            auto c = pts[h], d = pts[l];
            if (dist(c, d) != 5)
              continue;
            if (mat[c[3]][c[4]] + mat[d[3]][d[4]] != 2 + extras)
              continue;
            reach[3]++;
            Rows B(pts, pts + n);
            B[h][3] = u;
            B[l][3] = u;
            B.push_back(join3(h, c[3], v));
            B.push_back(join3(l, d[3], v));
            emit(1, B, join3(h, u, v), join3(l, u, v));
          }
      }
    next:;
    }
  }
}
int makePartitions(bool special) {
  paired = special;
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
  return L;
}
void mixed(A c, A d, const vector<A> &q) {
  for (int i = 0; i < 4; i++)
    pts[i] = i < 2 ? c : d;
  int st = 4;
  for (auto &a : q)
    pts[st++] = a;
  assert(st == n);
  int L = makePartitions(true);
  if (!L)
    return;
  reach[7]++;
  // The second coloring ties copies 0 and 3 together. Renumber the
  // two copies of the second triple to reuse the same partitions.
  auto swap23 = [](U r) {
    return ((r & ~12u) | ((r & 8) >> 1) | ((r & 4) << 1));
  };
  for (int i = 0; i < L; i++) {
    apply(list[i], 3);
    for (int j = i; j < L; j++) {
      bool ok = true;
      for (int a : list[i])
        for (int b : list[j])
          if (pop(sets[a] & swap23(sets[b])) >= 2)
            ok = false;
      if (!ok)
        continue;
      apply(list[j], 4);
      swap(pts[2][4], pts[3][4]);
      assert(pts[0][3] == pts[2][3] && pts[0][4] == pts[3][4]);
      A v = pts[0], u = pts[0];
      Rows B(pts + 1, pts + n);
      for (int h = 0; h < 3; h++) {
        A a = v;
        a[h] = d[h];
        B.push_back(a);
        u[h] = d[h];
      }
      reach[8]++;
      emit(2, B, v, u);
    }
  }
}
void solve() {
  arr++;
  makePartitions(false);
  scanpairs();
  // Case III. Pick the two least-indexed rows in a two-by-two
  // subsquare. Position the distinguished row in all four ways.
  A old[31];
  copy(pts, pts + n, old);
  for (int r = 0; r < n; r++)
    for (int i = r + 1; i < n; i++) {
      const A &a = old[r], &b = old[i];
      int h = -1;
      for (int j = 0; j < 3; j++)
        if (a[j] == b[j])
          h = j;
      if (h < 0)
        continue;
      int l = (h + 1) % 3, t = (h + 2) % 3;
      int j = -1, k = -1;
      for (int z = i + 1; z < n; z++) {
        if (old[z][l] == a[l] && old[z][t] == b[t])
          j = z;
        if (old[z][l] == b[l] && old[z][t] == a[t])
          k = z;
      }
      if (j < 0 || k < 0 || old[j][h] != old[k][h])
        continue;
      interCount++;
      vector<A> q;
      for (int g = 0; g < n; g++)
        if (g != r && g != i && g != j && g != k)
          q.push_back(old[g]);
      for (int ix : {r, i, j, k}) {
        A c = old[ix];
        for (int s = 0; s < 3; s++)
          c[s] = (old[r][s] + old[i][s] + old[j][s] + old[k][s]) / 2 - c[s];
        mixed(c, old[ix], q);
      }
    }
  copy(old, old + n, pts);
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

  automorph();
  for (int k = e; k < 6; k++) {
    row[k] = 1 << k;
    col[k] = 1 << reps[j][k];
  }
  latin(0);
  printf("kind %d triples %lld representatives %lld blocks %lld nodes %lld "
         "time %.3f\n",
         j, regular, arr, interCount, nodes, double(clock()) / CLOCKS_PER_SEC);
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
  assert(arr == (e ? 24418 : 4260));
  assert(emitcount[0] == (e ? 0 : 6) && emitcount[1] == (e ? 0 : 1) &&
         emitcount[2] == (e ? 0 : 1));
  printf(" counts ");
  for (auto x : emitcount)
    printf("%lld ", x);
  printf("\n");
}
