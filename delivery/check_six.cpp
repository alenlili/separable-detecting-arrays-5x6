#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
namespace Patched {
using LL = long long;
using U = uint64_t;
using P = array<int, 6>;
using Q = array<int, 7>;
const P F{0, 1, 2, 3, 4, 5};
const U all = (U(1) << 48) - 1;
// Symbols 0..5 are ordinary. The six characters at fixed positions r,c
// determine a permutation in G together with an omitted input.
int gid;
vector<P> perm, G;
int mult[120][120], inv[120], m, N;
U mask[1440], plain[720];
P compose(const P &a, const P &b) {
  P t;
  for (int i : F)
    t[i] = a[b[i]];
  return t;
}
int rankp(const P &a) {
  auto it = lower_bound(G.begin(), G.end(), a);
  assert(it != G.end() && *it == a);
  return it - G.begin();
}
int gaprank(U h) {
  P p;
  for (int i : F) {
    U q = (h >> (6 * i)) & 63;
    assert(q && !(q & (q - 1)));
    p[i] = __builtin_ctzll(q);
  }
  int j = lower_bound(perm.begin(), perm.end(), p) - perm.begin();
  assert(j < 720 && plain[j] == h);
  return N + j;
}
bool keep(P q) {
  if (gid == 120) {
    int r[] = {0, 1, 3, 2, 4};
    for (int a : F)
      if (a < 5)
        for (int b : F)
          if (b < 5)
            for (int c : F)
              if (c < 5)
                for (int d : F)
                  if (d < 5 && (a * d - b * c) % 5) {
                    bool ok = true;
                    for (int j : F) {
                      int x = j == 5 ? a : (a * j + b) % 5,
                          y = j == 5 ? c : (c * j + d) % 5;
                      if (q[j] != (y ? x * r[y] % 5 : 5)) {
                        ok = false;
                        break;
                      }
                    }
                    if (ok)
                      return true;
                  }
    return false;
  }
  int g = gid == 48 ? 2 : 3;
  for (int i = 1; i < 6; i++)
    if (i % g && q[i] / g != q[i - 1] / g)
      return false;
  return true;
}
void init() {
  P p = F;
  do {
    int i = perm.size();
    for (int x : F)
      plain[i] |= U(1) << (6 * x + p[x]);
    perm.push_back(p);
    if (keep(p))
      G.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  m = G.size();
  N = 6 * m;
  assert(m == gid && G[0] == F);
  for (int i = 0; i < m; i++) {
    for (int j = 0; j < m; j++) {
      int q = rankp(compose(G[i], G[j]));
      mult[i][j] = q;
      if (q == 0)
        inv[i] = j;
    }
    for (int x : F) {
      U a = U(1) << (36 + x) | U(1) << (42 + G[i][x]);
      for (int y : F)
        if (y != x)
          a |= U(1) << (6 * y + G[i][y]);
      mask[x * m + i] = a;
    }
  }
  for (int j = 0; j < 720; j++)
    mask[N + j] = plain[j];
}
vector<P> line;
LL steps[7] = {};
int tmpcol[6];
// Choose one cell for each omitted input. The leftover six bits must
// represent the ordinary permutation on the additional star line.
void extend(int d, U used) {
  ++steps[d];
  if (d == 6) {
    P l;
    for (int j : F)
      l[j] = tmpcol[j];
    assert(mask[gaprank(all ^ used)] == (all ^ used));
    line.push_back(l);
    return;
  }
  for (int i = d * m; i < (d + 1) * m; i++)
    if (!(mask[i] & used))
      tmpcol[d] = i, extend(d + 1, used | mask[i]);
}
int trans(int v, int a, int b, bool flip) {
  int x = v / m, q = v % m;
  if (flip)
    x = G[q][x], q = inv[q];
  return G[a][x] * m + mult[b][mult[q][inv[a]]];
}
// Send any one of the six cells to (0,id), optionally after swapping
// the two alphabets. Reorder cells by their new omitted input.
P norm(const P &l) {
  P best = l;
  for (int x : F)
    for (int rev = 0; rev < 2; rev++) {
      int t = l[x] % m;
      int from = rev ? G[t][x] : x;
      for (int a = 0; a < m; a++)
        if (G[a][from] == 0) {
          int b = mult[a][rev ? t : inv[t]];
          P k;
          for (int w : l) {
            int u = trans(w, a, b, rev);
            k[u / m] = u;
          }
          assert(k[0] == 0);
          if (k < best)
            best = k;
        }
    }
  return best;
}
struct Type {
  P l;
  int count;
  bool operator<(const Type &b) const {
    return count != b.count ? count < b.count : l < b.l;
  }
};
vector<Type> classes;
vector<int> cls;
void classify() {
  tmpcol[0] = 0;
  extend(1, mask[0]);
  cout << "group " << gid << " through";
  for (auto n : steps)
    cout << " " << n;
  cout << endl;
  map<P, int> occ;
  vector<P> canonical;
  for (auto &l : line) {
    auto k = norm(l);
    occ[k]++;
    canonical.push_back(k);
  }
  for (auto &v : occ)
    classes.push_back({v.first, v.second});
  sort(classes.begin(), classes.end());
  for (int j = 0; j < (int)classes.size(); j++)
    occ[classes[j].l] = j;
  for (auto &k : canonical)
    cls.push_back(occ[k]);
  cout << "classes " << classes.size() << " sizes";
  for (auto t : classes)
    cout << " " << t.count;
  cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
struct ColSearch {
  vector<Q> data;
  int wd = 0;
  vector<U> positive[6][1440];
  vector<U> v0;
  void reset() {
    data.clear();
    for (auto &a : positive)
      for (auto &v : a)
        vector<U>().swap(v);
  }
  void prepare() {
    wd = (data.size() + 63) / 64;
    v0.assign(wd, ~U(0));
    if (data.size() % 64)
      v0.back() = (U(1) << (data.size() % 64)) - 1;
  }
  const U *valid(int j, int v) {
    auto &a = positive[j - 1][v];
    if (a.empty()) {
      a.assign(wd, 0);
      U x = mask[v];
      for (int k = 0; k < (int)data.size(); k++)
        if (!(x & mask[data[k][j]]))
          a[k >> 6] |= U(1) << (k & 63);
    }
    return a.data();
  }
};
ColSearch option[720];
Q top;
LL rowcount;
void rows(ColSearch &dst, P &l, int d, const P &can, Q &z, int seen) {
  if (d == 6) {
    dst.data.push_back(z);
    return;
  }
  for (int a = can[d] & ~seen; a; a &= a - 1) {
    int j = __builtin_ctz(a);
    z[d] = l[j];
    rows(dst, l, d + 1, can, z, seen | (1 << j));
  }
}
// List all possible rows through u, in the column order fixed by top.
void make_rows(int u, int id) {
  auto &dst = option[u];
  dst.reset();
  int a = 0;
  while (a < m && G[a][0] != u / m)
    a++;
  assert(a < m);
  int b = mult[u % m][a];
  int tr[720];
  for (int i = 0; i < N; i++)
    tr[i] = trans(i, a, b, false);
  assert(tr[0] == u);
  for (int n = 0; n < (int)line.size(); n++)
    if (cls[n] >= id) {
      P l, can{};
      U rem = all;
      for (int j : F) {
        int w = l[j] = tr[line[n][j]];
        assert((rem & mask[w]) == mask[w]);
        rem ^= mask[w];
      }
      if (rem & mask[top[6]])
        continue;
      Q z;
      z[0] = u;
      z[6] = gaprank(rem);
      int ok = 1;
      for (int j = 1; j < 6 && ok; j++) {
        for (int k = 1; k < 6; k++)
          if (!(mask[top[j]] & mask[l[k]]))
            can[j] |= 1 << k;
        ok = can[j];
      }
      if (ok)
        rows(dst, l, 1, can, z, 1);
    }
  dst.prepare();
  rowcount += dst.data.size();
}
LL total = 0, calls[7];
Q result[6];
ofstream out;
void accept() {
  // Reconstruct the 180 ordinary rows and all projections directly.
  int f[4][4][6][6] = {};
  int triples[4][216] = {};
  string s;
  for (int r : F)
    for (int c : F) {
      int u = result[r][c];
      for (int a : F)
        if (a != u / m) {
          int v[] = {r, c, a, G[u % m][a]};
          for (int j = 0; j < 4; j++) {
            s += char(48 + v[j]);
            int p = 0;
            for (int k = 0; k < 4; k++)
              if (k != j)
                p = 6 * p + v[k];
            assert(++triples[j][p] == 1);
            for (int k = 0; k < j; k++)
              f[j][k][v[j]][v[k]]++;
          }
        }
    }
  for (int j = 0; j < 4; j++)
    for (int k = 0; k < j; k++)
      for (int a : F)
        for (int b : F)
          assert(f[j][k][a][b] == 5);
  if (out.is_open())
    out << total << " 0 0 1 " << s << "\n";
  total++;
}
int anchor[6];
vector<U> live[7][6];
int sz[7][6];
inline int pc(U x) { return __builtin_popcountll(x); }
int narrow(int d, int i, const Q &r) {
  auto &dst = option[anchor[i]];
  const U *p[6];
  for (int j = 0; j < 6; j++)
    p[j] = dst.valid(j + 1, r[j + 1]);
  int z = 0;
  U *o = live[d + 1][i].data();
  const U *a = live[d][i].data();
  for (int k = 0; k < dst.wd; k++) {
    o[k] = a[k] & p[0][k] & p[1][k] & p[2][k] & p[3][k] & p[4][k] & p[5][k];
    z += pc(o[k]);
  }
  return z;
}
// Columns 1..5 and the gap (slot 6) are checked by narrow().
// Column 0 has already been selected jointly for all rows.
void join(int d, int open) {
  calls[d]++;
  if (d == 6) {
    accept();
    return;
  }
  int j = __builtin_ctz(open);
  for (int z = open; z; z &= z - 1) {
    int i = __builtin_ctz(z);
    if (sz[d][i] < sz[d][j])
      j = i;
  }
  int rem = open ^ (1 << j);
  auto &a = option[anchor[j]];
  for (int k = 0; k < a.wd; k++)
    for (U m = live[d][j][k]; m; m &= m - 1) {
      const Q &r = a.data[64 * k + __builtin_ctzll(m)];
      int ok = 1;
      for (int z = rem; z; z &= z - 1) {
        int i = __builtin_ctz(z);
        if (!(sz[d + 1][i] = narrow(d, i, r))) {
          ok = 0;
          break;
        }
      }
      if (ok)
        result[j] = r, join(d + 1, rem);
    }
}
void show(int t) {
  cout << "id " << t << " rows " << rowcount << " calls";
  for (int j = 1; j <= 6; j++)
    cout << " " << calls[j];
  cout << " full " << total << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
  out.flush();
}
void run(int t) {
  rowcount = 0;
  auto &a = classes[t];
  result[0] = top = Q{};
  U r = all;
  for (int i : F) {
    r ^= mask[a.l[i]];
    top[i] = a.l[i];
  }
  top[6] = gaprank(r);
  result[0] = top;
  for (int i = m; i < N; i++)
    if (!(mask[i] & mask[0]))
      make_rows(i, t);
  for (int n = 0; n < (int)line.size(); n++)
    if (cls[n] >= t) {
      int ok = 1;
      for (int i = 1; i < 6; i++) {
        anchor[i] = line[n][i];
        auto &b = option[anchor[i]];
        if (!b.wd) {
          ok = 0;
          break;
        }
        for (int d = 1; d <= 6; d++)
          live[d][i].resize(b.wd);
        live[1][i] = b.v0;
        sz[1][i] = b.data.size();
      }
      if (ok)
        join(1, 62);
    }
  show(t);
}
} // namespace Patched
int main(int argc, char **argv) {
  using namespace Patched;
  assert(argc >= 2);
  gid = atoi(argv[1]);
  assert(gid == 48 || gid == 72 || gid == 120);
  init();
  classify();
  int n = argc > 2 ? atoi(argv[2]) : 0,
      v = argc > 3 ? atoi(argv[3]) : classes.size();
  if (argc > 4) {
    out.open(argv[4]);
    assert(out);
  }
  for (int t = n; t < min(v, (int)classes.size()); t++)
    run(t);
  cout << "done " << gid << " " << n << " " << min(v, (int)classes.size())
       << " got " << total << endl;
}
