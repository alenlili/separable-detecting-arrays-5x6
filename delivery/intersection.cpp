#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>

#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
#include <cstdlib>
#ifdef NDEBUG
#error This certificate requires assertions
#endif
// Enumerate the three missing Latin squares A(q,x)=y, B(q,y)=z,
// C(q,x)=z when B(q,A(q,x)) and C(q,x) differ at <=6 places.
namespace triplebound {
using Perm = array<int, 6>;
using Square = array<Perm, 6>;
using Triple = array<Square, 3>;
using Word = array<array<int, 18>, 6>;
using U = uint64_t;
const Perm id = {0, 1, 2, 3, 4, 5};
Perm product(Perm u, Perm v) {
  Perm w;
  for (int i : id)
    w[i] = u[v[i]];
  return w;
}
Perm inverse(Perm u) {
  Perm w;
  for (int i : id)
    w[u[i]] = i;
  return w;
}
Square B;
int col[6];
set<Square> previous;
vector<Square> mainClasses;
long long reduced;
void saveLatin() {
  reduced++;
  if (previous.count(B))
    return;
  mainClasses.push_back(B);
  for (int r : id)
    for (int c : id) {
      Perm sig = id;
      do {
        if (sig[B[r][c]] != 0)
          continue;
        Square M;
        for (int i : id)
          for (int j : id)
            M[sig[B[i][c]]][sig[B[r][j]]] = sig[B[i][j]];
        previous.insert(M);
      } while (next_permutation(sig.begin(), sig.end()));
    }
}
void latin(int i, int j, int open) {
  if (i == 6) {
    saveLatin();
    return;
  }
  if (j == 6) {
    latin(i + 1, 1, 63 ^ (1 << ((i + 1) % 6)));
    return;
  }
  for (int v = open & ~col[j]; v; v &= v - 1) {
    int b = v & -v;
    B[i][j] = __builtin_ctz(v);
    col[j] ^= b;
    latin(i, j + 1, open ^ b);
    col[j] ^= b;
  }
}
void classes() {
  for (int j : id) {
    B[0][j] = B[j][0] = j;
    col[j] = 1 << j;
  }
  latin(1, 1, 61);
  assert(reduced == 9408 && previous.size() == 9408 &&
         mainClasses.size() == 22);
}
int support(Perm p) {
  int r = 0;
  for (int i : id)
    r |= 1 << p[i];
  return r;
}
bool isLatin(const Square &L) {
  for (int i : id) {
    Perm a;
    for (int j : id)
      a[j] = L[j][i];
    if (support(L[i]) != 63 || support(a) != 63)
      return false;
  }
  return true;
}

set<Word> keys[7];
constexpr int limit = 6, low = 2;
long long scans, possible, badsets[4], raw[7][4];
vector<Perm> conjugate[46656];
int permid(Perm a) {
  int r = 0;
  for (int j : a)
    r = r * 6 + j;
  return r;
}
Perm normal(Perm v) {
  int length[7] = {}, vis = 0;
  for (int i : id)
    if (!(vis >> i & 1)) {
      int l = 0;
      for (int j = i; !(vis >> j & 1); j = v[j]) {
        vis |= 1 << j;
        l++;
      }
      length[l]++;
    }
  Perm h = id;
  int b = 0;
  for (int l = 2; l <= 6; l++)
    for (int q = 0; q < length[l]; q++) {
      for (int j = 0; j < l; j++)
        h[b + j] = b + (j + 1) % l;
      b += l;
    }
  return h;
}
void genperm() {
  Perm p = id;
  do {
    int k = permid(p);
    auto t = normal(p);
    Perm s = id;
    do {
      bool ok = true;
      for (int i : id)
        if (s[p[i]] != t[s[i]]) {
          ok = false;
          break;
        }
      if (ok)
        conjugate[k].push_back(s);
    } while (next_permutation(s.begin(), s.end()));
    assert(!conjugate[k].empty());
  } while (next_permutation(p.begin(), p.end()));
}
Square A, T, C;

Word canonical(const Triple &T, int er, int count) {
  Perm M[6][3][3];
  for (int i : id) {
    M[i][0][1] = T[0][i];
    M[i][1][2] = T[1][i];
    M[i][0][2] = T[2][i];
    for (int u = 0; u < 3; u++)
      for (int v = 0; v < u; v++)
        M[i][u][v] = inverse(M[i][v][u]);
  }
  array<int, 3> order = {0, 1, 2};
  Word best{};
  best[0][0] = 7;
  for (int bad : id)
    if (er >> bad & 1)
      do {
        int x = order[0], y = order[1], z = order[2];
        auto u = M[bad][x][y], v = M[bad][y][z], t = M[bad][x][z];
        Perm uv = product(v, u), d = product(inverse(uv), t);
        for (auto &s : conjugate[permid(d)]) {
          Perm ren[3];
          ren[0] = s;
          ren[1] = product(s, inverse(u));
          ren[2] = product(s, inverse(uv));
          Word w;
          int n = count, h = 1;
          for (int i : id) {
            int r = i == bad ? 0 : ((er >> i & 1) ? h++ : n++);
            int k = 0;
            for (auto e : {make_pair(0, 1), make_pair(1, 2), make_pair(0, 2)}) {
              int a = e.first, b = e.second;
              for (int j : id)
                w[r][k + ren[a][j]] = ren[b][M[i][order[a]][order[b]][j]];
              k += 6;
            }
          }
          sort(w.begin() + 1, w.begin() + count);
          sort(w.begin() + count, w.end());
          if (w < best)
            best = w;
        }
      } while (next_permutation(order.begin(), order.end()));
  assert(best[0][0] == 0);
  return best;
}
void save(int er, int m, int cost) {
  if (cost > limit)
    return;
  assert(cost >= low);
  assert(isLatin(C));
  raw[cost][m]++;
  auto w = canonical({A, B, C}, er, m);
  keys[cost].insert(w);
}
// For a possible pair A,B enumerate every choice of the bad rows of C.
// Two distinct permutations cannot differ at exactly one position.
void evaluate() {
  scans++;
  int cm[6] = {};
  int delta = 36;
  for (int q : id)
    for (int j : id) {
      int x = T[q][j] = B[q][A[q][j]];
      cm[j] |= 1 << x;
    }
  for (int v : cm)
    delta -= __builtin_popcount(v);
  if (delta > limit)
    return;
  assert(delta != 0);
  possible++;
  for (int er = 1; er < 64; er++) {
    int m = __builtin_popcount(er);
    if (m * 2 > limit)
      continue;
    int f[6] = {63, 63, 63, 63, 63, 63};
    int r[3], n = 0;
    bool ok = true;
    for (int q : id) {
      if (er >> q & 1) {
        r[n++] = q;
        continue;
      }
      for (int j : id) {
        int v = 1 << T[q][j];
        if (!(f[j] & v)) {
          ok = false;
          break;
        }
        f[j] ^= v;
      }
      if (!ok)
        break;
    }
    if (!ok)
      continue;
    badsets[m]++;
    C = T;
    if (m <= 2) {
      int a = r[0], b = m == 1 ? r[0] : r[1];
      auto rec = [&](auto &go, int j, int used, int used2, int d,
                     int d2) -> void {
        if (d + d2 > limit)
          return;
        if (j == 6) {
          if (d >= 2 && (m == 1 || d2 >= 2))
            save(er, m, d + d2);
          return;
        }
        for (int h = f[j] & ~used; h; h &= h - 1) {
          int u = h & -h;
          C[a][j] = __builtin_ctz(u);
          int v = f[j] ^ u;
          if (used2 & v)
            continue;
          if (m == 2)
            C[b][j] = __builtin_ctz(v);
          go(go, j + 1, used | u, used2 | v, d + (C[a][j] != T[a][j]),
             d2 + (m == 2 && C[b][j] != T[b][j]));
        }
      };
      rec(rec, 0, 0, 0, 0, 0);
    } else {
      assert(m == 3 && limit == 6);
      auto &a = C[r[0]], &b = C[r[1]], &c = C[r[2]];
      for (int i : id)
        for (int j = 0; j < i; j++) {
          swap(a[i], a[j]);
          for (int k : id)
            for (int l = 0; l < k; l++) {
              swap(b[k], b[l]);
              int d = 0;
              for (int x : id) {
                int rem = f[x] ^ (1 << a[x]) ^ (1 << b[x]);
                if (__builtin_popcount(rem) != 1) {
                  d = 99;
                  break;
                }
                c[x] = __builtin_ctz(rem);
                d += c[x] != T[r[2]][x];
              }
              if (d == 2 && support(c) == 63)
                save(er, m, 6);
              swap(b[k], b[l]);
            }
          swap(a[i], a[j]);
        }
    }
  }
}
// B ranges over isotopy representatives. A has first row 012345.
void run() {
  genperm();
  classes();
  int ix = 0;
  for (auto b : mainClasses) {
    B = b;
    for (auto &a : previous) {
      Perm p = id;
      do {
        for (int q : id)
          A[q] = a[p[q]];
        evaluate();
      } while (next_permutation(p.begin() + 1, p.end()));
    }
    cout << ++ix << " possible " << possible << " sizes ";
    for (int d = low; d <= limit; d++)
      cout << keys[d].size() << " ";
    cout << "time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  cout << "total " << scans << " filtered " << possible << " cases "
       << badsets[1] << " " << badsets[2] << " " << badsets[3] << endl;
  for (int d = low; d <= limit; d++) {
    cout << "defect " << d << " raw";
    for (auto n : raw[d])
      cout << " " << n;
    cout << " unique " << keys[d].size() << endl;
  }
}
} // namespace triplebound

#include <algorithm>
#ifdef __AVX2__
#include <immintrin.h>
#endif
// Exact join of six 30-point partial Latin squares by disjointness.
namespace Complete {
using U = uint64_t;
using Row = array<unsigned char, 30>;
using Perm = array<int, 6>;
using Info = array<array<Perm, 3>, 6>;
using PLS = vector<Row>;
int encode(int i, int j, int k) { return 36 * i + 6 * j + k; }
struct Board {
  U v[4];
  void set(int w) { v[w >> 6] |= 1ULL << (w % 64); }
  bool hits(const Board &x) const {
#ifdef __AVX2__
    __m256i a = _mm256_loadu_si256((const __m256i *)v);
    __m256i b = _mm256_loadu_si256((const __m256i *)x.v);
    return !_mm256_testz_si256(a, b);
#else
    return ((x.v[0] & v[0]) | (x.v[1] & v[1]) | (x.v[2] & v[2]) |
            (x.v[3] & v[3])) != 0;
#endif
  }
};
struct Generator {
  int side[6], top[6];
  Row path;
  PLS all;
  void fill(int a, int n) {
    if (a == 36) {
      assert(n == 30);
      all.push_back(path);
      return;
    }
    int i = a / 6, j = a % 6;
    if (i == j) {
      fill(a + 1, n);
      return;
    }
    int opts = 63 & ~(side[i] | top[j]);
    for (; opts; opts &= opts - 1) {
      int b = opts & -opts;
      side[i] |= b;
      top[j] |= b;
      path[n] = 6 * a + __builtin_ctz(opts);
      fill(a + 1, n + 1);
      side[i] ^= b;
      top[j] ^= b;
    }
  }
  void generate(const Perm &D) {
    all.clear();
    for (int i = 0; i < 6; i++) {
      side[i] = 1 << D[i];
      top[i] = 1 << i;
    }
    fill(0, 0);
  }
} picker;
Info data;
constexpr int MAX = 65536;
using Id = uint16_t;
struct Pool {
  int size, L;
  vector<Board> masks;
  vector<Row> code;
  vector<U> bans[216];
  void setup(int q, const PLS &v) {
    size = v.size();
    assert(size > 0 && size < MAX);
    L = (size + 63) / 64;
    masks.assign(size, Board{});
    code.resize(size);
    for (auto &a : bans)
      a.assign(L, 0);
    int tr[216];
    auto &A = data[q][0];
    auto &B = data[q][1];
    for (int w = 0; w < 216; w++)
      tr[w] = encode(w / 36, A[w / 6 % 6], B[A[w % 6]]);
    for (int h = 0; h < size; h++) {
      for (int j = 0; j < 30; j++) {
        int w = tr[v[h][j]];
        code[h][j] = w;
        masks[h].set(w);
        bans[w][h / 64] |= 1ULL << (h % 64);
      }
    }
  }
  // All candidates avoiding a selected set of thirty words.
  int get(const Row &r, Id *out) const {
    U t[MAX / 64];
    const U *b = bans[r[0]].data();
    for (int i = 0; i < L; i++)
      t[i] = b[i];
    for (int j = 1; j <= 28; j += 4) {
      const U *u = bans[r[j]].data(), *v = bans[r[j + 1]].data();
      const U *w = bans[r[j + 2]].data(), *x = bans[r[j + 3]].data();
      for (int i = 0; i < L; i++)
        t[i] |= u[i] | v[i] | w[i] | x[i];
    }
    t[L - 1] |= ~0ULL << ((size - 1) % 64) << 1;
    int n = 0;
    for (int i = 0; i < L; i++) {
      for (U v = ~(t[i] | bans[r[29]][i]); v; v &= v - 1)
        out[n++] = 64 * i + __builtin_ctzll(v);
    }
    return n;
  }
} pool[6];

vector<array<int, 216>> autos;
using Tup = array<int, 3>;
Tup unpack(int w) { return {w / 36, w / 6 % 6, w % 6}; }
void symmetry() {
  autos.clear();
  // A triple is encoded here by its forbidden pair graph, not by a change of
  // conventions.
  auto flags = [&](int q, Tup a) {
    return int(data[q][0][a[0]] == a[1]) + int(data[q][1][a[1]] == a[2]) +
           int(data[q][2][a[0]] == a[2]);
  };
  array<array<int, 216>, 6> counts;
  for (int q = 0; q < 6; q++)
    for (int w = 0; w < 216; w++)
      counts[q][w] = flags(q, unpack(w));
  auto orig = counts;
  sort(orig.begin(), orig.end());
  Tup perm = {0, 1, 2};
  do {
    // First two target maps have to remain the identity after relabeling.
    int p[3][3][6];
    for (int x = 0; x < 6; x++) {
      p[0][1][x] = p[1][0][x] = p[1][2][x] = p[2][1][x] = x;
      p[0][2][x] = data[0][2][x];
      p[2][0][data[0][2][x]] = x;
    }
    Perm s = {0, 1, 2, 3, 4, 5};
    do {
      Perm rel[3];
      rel[0] = s;
      for (int h = 1; h < 3; h++)
        for (int i = 0; i < 6; i++)
          rel[h][p[perm[h - 1]][perm[h]][i]] = rel[h - 1][i];
      bool ok = true;
      for (int i = 0; i < 6; i++)
        if (rel[2][p[perm[0]][perm[2]][i]] != data[0][2][rel[0][i]])
          ok = false;
      if (!ok)
        continue;
      array<int, 216> im;
      auto copy = counts;
      for (int w = 0; w < 216; w++) {
        auto a = unpack(w);
        int z = im[w] =
            encode(rel[0][a[perm[0]]], rel[1][a[perm[1]]], rel[2][a[perm[2]]]);
        for (int q = 0; q < 6; q++)
          copy[q][z] = counts[q][w];
      }
      if (copy[0] != counts[0])
        continue;
      sort(copy.begin(), copy.end());
      if (copy == orig)
        autos.push_back(im);
    } while (next_permutation(s.begin(), s.end()));
  } while (next_permutation(perm.begin(), perm.end()));
  assert(!autos.empty());
}
bool canonicalRow(int j) {
  auto a = pool[0].code[j];
  sort(a.begin(), a.end());
  for (auto &f : autos) {
    Row b;
    for (int k = 0; k < 30; k++)
      b[k] = f[a[k]];
    sort(b.begin(), b.end());
    if (b < a)
      return false;
  }
  return true;
}

Id cand[7][6][MAX];
int num[7][6], choice[6];
Board cache[6][MAX];
int order[6] = {0, 1, 2, 3, 4, 5};
long long vis[7], checks;

bool dfs(int d) {
  vis[d]++;
  if (d == 6) {
    cout << "slice ";
    for (int q = 0; q < 6; q++)
      for (int w : pool[q].code[choice[q]])
        cout << q << w / 36 << w / 6 % 6 << w % 6;
    cout << endl;
    return false;
  }
  int before[6];
  copy(order, order + 6, before);
  for (int i = d + 1; i < 6; i++)
    for (int j = i; j > d && num[d][order[j]] < num[d][order[j - 1]]; j--)
      swap(order[j], order[j - 1]);
  int a = order[d];
  for (int k = 0; k < num[d][a]; k++) {
    int t = d == 1 ? k : cand[d][a][k];
    choice[a] = cand[1][a][t];
    const auto &v = cache[a][t];
    int p = d + 1;
    for (; p < 6; p++) {
      int b = order[p], n = 0;
      Id *in = cand[d][b], *out = cand[d + 1][b];
      int m = num[d][b];
      const Board *ms = cache[b];
      if (d == 1) {
        int i = 0;
        for (; i + 4 <= m; i += 4) {
          int mask = (!v.hits(ms[i])) | ((!v.hits(ms[i + 1])) << 1) |
                     ((!v.hits(ms[i + 2])) << 2) | ((!v.hits(ms[i + 3])) << 3);
          for (; mask; mask &= mask - 1)
            out[n++] = i + __builtin_ctz(mask);
        }
        for (; i < m; i++)
          if (!v.hits(ms[i]))
            out[n++] = i;
      } else {
        for (int i = 0; i < m; i++) {
          int h = in[i];
          out[n] = h;
          n += !v.hits(ms[h]);
        }
      }
      checks += m;
      num[d + 1][b] = n;
      if (!n)
        break;
    }
    if (p == 6 && dfs(d + 1))
      return true;
  }
  copy(before, before + 6, order);
  return false;
}
void solve(int rec) {
  assert(data[0][0] == triplebound::id && data[0][1] == triplebound::id);
  for (int i = 0; i < 6; i++) {
    Perm inv, D;
    auto &r = data[i];
    for (int x = 0; x < 6; x++)
      inv[r[1][r[0][x]]] = x;
    for (int x = 0; x < 6; x++)
      D[x] = inv[r[2][x]];
    picker.generate(D);
    pool[i].setup(i, picker.all);
  }
  symmetry();
  fill(vis, vis + 7, 0LL);
  checks = 0;
  for (int j = 0; j < pool[0].size; j++) {
    if (!canonicalRow(j))
      continue;
    vis[0]++;
    choice[0] = j;
    for (int a = 1; a < 6; a++) {
      int n = num[1][a] = pool[a].get(pool[0].code[j], cand[1][a]);
      for (int k = 0; k < n; k++) {
        int u = cand[1][a][k];
        cache[a][k] = pool[a].masks[u];
      }
    }
    if (dfs(1))
      break;
  }
  cout << "case " << rec << " aut " << autos.size() << " visits ";
  for (auto h : vis)
    cout << h << " ";
  cout << "checks " << checks << " solutions " << vis[6] << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Complete

int main(int argc, char **argv) {
  int start = 2, end = 6;
  if (argc > 1) {
    start = end = atoi(argv[1]);
    if (argc > 2 || start < 2 || start > 6)
      return 1;
  }
  triplebound::run();
  for (int d = start; d <= end; d++) {
    long long v[7] = {}, total = 0;
    int n = 0;
    for (const auto &w : triplebound::keys[d]) {
      for (int i = 0; i < 6; i++)
        for (int j = 0; j < 3; j++)
          for (int x = 0; x < 6; x++)
            Complete::data[i][j][x] = w[i][j * 6 + x];
      Complete::solve(++n);
      for (int i = 0; i < 7; i++)
        v[i] += Complete::vis[i];
      total += Complete::checks;
    }
    assert(v[6] == (d == 6 ? 16 : 0));
    cout << "completed defect " << d << " profiles " << n << " counts ";
    for (auto x : v)
      cout << x << " ";
    cout << " checks " << total << " solutions " << v[6] << endl;
  }
}
