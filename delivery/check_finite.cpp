// Compile with assertions enabled. See the accompanying proof for the
// checkpoints.
#ifdef NDEBUG
#error Enable assertions for this exhaustive verification.
#endif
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
#include <map>
#include <set>
#include <vector>
using namespace std;
#include <string>
#ifdef NDEBUG
#error Do not disable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
namespace Cube {
using P = array<int, 6>;
using Q = array<int, 4>;
using U = uint64_t;
constexpr P ids{0, 1, 2, 3, 4, 5};
vector<P> labels;
int scaling[144][5], normalize[144], inf[144], compact[144], expand[36];
int num[46656];
int rankp(P p) {
  int j = 0;
  for (int t : p)
    j = j * 6 + t;
  return j;
}
int scaled(int k, int a) { return k == 5 ? 5 : a * k % 5; }
constexpr int width = 81;
alignas(32) U ok[720][width];
alignas(32) unsigned char fits[36][144][720];

int maxsum(P p, int a, int b) {
  int nt[5] = {};
  int best = 0;
  for (int x : ids) {
    int y = p[x], s = labels[a][x], t = labels[b][y];
    if (s < 5 && t < 5)
      best = max(best, ++nt[(s + t) % 5]);
  }
  return best;
}
void setup() {
  P p = ids;
  int k = 0;
  do {
    num[rankp(p)] = k++;
    if (p[p[0] == 5] == 0)
      labels.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  sort(labels.begin(), labels.end(), [](P a, P b) {
    int i = find(a.begin(), a.end(), 5) - a.begin(),
        j = find(b.begin(), b.end(), 5) - b.begin();
    return i != j ? i < j : a < b;
  });
  assert(k == 720 && labels.size() == 144);
  int t = 0;
  for (int i = 0; i < 144; i++) {
    P a = labels[i];
    inf[i] = find(a.begin(), a.end(), 5) - a.begin();
    assert(inf[i] == i / 24);
    int y = a[inf[i] < 2 ? 2 : 1];
    for (int j = 1; j <= 4; j++) {
      P b = a;
      for (int x : ids)
        b[x] = scaled(a[x], j);
      int m = find(labels.begin(), labels.end(), b) - labels.begin();
      assert(m < 144);
      scaling[i][j] = m;
      if (y * j % 5 == 1)
        normalize[i] = j;
    }
    if (y == 1)
      compact[i] = t, expand[t++] = i;
    else
      compact[i] = -1;
  }
  assert(t == 36);
  k = 0;
  do {
    for (int a = 0; a < 36; a++)
      for (int b = 0; b < 144; b++) {
        if (maxsum(p, expand[a], b) > 2)
          continue;
        int h = 144 * a + b;
        fits[a][b][k] = 1;
        ok[k][h / 64] |= 1ULL << (h % 64);
      }
    k++;
  } while (next_permutation(p.begin(), p.end()));
}

constexpr Q roles[6] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2},
                        {1, 2, 0, 3}, {1, 3, 0, 2}, {2, 3, 0, 1}};
struct Grid {
  P raw[6][6];
  int index[6][6];
  const U *table[6][6];
  void finish() {
    for (int i : ids)
      for (int j : ids) {
        auto &p = raw[i][j];
        int flags = 0;
        for (int h : p) {
          assert(h >= 0 && h < 6);
          flags |= 1 << h;
        }
        assert(flags == 63);
        int v = index[i][j] = num[rankp(p)];
        table[i][j] = ok[v];
      }
  }
  bool allows(int a, int b, int x, int y) const {
    if (compact[a] < 0) {
      int d = normalize[a];
      a = scaling[a][d];
      b = scaling[b][d];
    }
    auto &flags = fits[compact[a]][b];
    for (int i : ids)
      if (i != x)
        for (int j : ids)
          if (j != y)
            if (!flags[index[i][j]])
              return false;
    return true;
  }
};
Grid g[6];
long long counts[10];
long long totals[10];
long long classes = 0;
int it;
void accept(const string &, Q);
string raw;
void emit(Q l) {
  for (int k = 0; k < 6; k++) {
    auto r = roles[k];
    for (int i : ids)
      if (i != inf[l[r[2]]])
        for (int j : ids)
          if (j != inf[l[r[3]]]) {
            assert(maxsum(g[k].raw[i][j], l[r[0]], l[r[1]]) <= 2);
          }
  }
  counts[4]++;
  accept(raw, l);
}
struct Bundle {
  U mat[6][6][width + 1];
  uint32_t get(int i, int j, int a, int y) const {
    int t = 144 * a + 24 * y, s = t / 64, b = t % 64;
    U v = mat[i][j][s] >> b;
    if (b > 40)
      v |= mat[i][j][s + 1] << (64 - b);
    return v & 0xFFFFFF;
  }
  void make(const Grid &v) {
    for (int h = 0; h < width; h++) {
      U row[6][6];
      for (int i : ids) {
        U f = ~0ULL, e = ~0ULL;
        for (int j : ids) {
          row[i][j] = f;
          f &= v.table[i][j][h];
        }
        for (int j = 5; j > 0; j--) {
          e &= v.table[i][j][h];
          row[i][j - 1] &= e;
        }
      }
      for (int y : ids) {
        U before[6], f = ~0ULL, e = ~0ULL;
        for (int i : ids)
          before[i] = f, f &= row[i][y];
        for (int x = 5; x >= 0; x--) {
          mat[x][y][h] = before[x] & e;
          e &= row[x][y];
        }
      }
    }
  }
} cache[6];
void fast() {
  for (int i = 0; i < 10; i++)
    counts[i] = 0;
  for (int k = 0; k < 6; k++)
    cache[k].make(g[k]);
  for (int x : ids)
    for (int y : ids)
      for (int h = 0; h < width; h++) {
        U bits = cache[0].mat[x][y][h];
        counts[0] += __builtin_popcountll(bits);
        for (; bits; bits &= bits - 1) {
          int t = h * 64 + __builtin_ctzll(bits);
          int u = t / 144, a = expand[u], b = t % 144;
          uint32_t cm = cache[1].get(inf[b], y, u, x);
          if (!cm)
            continue;
          int C[24], n = 0;
          int mult = normalize[b], ib = compact[scaling[b][mult]];
          uint32_t z = cache[3].get(inf[a], y, ib, x);
          if (!z)
            continue;
          for (; cm; cm &= cm - 1) {
            int c = 24 * x + __builtin_ctz(cm);
            if (z >> (scaling[c][mult] % 24) & 1)
              C[n++] = c;
          }
          if (!n)
            continue;
          counts[1] += n;
          z = cache[4].get(inf[a], x, ib, y);
          for (uint32_t dm = cache[2].get(inf[b], x, u, y); dm; dm &= dm - 1) {
            int d = 24 * y + __builtin_ctz(dm);
            if (!(z >> (scaling[d][mult] % 24) & 1))
              continue;
            counts[2]++;
            for (int i = 0; i < n; i++) {
              counts[3]++;
              int c = C[i];
              if (g[5].allows(c, d, inf[a], inf[b]))
                emit({a, b, c, d});
            }
          }
        }
      }
  classes += counts[4] > 0;
  for (int i = 0; i < 10; i++)
    totals[i] += counts[i];
}

void ingest() {
  for (auto &z : g)
    for (auto &row : z.raw)
      for (auto &v : row)
        v.fill(-1);
  for (int t = 0; t < 216; t++) {
    Q q{t / 36, t / 6 % 6, t % 6, raw[t] - '0'};
    assert(q[3] >= 0 && q[3] < 6);
    for (int k = 0; k < 6; k++) {
      auto &r = roles[k];
      g[k].raw[q[r[2]]][q[r[3]]][q[r[0]]] = q[r[1]];
    }
  }
  for (auto &z : g)
    z.finish();
}
void log() {
  cout << "processed " << it << " stages";
  for (int i = 0; i < 5; i++)
    cout << " " << totals[i];
  cout << " classes " << classes << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
} // namespace Cube
namespace Cube {
using A = Q;
using L = P;
constexpr A id{0, 1, 2, 3};
int enc(A x) { return (x[0] * 6 + x[1]) * 6 + x[2]; }
int sub(int x, int y, int m) { return x == 5 ? 5 : (5 + x - y) * m % 5; }
using Latin = array<A, 216>;
Latin read(string s, A lab) {
  Latin v{};
  for (int i = 0; i < 216; i++) {
    A q{i / 36, i / 6 % 6, i % 6, s[i] - '0'};
    for (int j : id)
      v[i][j] = labels[lab[j]][q[j]];
  }
  return v;
}
struct Canon {
  Latin base;
  int rc;
  int shifts[4][5][4];
  void init(string s, A lab) {
    base = read(s, lab);
    A one{};
    bool corner = false;
    for (auto w : base) {
      if (count(w.begin(), w.end(), 5) == 4)
        corner = true;
      if (count(w.begin(), w.end(), 5) == 3)
        for (int i : id)
          if (w[i] < 5)
            one[i] = w[i];
    }
    rc = corner ? 5 : 1;
    if (corner) {
      for (auto w : base)
        if (count(w.begin(), w.end(), 5) == 2) {
          for (int j : id)
            if (w[j] < 5)
              for (int i : id)
                if (w[i] < 5)
                  shifts[j][w[j]][i] = w[i];
        }
    } else
      for (int j : id)
        for (int i : id)
          shifts[j][0][i] = one[i];
  }
  string rep(A p, int scale) {
    string v(216, '9'), u;
    for (int i = 0; i < rc; i++) {
      auto s = shifts[p[0]][i];
      for (auto w : base) {
        A y;
        for (int j : id)
          y[j] = sub(w[p[j]], s[p[j]], scale);
        v[enc(y)] = char(48 + y[3]);
      }
      if (!i || v < u)
        u = v;
    }
    return u;
  }
};

set<string> distinct;
map<string, vector<string>> sortedOrbits;
void accept(const string &s, Q lab) {
  Canon g;
  g.init(s, lab);
  string start = g.rep(id, 1);
  if (distinct.count(start))
    return;
  A p = id;
  set<string> v;
  do {
    for (int m = 1; m < 5; m++) {
      string u = g.rep(p, m);
      v.insert(u);
    }
  } while (next_permutation(p.begin(), p.end()));
  for (auto &z : v)
    assert(distinct.insert(z).second);
  sortedOrbits[*v.begin()] = {v.begin(), v.end()};
}
void scan(int argc, char **argv) {
  setup();
  raw.resize(216);
  for (int f = 1; f < argc; f++) {
    ifstream in(argv[f], ios::binary);
    assert(in);
    while (in.read(&raw[0], 216)) {
      ingest();
      fast();
      it++;
      if (it % 50000 == 0)
        Cube::log();
    }
    assert(in.eof() && !in.gcount());
  }
  Cube::log();
  cout << "orbits " << sortedOrbits.size() << " ordered " << distinct.size()
       << endl;
  assert(it == 264248 && classes == 409 && sortedOrbits.size() == 628 &&
         distinct.size() == 27258);
}
} // namespace Cube

namespace Join5 {
using P = array<int, 5>;
using U = uint64_t;
using Bits = array<U, 10>;
const P I{0, 1, 2, 3, 4};
const int N = 625;
P pts[N];
int add[N][N], negate5[N];
int key[N][10];
int encode(P p) { return ((p[0] * 5 + p[1]) * 5 + p[2]) * 5 + p[3]; }
void init() {
  for (int i = 0; i < N; i++) {
    P p{i / 125, i / 25 % 5, i / 5 % 5, i % 5, 0};
    p[4] = (20 - p[0] - p[1] - p[2] - p[3]) % 5;
    pts[i] = p;
    int z = 0;
    for (int a : I)
      for (int b : I)
        if (a < b) {
          int t = 0;
          for (int j : I)
            if (j != a && j != b)
              t = t * 5 + p[j];
          key[i][z] = z * 125 + t;
          z++;
        }
  }
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      P p;
      for (int a : I)
        p[a] = (pts[i][a] + pts[j][a]) % 5;
      add[i][j] = encode(p);
      if (!add[i][j])
        negate5[i] = j;
    }
}
struct Hole {
  uint16_t C[105];
  uint8_t used[N]{};
  bool ban[N]{};
  int n = 0, blocked = 0;
  int parent;
  void fill(string s, int miss, int label) {
    parent = label;
    uint8_t cnt[1250]{};
    for (int t = 0; t < 216; t++) {
      int vals[4] = {t / 36, t / 6 % 6, t % 6, s[t] - 48};
      if (*max_element(vals, vals + 4) >= 5)
        continue;
      P q{};
      int k = 0, z = 20;
      for (int i : I)
        if (i != miss) {
          q[i] = vals[k++];
          z -= q[i];
        }
      q[miss] = z % 5;
      int w = encode(q);
      assert(n < 105 && !used[w]);
      C[n++] = w;
      used[w] = 1;
      for (auto r : key[w]) {
        cnt[r]++;
        assert(cnt[r] <= 2);
      }
    }
    assert(n == 104 || n == 105);
    for (int i = 0; i < N; i++) {
      if (used[i])
        continue;
      for (int k : key[i])
        if (cnt[k] >= 2) {
          ban[i] = 1;
          blocked++;
          break;
        }
    }
    for (int i = 1; i < n; i++)
      swap(C[i], C[(i * 15173 + 59) % (i + 1)]);
  }
};
vector<Hole> A, B;

using namespace std;
namespace Fin {
using U = uint32_t;
using P = array<int, 3>;
constexpr P I{0, 1, 2};
int wt(U v) { return __builtin_popcount(v); }

int mod(int a) { return (a + 25) % 5; }
P point(int x) { return {x / 5, x % 5, mod(-x / 5 - x % 5)}; }
U line[3][5];
void init() {
  for (int k = 0; k < 25; k++) {
    P p = point(k);
    for (int i : I)
      line[i][p[i]] |= 1u << k;
  }
}
struct Pattern {
  U F, a[3];
  int q[3], c;
};
vector<Pattern> reg;
long long base[5], sol[5], feas[5];
long long check(U F) {
  U miss[3]{};
  int t = 10 - wt(F);
  assert(t >= 0 && t <= 3);
  base[t]++;
  for (int i : I)
    for (int j = 0; j < 5; j++) {
      U x = line[i][j] & F;
      if (wt(x) > 2)
        return 0;
      if (wt(x) == 1)
        miss[i] |= x;
    }
  feas[t]++;
  vector<U> can[3];
  for (int i : I) {
    int b = (i + 1) % 3, c = (i + 2) % 3;
    U w0 = F ^ miss[b], w1 = F ^ miss[c];
    for (U h = F; h; h = (h - 1) & F) {
      int sz = wt(h);
      if (sz < max(3, 5 - t) || sz > min(5, 6 - t))
        continue;
      if (wt(h & w0) * 2 != wt(w0) || wt(h & w1) * 2 != wt(w1))
        continue;
      bool ok = true;
      for (int j = 0; j < 5; j++)
        if (wt(h & line[b][j]) > 1 || wt(h & line[c][j]) > 1) {
          ok = false;
          break;
        }
      if (ok)
        can[i].push_back(h);
    }
    if (!can[i].size())
      return 0;
  }
  int z = 0;
  for (U a : can[0])
    for (U b : can[1]) {
      if ((a & b) & miss[2])
        continue;
      U k2 = miss[2] & ~(a | b);
      if (wt(k2) > 1)
        continue;
      for (U c : can[2]) {
        if (((b & c) & miss[0]) || ((a & c) & miss[1]))
          continue;
        U k[3] = {miss[0] & ~(b | c), miss[1] & ~(a | c), k2};
        if (wt(k[0]) > 1 || wt(k[1]) > 1)
          continue;
        int v = wt(k[0]) + wt(k[1]) + wt(k2);
        if (v != t && !(v == 0 && t == 2))
          continue;
        Pattern x{F, {a, b, c}, {-1, -1, -1}, int(v != t)};
        for (int i : I) {
          if (k[i])
            x.q[i] = point(__builtin_ctz(k[i]))[i];
          assert(wt(x.a[i]) + v - wt(k[i]) + x.c == 5);
        }
        sol[x.c ? 4 : t]++;
        z++;
        reg.push_back(x);
      }
    }
  return z;
}
void build(int r = 0, U F = 0) {
  if (r == 5) {
    if (wt(F) >= 7)
      check(F);
    return;
  }
  for (U x = 0; x < 32; x++)
    if (wt(x) <= 2) {
      U y = F | (x << (5 * r));
      if (wt(y) + 2 * (4 - r) < 7)
        continue;
      if (r >= 2) {
        bool ok = true;
        for (int j = 0; j < 5; j++)
          if (wt(y & line[1][j]) > 2 || wt(y & line[2][j]) > 2)
            ok = false;
        if (!ok)
          continue;
      }
      build(r + 1, y);
    }
}

} // namespace Fin

using namespace std;
namespace Joint {
using U = uint32_t;
using S = uint64_t;
int idx[33554432];
int num;
bool allow[1441][1441];
int get(U m) {
  if (!idx[m])
    idx[m] = ++num;
  return idx[m];
}
using Fixed = array<array<int, 25>, 75>;
Fixed grid;
void setup() {
  Fin::init();
  Fin::build();
  for (auto &x : Fin::reg) {
    int a = get(x.F ^ x.a[0]), b = get(x.F ^ x.a[1]);
    assert(num <= 1440);
    allow[a][b] = true;
  }
  int used = 0;
  for (int i = 1; i <= num; i++)
    for (int j = 1; j <= num; j++)
      used += allow[i][j];
  cout << "perm " << num << " pairs " << used << endl;
  int v = 0;
  for (int k = 2; k < 5; k++)
    for (int l : I)
      for (int m : I) {
        for (int i : I)
          for (int j : I) {
            P p{i, j, 0, 0, 0};
            int h = 0;
            for (int z = 2; z < 5; z++)
              p[z] = z == k ? (20 - l - m - i - j) % 5 : (h++ ? m : l);
            grid[v][i * 5 + j] = encode(p);
          }
        v++;
      }
}
int keyA[75];
int gid(int u, const Hole &h, int shift) {
  U v = 0;
  for (int j = 0; j < 25; j++)
    if (h.used[add[grid[u][j]][shift]])
      v |= 1u << j;
  int k = idx[v];
  assert(k > 0);
  return k;
}
void prepare(int i) {
  for (int u = 0; u < 75; u++)
    keyA[u] = gid(u, A[i], 0);
}
int lineid[5][4];
void getlines() {
  int n = 0, deg[5] = {};
  for (int i : I)
    for (int j : I)
      if (i < j) {
        lineid[i][deg[i]++] = n;
        lineid[j][deg[j]++] = n++;
      }
}
bool unique(const Hole &x, const Hole &y, int t, int k) {
  int seen[1250] = {};
  for (int i = 0; i < x.n; i++) {
    int z = add[x.C[i]][t];
    if (y.used[z])
      continue;
    for (int a : lineid[k]) {
      int q = key[z][a];
      if (seen[q])
        return false;
      seen[q] = 1;
    }
  }
  return true;
}
} // namespace Joint

namespace Hybrid {
using Mask = uint32_t;
vector<Mask> family[1441][1441];
void build() {
  for (auto &x : Fin::reg) {
    int a = Joint::idx[x.F ^ x.a[0]], b = Joint::idx[x.F ^ x.a[1]];
    auto &v = family[a][b];
    if (find(v.begin(), v.end(), x.F) == v.end())
      v.push_back(x.F);
  }
  map<int, int> h;
  for (int i = 1; i <= Joint::num; i++)
    for (int j = 1; j <= Joint::num; j++)
      if (family[i][j].size())
        h[family[i][j].size()]++;
  for (auto z : h)
    cout << z.first << ":" << z.second << " ";
  cout << endl;
}
int cells[1250][5], deg[1250];
void groups() {
  for (int i = 0; i < N; i++)
    for (auto j : key[i])
      cells[j][deg[j]++] = i;
  for (auto x : deg)
    assert(x == 5);
}
long long hits[12];
struct Limits {
  uint8_t forced[N], possible[N];
  vector<Mask> *tables[75];
  const Hole *l, *r;
  int t, d, ps, fs;
  bool setup(const Hole &x, const Hole &y, int shift) {
    l = &x;
    r = &y;
    t = shift;
    d = negate5[t];
    uint8_t freq[1250] = {};
    bool freeIJ[125] = {};
    ps = fs = 0;
    for (int i = 0; i < N; i++) {
      int z = add[i][d];
      bool a = l->used[i], b = r->used[z];
      forced[i] = a || b;
      if (forced[i]) {
        fs++;
        for (auto k : key[i])
          freq[k]++;
        if (a && b)
          freeIJ[key[i][0]] = true;
      }
    }
    for (int i = 0; i < N; i++) {
      if (forced[i]) {
        possible[i] = 1;
        ps++;
        continue;
      }
      if (!freeIJ[key[i][0]]) {
        possible[i] = 0;
        continue;
      }
      bool keep = true;
      for (int h : key[i])
        if (freq[h] >= 2)
          keep = false;
      if (keep)
        for (int h : Joint::lineid[0])
          if (freq[key[i][h]]) {
            int k = key[i][h];
            bool present = false;
            for (int u : cells[k])
              present |= l->used[u];
            if (!present)
              keep = false;
          }
      if (keep)
        for (int h : Joint::lineid[1])
          if (freq[key[i][h]]) {
            int k = key[i][h];
            bool present = false;
            for (int u : cells[k])
              present |= r->used[add[u][d]];
            if (!present)
              keep = false;
          }
      ps += keep;
      possible[i] = keep;
    }
    hits[0]++;
    if (ps < 190 || fs > 195)
      return false;
    hits[1]++;
    int count = fs;
    for (int k = 0; k < 125; k++)
      if (freeIJ[k]) {
        bool hit = false;
        for (int u : cells[k])
          hit |= possible[u] && !forced[u];
        if (hit)
          count++;
      }
    if (count < 190)
      return false;
    hits[2]++;
    return true;
  }
  bool fix(bool first) {
    bool updated;
    do {
      updated = false;
      for (int hh = 0; hh < 75; hh++) {
        int j = hh * 31 % 75;
        if (first)
          tables[j] = &family[Joint::keyA[j]][Joint::gid(j, *r, d)];
        if (first && tables[j]->empty())
          return false;
        Mask m = 0, p = 0;
        auto &g = Joint::grid[j];
        for (int k = 0; k < 25; k++) {
          int u = g[k];
          m |= forced[u] << k;
          p |= possible[u] << k;
        }
        Mask can = 0, req = p;
        for (auto h : *tables[j])
          if (!(h & ~p) && !(m & ~h)) {
            can |= h;
            req &= h;
          }
        if (!can)
          return false;
        if (req == m && can == p)
          continue;
        updated = true;
        for (Mask z = p ^ can; z; z &= z - 1)
          possible[g[__builtin_ctz(z)]] = 0;
        for (Mask z = m ^ req; z; z &= z - 1)
          forced[g[__builtin_ctz(z)]] = 1;
      }
      first = false;
    } while (updated);
    hits[3]++;
    fs = ps = 0;
    for (int i = 0; i < N; i++)
      fs += forced[i], ps += possible[i];
    if (ps < 190 || fs > 195)
      return false;
    hits[4]++;
    for (int h = 0; h < 1250; h++) {
      int n = 0;
      for (int u : cells[h])
        n += forced[u];
      if (n > 2)
        return false;
    }
    hits[5]++;
    int pp[10][25] = {}, ff[10][25] = {};
    for (int i = 0; i < N; i++)
      if (possible[i]) {
        int k = 0;
        for (int a : I)
          for (int b : I)
            if (a < b) {
              int v = pts[i][a] * 5 + pts[i][b];
              pp[k][v]++;
              ff[k++][v] += forced[i];
            }
      }
    for (int i = 0; i < 10; i++)
      for (int j = 0; j < 25; j++)
        if (ff[i][j] > 10 || pp[i][j] < 7)
          return false;
    hits[6]++;
    return true;
  }
};
} // namespace Hybrid
alignas(32) Bits allow[N];
long long tests, allowed, back, all, stage1;
int pairj = 1;

// Detect the surviving shapes without depending on catalog indices.
string shape(const Hole &x) {
  P order = I;
  do {
    bool ok = true;
    for (int j = 0; j < x.n; j++) {
      int t = 0;
      for (int h : I)
        t += pts[x.C[j]][h] * order[h];
      if (t % 5)
        ok = false;
    }
    if (!ok)
      continue;
    int aa = 0, bb = 0, n = 0;
    for (int a : I)
      for (int b : I) {
        P v;
        for (int h : I)
          v[h] = (a + order[h] * b) % 5;
        if (x.used[encode(v)]) {
          aa |= 1 << a;
          bb |= 1 << b;
          n++;
        }
      }
    if (n != x.n - 100)
      continue;
    if (__builtin_popcount(aa) != 1 && __builtin_popcount(bb) != 1)
      continue;
    return string(__builtin_popcount(aa) == 1 ? "fixed_value_" : "constant_") +
           to_string(n);
  } while (next_permutation(order.begin() + 2, order.end()));
  return "other";
}
map<int, map<int, int>> live;
int loI = 1000, hiI = 0;
long long uniqueCount;

void match(int i, int j, int t) {
  allowed++;
  auto &l = A[i];
  auto &r = B[j];
  int d = negate5[t];
  for (int z = 0; z < l.n; z++)
    if (r.ban[add[l.C[z]][d]])
      return;
  back++;
  int cov[5][5] = {}, n = 0;
  for (int z = 0; z < r.n; z++) {
    int k = add[r.C[z]][t];
    if (!l.used[k])
      continue;
    n++;
    for (int h : I)
      cov[h][pts[k][h]]++;
  }
  if (n < 15)
    return;
  stage1++;
  for (int h = 1; h < 5; h++)
    if (h != pairj)
      for (int f : I)
        if (cov[h][f] < 3)
          return;

  all++;
  if (!Joint::unique(r, l, t, 0) || !Joint::unique(l, r, d, 1))
    return;
  uniqueCount++;
  Hybrid::Limits y{};
  if (!y.setup(l, r, t) || !y.fix(true))
    return;
  loI = min(loI, n);
  hiI = max(hiI, n);
  live[i][r.parent]++;
}
int search(int i) {
  auto &x = A[i];
  for (int u = 0; u < N; u++) {
    Bits &p = allow[u];
    p.fill(0);
    for (int j = 0; j < N; j++)
      if (!x.ban[add[u][j]])
        p[j >> 6] |= 1ULL << (j & 63);
  }
  long long before = all;
  for (int j = 0; j < int(B.size()); j++) {
    auto &y = B[j];
    tests++;
    Bits valid = allow[y.C[0]];
    bool ok = true;
    for (int z = 1; z < y.n; z++) {
      U v = 0;
      auto &r = allow[y.C[z]];
      for (int q = 0; q < 10; q++) {
        valid[q] &= r[q];
        v |= valid[q];
      }
      if (!v) {
        ok = false;
        break;
      }
    }
    if (ok)
      for (int h = 0; h < 10; h++)
        for (auto mask = valid[h]; mask; mask &= mask - 1)
          match(i, j, h * 64 + __builtin_ctzll(mask));
  }
  return all - before;
}

void finish() {
  init();
  Joint::setup();
  Joint::getlines();
  Hybrid::build();
  Hybrid::groups();
  int q = 0;
  for (auto &w : Cube::sortedOrbits) {
    A.emplace_back();
    A.back().fill(w.first, 0, q);
    for (auto &z : w.second) {
      B.emplace_back();
      B.back().fill(z, 1, q);
    }
    q++;
  }
  for (int i = 0; i < q; i++) {
    Joint::prepare(i);
    search(i);
    if (i % 100 == 99 || i == q - 1)
      cout << "processed " << i + 1 << " stage " << all << " t "
           << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  cout << "tests " << tests << " one " << allowed << " both " << back
       << " intersections " << all << " unique " << uniqueCount << endl;
  cout << "passed";
  for (int k = 0; k <= 6; k++)
    cout << " " << Hybrid::hits[k];
  cout << " count " << live.size() << " meet " << loI << ".." << hiI << endl;
  bool ok = true;
  for (auto &y : live) {
    string name = shape(A[y.first]);
    ok &= name != "other";
    cout << "rep " << y.first << " " << name << " partners";
    for (auto t : y.second)
      cout << " " << t.first << ":" << t.second;
    cout << endl;
  }

  // All five holes must themselves survive as first holes. A selected
  // partner may have any of the four possible roles after normalization.
  set<int> survivors;
  for (auto &y : live)
    survivors.insert(y.first);
  auto counts = Hybrid::hits[6];
  B.erase(remove_if(B.begin(), B.end(),
                    [&](const Hole &v) { return !survivors.count(v.parent); }),
          B.end());
  q = 0;
  for (auto &w : Cube::sortedOrbits) {
    if (survivors.count(q)) {
      for (int axis = 0; axis < 4; axis++) {
        Cube::Q orient = Cube::id;
        swap(orient[0], orient[axis]);
        string u(216, '9');
        for (int i = 0; i < 216; i++) {
          Cube::Q v{i / 36, i / 6 % 6, i % 6, w.first[i] - 48}, y;
          for (int k : Cube::id)
            y[k] = v[orient[k]];
          u[Cube::enc(y)] = char('0' + y[3]);
        }
        A.emplace_back();
        A.back().fill(u, 0, q);
      }
    }
    q++;
  }
  live.clear();
  loI = 1000;
  hiI = 0;
  for (int i = q; i < int(A.size()); i++) {
    Joint::prepare(i);
    search(i);
  }
  cout << "all roles " << Hybrid::hits[6] - counts << " meet " << loI << ".."
       << hiI << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
  ok &= loI >= 100;
  if (!ok)
    cerr << "Unsupported shape or small intersection" << endl;
  assert(ok);
}
} // namespace Join5
int main(int argc, char **argv) {
  assert(argc >= 2);
  Cube::scan(argc, argv);
  Join5::finish();
}
