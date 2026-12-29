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
#include <string>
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
string raw;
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
// For each deleted special input, enumerate all row sets for the
// operation on the other two inputs. See finite.md for the normalization.
namespace Extra {
using L = array<int, 5>;
constexpr L I{0, 1, 2, 3, 4};
vector<L> row;
using S = array<U, 2>;
int rank(L p) {
  int a = 0;
  for (int x : p)
    a = a * 6 + x;
  return a;
}
S table[7776];
S compatible[120];
int num[7776];
struct Family {
  L rows;
  int kind;
};
L chosen;
vector<Family> f;
map<L, int> canon;
int tag(L q) {
  L best{120, 120, 120, 120, 120};
  for (int r : q)
    for (int m = 1; m < 5; m++)
      for (int t : I) {
        L u;
        for (int x : I) {
          L w;
          for (int b : I)
            w[(m * row[r][b] + t) % 5] = (m * row[q[x]][b] + t) % 5;
          u[x] = num[rank(w)];
        }
        sort(u.begin(), u.end());
        best = min(best, u);
      }
  int a = canon.size();
  return canon.emplace(best, a).first->second;
}
void families(int level = 0, S allowed = S{~0ULL, (1ULL << 56) - 1}) {
  if (level == 5) {
    f.push_back({chosen, tag(chosen)});
    return;
  }
  for (int i = level * 24; i < level * 24 + 24; i++)
    if (allowed[i >> 6] >> (i & 63) & 1) {
      chosen[level] = i;
      families(level + 1,
               S{allowed[0] & compatible[i][0], allowed[1] & compatible[i][1]});
    }
}
void init() {
  L q = I;
  do {
    num[rank(q)] = row.size();
    row.push_back(q);
  } while (next_permutation(q.begin(), q.end()));
  for (int z = 0; z < 7776; z++) {
    L d;
    int l = z;
    for (int i = 4; i >= 0; i--)
      d[i] = l % 6, l /= 6;
    for (int i = 0; i < 120; i++) {
      int t = 0;
      for (int j : I)
        t += d[j] == row[i][j];
      if (t <= 2)
        table[z][i >> 6] |= 1ULL << (i & 63);
      if (!t && row[num[z]] == d)
        compatible[num[z]][i >> 6] |= 1ULL << (i & 63);
    }
  }
  families();
  assert(f.size() == 1344);
  printf("kinds %d\n", int(canon.size()));
  for (auto &v : canon) {
    printf("type %d ", v.second);
    for (int r : v.first) {
      for (int c : row[r])
        printf("%d", c);
      printf(" ");
    }
    puts("");
  }
}
int id2[4][4];
long long totals[128], partial, seen, record, valid;
int batch;
struct Candidate {
  int family;
  vector<Q> list;
};
vector<Candidate> extras;
vector<Q> extract(int d, int x, int y, int z, int inf4) {
  int index[3] = {x, y, z};
  vector<Q> keep;
  for (int t = 0; t < 216; t++) {
    Q w{t / 36, t / 6 % 6, t % 6, raw[t] - 48}, r{};
    int b = w[d];
    if (b == inf4)
      continue;
    int m = 0;
    for (int i = 0; i < 4; i++)
      if (i != d) {
        r[m] = labels[index[m]][w[i]];
        m++;
      }
    r[3] = b - (b > inf4);
    if (*max_element(r.begin(), r.end()) < 5)
      keep.push_back(r);
  }
  assert(keep.size() == 104 || keep.size() == 105);
  return keep;
}

vector<int> cover[120];
void check(int a, int b, int c, int d, int x, int y, int z, int excl) {
  partial++;
  int axis[4] = {a, b, c, d};
  int l[4] = {x, y, z, -1};
  // Each bit is one possible permutation giving a row of the operation.
  S opt{~0ULL, (1ULL << 56) - 1};
  for (int h = 0; h < 3; h++) {
    int q = id2[axis[h]][d];
    auto &gr = g[q];
    auto r = roles[q];
    int t[4];
    for (int i = 0; i < 3; i++)
      t[axis[i]] = l[i];
    int m = t[r[2]], n = t[r[3]];
    for (int j : ids)
      if (j != inf[m])
        for (int k : ids)
          if (k != inf[n]) {
            int bias = 15 - labels[m][j] - labels[n][k];
            L word;
            P &v = gr.raw[j][k];
            if (d == r[0]) {
              for (int i : ids)
                if (i != excl) {
                  int ar = labels[l[h]][v[i]];
                  word[i - (i > excl)] = ar == 5 ? 5 : (bias - ar) % 5;
                }
            } else {
              for (int i : ids)
                if (v[i] != excl) {
                  int ar = labels[l[h]][i];
                  word[v[i] - (v[i] > excl)] = ar == 5 ? 5 : (bias - ar) % 5;
                }
            }
            S msk = table[rank(word)];
            opt[0] &= msk[0];
            opt[1] &= msk[1];
            if (!(opt[0] | opt[1]))
              return;
          }
  }
  if (__builtin_popcountll(opt[0]) + __builtin_popcountll(opt[1]) < 5)
    return;
  seen++;
  for (U w = opt[0] & 0xFFFFFF; w; w &= w - 1) {
    int i = __builtin_ctzll(w);
    for (int j : cover[i]) {
      auto &u = f[j];
      bool ok = true;
      for (int t : u.rows)
        if (!((opt[t >> 6] >> (t & 63)) & 1)) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      valid++;
      totals[u.kind]++;
      if (u.kind != batch) {
        record++;
        extras.push_back({j, extract(d, x, y, z, excl)});
      }
    }
  }
}
void scan() {
  for (int k = 0; k < 6; k++)
    cache[k].make(g[k]);
  // d is the location of the remaining input of the binary operation.
  for (int d = 0; d < 4; d++) {
    int a = d == 0, b = 1 + (d < 2), c = 2 + (d < 3);
    const Bundle &ab = cache[id2[a][b]], &ac = cache[id2[a][c]],
                 &bc = cache[id2[b][c]];
    for (int x : ids)
      for (int y : ids)
        for (int h = 0; h < width; h++) {
          U bits = ab.mat[c < d ? x : y][c < d ? y : x][h];
          for (; bits; bits &= bits - 1) {
            int t = h * 64 + __builtin_ctzll(bits);
            int u = t / 144, i = expand[u], j = t % 144;
            uint32_t cm = ac.get(b < d ? inf[j] : y, b < d ? y : inf[j], u, x);
            if (!cm)
              continue;
            int mult = normalize[j], ib = compact[scaling[j][mult]];
            uint32_t z = bc.get(a < d ? inf[i] : y, a < d ? y : inf[i], ib, x);
            if (!z)
              continue;
            for (; cm; cm &= cm - 1) {
              int k = 24 * x + __builtin_ctz(cm);
              if (z >> (scaling[k][mult] % 24) & 1)
                check(a, b, c, d, i, j, k, y);
            }
          }
        }
  }
}
void report() {
  cout << "cubes " << it << " triple " << partial << " rows " << seen
       << " accepted " << valid << " nonlinear " << record << " types";
  for (int i = 0; i < int(canon.size()); i++)
    cout << " " << totals[i];
  cout << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
}
void run(int argc, char **argv) {
  assert(argc >= 2);
  setup();
  init();
  raw.resize(216);
  for (int k = 0; k < 6; k++)
    id2[roles[k][0]][roles[k][1]] = id2[roles[k][1]][roles[k][0]] = k;
  for (int i = 0; i < 1344; i++)
    cover[f[i].rows[0]].push_back(i);
  L q;
  for (int r : I) {
    L t;
    for (int j : I)
      t[j] = (r + j) % 5;
    q[r] = num[rank(t)];
  }
  batch = tag(q);
  cout << "linear " << batch << endl;
  for (int i = 1; i < argc; i++) {
    ifstream s(argv[i], ios::binary);
    assert(s);
    while (s.read(&raw[0], 216)) {
      ingest();
      scan();
      it++;
      if (it % 10000 == 0)
        report();
    }
    assert(s.eof() && !s.gcount());
  }
  report();
  assert(it == 264248 && batch == 1);
}
} // namespace Extra
} // namespace Cube
// Align candidates in the two deletion roles before imposing the line bounds.
namespace Wide {
using namespace Cube;
using namespace Cube::Extra;
using Square = array<L, 5>;
using T = array<int, 3>;
constexpr T J{0, 1, 2};
using Bits = array<U, 10>;
int lines[625][10], roles5[5][4], pos[625][5], inv5[5][5];
long long stats[12];
Square base;
struct Map {
  L rowmap, colmap;
  int mult, C;
};
vector<Map> moves[2][1344];
// Enumerate changes of scale, shift, and independent row/column labels
// identifying an operation with the representative or its transpose.
void prepare(L fs) {
  for (int a : I)
    base[a] = row[fs[a]];
  for (int a : I)
    for (int b : I)
      inv5[base[a][b]][a] = b;
  for (int e = 0; e < 2; e++) {
    Square goal = base;
    if (e)
      for (int a : I)
        for (int b : I)
          goal[a][b] = base[b][a];
    for (int h = 0; h < int(f.size()); h++) {
      auto &u = moves[e][h];
      u.clear();
      auto &d = f[h].rows;
      for (int m = 1; m <= 4; m++)
        for (int c : I)
          for (int p : I) {
            Map v;
            v.mult = m;
            v.C = c;
            v.rowmap[0] = p;
            for (int i : I) {
              int r = (m * row[d[0]][i] + c) % 5;
              v.colmap[i] =
                  find(goal[p].begin(), goal[p].end(), r) - goal[p].begin();
            }
            bool ok = true;
            for (int j : I) {
              int r = (m * row[d[j]][0] + c) % 5;
              for (int a : I)
                if (goal[a][v.colmap[0]] == r)
                  v.rowmap[j] = a;
              for (int i : I)
                if (goal[v.rowmap[j]][v.colmap[i]] !=
                    (m * row[d[j]][i] + c) % 5)
                  ok = false;
            }
            if (ok)
              u.push_back(v);
          }
    }
  }
  for (int i = 0; i < 625; i++) {
    auto &p = pos[i];
    int b = i % 5;
    p[0] = i / 125;
    p[1] = i / 25 % 5;
    p[2] = i / 5 % 5;
    p[4] = b;
    int r = (15 - p[0] - p[1] - p[2]) % 5;
    for (int a : I)
      if (base[a][b] == r)
        p[3] = a;
    int z = 0, deg[5] = {};
    for (int a : I)
      for (int c : I)
        if (a < c) {
          int v = z;
          for (int k : I)
            if (k != a && k != c)
              v = 5 * v + p[k];
          roles5[a][deg[a]++] = z;
          roles5[c][deg[c]++] = z;
          lines[i][z++] = v;
        }
  }
}
using Keys = set<string>;
void convert(const vector<Q> &list, int h, int side, Keys &out) {
  string best;
  for (const Map &v : moves[side][h]) {
    T order = J;
    do {
      for (int u : I)
        for (int w : I) {
          T add{u, w, (15 - u - w - v.C) % 5};
          string t(125, '5');
          for (auto &r : list) {
            int x = 0, s = 0;
            for (int i : J) {
              int y = (r[order[i]] * v.mult + add[i]) % 5;
              x = x * 5 + y;
              s += y;
            }
            int a = v.colmap[r[3]], b = side ? inv5[(15 - s) % 5][a] : a;
            assert(t[x] == '5');
            t[x] = char(48 + b);
          }
          if (side)
            out.insert(t);
          else if (best.empty() || t < best)
            best = t;
        }
    } while (next_permutation(order.begin(), order.end()));
  }
  if (!side && !best.empty())
    out.insert(best);
}
struct Point {
  Bits set{}, ban{};
  int n = 0;
  uint16_t v[105];
  bool has(int k) const { return set[k >> 6] >> (k & 63) & 1; }
  Point(const string &key, int side) {
    int freq[1250] = {};
    for (int i = 0; i < 125; i++)
      if (key[i] != '5') {
        int k = 5 * i + key[i] - 48;
        v[n++] = k;
        set[k >> 6] |= 1ULL << (k & 63);
        for (int z : lines[k]) {
          freq[z]++;
          assert(freq[z] <= 2);
        }
        for (int z : roles5[3 + side])
          assert(freq[lines[k][z]] == 1);
      }
    assert(n >= 104);
    for (int k = 0; k < 625; k++)
      if (!has(k)) {
        for (int z : lines[k])
          if (freq[z] == 2) {
            ban[k >> 6] |= 1ULL << (k & 63);
            break;
          }
      }
  }
};
bool role(const Point &a, const Point &b, int h) {
  int occ[1250] = {};
  for (int i = 0; i < a.n; i++) {
    int k = a.v[i];
    if (!b.has(k))
      for (int z : roles5[h])
        if (occ[lines[k][z]]++)
          return false;
  }
  return true;
}
int pairtest(const Point &a, const Point &b) {
  stats[0]++;
  for (int i = 0; i < 10; i++)
    if ((a.ban[i] & b.set[i]) | (b.ban[i] & a.set[i]))
      return 0;
  stats[1]++;
  int n = 0, hits[3][5] = {};
  for (int i = 0; i < a.n; i++) {
    int k = a.v[i];
    if (b.has(k)) {
      n++;
      for (int j : J)
        hits[j][pos[k][j]]++;
    }
  }
  if (n < 15)
    return 0;
  for (int j : J)
    for (int c : I)
      if (hits[j][c] < 3)
        return 0;
  stats[2]++;
  if (!role(a, b, 4) || !role(b, a, 3))
    return 0;
  stats[3]++;
  // An extra point is possible only on a 34-line with a shared point.
  int freq[1250] = {};
  bool allow[1250] = {}, seen[1250] = {};
  for (int k = 0; k < 625; k++) {
    if (a.has(k) || b.has(k))
      for (int z : lines[k])
        freq[z]++;
    if (a.has(k) && b.has(k))
      allow[lines[k][9]] = true;
  }
  int m = a.n + b.n - n;
  for (int k = 0; k < 625; k++)
    if (!a.has(k) && !b.has(k)) {
      int p = lines[k][9];
      if (!allow[p] || seen[p])
        continue;
      bool ok = true;
      for (int z : lines[k])
        if (freq[z] >= 2)
          ok = false;
      if (ok) {
        m++;
        seen[p] = true;
      }
    }
  if (m >= 190)
    stats[4]++;
  return m;
}
void finish() {
  for (auto &g : canon) {
    int tag = g.second;
    if (tag == batch)
      continue;
    prepare(g.first);
    Keys cones[2];
    for (auto &r : extras) {
      for (int side : {0, 1})
        convert(r.list, r.family, side, cones[side]);
    }
    cout << "type " << tag << " first " << cones[0].size() << " other "
         << cones[1].size() << endl;
    fill(stats, stats + 12, 0);
    vector<Point> a;
    for (auto &z : cones[0])
      a.emplace_back(z, 0);
    int best = 0;
    for (auto &z : cones[1]) {
      Point b(z, 1);
      for (auto &p : a)
        best = max(best, pairtest(p, b));
    }
    cout << "check ";
    for (int k = 0; k < 5; k++)
      cout << stats[k] << " ";
    cout << "best " << best << " t " << double(clock()) / CLOCKS_PER_SEC
         << endl;
    assert(stats[4] == 0);
  }
}
} // namespace Wide
int main(int argc, char **argv) {
  Cube::Extra::run(argc, argv);
  Wide::finish();
}
