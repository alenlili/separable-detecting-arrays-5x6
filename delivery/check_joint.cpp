#ifdef NDEBUG
#error Do not turn off assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Small = unsigned char;
using Word = array<int, 4>;
using P6 = array<Small, 7>;
using Rows = vector<Word>;
using Map = array<P6, 4>;
using U = unsigned long long;
P6 s6[720];
int np;
vector<Word> s4;
int key(Word a) { return ((a[0] * 7 + a[1]) * 7 + a[2]) * 7 + a[3]; }
Word reorder(Word a, Word p) { return {a[p[0]], a[p[1]], a[p[2]], a[p[3]]}; }
Word mapw(Word a, const Map &f) {
  return {f[0][a[0]], f[1][a[1]], f[2][a[2]], f[3][a[3]]};
}
void init() {
  P6 a = {0, 1, 2, 3, 4, 5, 6};
  do {
    s6[np++] = a;
  } while (next_permutation(a.begin(), a.begin() + 6));
  Word b = {0, 1, 2, 3};
  do {
    s4.push_back(b);
  } while (next_permutation(b.begin(), b.end()));
}
Rows complete(Rows r) {
  assert(r.size() == 180);
  int count[2401] = {};
  bool seen[2401] = {};
  for (Word a : r) {
    assert(!seen[key(a)]);
    seen[key(a)] = 1;
    for (int i = 0; i < 4; i++) {
      Word w = a;
      w[i] = 6;
      assert(!(count[key(w)]++));
    }
  }
  for (int u = 0; u < 2401; u++) {
    Word a = {u / 343, u / 49 % 7, u / 7 % 7, u % 7};
    if (std::count(a.begin(), a.end(), 6) == 1 && !count[u])
      r.push_back(a);
  }
  assert(r.size() == 324);
  return r;
}
struct Layer {
  int p[6][6][2];
  int H[4][6][6]; // H0 and H1 take (c,d); H2 and H3 take (a,b)
  bool occ[2401];
  void read(const Rows &in, Word order) {
    memset(occ, 0, sizeof occ);
    memset(H, -1, sizeof H);
    for (Word x : in) {
      Word w = reorder(x, order);
      occ[key(w)] = true;
      int a = w[0], b = w[1], c = w[2], d = w[3];
      if (d == 6) {
        assert(H[3][a][b] == -1);
        H[3][a][b] = c;
      }
      if (c == 6) {
        assert(H[2][a][b] == -1);
        H[2][a][b] = d;
      }
      if (b == 6) {
        assert(H[1][c][d] == -1);
        H[1][c][d] = a;
      }
      if (a == 6) {
        assert(H[0][c][d] == -1);
        H[0][c][d] = b;
      }
    }
  }
};
// Candidate permutations for one coordinate from two fixed coordinates.
struct Allowed {
  int n[6], ord[6], mask[6];
  P6 perm, v[720];
  int tot;
  void build(const int src[6][6], const int target[6][6], const P6 &a,
             const P6 &b) {
    for (int i = 0; i < 6; i++)
      mask[i] = 63;
    for (int i = 0; i < 6; i++) {
      const int *s = src[i], *d = target[a[i]];
      for (int j = 0; j < 6; j++)
        mask[s[j]] &= ~(1 << d[b[j]]);
    }
    int all = 0;
    tot = 0;
    for (int i = 0; i < 6; i++) {
      if (!mask[i])
        return;
      all |= mask[i];
      ord[i] = i;
      n[i] = __builtin_popcount(mask[i]);
    }
    if (all != 63)
      return;
    for (int i = 1; i < 6; i++)
      for (int j = i; j > 0 && n[ord[j]] < n[ord[j - 1]]; j--)
        swap(ord[j], ord[j - 1]);
    perm[6] = 6;
    go(0, 63);
  }
  void go(int dep, int bits) {
    if (dep == 6) {
      v[tot++] = perm;
      return;
    }
    int a = ord[dep];
    for (int m = mask[a] & bits; m; m &= m - 1) {
      int k = __builtin_ctz(m);
      perm[a] = k;
      go(dep + 1, bits ^ (1 << k));
    }
  }
};

#include <map>
#include <set>
#include <sstream>
#include <string>
using Core = array<int, 108>;
int countCases = 0;
vector<Rows> allSlices;
map<Core, vector<int>> groups;
struct Hole {
  int h[36];
};
int all30, all6;
void load(istream &in) {
  string line;
  while (getline(in, line)) {
    if (line.compare(0, 6, "slice "))
      continue;
    Rows rows;
    for (int k = 0; k < 180; k++) {
      Word w;
      for (int j = 0; j < 4; j++) {
        w[j] = line.at(6 + k * 4 + j) - '0';
        assert(w[j] >= 0 && w[j] < 6);
      }
      rows.push_back(w);
    }
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < i; j++) {
        int cnt[36] = {};
        for (auto w : rows)
          cnt[w[i] * 6 + w[j]]++;
        for (int x : cnt)
          assert(x == 5);
      }
    Rows u = complete(rows);
    Layer a;
    a.read(u, s4[0]);
    Core c;
    int pos = 0;
    for (int i = 1; i <= 3; i++)
      for (int x = 0; x < 6; x++)
        for (int y = 0; y < 6; y++)
          c[pos++] = a.H[i][x][y];
    int same = 0;
    for (int q = 0; q < 6; q++)
      for (int x = 0; x < 6; x++) {
        int y = a.H[3][q][x], z = a.H[2][q][x];
        same += a.H[1][y][z] == q;
      }
    assert(same == 30);
    int all = 0;
    for (int q = 0; q < 6; q++)
      for (int x = 0; x < 6; x++) {
        int y = a.H[3][q][x], z = a.H[2][q][x];
        all += (a.H[1][y][z] == q && a.H[0][y][z] == x);
      }
    assert(all == 30 || all == 6);
    all30 += all == 30;
    all6 += all == 6;
    groups[c].push_back(allSlices.size());
    allSlices.push_back(u);
  }
  assert(groups.size() == 1 && all30 == 4 && all6 == 12);
  cout << "Four-way common holes, 30: " << all30 << " 6: " << all6 << endl;
  cout << "Slices " << allSlices.size() << " groups " << groups.size() << endl;
}
using Index = vector<int>;
Layer X, Y;
struct Entry {
  int idx;
  Layer lay;
  Word rows[180];
  Entry(int k, Word p) : idx(k) {
    auto &v = allSlices[k];
    lay.read(v, p);
    for (int i = 0; i < 180; i++)
      rows[i] = reorder(v[i], p);
  }
};

#include <bitset>
using Mask = bitset<2401>;
using Codes = array<unsigned short, 324>;
struct Node {
  int id;
  Codes code;
  Mask m;
};
vector<vector<Node>> pool;
vector<set<Codes>> seen;
// Store distinct normalized neighbors of a fixed first slice.
void connect(int x, int y, const Word &p, const P6 &a, const P6 &b, const P6 &c,
             const P6 &d) {
  Node v;
  v.id = x;
  Map g{a, b, c, d};
  int k = 0;
  for (auto w : allSlices[x]) {
    int t = key(mapw(reorder(w, p), g));
    v.m[t] = true;
    v.code[k++] = t;
  }
  sort(v.code.begin(), v.code.end());
  if (seen[y].insert(v.code).second)
    pool[y].push_back(v);
}
namespace Extend {
using U = uint64_t;
using Three = array<int, 3>;
using Perm = array<unsigned char, 7>;
using Row = array<unsigned short, 48>;
struct Mask {
  array<U, 6> a{};
  void set(int w) { a[w / 64] |= 1ULL << (w % 64); }
  bool test(int w) const { return a[w / 64] >> (w % 64) & 1; }
  bool hits(const Mask &b) const {
    return (a[0] & b.a[0]) || (a[1] & b.a[1]) || (a[2] & b.a[2]) ||
           (a[3] & b.a[3]) || (a[4] & b.a[4]) || (a[5] & b.a[5]);
  }
  Mask operator|(const Mask &b) const {
    Mask r;
    for (int i = 0; i < 6; i++)
      r.a[i] = a[i] | b.a[i];
    return r;
  }
};
const Perm id = {0, 1, 2, 3, 4, 5, 6};

vector<int> allowed;
int covers[343][3];
void setup() {
  for (int i = 0; i < 343; i++) {
    int a = i / 49, b = i / 7 % 7, c = i % 7;
    if ((!a) + (!b) + (!c) > 1)
      continue;
    allowed.push_back(i);
    covers[i][0] = 7 * a + b;
    covers[i][1] = 48 + 7 * a + c;
    covers[i][2] = 96 + 7 * b + c;
  }
  assert(allowed.size() == 324);
}
struct DLX {
  static const int MAX = 1500;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[200], stack[64], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 200);
    for (int i = 0; i <= m; i++) {
      up[i] = down[i] = i;
      size[i] = 0;
      left[i] = i - 1;
      right[i] = i + 1;
    }
    left[0] = m;
    right[m] = 0;
  }
  void add(int w, const int *c, int n) {
    int first = top + 1;
    for (int j = 0; j < n; j++) {
      int t = ++top, a = c[j];
      assert(t < MAX && a > 0);
      col[t] = a;
      code[t] = w;
      size[a]++;
      up[t] = up[a];
      down[t] = a;
      down[up[a]] = t;
      up[a] = t;
      left[t] = t - 1;
      right[t] = t + 1;
    }
    right[top] = first;
    left[first] = top;
  }
  void cover(int c) {
    right[left[c]] = right[c];
    left[right[c]] = left[c];
    for (int r = down[c]; r != c; r = down[r])
      for (int t = right[r]; t != r; t = right[t]) {
        down[up[t]] = down[t];
        up[down[t]] = up[t];
        size[col[t]]--;
      }
  }
  void restore(int c) {
    for (int r = up[c]; r != c; r = up[r])
      for (int t = left[r]; t != r; t = left[t]) {
        down[up[t]] = up[down[t]] = t;
        size[col[t]]++;
      }
    right[left[c]] = left[right[c]] = c;
  }
  template <class End> bool dfs(int n, End &emit) {
    ++nodes;
    int c = right[0];
    if (!c)
      return emit(stack, n);
    for (int t = right[c]; t; t = right[t])
      if (size[t] < size[c]) {
        c = t;
        if (size[c] <= 1)
          break;
      }
    if (!size[c])
      return false;
    cover(c);
    for (int r = down[c]; r != c; r = down[r]) {
      stack[n] = code[r];
      for (int j = right[r]; j != r; j = right[j])
        cover(col[j]);
      if (dfs(n + 1, emit))
        return true;
      for (int j = left[r]; j != r; j = left[j])
        restore(col[j]);
    }
    restore(c);
    return false;
  }

} solver[6];
long long calls[7], checks[7];
Mask busy[7];
Row s[6];
int force[6];
bool fill(int d) {
  calls[d]++;
  if (d == 6)
    return true;
  auto &L = solver[d];
  L.init(144);
  for (int w : allowed)
    if (!busy[d].test(w)) {
      if (w / 7 == 1 && w % 7 != force[d])
        continue;
      L.add(w, covers[w], 3);
    }
  auto got = [&](int *a, int n) {
    assert(n == 48);
    checks[d]++;
    busy[d + 1] = busy[d];
    for (int j = 0; j < 48; j++) {
      s[d][j] = a[j];
      busy[d + 1].set(a[j]);
    }
    return fill(d + 1);
  };
  return L.dfs(0, got);
}

long long distinct, hit, found;
map<array<U, 6>, bool> memo;
// The complement of b has to contain three disjoint Latin squares with
// the common corner removed. Only the union of the first three matters.
inline bool possible(Mask b) {
  auto pv = memo.emplace(b.a, false);
  if (!pv.second) {
    hit++;
    return pv.first->second;
  }
  distinct++;
  int k = 3;
  for (int z = 1; z <= 6; z++)
    if (!b.test(7 + z))
      force[k++] = z;
  assert(k == 6);
  busy[3] = b;
  bool ans = fill(3);
  if (ans)
    found++;
  pv.first->second = ans;
  return ans;
}
using Bundle = array<Mask, 24>;
Bundle extract(const Codes &v) {
  Bundle r{};
  for (int w : v) {
    int x[4] = {w / 343, w / 49 % 7, w / 7 % 7, w % 7};
    for (int i = 0; i < 4; i++)
      if (x[i] != 6) {
        int z = 0;
        for (int j = 0; j < 4; j++)
          if (i != j)
            z = 7 * z + (x[j] + 1) % 7;
        r[i * 6 + x[i]].set(z);
      }
  }
  for (auto b : r) {
    int k = 0;
    for (auto x : b.a)
      k += __builtin_popcountll(x);
    assert(k == 48);
  }
  return r;
}
int ord[24] = {0, 1,  2,  3, 4,  5,  6,  12, 18, 7,  13, 19,
               8, 14, 20, 9, 15, 21, 10, 16, 22, 11, 17, 23};
Bundle ref;
vector<Bundle> neigh;
long long alive[25];
long long tr;
bool test(int a, int b) {
  tr++;
  for (int k = 0; k < 24; k++) {
    alive[k]++;
    int i = ord[k];
    Mask x = ref[i] | neigh[a][i] | neigh[b][i];
    if (!possible(x))
      return false;
  }
  alive[24]++;
  return true;
}
void stats(int i) {
  cout << "base " << i << " examined " << tr << " checked " << distinct
       << " reused " << hit << " extendible " << found << " alive ";
  for (int j = 0; j <= 24 && alive[j]; j++)
    cout << alive[j] << " ";
  cout << "nodes " << solver[3].nodes << " " << solver[4].nodes << " "
       << solver[5].nodes << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}
void go() {
  setup();
  for (int t = 0; t < int(pool.size()); t++) {
    Codes r{};
    int k = 0;
    for (auto w : allSlices[t])
      r[k++] = key(w);
    ref = extract(r);
    neigh.clear();
    for (auto &n : pool[t])
      neigh.push_back(extract(n.code));
    for (int i = 0; i < int(neigh.size()); i++)
      for (int j = 0; j < i; j++)
        if ((pool[t][i].m & pool[t][j].m).none()) {
          if (test(i, j)) {
            cout << "survivor " << t << " " << i << " " << j << endl;
            exit(2);
          }
          if (tr % 5000 == 0)
            stats(t);
        }
    stats(t);
  }
}
} // namespace Extend
U counts[6];
void run(const Index &source, const Index &target, Word p) {
  vector<Entry> src, tgt;
  for (int i : source)
    src.emplace_back(i, p);
  for (int i : target)
    tgt.emplace_back(i, s4[0]);
  X = src[0].lay;
  Y = tgt[0].lay;
  assert(!p[0]);
  Allowed g, h;
  for (auto &a : s6)
    for (auto &b : s6) {
      g.build(X.H[3], Y.H[3], a, b);
      if (!g.tot)
        continue;
      h.build(X.H[2], Y.H[2], a, b);
      if (!h.tot)
        continue;
      counts[0]++;
      counts[1] += g.tot * h.tot;
      for (int u = 0; u < g.tot; u++)
        for (int v = 0; v < h.tot; v++) {
          const P6 &c = g.v[u], &d = h.v[v];
          bool ok = true;
          for (int i = 0; i < 6 && ok; i++)
            for (int j = 0; j < 6; j++)
              if (a[X.H[1][i][j]] == Y.H[1][c[i]][d[j]]) {
                ok = false;
                break;
              }
          if (!ok)
            continue;
          counts[2]++;
          for (const auto &s : src)
            for (const auto &t : tgt) {
              counts[3]++;
              for (int i = 0; i < 6; i++)
                for (int j = 0; j < 6; j++)
                  if (b[s.lay.H[0][i][j]] == t.lay.H[0][c[i]][d[j]])
                    goto fail;
              counts[4]++;
              for (auto &w : s.rows)
                if (t.lay.occ[((a[w[0]] * 7 + b[w[1]]) * 7 + c[w[2]]) * 7 +
                              d[w[3]]])
                  goto fail;
              counts[5]++;
              connect(s.idx, t.idx, p, a, b, c, d);
            fail:;
            }
        }
    }
}
int main(int argc, char **argv) {
  init();
  if (argc == 1)
    load(cin);
  else {
    ifstream in(argv[1]);
    assert(in);
    load(in);
  }
  pool.resize(allSlices.size());
  seen.resize(allSlices.size());
  for (auto i = groups.begin(); i != groups.end(); i++)
    for (auto j = i; j != groups.end(); j++) {
      for (auto p : s4)
        if (!p[0])
          run(i->second, j->second, p);
      cout << "counts ";
      for (auto x : counts)
        cout << x << " ";
      cout << "time " << clock() / double(CLOCKS_PER_SEC) << endl;
    }
  assert(!groups.empty());
  Extend::go();
  assert(Extend::tr == 293136 && Extend::distinct == 29294 &&
         Extend::alive[8] == 0);
  cout << "No triple extends." << endl;
}
