#include <immintrin.h>
#define CENSUS6_LIBRARY
#include "census6.cpp"
using namespace Census;
namespace TestStar {
using Point = array<int, 4>;

struct Set {
  int n = 0;
  U m[120];
  void add(U w) {
    assert(n < 120);
    m[n++] = w;
  }
};
LL nd;
using Mask = array<U, 6>;

using Trio = array<int, 3>;
using Cube = array<Sq, 6>;
struct Face {
  Set opts[6][6][6], live[6];
  P order;
  Mask rows, s;
  void build(const Sq &a) {
    for (int y : J) {
      rows[y] = masks[look(a[y])];
      for (int i : J)
        for (int j : J)
          opts[y][i][j].n = 0;
      P inverse = inv[look(a[y])];
      for (int p = 0; p < 720; p++) {
        U x = masks[p], r = x & rows[y];
        if (r && (r & (r - 1)))
          continue;
        for (U t = r ? r : x; t; t &= t - 1) {
          int h = __builtin_ctzll(t), z = h / 6, w = h % 6;
          opts[y][inverse[w]][a[y][z]].add(x ^ (U(1) << h));
        }
      }
    }
  }
  void search(int d, U used, vector<Mask> &v) {
    ++nd;
    if (d == 6) {
      v.push_back(s);
      return;
    }
    int y = order[d];
    auto &f = live[y];
    for (int i = 0; i < f.n; i++)
      if (!(f.m[i] & used)) {
        s[y] = f.m[i];
        search(d + 1, used | f.m[i], v);
      }
  }
  void generate(Trio p, vector<Mask> &v) {
    for (int y : J) {
      auto &f = live[y];
      auto &q = opts[y][p[1]][p[2]];
      f.n = 0;
      for (int j = 0; j < q.n; j++)
        if (!(q.m[j] & rows[p[0]]))
          f.add(q.m[j]);
      if (!f.n)
        return;
      int i = y;
      while (i && live[order[i - 1]].n > f.n)
        order[i] = order[i - 1], i--;
      order[i] = y;
    }
    search(0, 0, v);
  }
} face;
int pack3(Trio p) { return p[0] * 36 + p[1] * 6 + p[2]; }
Trio unpack3(int i) { return {i / 36, i / 6 % 6, i % 6}; }
vector<Mask> db[12][216];
void prepare() {
  prep();
  classes();
  for (int i = 0; i < 12; i++) {
    auto &a = reps[i];
    face.build(a);
    map<int, int> tab[2];
    for (int j = 0; j < 216; j++) {
      auto &v = db[i][j];
      auto p = unpack3(j);
      face.generate(p, v);
      tab[a[p[0]][p[1]] == p[2]][v.size()]++;
    }
    cout << "square " << i << " nodes " << nd << " time "
         << clock() / double(CLOCKS_PER_SEC);
    for (auto &v : tab) {
      cout << " ->";
      for (auto &b : v)
        cout << " " << b.first << "/" << b.second;
    }
    cout << endl;
  }
}
// Independent generation of each table by explicit 5! bijections.
// The symbols skipped on each side are prescribed by the marked entries.
struct Control {
  vector<U> option[6];
  vector<Mask> all;
  Mask partial;
  P order;
  void recurse(int depth, U used) {
    if (depth == 6) {
      all.push_back(partial);
      return;
    }
    int y = order[depth];
    for (U w : option[y])
      if (!(w & used)) {
        partial[y] = w;
        recurse(depth + 1, used | w);
      }
  }
  void test() {
    LL count = 0;
    for (int j = 0; j < 12; j++) {
      const Sq &a = reps[j];
      for (int id = 0; id < 216; id++) {
        auto p = unpack3(id);
        for (int y : J) {
          auto &v = option[y];
          v.clear();
          array<int, 5> x, z;
          int r = 0, t = 0;
          for (int i : J) {
            if (a[y][i] != p[2])
              x[r++] = i;
            if (i != a[y][p[1]])
              z[t++] = i;
          }
          assert(r == 5 && t == 5);
          do {
            U b = 0;
            for (int h = 0; h < 5; h++) {
              int i = x[h], k = z[h];
              if (k == a[y][i] || k == a[p[0]][i]) {
                b = 0;
                break;
              }
              b |= U(1) << (6 * i + k);
            }
            if (b)
              v.push_back(b);
          } while (next_permutation(z.begin(), z.end()));
        }
        order = J;
        sort(order.begin(), order.end(),
             [&](int u, int v) { return option[u].size() < option[v].size(); });
        all.clear();
        recurse(0, 0);
        vector<Mask> b = db[j][id];
        sort(b.begin(), b.end());
        sort(all.begin(), all.end());
        assert(all == b);
        count += all.size();
      }
    }
    cout << "recomputed " << count << " pieces across 2592 lists" << endl;
    assert(count == 738456);
  }
} extra;
using Byte = unsigned char;
using Piece = array<Byte, 30>;
using Map = array<Byte, 216>;
using Vec = __m256i;
struct Bits {
  U u[4];
  Vec get() const {
    return _mm256_loadu_si256(reinterpret_cast<const Vec *>(u));
  }
  void put(Vec v) { _mm256_storeu_si256(reinterpret_cast<Vec *>(u), v); }
  void add(int i) { u[(i / 64) % 4] |= U(1) << (i % 64); }
  bool has(int i) const { return (u[(i / 64) % 4] >> (i % 64)) & 1; }
};
using Part = array<Byte, 5>;
using RowSeq = array<Byte, 6>;
struct Pack {
  int n, b;
  vector<Piece> items;
  vector<Part> parts;
  vector<RowSeq> seq;
  vector<Bits> mask;
  void fill(const vector<Mask> &v) {
    n = v.size();
    b = (n + 255) / 256;
    assert(b && b <= 4);
    mask.resize(b * 216);
    items.resize(n);
    seq.resize(n);
    map<Part, int> id;
    for (int i = 0; i < n; i++) {
      int r = 0;
      auto &t = items[i];
      for (int y : J)
        for (U s = v[i][y]; s; s &= s - 1)
          t[r++] = 36 * y + __builtin_ctzll(s);
      assert(r == 30);
      for (int j : J) {
        Part r;
        copy(t.begin() + 5 * j, t.begin() + 5 * j + 5, r.begin());
        int k = id.size();
        auto s = id.emplace(r, k);
        if (s.second)
          parts.push_back(r);
        assert(s.first->second < 256);
        seq[i][j] = s.first->second;
      }
      auto a = mask.data() + 216 * (i / 256);
      for (int j = 0; j < 216; j++)
        a[j].add(i);
      for (int j : t)
        a[j].u[i / 64 % 4] ^= U(1) << (i % 64);
    }
  }
} data[12][216];
struct Maps {
  int cl[6];
  Map from[6], to[6], turn[6][6];
  void init(const Cube &b) {
    for (int t : J) {
      Par a;
      auto &e = norm(b[t], a);
      auto g = compose(e.rev, a);
      cl[t] = e.orbit;
      assert(g.act(b[t]) == reps[cl[t]]);
      for (int i = 0; i < 216; i++) {
        auto p = unpack3(i);
        Trio v;
        for (int j : I)
          v[j] = g.f[j][p[g.p[j]]];
        int h = pack3(v);
        to[t][i] = h;
        from[t][h] = i;
      }
    }
    for (int i : J)
      for (int j : J)
        for (int k = 0; k < 216; k++)
          turn[i][j][k] = to[j][from[i][k]];
  }
} maps;
Pack *pk[6];
P order, choices;
int cubeid, dir, gap;
ofstream out;
LL distanceSteps[7], cases, loaded, outputs;
bool checking = false;
void found() {
  outputs++;
  if (checking) {
    for (int i : J)
      assert(choices[i] == pk[order[i]]->n - 1);
    return;
  }
  out << cubeid << " " << dir << " " << gap;
  for (int h = 0; h < 6; h++) {
    out << " " << order[h] << " ";
    auto &a = pk[order[h]]->items[choices[h]];
    for (int j : a) {
      auto v = unpack3(maps.from[order[h]][j]);
      for (int i : v)
        out << i;
    }
  }
  out << endl;
}

struct Pre {
  Bits masks[4][256];
  void init(int d, int t) {
    int i = order[d], j = order[t];
    auto &a = *pk[j];
    auto &x = *pk[i];
    auto &v = maps.turn[i][j];
    for (int z = 0; z < a.b; z++) {
      auto m = a.mask.data() + z * 216;
      int h = 0;
      for (auto &r : x.parts) {
        Vec u = _mm256_and_si256(m[v[r[0]]].get(), m[v[r[1]]].get());
        Vec y = _mm256_and_si256(m[v[r[2]]].get(), m[v[r[3]]].get());
        masks[z][h++].put(
            _mm256_and_si256(m[v[r[4]]].get(), _mm256_and_si256(u, y)));
      }
    }
  }
  static inline Vec first(const Bits *m, const RowSeq &t) {
    Vec x = _mm256_and_si256(m[t[0]].get(), m[t[1]].get());
    Vec y = _mm256_and_si256(m[t[2]].get(), m[t[3]].get());
    Vec z = _mm256_and_si256(m[t[4]].get(), m[t[5]].get());
    return _mm256_and_si256(x, _mm256_and_si256(y, z));
  }
};
struct Adj {
  Bits val[800][4];
  int stamp[800], b;
  Pre table;
  int turn;
  void init(int x, int y) {
    turn = 0;
    b = pk[order[y]]->b;
    assert(b <= 4);
  }
  inline const Bits *row(int d, int t, int item) {
    if (stamp[item] != cases) {
      if (!turn) {
        turn = 1;
        table.init(d, t);
      }
      auto &p = pk[order[d]]->seq[item];
      for (int i = 0; i < b; i++)
        val[item][i].put(Pre::first(table.masks[i], p));
      stamp[item] = cases;
    }
    return val[item];
  }
};
Adj graph[6][6];
Bits live[6][6][4];
inline bool filter(int d, int t, int id) {
  auto &g = graph[d][t];
  auto edge = g.row(d, t, id);
  Bits *a = live[d][t], *b = live[d + 1][t];
  Vec q = _mm256_and_si256(a[0].get(), edge[0].get());
  b[0].put(q);
  for (int i = 1; i < g.b; i++) {
    Vec m = _mm256_and_si256(a[i].get(), edge[i].get());
    b[i].put(m);
    q = _mm256_or_si256(q, m);
  }
  return !_mm256_testz_si256(q, q);
}
template <int d> struct Search {
  static void run() {
    auto &x = *pk[order[d]];
    for (int i = 0; i < x.b; i++)
      for (int w = 0; w < 4; w++)
        for (U a = live[d][d][i].u[w]; a; a &= a - 1) {
          int id = i * 256 + 64 * w + __builtin_ctzll(a);
          choices[d] = id;
          distanceSteps[d]++;
          int t = d + 1;
          while (t < 6 && filter(d, t, id))
            t++;
          if (t == 6)
            Search<d + 1>::run();
        }
  }
};
template <> struct Search<6> {
  static void run() {
    distanceSteps[6]++;
    found();
  }
};
void visit() {
  cases++;
  for (int i : J) {
    int j = i;
    while (j && pk[order[j - 1]]->n > pk[i]->n)
      order[j] = order[j - 1], j--;
    order[j] = i;
  }
  for (int i : J) {
    auto &x = *pk[order[i]];
    assert(x.n <= 800);
    for (int q = 0; q < x.b; q++)
      for (int p = 0; p < 4; p++) {
        int k = x.n - 256 * q - 64 * p;
        live[0][i][q].u[p] = k >= 64 ? ~U(0) : k <= 0 ? 0 : (U(1) << k) - 1;
      }
    for (int j = i + 1; j < 6; j++)
      graph[i][j].init(i, j);
  }
  Search<0>::run();
}

// Synthetic domains for checking the disjointness search. The six distinguished
// targets are disjoint pieces from a real 180-row slice. They need not meet the
// earlier, separate conditions on the marked faces of a cube.
void checkJoin(const char *file) {
  ifstream f(file);
  assert(f);
  char c;
  int x, y, z, w, rows = 0;
  Mask u[6] = {};
  while (f >> x >> c >> y >> c >> z >> c >> w) {
    for (int k : {x, y, z, w})
      assert(k >= 0 && k < 6);
    u[x][y] |= U(1) << (z * 6 + w);
    rows++;
  }
  assert(f.eof() && rows == 180);
  Cube a;
  for (int i : J)
    for (int j : J)
      for (int k : J)
        a[i][j][k] = (i + j + k) % 6;
  maps.init(a);
  for (int i : J) {
    P p = perm[(127 * i + 19) % 720], q = perm[(247 * i + 29) % 720],
      r = perm[(391 * i + 57) % 720];
    for (int j = 0; j < 216; j++) {
      auto t = unpack3(j);
      int k = pack3({p[t[(i + 1) % 3]], q[t[(i + 2) % 3]], r[t[i % 3]]});
      maps.to[i][j] = k;
      maps.from[i][k] = j;
    }
  }
  for (int i : J)
    for (int j : J)
      for (int k = 0; k < 216; k++)
        maps.turn[i][j][k] = maps.to[j][maps.from[i][k]];
  auto translate = [&](int i, int h) {
    Mask v{};
    for (int j : J)
      for (U p = u[h][j]; p; p &= p - 1) {
        int k = maps.to[i][j * 36 + __builtin_ctzll(p)];
        v[k / 36] |= U(1) << (k % 36);
      }
    for (U p : v)
      assert(__builtin_popcountll(p) == 5);
    return v;
  };
  P n{1, 65, 257, 300, 516, 799};
  for (int bad = 0; bad < 2; bad++) {
    Pack examples[6];
    for (int i : J) {
      vector<Mask> v(n[i], translate(i, i == 1 ? 2 : 0));
      if (!bad || i != 5)
        v[n[i] - 1] = translate(i, i);
      examples[i].fill(v);
      pk[i] = &examples[i];
    }
    checking = true;
    outputs = 0;
    visit();
    assert(outputs == 1 - bad);
    cout << "control " << bad << " found " << outputs << endl;
  }
  checking = false;
  outputs = 0;
  for (auto &r : graph)
    for (auto &g : r)
      fill(g.stamp, g.stamp + 800, 0);
  cases = 0;
  for (auto &d : distanceSteps)
    d = 0;
}

void examine(Cube &b) {
  loaded++;
  for (dir = 0; dir < 4; dir++) {
    Cube a;
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          Point s{i, j, k, b[i][j][k]};
          swap(s[0], s[dir]);
          a[s[0]][s[1]][s[2]] = s[3];
        }
    maps.init(a);
    for (gap = 0; gap < 216; gap++) {
      for (int i : J)
        pk[i] = &data[maps.cl[i]][maps.to[i][gap]];
      visit();
    }
  }
}
void report() {
  cout << "cubes " << loaded << " tests " << cases << " counts";
  for (auto z : distanceSteps)
    cout << " " << z;
  cout << " hits " << outputs << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}
int run(int argc, char **argv) {
  assert(argc == 5 || argc == 6);
  prepare();
  if (argc > 5) {
    extra.test();
    checkJoin(argv[5]);
  }
  LL sum = 0, peak = 0;
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < 216; j++) {
      sum += db[i][j].size();
      peak = max<LL>(peak, db[i][j].size());
      data[i][j].fill(db[i][j]);
      vector<Mask>().swap(db[i][j]);
    }
  cout << "all faces " << sum << " peak " << peak << endl;
  out.open(argv[2]);
  assert(out);
  int lo = atoi(argv[3]), hi = atoi(argv[4]);
  cubeid = 0;
  for (int n = 0; n < 12 && cubeid < hi; n++) {
    ifstream f(string(argv[1]) + "/c" + to_string(n) + ".bin", ios::binary);
    assert(f);
    char r[216];
    while (cubeid < hi && f.read(r, 216)) {
      if (cubeid >= lo) {
        Cube b;
        int k = 0;
        for (auto &a : b)
          for (auto &p : a)
            for (auto &x : p) {
              x = r[k++] - '0';
              assert(x >= 0 && x < 6);
            }
        examine(b);
        if (!(loaded % 100) || loaded <= 2)
          report();
      }
      cubeid++;
    }
  }
  assert(cubeid == hi);
  report();
  out.close();
  assert(out);
  return 0;
}
} // namespace TestStar
int main(int argc, char **argv) { return TestStar::run(argc, argv); }
