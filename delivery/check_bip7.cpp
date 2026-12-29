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
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Four {
using U = uint64_t;
using Point = array<int, 4>;
using Perm = array<int, 7>;
constexpr Point axes = {0, 1, 2, 3};
const Perm sym = {0, 1, 2, 3, 4, 5, 6};
inline int enc(const Point &w) {
  return ((w[0] * 7 + w[1]) * 7 + w[2]) * 7 + w[3];
}
inline int skip(const Point &w, int t) {
  int n = 0;
  for (int i : axes)
    if (i != t)
      n = n * 7 + w[i];
  return 343 * t + n;
}
vector<vector<Point>> slices;
vector<Perm> maps;
struct Match {
  int x, y;
  Point a, b;
};
vector<Match> pairs;
void setup(string file, string pairfile) {
  auto p = sym;
  for (int k = 1; k >= 0; k--)
    do {
      bool q = true;
      for (int i = 0; i < 3; i++)
        if (p[i] % 3 != p[i + 3] % 3)
          q = false;
      if (q == k)
        maps.push_back(p);
    } while (next_permutation(p.begin(), p.begin() + 6));
  assert(maps.size() == 720);
  ifstream f(file);
  assert(f);
  int x, y, z, t;
  string line;
  while (f >> x >> y >> z >> t >> line) {
    assert(x == int(slices.size()) && line.size() == 720);
    vector<Point> S;
    int cnt[1372] = {};
    for (int k = 0; k < 180; k++) {
      Point p;
      for (int i : axes) {
        p[i] = line[4 * k + i] - '0';
        assert(0 <= p[i] && p[i] < 6);
      }
      for (int i : axes)
        assert(!cnt[skip(p, i)]++);
      S.push_back(p);
    }
    for (int i : axes)
      for (int j = 0; j < 216; j++) {
        Point p;
        int r = j;
        for (int k : axes)
          if (i == k)
            p[k] = 6;
          else
            p[k] = r % 6, r /= 6;
        if (!cnt[skip(p, i)])
          S.push_back(p);
      }
    assert(S.size() == 324);
    slices.push_back(S);
  }
  assert(f.eof());
  ifstream g(pairfile);
  assert(g);
  Match m;
  while (g >> m.x >> m.y) {
    for (int &i : m.a)
      g >> i;
    for (int &i : m.b)
      g >> i;
    assert(g);
    pairs.push_back(m);
  }
  assert(g.eof());
}
using Count = long long;
Count nodes, pairTests, choices;
using Mask = array<U, 3>;
// Vertices are points in one three-coordinate face. Each line is
// a clique of size four, and each point is in three cliques.
// Select one point on every line. At depth d, left[k] lists all
// uncovered lines with k remaining points.
struct Graph {
  int nb[192][9], deg[192], n, lines;
  int size[1372], line[144][4], col[192][3], mapcol[1372], num[192];
  int open[144];
  bool used[192];
  U left[5][3];
  vector<Mask> sets[2];
  Mask pick;
  void update(int z, int mask) {
    int m = open[z];
    U b = U(1) << (z & 63);
    if (m)
      left[__builtin_popcount(m)][z >> 6] ^= b;
    if (mask)
      left[__builtin_popcount(mask)][z >> 6] ^= b;
    open[z] = mask;
  }
  void visit(int s, int depth, int v) {
    nodes++;
    int killed[9], kn = 0, prev[3];
    int stack[18], top = 0;
    for (int i = 0; i < 3; i++) {
      int z = col[v][i] >> 2;
      prev[i] = open[z];
      assert(prev[i]);
      update(z, 0);
    }
    bool ok = true;
    for (int i = 0; i < 9 && ok; i++) {
      int u = nb[v][i];
      if (used[u])
        continue;
      used[u] = true;
      killed[kn++] = u;
      for (int e : col[u]) {
        int z = e >> 2;
        if (!open[z])
          continue;
        stack[top++] = e;
        int m = open[z] ^ (1 << (e & 3));
        update(z, m);
        if (!m) {
          ok = false;
          break;
        }
      }
    }
    if (ok) {
      pick[v >> 6] ^= U(1) << (v & 63);
      if (depth + 1 == n / 4) {
        sets[s].push_back(pick);
        choices++;
      } else {
        int key = -1;
        for (int r = 1; r <= 4 && key < 0; r++)
          for (int b = 0; b < 3; b++)
            if (left[r][b]) {
              key = 64 * b + __builtin_ctzll(left[r][b]);
              break;
            }
        assert(key >= 0);
        for (int y = open[key]; y; y &= y - 1)
          visit(s, depth + 1, line[key][__builtin_ctz(y)]);
      }
      pick[v >> 6] ^= U(1) << (v & 63);
    }
    while (top) {
      int e = stack[--top], z = e >> 2;
      update(z, open[z] ^ (1 << (e & 3)));
    }
    while (kn)
      used[killed[--kn]] = false;
    for (int i = 0; i < 3; i++)
      update(col[v][i] >> 2, prev[i]);
  }
  // The other two colors exist exactly when their induced graph is bipartite.
  bool bip(const Mask &a, const Mask &b) {
    pairTests++;
    Mask m;
    for (int i = 0; i < 3; i++)
      m[i] = a[i] | b[i];
    int paint[192] = {}, q[192];
    for (int k = 0; k < n; k++)
      if (!paint[k] && !(m[k >> 6] >> (k & 63) & 1)) {
        int end = 1;
        q[0] = k;
        paint[k] = 1;
        for (int j = 0; j < end; j++) {
          int v = q[j];
          for (int u : nb[v]) {
            if (m[u >> 6] >> (u & 63) & 1)
              continue;
            if (paint[u] == paint[v])
              return false;
            if (!paint[u])
              paint[u] = -paint[v], q[end++] = u;
          }
        }
      }
    return true;
  }
  bool join() {
    if (sets[0].size() > sets[1].size())
      sets[0].swap(sets[1]);
    int B = (sets[1].size() + 63) / 64;
    vector<U> bitmap(B * n);
    for (int i = 0; i < int(sets[1].size()); i++)
      for (int j = 0; j < 3; j++)
        for (U k = sets[1][i][j]; k; k &= k - 1)
          bitmap[B * (64 * j + __builtin_ctzll(k)) + (i >> 6)] |= U(1)
                                                                  << (i & 63);
    vector<U> t(B);
    for (auto &a : sets[0]) {
      fill(t.begin(), t.end(), 0);
      for (int j = 0; j < 3; j++)
        for (U k = a[j]; k; k &= k - 1) {
          const U *p = &bitmap[B * (64 * j + __builtin_ctzll(k))];
          for (int u = 0; u < B; u++)
            t[u] |= p[u];
        }
      for (int u = 0; u < B; u++)
        for (U k = ~t[u]; k; k &= k - 1) {
          int w = 64 * u + __builtin_ctzll(k);
          if (w >= int(sets[1].size()))
            break;
          if (bip(a, sets[1][w]))
            return true;
        }
    }
    return false;
  }
  bool test(const vector<Point> &T, int pos, int value) {
    assert(pos >= 0);
    n = lines = 0;
    fill(size, size + 1372, 0);
    for (auto &w : T)
      if (w[pos] == value) {
        assert(n < 192);
        deg[n] = num[n] = 0;
        for (int i : axes)
          if (i != pos) {
            int l = skip(w, i);
            assert(size[l] < 4);
            if (!size[l])
              mapcol[l] = lines++;
            int h = mapcol[l];
            assert(h < 144);
            col[n][num[n]++] = 4 * h + size[l];
            line[h][size[l]++] = n;
          }
        n++;
      }
    assert(n == (value == 6 ? 144 : 192) && 4 * lines == 3 * n);
    for (auto &a : left)
      fill(a, a + 3, 0);
    for (int h = 0; h < lines; h++) {
      for (int a : line[h])
        for (int b : line[h])
          if (a != b)
            nb[a][deg[a]++] = b;
      open[h] = 0;
      update(h, 15);
    }
    for (int v = 0; v < n; v++) {
      assert(deg[v] == 9 && num[v] == 3);
      used[v] = false;
    }
    pick = Mask{};
    for (int s = 0; s < 2; s++) {
      sets[s].clear();
      // Every coloring uses four different colors on the first clique.
      // Enumerate the first two color classes using this ordering.
      visit(s, 0, line[0][s]);
      if (sets[s].empty())
        return false;
    }
    return join();
  }
} graph;
int banned[2401];
vector<Point> pool;
void init_pair(int id) {
  fill(banned, banned + 2401, 0);
  auto r = pairs.at(id);
  for (auto &p : slices.at(r.x))
    assert(!banned[enc(p)]++);
  for (auto &p : slices.at(r.y)) {
    Point q;
    for (int i : axes)
      q[i] = maps.at(r.b[i])[p.at(r.a[i])];
    assert(!banned[enc(q)]++);
  }
  pool.clear();
  for (int v = 0; v < 2401; v++)
    if (!banned[v]) {
      int z = v, m = 0;
      Point p;
      for (int j = 3; j >= 0; j--) {
        p[j] = z % 7;
        z /= 7;
        m += p[j] == 6;
      }
      if (m <= 1)
        pool.push_back(p);
    }
  assert(pool.size() == 1512);
}

int main_(int argc, char **argv) {
  assert(argc == 4);
  setup(argv[1], argv[2]);
  ifstream f(argv[3]);
  assert(f);
  int id = -1, last = -1;
  string z;
  long long reached[30] = {}, tests = 0, reuse = 0;
  int nr = 0;
  map<string, bool> memo[6];
  vector<Point> rest;
  auto stats = [&]() {
    cout << "cubes " << nr << " visits " << nodes << " choices " << choices
         << " joins " << pairTests << " tests " << tests << " reuse " << reuse
         << " passed";
    for (int i = 0; i < 30 && reached[i]; i++)
      cout << " " << reached[i];
    cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  };
  while (f >> id >> z) {
    assert(z.size() == 216);
    if (last != id) {
      init_pair(id);
      last = id;
      for (auto &a : memo)
        a.clear();
    }
    int cover[1372] = {};
    for (int i = 0; i < 216; i++) {
      Point w = {i / 36, i / 6 % 6, i % 6, z[i] - '0'};
      assert(w[3] >= 0 && w[3] < 6 && !banned[enc(w)]);
      for (int j : axes)
        assert(!cover[skip(w, j)]++);
    }
    bool built = false;
    auto check = [&](int i, int v) {
      if (!built) {
        rest.clear();
        for (auto &w : pool)
          if (*max_element(w.begin(), w.end()) == 6 ||
              z[w[0] * 36 + w[1] * 6 + w[2]] - '0' != w[3])
            rest.push_back(w);
        assert(rest.size() == 1296);
        built = true;
      }
      tests++;
      return graph.test(rest, i, v);
    };
    nr++;
    reached[0]++;
    bool ok = true;
    for (int j = 0; j < 28; j++) {
      int i = j / 7, v = j % 7;
      if (j < 6) {
        auto key = z.substr(36 * v, 36);
        auto it = memo[v].find(key);
        if (it != memo[v].end()) {
          ok = it->second;
          reuse++;
        } else {
          ok = check(i, v);
          memo[v][key] = ok;
        }
      } else
        ok = check(i, v);
      if (!ok)
        break;
      ++reached[j + 1];
      if (j == 5)
        cout << "six faces " << nr << " pair " << id << " cube " << z << endl;
    }
    if (ok) {
      cerr << "An obstruction was not found for cube " << nr << endl;
      return 1;
    }
    if (nr % 5000 == 0 || nr == 1)
      stats();
  }
  assert(f.eof());
  stats();
  assert((slices.size() == 4 && pairs.size() == 510 && nr == 40790) ||
         (slices.size() == 2 && pairs.size() == 54 && nr == 46));
  return 0;
}
} // namespace Four
int main(int argc, char **argv) { return Four::main_(argc, argv); }
