#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <numeric>
namespace Near {
using namespace Census;
Sq swapout(Sq a, int q) {
  Sq b;
  for (int i : J)
    for (int j : J) {
      T x{i, j, a[i][j]};
      b[x[(q + 1) % 3]][x[(q + 2) % 3]] = x[q];
    }
  return b;
}
int common(const Sq &a, const Sq &b) {
  int c[6][6] = {}, n = 0;
  for (int i : J)
    for (int j : J)
      n += c[a[i][j]][b[i][j]]++;
  return n;
}
struct Mates {
  int price[720];
  vector<int> opt[6];
  int floor[7], ord[6], p[6];
  int goal;
  vector<pair<P, int>> list;
  void dfs(int depth, U used, int cost) {
    if (depth == 6) {
      list.push_back({packBoard(), cost});
      return;
    }
    int row = ord[depth];
    for (int j : opt[row]) {
      if (cost + price[j] + floor[depth + 1] > goal)
        break;
      if (used & masks[j])
        continue;
      p[row] = j;
      dfs(depth + 1, used | masks[j], cost + price[j]);
    }
  }
  P packBoard() const {
    Sq a;
    for (int i : J)
      for (int j : J)
        a[j][perm[p[i]][j]] = i;
    return pack(a);
  }
  void build(const Sq &a, int limit) {
    goal = limit;
    list.clear();
    for (int i : J)
      opt[i].clear();
    for (int h = 0; h < 720; h++) {
      int n[6] = {}, z = 0;
      for (int j : J)
        z += n[a[j][perm[h][j]]]++;
      price[h] = z;
      opt[perm[h][0]].push_back(h);
    }
    for (auto &v : opt)
      sort(v.begin(), v.end(),
           [&](int i, int j) { return price[i] < price[j]; });
    iota(ord, ord + 6, 0);
    sort(ord, ord + 6,
         [&](int i, int j) { return price[opt[i][0]] > price[opt[j][0]]; });
    floor[6] = 0;
    for (int j = 5; j >= 0; j--)
      floor[j] = floor[j + 1] + price[opt[ord[j]][0]];
    dfs(0, 0, 0);
  }
};
using V = array<int, 4>;
using Cube = array<Sq, 6>;
constexpr V IV = {0, 1, 2, 3};
struct Faces {
  Sq a[4][6];
  int lab[4][6];
  int nz[4] = {}, n = 0;
  void build(const Cube &c) {
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          V x{i, j, k, c[i][j][k]};
          for (int d : IV)
            a[d][x[d]][x[(d + 1) % 4]][x[(d + 2) % 4]] = x[(d + 3) % 4];
        }

    for (int d : IV)
      for (int t : J) {
        auto x = lab[d][t] = orbit(a[d][t]);
        if (x == 1 || x == 7 || x == 8 || x == 9)
          nz[d]++, n++;
      }
  }
};
template <class Eval> void census(string path, Eval call) {
  int n = 0;
  for (int q = 0; q < 12; q++) {
    ifstream f(path + "/c" + to_string(q) + ".bin", ios::binary);
    assert(f);
    char v[216];
    while (f.read(v, 216)) {
      Cube a;
      int j = 0;
      for (auto &b : a)
        for (auto &r : b)
          for (int &x : r) {
            x = v[j++] - '0';
            assert(0 <= x && x < 6);
          }
      Faces h;
      h.build(a);
      call(n, a, h);
      n++;
    }
  }
  assert(n == 264248);
}
Mates db[12][3];
void mates() {
  for (int k = 0; k < 12; k++) {
    cout << "class " << k;
    for (int p : I) {
      Sq t = swapout(reps[k], p);
      auto &e = db[k][p];
      e.build(t, 3);
      assert(e.list.size() <= 64);
      for (auto &v : e.list)
        assert(v.second == 2 && common(t, unpack(v.first)) == 2);
      assert(e.list.empty() == (k != 1 && k != 7 && k != 8 && k != 9));
      cout << " " << e.list.size();
    }
    cout << endl;
  }
}
// Change order and labels on the two arguments of a candidate mate.
// Output labels of that mate can always be chosen freely.
vector<Sq> generate(const Sq &a) {
  Par h;
  auto &r = norm(a, h);
  Par b = compose(r.rev, h);
  assert(b.act(a) == reps[r.orbit]);
  int k = 0;
  while (b.p[k] != 2)
    k++;
  int u = (k + 1) % 3, v = (k + 2) % 3;
  vector<Sq> out;
  for (auto &e : db[r.orbit][k].list) {
    assert(e.second == 2);
    auto w = unpack(e.first);
    Sq g;
    for (int i : J)
      for (int j : J) {
        int y = b.f[u][b.p[u] ? j : i], z = b.f[v][b.p[v] ? j : i];
        g[i][j] = w[y][z];
      }
    assert(common(g, a) == 2);
    out.push_back(g);
  }
  return out;
}
struct Axis {
  Sq at[3][6]; // index axes x,y,z with fixed direction first, other two in
               // increasing order
  vector<Sq> alt[3][6];
  void fill(const Cube &l, bool force = true) {
    for (int x : J)
      for (int y : J)
        for (int z : J) {
          at[0][x][y][z] = at[1][y][x][z] = at[2][z][x][y] = l[x][y][z];
        }
    if (force)
      for (int d : I)
        for (int v : J)
          alt[d][v] = generate(at[d][v]);
  }
};
Sq normalize(const Sq &a, int j) {
  Sq u;
  auto &back = inv[look(a[j])];
  for (int x : J)
    for (int y : J)
      u[x][y] = back[a[x][y]];
  assert(u[j] == J);
  return u;
}
struct Bridge {
  struct Layer {
    vector<Sq> near;
    U supports[720] = {};
  } f[6];
  int r, s;
  void create(const Axis &d, int i, int j) {
    r = i;
    s = j;
    for (int z : J) {
      Layer &l = f[z];
      fill_n(l.supports, 720, 0);
      l.near.clear();
      for (auto &g : d.alt[2][z]) {
        Sq u = normalize(g, r);
        P p;
        for (int t : J)
          p[t] = u[t][s];
        l.supports[look(p)] |= U(1) << l.near.size();
        l.near.push_back(u);
      }
      assert(l.near.size() <= 64);
    }
  }
  // Fix planes x=r and y=s. Their common line determines
  // the order of the symbols in the second plane.
  int prepare(const Sq &a, const Sq &g) {
    for (int z : J)
      h[g[r][z]] = a[s][z];
    int m = 0;
    for (int z : J) {
      for (int y : J)
        base[z][y] = a[y][z];
      const auto &t = inv[look(base[z])];
      P p;
      for (int x : J)
        p[x] = t[h[g[x][z]]];
      ok[z] = f[z].supports[look(p)];
      m += bool(ok[z]);
    }
    return m;
  }
  P h, base[6];
  U ok[6];
};
Cube orient(const Cube &c, int out, int third) {
  V p{};
  p[2] = third;
  p[3] = out;
  int rem = 0;
  for (int j : IV)
    if (j != third && j != out)
      p[rem++] = j;
  assert(rem == 2);
  Cube a;
  for (int x : J)
    for (int y : J)
      for (int z : J) {
        V t{x, y, z, c[x][y][z]};
        a[t[p[0]]][t[p[1]]][t[p[2]]] = t[p[3]];
      }
  return a;
}

// At least one minimum plane on each axis. When five are on
// the third axis, one more plane is forced. When there are four
// on every axis, check the necessary conditions in the first two.
struct Three {
  Axis a;
  Cube w;
  Bridge e;
  P order, X, Y;
  int x0, y0;
  LL strata = 0, combos = 0, anchors = 0, nodes[6] = {}, pairs = 0, fail = 0;
  int best = 0;
  const Sq *v0, *p0;
  bool possible(int d) {
    int cnt = 0;
    for (int x : J) {
      if (x == (d ? y0 : x0)) {
        cnt++;
        continue;
      }
      for (auto &g : a.alt[d][x]) {
        P map;
        if (d == 0)
          for (int z : J)
            map[g[y0][z]] = e.h[(*p0)[x][z]];
        else
          for (int z : J)
            map[g[x0][z]] = (*v0)[x][z];
        bool ok = true;
        for (int j = 0; j < 4 && ok; j++)
          for (int k : J) {
            int z = order[j];
            if (map[g[k][z]] != (d ? w[k][x][z] : w[x][k][z])) {
              ok = false;
              break;
            }
          }
        if (ok) {
          cnt++;
          break;
        }
      }
    }
    return cnt >= 4;
  }

  void choose(int dep, int q) {
    nodes[dep]++;
    if (dep == q) {
      if (q == 4) {
        if (possible(0) && possible(1))
          fail++;
      } else {
        for (int x : J)
          for (int y : J) {
            int missing = 63;
            for (int i = 0; i < 5; i++)
              missing ^= 1 << w[x][y][order[i]];
            assert(__builtin_popcount(missing) == 1);
            w[x][y][order[5]] = __builtin_ctz(missing);
          }
        Axis b;
        b.fill(w, false);
        int score = 0;
        for (int d : I)
          for (int v : J)
            score += (common(a.at[d][v], b.at[d][v]) == 2);
        best = max(best, score);
        if (score >= 12)
          fail++;
      }
      return;
    }
    int z = order[dep];
    for (U r = e.ok[z]; r; r &= r - 1) {
      auto &v = e.f[z].near[__builtin_ctzll(r)];
      bool valid = true;
      for (int x : J) {
        for (int y : J) {
          int q = w[x][y][z] = e.base[z][v[x][y]];
          for (int h = 0; h < dep; h++)
            if (w[x][y][order[h]] == q)
              valid = false;
          if (!valid)
            break;
        }
        if (!valid)
          break;
      }
      if (valid)
        choose(dep + 1, q);
    }
  }

  void test(const Cube &l, int q) {
    strata++;
    a.fill(l);
    X = Y = J;
    sort(X.begin(), X.end(),
         [&](int i, int j) { return a.alt[0][i].size() < a.alt[0][j].size(); });
    sort(Y.begin(), Y.end(),
         [&](int i, int j) { return a.alt[1][i].size() < a.alt[1][j].size(); });
    for (int i : J)
      if (!a.alt[0][X[i]].empty())
        for (int j : J)
          if (!a.alt[1][Y[j]].empty()) {
            if (q == 5 ? i + j > 6 : max(i, j) > 2)
              continue;
            x0 = X[i];
            y0 = Y[j];
            combos++;
            e.create(a, x0, y0);
            for (auto &v : a.alt[0][x0])
              for (auto &p : a.alt[1][y0]) {
                anchors++;
                v0 = &v;
                p0 = &p;
                int m = e.prepare(v, p);
                if (m < q || m < i + j)
                  continue;
                pairs++;
                for (int r : J)
                  for (int s = r + 1; s <= (q == 4 ? 5 : 6); s++) {
                    if (q == 5 && s < 6)
                      continue;
                    if (m - bool(e.ok[r]) - (q == 4 && e.ok[s]) != q)
                      continue;
                    int u = 0;
                    for (int t : J)
                      if (t != r && t != s)
                        order[u++] = t;
                    assert(u == q);
                    order[q] = r;
                    sort(order.begin(), order.begin() + q, [&](int i, int j) {
                      return __builtin_popcountll(e.ok[i]) <
                             __builtin_popcountll(e.ok[j]);
                    });
                    choose(0, q);
                  }
              }
          }
  }
  void show(int q) {
    cout << "three axes, " << q << " planes: " << strata << " cases, " << combos
         << " starts, " << anchors << " pairs, " << pairs << " passed. nodes";
    for (auto k : nodes)
      cout << " " << k;
    cout << " best " << best << " exceptions " << fail << endl;
  }
} four, five;
// All planes in two directions. Rows and columns of the cube
// are restricted by matching each of the 36 shared lines.
int mul[720][720], rev[720];
void product() {
  for (int i = 0; i < 720; i++) {
    rev[i] = look(inv[i]);
    for (int j = 0; j < 720; j++) {
      P h;
      for (int z : J)
        h[z] = perm[i][perm[j][z]];
      mul[i][j] = look(h);
    }
  }
}

struct Two {
  LL strata = 0, anchors = 0, nodes[7] = {}, made = 0;
  int minimum = 100, least = 1000, distinct = 0;
  Cube sample[2];
  Axis a;
  Cube w, l;
  P X, Y, choice[6], perm0;
  vector<P> columns[6];
  U supports[6][6][720], can[7][6];
  int need[6][6];
  void check() {
    made++;
    int n = 0, score = 0;
    for (int x : J)
      for (int y : J)
        w[x][y] = perm[mul[perm0[x]][choice[x][y]]];
    Axis b;
    b.fill(w, false);
    for (int d = 0; d < 2; d++)
      for (int i : J)
        assert(common(a.at[d][i], b.at[d][i]) == 2);
    for (int z : J) {
      int d = common(a.at[2][z], b.at[2][z]);
      minimum = min(minimum, d);
      score += d;
      U m = 0;
      for (int i : J)
        for (int j : J)
          m |= U(1) << (6 * l[i][j][z] + w[i][j][z]);
      n += __builtin_popcountll(m);
    }
    if (score < least) {
      sample[0] = l;
      sample[1] = w;
      least = score;
    }
    distinct = max(distinct, n);
  }
  void choose(int dep) {
    nodes[dep]++;
    if (dep == 6) {
      check();
      return;
    }
    int x = X[dep];
    for (const P &g : columns[x]) {
      bool yes = true;
      for (int i = 1; i < 6; i++) {
        int y = Y[i];
        U mask = can[dep + 1][y] =
            can[dep][y] & supports[y][x][mul[need[x][y]][g[y]]];
        if (!mask) {
          yes = false;
          break;
        }
      }
      if (yes) {
        choice[x] = g;
        choose(dep + 1);
      }
    }
  }
  void test(const Cube &b) {
    l = b;
    a.fill(l);
    X = Y = J;
    sort(X.begin(), X.end(),
         [&](int i, int j) { return a.alt[0][i].size() < a.alt[0][j].size(); });
    sort(Y.begin(), Y.end(),
         [&](int i, int j) { return a.alt[1][i].size() < a.alt[1][j].size(); });
    int r = X[0], s = Y[0];
    for (int x : J) {
      columns[x].clear();
      assert(!a.alt[0][x].empty());
      for (auto &g : a.alt[0][x])
        columns[x].push_back(pack(normalize(g, s)));
    }
    vector<P> rows;
    for (int y : J) {
      assert(!a.alt[1][y].empty() && a.alt[1][y].size() <= 64);
      can[1][y] = ~U(0);
      for (int x : J)
        fill_n(supports[y][x], 720, 0);
      int k = 0;
      for (auto &g : a.alt[1][y]) {
        auto p = pack(normalize(g, r));
        if (y == s)
          rows.push_back(p);
        for (int x : J)
          supports[y][x][p[x]] |= U(1) << k;
        k++;
      }
    }
    for (auto &v : columns[r])
      for (auto &p : rows) {
        anchors++;
        choice[r] = v;
        perm0 = p;
        for (int x : J)
          for (int y : J)
            need[x][y] = mul[rev[v[y]]][p[x]];
        choose(1);
      }
  }

  void show() {
    cout << "two axes: " << strata << " cases, " << anchors << " pairs. nodes";
    for (auto k : nodes)
      cout << " " << k;
    cout << " pairs of cubes " << made << " minimum " << minimum
         << " minimum sum " << least << " most distinct " << distinct << endl;
  }
} two;
int run(int argc, char **argv) {
  assert(argc == 2 || argc == 3);
  prep();
  classes();
  mates();
  product();
  census(argv[1], [&](int n, const Cube &b, const Faces &h) {
    if (n % 50000 == 49999)
      cout << "progress " << n + 1 << " time "
           << double(clock()) / CLOCKS_PER_SEC << endl;
    for (int out : IV)
      if (h.n - h.nz[out] >= 12) {
        int first = -1;
        for (int third : IV)
          if (out != third) {
            if (first < 0 || h.nz[third] < h.nz[first])
              first = third;
            if (h.nz[third] >= 5)
              five.test(orient(b, out, third), 5);
            if (h.n - h.nz[third] - h.nz[out] == 12) {
              two.strata++;
              two.test(orient(b, out, third));
            }
          }
        if (h.nz[first] >= 4)
          four.test(orient(b, out, first), 4);
      }
  });
  five.show(5);
  four.show(4);
  two.show();
  assert(five.fail == 0 && four.fail == 0 && two.made > 0 && two.minimum >= 12);
  if (argc == 3) {
    ofstream out(argv[2]);
    assert(out);
    for (int x : J)
      for (int y : J)
        for (int z : J) {
          out << x << "," << y << "," << z << "," << two.sample[0][x][y][z]
              << "," << two.sample[1][x][y][z] << "\n";
        }
  }
  cout << "time " << double(clock()) / CLOCKS_PER_SEC << endl;
  return 0;
}
} // namespace Near
int main(int argc, char **argv) { return Near::run(argc, argv); }
