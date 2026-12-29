#include "near_triangle.h"
namespace Near {
using V = array<int, 4>;
using Cube = array<Sq, 6>;
constexpr V IV = {0, 1, 2, 3};
struct Faces {
  Sq a[4][6];
  int lab[4][6];
  int nz[4] = {}, s[4] = {}, n = 0, sum = 0;
  void build(const Cube &c) {
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          V x{i, j, k, c[i][j][k]};
          for (int d : IV)
            a[d][x[d]][x[(d + 1) % 4]][x[(d + 2) % 4]] = x[(d + 3) % 4];
        }
    constexpr int cost[12] = {6, 2, 6, 4, 6, 6, 6, 2, 2, 2, 5, 6};
    for (int d : IV)
      for (int t : J) {
        auto x = lab[d][t] = orbit(a[d][t]);
        if (cost[x] == 2)
          nz[d]++, n++;
        s[d] += cost[x];
        sum += cost[x];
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
Sq normalize(const Sq &a, int j, int k) {
  Sq u;
  auto &back = inv[look(a[j])];
  for (int x : J)
    for (int y : J)
      u[x][y] = back[a[x][y]];
  assert(u[j] == J);
  return u;
}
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
LL strata, anchors, nodes[7], made, hist[91], partial[7];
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

struct Cell {
  U id;
  P r;
  void build(const Sq &a, int first) {
    const P &nn = inv[look(a[first])];
    P v;
    for (int i : J) {
      P t;
      for (int j : J)
        t[j] = nn[a[i][j]];
      r[i] = t[0];
      v[t[0]] = look(t);
    }
    id = code(v);
  }
  Sq norm(const Sq &a) const {
    Sq u;
    const P &nn = inv[look(a[0])];
    for (int i : J)
      for (int j : J)
        u[r[i]][j] = nn[a[i][j]];
    return u;
  }
};
using Matches = unordered_map<U, vector<P>>;
map<U, Matches> dbMatch;
Matches &getmatch(const Cell &h, const Sq &w) {
  auto it = dbMatch.emplace(h.id, Matches{});
  auto &m = it.first->second;
  if (it.second) {
    Sq y = h.norm(w);
    for (auto &g : generate(y)) {
      for (int i : J) {
        Cell b;
        b.build(g, i);
        m[b.id].push_back(b.r);
      }
    }
  }
  return m;
}
struct Item {
  Cube c;
  int out, third, num;
};
struct Root {
  const Item *ptr;
  Cube w;
  Sq f[2][6];
  Cell first[2];
  Matches *stored[2];
  void fill(const Item &x, int d) {
    ptr = &x;
    int k = d - (d > x.out);
    int r = k == 0 ? 1 : 0, s = k == 2 ? 1 : 2;
    for (int i : J)
      for (int j : J)
        for (int l : J) {
          T v{i, j, l};
          int a = x.c[i][j][l], b = v[k];
          w[a][v[r]][v[s]] = f[0][v[r]][a][v[s]] = f[1][v[s]][a][v[r]] = b;
        }
    for (int a = 0; a < 2; a++) {
      first[a].build(f[a][0], 0);
      stored[a] = &getmatch(first[a], f[a][0]);
    }
  }
};
LL pairs, by[2], firsthit[2], allhit[2], hit, counts[4][4][4], brute, checks;

using A = array<int, 12>;
struct Eval {
  map<Key, int> seen;
  map<A, int> cases;
  vector<Key> keys;
  Cube first;
  int id(const Key &v) {
    auto it = seen.emplace(v, seen.size());
    if (it.second)
      keys.push_back(v);
    return it.first->second;
  }
  void test(int n, const Item &u, const Item &v, int permid, int pattern) {
    int b = u.out, c = v.out;
    assert(b < c);
    V p{b, c, 0, 0};
    int z = 2;
    for (int r : IV)
      if (r != b && r != c)
        p[z++] = r;
    int q = c - 1, t = b;
    Cube g[3];
    for (int x : J)
      for (int y : J)
        for (int k : J) {
          V a{x, y, k, first[x][y][k]};
          g[0][a[c]][a[p[2]]][a[p[3]]] = a[b];
          T w{x, y, k};
          g[1][w[q]][w[q == 0 ? 1 : 0]][w[q == 2 ? 1 : 2]] = u.c[x][y][k];
          g[2][w[t]][w[t == 0 ? 1 : 0]][w[t == 2 ? 1 : 2]] =
              inv[permid][v.c[x][y][k]];
        }
    A a;
    for (int s = 0; s <= 1; s++)
      for (int r : J) {
        Sq M[3];
        for (int y : I)
          for (int l : J)
            for (int m : J)
              M[y][l][m] = s ? g[y][l][m][r] : g[y][l][r][m];
        Face3 h;
        h.load(M[0], M[1], M[2]);
        assert((h.score(2) != 2) == (u.third == p[s + 2]));
        assert((h.score(1) != 2) == (v.third == p[s + 2]));
        assert((h.score(0) != 2) == (pattern % 10 == s + 2));
        a[s * 6 + r] = id(h.canon());
      }
    sort(a.begin(), a.begin() + 6);
    sort(a.begin() + 6, a.end());
    A rev;
    copy_n(a.begin() + 6, 6, rev.begin());
    copy_n(a.begin(), 6, rev.begin() + 6);
    cases[min(a, rev)]++;
  }
} wedge;
LL extra;
bool good(const Sq &f, const Sq &g, const P &r) {
  int z = 0, c[6][6] = {};
  for (int i : J)
    for (int j : J) {
      z += c[f[i][j]][g[r[i]][j]]++;
      if (z > 2)
        return false;
    }
  assert(z == 2);
  return true;
}
int test(const Root &a, const Root &b, int d, const P &r) {
  for (int j : J)
    if (!good(a.f[d][j], b.f[d][j], r))
      return -1;
  bool ax = true;
  for (int i : J)
    if (common(a.w[i], b.w[r[i]]) != 2) {
      ax = false;
      break;
    }
  if (ax)
    return d + 1;
  if (d)
    return -1;
  for (int i : J)
    if (!good(a.f[1][i], b.f[1][i], r))
      return -1;
  return 0;
}
void work(int n, const Root &a, const Root &b) {
  pairs++;
  int u = a.ptr->out, v = b.ptr->out;
  V pos{};
  int z = 2;
  pos[0] = u;
  pos[1] = v;
  for (int i : IV)
    if (i != u && i != v)
      pos[z++] = i;
  int t = find(pos.begin(), pos.end(), a.ptr->third) - pos.begin();
  int s = find(pos.begin(), pos.end(), b.ptr->third) - pos.begin();
  int zz = 0;
  for (int d = 0; d < 2; d++) {
    auto &m = *a.stored[d];
    auto it = m.find(b.first[d].id);
    if (it == m.end())
      continue;
    by[d]++;
    const P &p = a.first[d].r, &q = inv[look(b.first[d].r)];
    for (auto &g : it->second) {
      P r;
      for (int i : J)
        r[i] = q[g[p[i]]];
      firsthit[d]++;
      // This must hold by construction.
      assert(good(a.f[d][0], b.f[d][0], r));
      int idx = test(a, b, d, r);
      if (idx < 0)
        continue;
      allhit[d]++;
      int j = idx == 0 ? 0 : 4 - idx;
      counts[t][s][j]++;
      zz++;
      hit++;
      if ((((1 << t) | (1 << s) | (1 << j)) & 12) == 12) {
        extra++;
        wedge.test(n, *a.ptr, *b.ptr, look(r), j);
      }
    }
  }
  if (pairs % 997 == 0 || pairs < 5) {
    int wt = 0;
    checks++;
    for (int k = 0; k < 720; k++) {
      bool yes = test(a, b, 0, perm[k]) >= 0 || test(a, b, 1, perm[k]) >= 0;
      wt += yes;
    }
    brute += wt;
    assert(wt == zz);
  }
}
void flush(int n, const vector<Item> (&x)[4]) {
  for (int i : IV)
    for (int j : IV)
      if (i < j && x[i].size() && x[j].size()) {
        vector<Root> l(x[i].size()), r(x[j].size());
        for (size_t k = 0; k < l.size(); k++)
          l[k].fill(x[i][k], j);
        for (size_t k = 0; k < r.size(); k++)
          r[k].fill(x[j][k], i);
        for (auto &a : l)
          for (auto &b : r)
            work(n, a, b);
      }
}
vector<Item> items[4];
struct Solver {
  int n, out, third;
  Axis a;
  Cube w, l;
  P X, Y, choice[6], perm0;
  vector<P> columns[6];
  U supports[6][6][720], can[7][6];
  int need[6][6];
  void check() {
    made++;
    int cnt = 0;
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
      hist[d]++;
      cnt += d == 90;
    }
    partial[cnt]++;
    V p{};
    p[2] = third;
    p[3] = out;
    int t = 0;
    for (int i : IV)
      if (i != third && i != out)
        p[t++] = i;
    V q{};
    t = 0;
    for (int i : IV)
      if (i != out)
        q[t++] = i;
    Cube y;
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          V r;
          r[p[0]] = i;
          r[p[1]] = j;
          r[p[2]] = k;
          y[r[q[0]]][r[q[1]]][r[q[2]]] = w[i][j][k];
        }
    items[out].push_back({y, out, third, int(made)});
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
        columns[x].push_back(pack(normalize(g, s, r)));
    }
    vector<P> rows;
    for (int y : J) {
      assert(!a.alt[1][y].empty() && a.alt[1][y].size() <= 64);
      can[1][y] = ~U(0);
      for (int x : J)
        fill_n(supports[y][x], 720, 0);
      int k = 0;
      for (auto &g : a.alt[1][y]) {
        auto p = pack(normalize(g, r, s));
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
} job;

void show(int n) {
  cout << n << " active " << strata << " anchors " << anchors << " mates "
       << made << " pairs " << pairs;
  cout << " first " << firsthit[0] << " " << firsthit[1] << " triples " << hit
       << " extra " << extra << " controls " << checks << " " << brute
       << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
int run(int argc, char **argv) {
  assert(argc == 3);
  prep();
  classes();
  mates();
  product();
  census(argv[1], [&](int n, const Cube &b, const Faces &h) {
    if (n % 10000 == 9999)
      show(n + 1);
    for (int out : IV)
      for (int third : IV)
        if (out != third && h.n - h.nz[out] - h.nz[third] == 12) {
          job.n = n;
          job.out = out;
          job.third = third;
          strata++;
          job.test(orient(b, out, third));
        }
    wedge.first = b;
    flush(n, items);
    for (auto &x : items)
      x.clear();
  });
  show(264248);
  for (int i : IV)
    for (int j : IV)
      for (int k : IV)
        if (counts[i][j][k])
          cout << i << j << k << " " << counts[i][j][k] << endl;
  ofstream f(argv[2]);
  assert(f);
  for (int i = 0; i < int(wedge.keys.size()); i++) {
    auto &q = wedge.keys[i];
    Face3 h;
    h.load(q);
    assert(h.canon() == q);
    cout << i << " scores";
    for (int j : I)
      cout << " " << h.score(j);
    cout << endl;
    for (auto t : q)
      f << t << " ";
    f << 1 << endl;
  }
  for (auto &a : wedge.cases) {
    for (auto i : a.first)
      cout << i << " ";
    cout << "times " << a.second << endl;
  }
  return 0;
}
} // namespace Near
int main(int argc, char **argv) { return Near::run(argc, argv); }
