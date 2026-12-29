#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;

namespace GroupCheck {
using LL = long long;
using Word = array<int, 5>;
using P = array<int, 6>;
const Word I{0, 1, 2, 3, 4};
const P J{0, 1, 2, 3, 4, 5};
const int M = 32768;
int G, N = 6;
int add(int x, int y) {
  return ((x % 3) + (G == 7 && x >= 3 ? 2 : 1) * (y % 3)) % 3 +
         3 * ((x / 3) ^ (y / 3));
}
int reflect(int x, int bit) {
  return 3 * (x / 3) + (bit ? 2 : 1) * (x % 3) % 3;
}
int key(Word v) {
  return v[0] + 8 * v[1] + 64 * v[2] + 512 * v[3] + 4096 * v[4];
}
Word word(int x) {
  Word v;
  for (int &p : v) {
    p = x & 7;
    x >>= 3;
  }
  return v;
}
struct Action {
  Word perm = I;
  array<P, 5> f{J, J, J, J, J};
  Word act(Word v) const {
    Word r;
    for (int i : I) {
      int a = v[i];
      r[perm[i]] = a < 6 ? f[i][a] : a;
    }
    return r;
  }
};
Action leftAction(int a) {
  Action g;
  for (int i : I)
    for (int x : J)
      g.f[i][x] = add(a, x);
  return g;
}
vector<Action> regular(int group, int q, int twist) {
  G = group;
  vector<Action> t;
  t.push_back(leftAction(1));
  t.push_back(leftAction(3));
  for (int k = 1; k <= (q == 4 ? 1 : 2); k++) {
    Action g;
    for (int i : I) {
      if (i < 4)
        g.perm[i] = q == 4 ? (i + k) % 4 : i ^ k;
      for (int x : J)
        g.f[i][x] = reflect(x, twist && (k & 1));
    }
    t.push_back(g);
  }
  return t;
}
struct Disjoint {
  int p[M];
  int root(int x) { return p[x] == x ? x : p[x] = root(p[x]); }
  void join(int a, int b) {
    a = root(a);
    b = root(b);
    if (a != b)
      p[max(a, b)] = min(a, b);
  }
  void init(const vector<Action> &t) {
    for (const auto &g : t) {
      Word p = g.perm;
      sort(p.begin(), p.end());
      assert(p == I);
      for (auto a : g.f) {
        if (N == 5)
          assert(a[5] == 5);
        sort(a.begin(), a.end());
        assert(a == J);
      }
    }
    iota(p, p + M, 0);
    for (auto g : t)
      for (int k = 0; k < M; k++)
        join(k, key(g.act(word(k))));
  }
} equiv;
vector<vector<int>> v, lineIds;
int nl, objs;
int at[M], by[M], use[M], marker[M];
// The symbol 6 is the star. A 7 marks the missing coordinate of a line.
// A row orbit is allowed only if no two rows cover the same actual line.
void make(const vector<Action> &t) {
  equiv.init(t);
  fill(at, at + M, -1);
  fill(by, by + M, -1);
  fill(marker, marker + M, -1);
  fill(use, use + M, -1);
  nl = objs = 0;
  v.clear();
  lineIds.clear();
  int n = 0, all = 0;
  for (int i = 0; i < M; i++) {
    auto a = word(i);
    if (N == 5 && count(a.begin(), a.end(), 5))
      continue;
    if (count(a.begin(), a.end(), 6) > 1)
      continue;
    int h = count(a.begin(), a.end(), 7), k = equiv.root(i);
    if (h == 1) {
      if (at[k] < 0)
        at[k] = nl++;
      at[i] = at[k];
      n++;
    } else if (!h) {
      all++;
      if (by[k] < 0) {
        by[k] = objs++;
        v.emplace_back();
      }
      by[i] = by[k];
      v[by[i]].push_back(i);
    }
  }
  assert(n == 5 * N * N * N * (N + 4) && all == N * N * N * N * (N + 5));
  int ok = 0;
  for (int i = 0; i < objs; i++) {
    vector<int> line;
    bool possible = true;
    for (int id : v[i])
      for (int h : I) {
        int x = id | (7 << (3 * h));
        if (marker[x] == i)
          possible = false;
        marker[x] = i;
        int k = at[x];
        assert(k >= 0);
        if (use[k] != i) {
          use[k] = i;
          line.push_back(k);
        }
      }
    if (!possible)
      line.clear();
    else
      ok++;
    lineIds.push_back(move(line));
  }
  cout << " columns " << nl << " orbits " << objs << " allowed " << ok;
}
struct Matrix {
  static const int MX = 11000, LEN = 90000;
  int left[MX], right[MX], cnt[MX], up[LEN], down[LEN], item[LEN], index[LEN],
      start[LEN];
  int n, top, q;
  LL nodes;
  struct Choice {
    int orb, phase, tile;
  };
  Choice row[15000];
  int path[2300], length;

  int deepest;
  void initialize() {
    nodes = 0;
    deepest = 0;
    n = nl;
    assert(n + 1 < MX);
    for (int i = 0; i <= n; i++) {
      up[i] = down[i] = i;
      left[i] = i - 1;
      right[i] = i + 1;
      cnt[i] = 0;
    }
    left[0] = n;
    right[n] = 0;
    top = n + 1;
    q = 0;
  }
  void put(int col) {
    int h = ++col, x = top++;
    assert(x < LEN && h > 0 && h <= n);
    cnt[h]++;
    item[x] = h;
    index[x] = q;
    up[x] = up[h];
    down[x] = h;
    up[h] = down[up[x]] = x;
  }

  void setup() {
    initialize();
    for (int i = 0; i < objs; i++)
      if (!lineIds[i].empty()) {
        row[q] = {i, 0, 0};
        start[q] = top;
        for (int j : lineIds[i])
          put(j);
        q++;
      }
    start[q] = top;
  }
  inline void cover(int h) {
    right[left[h]] = right[h];
    left[right[h]] = left[h];
    for (int x = down[h]; x != h; x = down[x]) {
      int r = index[x];
      for (int i = start[r]; i < start[r + 1]; i++)
        if (i != x) {
          cnt[item[i]]--;
          up[down[i]] = up[i];
          down[up[i]] = down[i];
        }
    }
  }
  inline void restore(int h) {
    for (int x = up[h]; x != h; x = up[x]) {
      int r = index[x];
      for (int i = start[r + 1] - 1; i >= start[r]; i--)
        if (i != x) {
          cnt[item[i]]++;
          up[down[i]] = down[up[i]] = i;
        }
    }
    right[left[h]] = left[right[h]] = h;
  }
  int dfs(int d) {
    ++nodes;
    if (d > deepest)
      deepest = d;
    if (!right[0]) {
      length = d;
      return 1;
    }
    int s = 10, h = 0;
    for (int c = right[0]; c; c = right[c])
      if (cnt[c] < s) {
        h = c;
        s = cnt[c];
        if (!s)
          return 0;
      }
    assert(h);
    cover(h);
    for (int x = down[h]; x != h; x = down[x]) {
      int r = index[x];
      path[d] = r;
      for (int i = start[r]; i < start[r + 1]; i++)
        if (i != x)
          cover(item[i]);
      int ok = dfs(d + 1);
      if (ok)
        return ok;
      for (int i = start[r + 1] - 1; i >= start[r]; i--)
        if (i != x)
          restore(item[i]);
    }
    restore(h);
    return 0;
  }

  void emit(const string &file) {
    ofstream out(file);
    assert(out);
    static int cov[M];
    fill(cov, cov + M, 0);
    int n = 0, m = 0;
    for (int i = 0; i < length; i++)
      for (int id : v[row[path[i]].orb]) {
        for (int h : I)
          assert(++cov[id | (7 << (3 * h))] == 1);
        m++;
        auto a = word(id);
        if (find(a.begin(), a.end(), 6) == a.end()) {
          for (int j : I)
            out << a[j] << (j == 4 ? '\n' : ',');
          n++;
        }
      }
    assert(m == N * N * N * (N + 4) && n == N * N * N * (N - 1));
    out.close();
    assert(out);
  }
} matrix;
int solve(const vector<Action> &t, const string &file) {
  make(t);
  matrix.setup();
  int z = matrix.dfs(0);
  cout << " result " << z << " nodes " << matrix.nodes << " depth "
       << matrix.deepest << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
  if (z == 1 && N == 5)
    matrix.emit(file);
  return z;
}

P flip() { return P{3, 4, 5, 0, 1, 2}; }
P comp(P a, P b) {
  P v;
  for (int i : J)
    v[i] = a[b[i]];
  return v;
}
P inverse(P a) {
  P b;
  for (int i : J)
    b[a[i]] = i;
  return b;
}
int fixed(P a) {
  int n = 0;
  for (int i : J)
    n += (a[i] == i);
  return n;
}
bool inv(P a) { return comp(a, a) == J; }
Action uniform(Word perm, P p) {
  Action g;
  g.perm = perm;
  g.f.fill(p);
  return g;
}
const Word u{1, 0, 2, 3, 4}, swap23{0, 1, 3, 2, 4}, t{2, 3, 0, 1, 4};
vector<Action> separate(int group) {
  G = group;
  P r{0, 2, 1, 3, 5, 4};
  return {leftAction(1), leftAction(3), uniform(u, r), uniform(swap23, r)};
}
vector<Action> s4() {
  vector<Action> gs;
  for (int j = 0; j < 3; j++) {
    Word p = I;
    swap(p[j], p[j + 1]);
    P a = J;
    swap(a[j], a[j + 1]);
    swap(a[4], a[5]);
    gs.push_back(uniform(p, a));
  }
  return gs;
}
P alpha{0, 2, 1, 3, 5, 4}, alpha2{0, 5, 4, 3, 2, 1};
vector<Action> split3(bool k) {
  Action h = uniform(Word{0, 1, 2, 4, 3}, J),
         s = uniform(Word{0, 2, 1, 3, 4}, alpha),
         c = uniform(Word{1, 2, 0, 3, 4}, J);
  for (int i = 0; i < 3; i++)
    h.f[i] = k ? alpha2 : alpha;
  return {uniform(I, flip()), s, c, h};
}
using Three = array<P, 3>;
set<Three> dihedral(bool restrict) {
  vector<P> central, twos;
  P p = J, a = flip();
  do {
    if (comp(a, p) != comp(p, a))
      continue;
    central.push_back(p);
    if (inv(p))
      twos.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  assert(central.size() == 48);
  set<Three> z;
  for (P x : twos)
    for (P y : twos) {
      P xy = comp(x, y);
      if (!inv(comp(xy, xy)) || inv(xy))
        continue;
      for (P b : twos) {
        if (restrict && (fixed(b) != 2 || fixed(comp(a, b)) || fixed(x) != 2 ||
                         fixed(comp(a, x))))
          continue;
        Three r{x, y, b};
        for (auto p : central) {
          auto j = inverse(p);
          P e = comp(p, comp(x, j)), d = comp(p, comp(y, j)),
            f = comp(p, comp(b, j));
          if (pair<P, P>{e, d} < pair<P, P>{r[0], r[1]})
            r[0] = e, r[1] = d;
          r[2] = min(r[2], f);
        }
        z.insert(r);
      }
    }
  return z;
}
vector<Action> d8(const Three &k) {
  Action g = uniform(u, k[2]);
  g.f[4] = k[0];
  Action h = uniform(t, J);
  h.f[4] = k[1];
  return {uniform(I, flip()), g, h};
}

void control(string file) {
  N = 5;
  auto a = uniform(I, P{1, 2, 3, 4, 0, 5});
  auto b = uniform(Word{1, 2, 3, 0, 4}, J);
  cout << "positive control";
  assert(solve({a, b}, file) == 1);
  N = 6;
}
} // namespace GroupCheck

int main(int argc, char **argv) {
  using namespace GroupCheck;
  assert(argc == 2);
  string file = argv[1];
  control(file);
  for (int g : {6, 7}) {
    cout << "separate " << g;
    assert(solve(separate(g), file) == 0);
    cout << "V4 " << g;
    assert(solve(regular(g, 2, 1), file) == 0);
  }
  cout << "S4";
  assert(solve(s4(), file) == 0);
  for (int i : {0, 1}) {
    cout << "mixed " << i;
    assert(solve(split3(i), file) == 0);
  }
  auto all = dihedral(true);
  int i = 0;
  cout << "D8 total " << all.size() << endl;
  for (auto k : all) {
    cout << "D8 " << i++;
    for (auto a : k) {
      cout << " ";
      for (int x : a)
        cout << x;
    }
    assert(solve(d8(k), file) == 0);
  }
}
