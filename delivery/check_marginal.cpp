#ifdef NDEBUG
#error keep assertions on
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Layers {
using LB = long long;
using U = uint32_t;
using W = uint64_t;
using B = unsigned char;
using V = array<int, 3>;
using P = array<int, 5>;
using M = array<U, 3>;
const V I{0, 1, 2};
const P F{0, 1, 2, 3, 4};
const U full = 33554431;
int code(int x, int y, int z) { return 36 * x + 6 * y + z; }
V vals[216];
int delta(int a, int b) { return (b + 5 - a) % 5; }
int diffcode(V x) { return 5 * delta(x[0], x[1]) + delta(x[0], x[2]); }
V faces(V x) { return {6 * x[0] + x[1], 6 * x[0] + x[2], 6 * x[1] + x[2]}; }
int factor(int i, int x, int y) {
  return i == 0 ? x : i == 1 ? y : delta(x, y);
}
struct Line {
  U ban[3][5] = {};
  U z[600][25];
  int pos[216][3];
  void init() {
    int num = 0;
    V p = I;
    do {
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < 5; b++)
          for (int s = 1; s < 5; s++) {
            U u = 0;
            for (int i : F)
              for (int j : F) {
                V x{0, i, j}, y{x[p[0]] * s, (x[p[1]] * s + a) % 5,
                                (x[p[2]] * s + b) % 5};
                y[0] %= 5;
                U t = 1u << diffcode(y);
                assert(!(u & t));
                u |= t;
                z[num][5 * i + j] = t;
              }
            num++;
          }
    } while (next_permutation(p.begin(), p.end()));
    assert(num == 600);
    for (int k = 0; k < 216; k++) {
      V x = vals[k] = {k / 36, k / 6 % 6, k % 6};
      for (int i : I)
        pos[k][i] = 36 * i + faces(x)[i];
    }
    for (int i : I)
      for (int a : F)
        for (int b : F)
          ban[i][delta(a, b)] |= 1u << (5 * a + b);
  }
  int canonical(U w, U d) const {
    int m = 0;
    for (auto &g : z) {
      U a = 0, b = 0;
      for (U t = d; t; t &= t - 1)
        b |= g[__builtin_ctz(t)];
      if (b < d)
        return 0;
      if (b > d)
        continue;
      for (U t = w; t; t &= t - 1)
        a |= g[__builtin_ctz(t)];
      if (a < w)
        return 0;
      if (a == w)
        m++;
    }
    assert(m && 600 % m == 0);
    return 600 / m;
  }
} act;
struct Layer {
  W support[2] = {};
  M star{};
  V missing{5, 5, 5};
  void add(int t) {
    auto x = vals[t];
    int n = count(x.begin(), x.end(), 5);
    if (n == 0) {
      int k = 25 * x[0] + 5 * x[1] + x[2];
      support[k / 64] |= W(1) << (k % 64);
    }
    if (n == 1)
      for (int i : I) {
        int b = faces(x)[i];
        if (b < 30 && b % 6 != 5)
          star[i] |= 1u << (5 * (b / 6) + b % 6);
      }
    if (n == 2)
      for (int i : I)
        if (x[i] != 5)
          missing[i] = x[i];
  }
};
struct Form {
  U lo, two;
  M n1{}, n2{}, n3{};
  int target[3][5];
  Layer forced;
  bool hole;
  void set(U w, U d, bool h) {
    lo = w;
    two = d;
    hole = h;
    forced = {};
    for (int i : I)
      for (int j : F) {
        int v = 3;
        for (int a : F)
          for (int b : F)
            if (factor(i, a, b) == j) {
              v -= ((w >> (5 * a + b)) & 1) + ((d >> (5 * a + b)) & 1);
            }
        assert(0 <= v && v <= 3);
        target[i][j] = v;
        if (v == 1)
          n1[i] |= act.ban[i][j];
        if (v == 2)
          n2[i] |= act.ban[i][j];
        if (v == 3)
          n3[i] |= act.ban[i][j];
      }
  }
  int allow(int t) {
    auto x = vals[t];
    int n = count(x.begin(), x.end(), 5);
    if (n == 3)
      return hole ? 2 : 0;
    if (n == 2)
      return hole ? 0 : 1;
    if (n == 1)
      for (int i : I) {
        int b = faces(x)[i];
        if (b < 30 && b % 6 != 5) {
          int r = target[i][delta(b / 6, b % 6)];
          return r == 3 ? 2 : (r >= 1);
        }
      }
    int b = diffcode(x);
    if (two >> b & 1)
      return 2;
    return lo >> b & 1;
  }
};
using Opt = array<B, 108>;
struct Latin {
  int value[108][6], bit[216][3], path[36];
  int count[108];
  vector<Layer> answer;
  LB nodes = 0, stars = 0;
  void init() {
    for (int t = 0; t < 216; t++)
      for (int k : I) {
        int c = act.pos[t][k], d = count[c]++;
        value[c][d] = t;
        bit[t][k] = 1 << d;
      }
    for (int v : count)
      assert(v == 6);
  }
  bool take(Opt &u, int t) {
    for (int j : I) {
      int k = act.pos[t][j];
      if (!(u[k] & bit[t][j]))
        return false;
      U choices = u[k] ^ bit[t][j];
      u[k] = 0;
      for (; choices; choices &= choices - 1) {
        int x = value[k][__builtin_ctz(choices)];
        for (int d : I)
          if (d != j) {
            int r = act.pos[x][d];
            assert(u[r] & bit[x][d]);
            u[r] ^= bit[x][d];
            if (!u[r])
              return false;
          }
      }
    }
    return true;
  }
  void run(const Opt &u, int d) {
    nodes++;
    if (d == 36) {
      Layer a;
      for (int x : path)
        a.add(x);
      answer.push_back(a);
      stars++;
      return;
    }
    int k = -1, h = 7;
    for (int j = 0; j < 108; j++)
      if (u[j]) {
        int z = __builtin_popcount(u[j]);
        if (z < h) {
          k = j;
          h = z;
          if (h == 1)
            break;
        }
      }
    assert(k >= 0);
    for (int f = u[k]; f; f &= f - 1) {
      Opt v = u;
      int t = value[k][__builtin_ctz(f)];
      if (take(v, t)) {
        path[d] = t;
        run(v, d + 1);
      }
    }
  }
  void solve(Form &g) {
    answer.clear();
    Opt a{};
    vector<int> forced;
    for (int t = 0; t < 216; t++) {
      int u = g.allow(t);
      if (!u)
        continue;
      if (u == 2) {
        forced.push_back(t);
        g.forced.add(t);
      }
      for (int j : I)
        a[act.pos[t][j]] |= bit[t][j];
    }
    for (int x : a)
      if (!x)
        return;
    int n = 0;
    for (int x : forced) {
      if (!take(a, x))
        return;
      path[n++] = x;
    }
    run(a, n);
  }
} ls;
struct Stats {
  LB raw = 0, check = 0, orbits = 0, visits = 0, pairs = 0, compatible = 0;
  int large = 0, live = 0;
  void print() {
    cout << "raw " << raw << " orbits " << check << " expanded " << orbits
         << " latin " << ls.stars << " max " << large << " rows " << ls.nodes
         << " pairs " << pairs << " compatible " << compatible << " live "
         << live << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
} stats;
bool centre;
void pair_solve(const Form &v, const Layer &p, const Layer &q);
void check(U w, U d) {
  stats.raw++;
  int size = act.canonical(w, d);
  if (!size)
    return;
  stats.check++;
  stats.orbits += size;
  Form g{};
  g.set(w, d, centre);
  ls.solve(g);
  auto &z = ls.answer;
  int n = z.size();
  stats.large = max(stats.large, n);
  LB old = stats.compatible;
  for (int i = 0; i < n; i++)
    for (int j = i; j < n; j++) {
      auto &p = z[i];
      auto &q = z[j];
      stats.pairs++;
      if ((p.support[0] & q.support[0]) != g.forced.support[0] ||
          (p.support[1] & q.support[1]) != g.forced.support[1])
        continue;
      bool ok = true;
      for (int k : I) {
        if (!centre && p.missing[k] == q.missing[k]) {
          ok = false;
          break;
        }
        U a = p.star[k], b = q.star[k];
        if ((a & b & g.n1[k]) || ((a | b) & g.n2[k]) != g.n2[k] ||
            ((a & b) & g.n3[k]) != g.n3[k]) {
          ok = false;
          break;
        }
      }
      if (ok) {
        stats.compatible++;
        pair_solve(g, p, q);
      }
    }
  stats.live += stats.compatible > old;
  if (stats.check < 5 || stats.check % 1000 == 0)
    stats.print();
}
vector<P> rows[4];
int sums[3][5];
void gen(int x, int left, U m, U two) {
  if (x == 5) {
    assert(left == 0);
    for (int i : I)
      if (find(sums[i], sums[i] + 5, 2) == sums[i] + 5)
        return;
    check(m, two);
    return;
  }
  for (int d = centre ? 0 : 1; d <= 3; d++)
    if (left >= d && left - d <= 3 * (4 - x) &&
        left - d >= (centre ? 0 : 4 - x)) {
      sums[0][x] = d;
      for (auto &r : rows[d]) {
        bool ok = true;
        for (int j : F)
          if (sums[1][j] + r[j] > 3 || sums[2][delta(x, j)] + r[j] > 3) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        U u = m, t = two;
        for (int j : F) {
          sums[1][j] += r[j];
          sums[2][delta(x, j)] += r[j];
          if (r[j])
            u |= 1u << (5 * x + j);
          if (r[j] == 2)
            t |= 1u << (5 * x + j);
        }
        if (x < 4 || centre ||
            (*min_element(sums[1], sums[1] + 5) &&
             *min_element(sums[2], sums[2] + 5)))
          gen(x + 1, left - d, u, t);
        for (int j : F) {
          sums[1][j] -= r[j];
          sums[2][delta(x, j)] -= r[j];
        }
      }
    }
}
void generate() {
  act.init();
  ls.init();
  for (int h = 0; h < 243; h++) {
    int v = h;
    P r;
    for (int j : F) {
      r[j] = v % 3;
      v /= 3;
    }
    int n = accumulate(r.begin(), r.end(), 0);
    if (n <= 3)
      rows[n].push_back(r);
  }
  gen(0, centre ? 11 : 12, 0, 0);
  stats.print();
  assert(stats.orbits == stats.raw);
}
} // namespace Layers

namespace Layers {
const int g1[] = {0, 0, 1}, g2[] = {1, 2, 2}, g3[] = {2, 1, 0};
using Family = vector<P>;
set<Family> all;
struct Choice {
  U d, h;
  int l, r;
};
const P apex = {5, 5, 5, 5, 5};
LB num = 0, ncomb = 0;
set<pair<U, U>> good;
void emit(const Form &g, const Layer &p, const Layer &q, const Choice u[3]) {
  P a[3];
  for (auto &x : a)
    x.fill(-1);
  if (!centre) {
    auto put = [&](int i, int j, int c) {
      assert(c < 5);
      if (a[i][c] >= 0)
        return false;
      a[i][c] = j;
      return true;
    };
    for (int i : I)
      if (!put(i, 3, p.missing[i]) || !put(i, 4, q.missing[i]))
        return;
    for (int k : I)
      if (!put(g1[k], g3[k], u[k].l) || !put(g2[k], g3[k], u[k].r))
        return;
    for (int i : I)
      for (int c : F)
        if (a[i][c] < 0)
          a[i][c] = i;
    for (int k : I)
      for (U v = u[k].d; v; v &= v - 1) {
        int t = __builtin_ctz(v), l = a[g1[k]][t / 5], r = a[g2[k]][t % 5];
        if (l == g1[k] || l == g2[k] || r == g1[k] || r == g2[k])
          return;
      }
  } else
    for (auto &x : a)
      x = F;
  num++;
  good.insert({g.lo, g.two});
  Family b;
  if (centre) {
    for (int i : F) {
      auto w = apex;
      w[i] = 6;
      b.push_back(w);
    }
  } else
    for (int i : I)
      for (int j : F) {
        P w = apex;
        w[i] = j;
        if (i != j)
          w[j] = 6;
        b.push_back(w);
      }
  for (int k : I) {
    auto add = [&](U m, int c) {
      for (; m; m &= m - 1) {
        int t = __builtin_ctz(m);
        P w = apex;
        w[g1[k]] = a[g1[k]][t / 5];
        w[g2[k]] = a[g2[k]][t % 5];
        if (c >= 0)
          w[c] = 6;
        b.push_back(w);
      }
    };
    add(p.star[k], 3);
    add(q.star[k], 4);
    add(u[k].d, -1);
    add(u[k].h, g3[k]);
  }
  for (int t = 0; t < 125; t++) {
    V x{t / 25, t / 5 % 5, t % 5};
    int c = diffcode(x);
    int j = ((g.lo >> c) & 1) + ((g.two >> c) & 1);
    if (!j)
      continue;
    P w = apex;
    for (int i : I)
      w[i] = a[i][x[i]];
    for (int i : {3, 4})
      if (((i == 3 ? p : q).support[t / 64] >> (t % 64)) & 1) {
        w[i] = 6;
        b.push_back(w);
        w[i] = 5;
        j--;
      }
    assert(j == 0 || j == 1);
    if (j)
      b.push_back(w);
  }
  assert(b.size() == 120);
  if (centre) {
    auto c = b;
    sort(c.begin(), c.end());
    for (auto w : c) {
      for (auto &j : w)
        if (j < 5)
          j = (j + 1) % 5;
      assert(binary_search(c.begin(), c.end(), w));
    }
    return;
  }
  for (int k : F) {
    set<P> test;
    for (auto w : b) {
      w[k] = 7;
      assert(test.insert(w).second);
    }
  }
  P t = F;
  do {
    {
      Family f;
      for (auto w : b) {
        P z;
        for (int k : F)
          z[t[k]] = w[k] < 5 ? t[w[k]] : w[k];
        f.push_back(z);
      }
      sort(f.begin(), f.end());
      all.insert(move(f));
    }
  } while (next_permutation(t.begin() + 3, t.end()) ||
           next_permutation(t.begin(), t.begin() + 3));
}
bool match(U u, int &l, int &r) {
  int a = 31, b = 31;
  for (; u; u &= u - 1) {
    int t = __builtin_ctz(u);
    if (!(a >> (t / 5) & 1) || !(b >> (t % 5) & 1))
      return false;
    a ^= 1u << (t / 5);
    b ^= 1u << (t % 5);
  }
  l = a ? __builtin_ctz(a) : 5;
  r = b ? __builtin_ctz(b) : 5;
  return true;
}
void pair_solve(const Form &g, const Layer &p, const Layer &q) {
  vector<Choice> c[3];
  for (int k : I) {
    U r = g.n1[k] ^ g.n3[k] ^ p.star[k] ^ q.star[k], m = r & g.n1[k];
    assert(__builtin_popcount(r) == (centre ? 10 : 7));
    for (U d = m; d; d = (d - 1) & m) {
      if (__builtin_popcount(d) != (centre ? 5 : 3))
        continue;
      int l, b;
      if (!match(d, l, b) || !match(r ^ d, l, b))
        continue;
      c[k].push_back({d, r ^ d, l, b});
    }
    if (c[k].empty())
      return;
  }
  for (auto &a : c[0])
    for (auto &b : c[1])
      for (auto &d : c[2]) {
        Choice w[] = {a, b, d};
        ncomb++;
        emit(g, p, q, w);
      }
}
} // namespace Layers

namespace Centre {
using LL = long long;
using B = unsigned char;
using P = array<int, 5>;
using Family = vector<P>;
const P I{0, 1, 2, 3, 4};
Family moveTo(const Family &a, const P &p) {
  Family b;
  for (auto &w : a) {
    P r;
    for (auto i : I)
      r[p[i]] = w[i] < 5 ? p[w[i]] : w[i];
    b.push_back(r);
  }
  sort(b.begin(), b.end());
  return b;
}
using Word = array<int, 4>;
int code(Word x) {
  int u = 0;
  for (int j : x)
    u = 7 * u + j;
  return u;
}
Word decode(int k) { return {k / 343, k / 49 % 7, k / 7 % 7, k % 7}; }
struct CoverU {
  int cells[2401][4], item[1372][7];
  int forced[1600], path[324], num;
  B value[325][1372], initial[1372];
  int mark[2401];
  LL nodes;
  void init() {
    memset(initial, 0, sizeof initial);
    int n = 0;
    for (int k = 0; k < 2401; k++) {
      auto x = decode(k);
      if (count(x.begin(), x.end(), 6) > 1)
        continue;
      n++;
      for (int j = 0; j < 4; j++) {
        int r = j;
        for (int u = 0; u < 4; u++)
          if (u != j)
            r = r * 7 + x[u];
        initial[r] |= 1u << x[j];
        item[r][x[j]] = k;
        cells[k][j] = r;
      }
    }
    assert(n == 2160);
    n = 0;
    for (auto x : initial)
      n += x != 0;
    assert(n == 1296);
  }
  bool choose(B *state, int w, int &last, int &pair) {
    auto r = decode(w);
    int j = 0;
    for (int k : cells[w]) {
      if (!(state[k] >> r[j] & 1))
        return false;
      unsigned m = state[k] ^ (1u << r[j]);
      state[k] = 0;
      for (; m; m &= m - 1) {
        int x = item[k][__builtin_ctz(m)];
        Word q = decode(x);
        for (int a = 0; a < 4; a++)
          if (a != j) {
            int t = cells[x][a];
            B &v = state[t];
            assert(v >> q[a] & 1);
            v ^= 1u << q[a];
            if (!v)
              return false;
            if (!(v & (v - 1)))
              forced[last++] = t;
            else if (__builtin_popcount(v) == 2)
              pair = t;
          }
      }
      j++;
    }
    return true;
  }
  int visit(int depth, int last, int pair, int first) {
    nodes++;

    if (depth == 324)
      return 1;
    auto &a = value[depth];
    while (last && !a[forced[last - 1]])
      last--;
    int k = last ? forced[--last] : pair;
    if (k < 0 || !a[k]) {
      int best = 8;
      for (int j = first; j < 1372; j++)
        if (a[j]) {
          int v = __builtin_popcount(a[j]);
          if (v < best) {
            best = v;
            k = j;
            if (v <= 2)
              break;
          }
        }
      assert(k >= 0 && a[k]);
    }
    for (unsigned v = a[k]; v; v &= v - 1) {
      int w = item[k][__builtin_ctz(v)];
      auto &b = value[depth + 1];
      memcpy(b, a, sizeof b);
      int p = last, t = -1;
      if (!choose(b, w, p, t))
        continue;
      path[depth] = w;
      int h = first;
      while (h < 1372 && !b[h])
        h++;
      int r = visit(depth + 1, p, t, h);
      if (r)
        return r;
    }
    return 0;
  }
  int solve(const Family &a, const Family &b) {
    nodes = 0;
    auto &x = value[0];
    memcpy(x, initial, sizeof x);
    int m = 0, pr = -1;
    memset(mark, 0, sizeof mark);
    num = 0;
    for (auto s : {&a, &b})
      for (auto p : *s)
        if (p[4] == 5) {
          int w = code(Word{p[0], p[1], p[2], p[3]});
          if (mark[w]++)
            continue;
          path[num++] = w;
          if (!choose(x, w, m, pr))
            return 0;
        }
    assert(num == 149);
    memcpy(value[num], x, sizeof x);
    return visit(num, m, pr, 0);
  }
} cover;
vector<Family> table[2];
using Core = vector<P>;
Core common(const Family &u) {
  Core v;
  for (auto w : u)
    if (w[2] >= 5 && w[3] >= 5)
      v.push_back(w);
  assert(v.size() == 25);
  return v;
}
void check() {
  vector<Core> s;
  for (auto &v : table[1])
    s.push_back(common(v));
  LL tested = 0, attempts = 0, sol = 0, sum = 0, skips = 0, big = 0;
  int u = 0;
  for (auto &a : table[0]) {
    auto x = common(a);
    int v = 0;
    for (auto &b : table[1]) {
      if (s[v++] != x)
        continue;
      attempts++;
      // Normalise by the group interchanging the two common coordinates,
      // and/or the two single coordinates.
      bool best = true;
      for (int i : {0, 1})
        for (int j : {0, 1})
          if (i || j) {
            P p = I;
            if (i)
              swap(p[0], p[1]);
            if (j)
              swap(p[2], p[3]);
            Family y = moveTo(j ? b : a, p);
            if (y < a || (y == a && moveTo(j ? a : b, p) < b)) {
              best = false;
              break;
            }
          }
      if (!best)
        continue;
      tested++;
      int r = cover.solve(a, b);
      sum += cover.nodes;
      big = max(big, cover.nodes);
      if (r == 1)
        sol++;
      else if (r < 0)
        skips++;
      if (tested <= 5 || r || tested % 500 == 0)
        cout << "pair " << u << " " << v - 1 << " result " << r << " depth "
             << cover.num << " tests " << tested << " nodes " << cover.nodes
             << " max " << big << " sum " << sum << " live " << sol
             << " skipped " << skips << " time "
             << clock() / double(CLOCKS_PER_SEC) << endl;
    }
    u++;
  }
  assert(attempts == 1400 && tested == 364 && !sol && !skips);
  cout << "all " << attempts << " tests " << tested << " max " << big << " sum "
       << sum << " live " << sol << " skipped " << skips << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
} // namespace Centre

int main(int argc, char **argv) {
  assert(argc == 2);
  Layers::centre = atoi(argv[1]) == 430;
  assert(Layers::centre || atoi(argv[1]) == 435);
  Layers::generate();
  cout << "comb " << Layers::ncomb << " success " << Layers::num << " shapes "
       << Layers::good.size() << " output " << Layers::all.size() << endl;
  if (Layers::centre) {
    assert(Layers::num == 1356 && Layers::good.size() == 363);
    cout << "all " << Layers::num << " lifts are invariant" << endl;
  } else {
    using namespace Centre;
    assert(Layers::all.size() == 1344 && Layers::num == 950);
    table[0].assign(Layers::all.begin(), Layers::all.end());
    P p = I;
    swap(p[2], p[3]);
    for (auto &x : table[0])
      table[1].push_back(moveTo(x, p));
    sort(table[1].begin(), table[1].end());
    cover.init();
    check();
  }
  return 0;
}
