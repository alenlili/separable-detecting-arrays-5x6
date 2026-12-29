#ifdef NDEBUG
#error keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
namespace Support {
using W = array<int, 5>;
using P = array<int, 6>;
using B = unsigned char;
using LL = long long;
using U = uint64_t;
const W I{0, 1, 2, 3, 4};
const P J{0, 1, 2, 3, 4, 5};
const int universe = 16807, tn = 10800;
struct Sym {
  W p;
  P q;
  W operator()(W w) const {
    W r;
    for (int i : I)
      r[p[i]] = w[i] < 6 ? q[w[i]] : w[i];
    return r;
  }
  bool operator<(const Sym &b) const { return p != b.p ? p < b.p : q < b.q; }
};
const Sym identity{I, J};
Sym compose(const Sym &a, const Sym &b) {
  Sym r;
  for (int i : I)
    r.p[i] = a.p[b.p[i]];
  for (int j : J)
    r.q[j] = a.q[b.q[j]];
  return r;
}
template <class T> T inv(T a) {
  auto r = a;
  for (int i : a)
    r[a[i]] = i;
  return r;
}
Sym inverse(const Sym &a) { return {inv(a.p), inv(a.q)}; }
using Group = vector<Sym>;
Group closure(Group gens) {
  Group g{identity};
  set<Sym> seen{identity};
  for (int k = 0; k < int(g.size()); k++)
    for (auto &r : gens) {
      auto a = compose(g[k], r);
      if (seen.insert(a).second)
        g.push_back(a);
    }
  return g;
}
template <class T> int parity(T p) {
  int v = 0;
  for (int i : p)
    for (int j : p)
      if (j < i)
        v ^= p[j] > p[i];
  return v;
}
W cycle(W p) {
  W best{};
  best.fill(9);
  for (int i : I)
    for (int s = 1; s < 5; s++) {
      W q;
      for (int j : I)
        q[j] = p[(i + j * s) % 5];
      best = min(best, q);
    }
  return best;
}
vector<W> sylow;
P outer(W p) {
  if (sylow.empty()) {
    W w = I;
    do {
      if (cycle(w) == w)
        sylow.push_back(w);
    } while (next_permutation(w.begin(), w.end()));
    assert(sylow.size() == 6);
  }
  P q;
  for (int i : J) {
    auto v = sylow[i];
    for (int &x : v)
      x = p[x];
    q[i] = find(sylow.begin(), sylow.end(), cycle(v)) - sylow.begin();
    assert(q[i] < 6);
  }
  return q;
}
Group group(bool exceptional) {
  Group g;
  W p = I;
  do {
    if (parity(p))
      continue;
    P q = J;
    if (exceptional)
      q = outer(p);
    else
      for (int i : I)
        q[i] = p[i];
    g.push_back({p, q});
  } while (next_permutation(p.begin(), p.end()));
  assert(g.size() == 60 && closure(g).size() == g.size());
  return g;
}
W decode(int k) {
  W r;
  for (int i = 4; i >= 0; i--) {
    r[i] = k % 7;
    k /= 7;
  }
  return r;
}
int code(W w) {
  int k = 0;
  for (int i : w)
    k = 7 * k + i;
  return k;
}
int pcode(W w) {
  int k = 0;
  for (int i : w)
    k = k * 8 + i;
  return k;
}
int card(const W &w) {
  int m = 0;
  for (int k : w)
    if (k < 7)
      m |= 1 << k;
  return __builtin_popcount(m);
}
int top(const W &w) {
  int m = 0;
  for (int x : w)
    if (x < 7)
      m = max(m, (int)count(w.begin(), w.end(), x));
  return m;
}
struct Vertex {
  int i, j, x;
  int axes[3];
  int id[3][6][6];
  W proto;
  void set(int a, int b, int c) {
    i = a;
    j = b;
    x = c;
    int n = 0;
    for (int k : I)
      if (k != i && k != j)
        axes[n++] = k;
    proto.fill(7);
    proto[i] = proto[j] = x;
  }
  int label(int a) {
    assert(a != x);
    return a - (a > x);
  }
  int digit(int a) { return a + (a >= x); }
};
const int first[] = {0, 0, 1}, second[] = {1, 2, 2}, omit[] = {2, 1, 0};
struct Universe {
  W values[universe], pro[tn], face[universe];
  int rank[tn], rr[universe], v[32768], vertex[5][5][6];
  Vertex block[60];
  vector<int> valid, low, hi;
  void init() {
    fill(v, v + 32768, -1);
    int n = 0;
    for (int k = 0; k < universe; k++) {
      W w = values[k] = decode(k);
      if (count(w.begin(), w.end(), 6) > 1)
        continue;
      valid.push_back(k);
      rr[k] = card(w);
      (rr[k] <= 3 ? low : hi).push_back(k);
      for (int i : I) {
        W a = w;
        a[i] = 7;
        int z = pcode(a);
        if (v[z] < 0) {
          assert(n < tn);
          v[z] = n;
          pro[n] = a;
          rank[n] = card(a);
          n++;
        }
        face[k][i] = v[z];
      }
    }
    assert(n == tn && valid.size() == 14256 && hi.size() == 9720 &&
           low.size() == 4536);
    int r = 0;
    bool seen[tn] = {};
    for (int i : I)
      for (int j : I)
        if (i < j)
          for (int t : J) {
            auto &b = block[r];
            b.set(i, j, t);
            vertex[i][j][t] = vertex[j][i][t] = r++;
            for (int k = 0; k < 3; k++)
              for (int x : J)
                for (int y : J)
                  if (x != y) {
                    auto w = b.proto;
                    w[b.axes[first[k]]] = b.digit(x);
                    w[b.axes[second[k]]] = b.digit(y);
                    int c = v[pcode(w)];
                    assert(c >= 0 && rank[c] == 3 && !seen[c]);
                    seen[c] = true;
                    b.id[k][x][y] = c;
                  }
          }
    assert(r == 60);
    for (int i = 0; i < tn; i++)
      assert(bool(seen[i]) == (rank[i] == 3));
  }
  int image(int j, const Sym &g) {
    auto &b = block[j];
    return vertex[g.p[b.i]][g.p[b.j]][g.q[b.x]];
  }
  void check(const vector<int> &rows) {
    int hit[tn] = {};
    int d = 0;
    for (int k : rows) {
      assert(k >= 0 && k < universe && rr[k] > 0);
      for (int i : face[k])
        assert(++hit[i] == 1);
      d += find(values[k].begin(), values[k].end(), 6) == values[k].end();
    }
    assert(d == 1080 && rows.size() == 2160);
    for (int a : hit)
      assert(a == 1);
  }

} p;
struct Triangle {
  int adj[3][3][6];
  int edges[3];
  LL nodes = 0;
  void flip(int i, int j, int x, int y) {
    adj[i][j][x] ^= 1 << y;
    adj[j][i][y] ^= 1 << x;
  }
  bool run(int depth) {
    nodes++;
    if (!depth)
      return true;
    int n = 7, u = 0, v = 0, w = 0, r = 0, s = 0, dom = 0;
    for (int e = 0; e < 3; e++) {
      int i = first[e], j = second[e], k = omit[e];
      for (int a : J)
        for (unsigned c = adj[i][j][a]; c; c &= c - 1) {
          int b = __builtin_ctz(c), m = adj[i][k][a] & adj[j][k][b],
              h = __builtin_popcount(m);
          if (h < n) {
            n = h;
            u = i;
            v = j;
            w = k;
            r = a;
            s = b;
            dom = m;
            if (!h)
              return false;
            if (h == 1)
              goto done;
          }
        }
    }
  done:
    assert(n < 7);
    flip(u, v, r, s);
    for (int c = dom; c; c &= c - 1) {
      int x = __builtin_ctz(c);
      flip(u, w, r, x);
      flip(v, w, s, x);
      bool ok = run(depth - 1);
      flip(u, w, r, x);
      flip(v, w, s, x);
      if (ok) {
        flip(u, v, r, s);
        return true;
      }
    }
    flip(u, v, r, s);
    return false;
  }
  template <class F> bool possible(int h, F free) {
    auto &b = p.block[h];
    memset(adj, 0, sizeof adj);
    for (int i = 0; i < 3; i++) {
      edges[i] = 0;
      for (int x : J)
        for (int y : J)
          if (x != y && free(b.id[i][x][y])) {
            flip(first[i], second[i], x, y);
            edges[i]++;
          }
    }
    if (edges[0] != edges[1] || edges[0] != edges[2])
      return false;
    for (int k = 0; k < 3; k++)
      for (int x : J)
        if (__builtin_popcount(adj[k][(k + 1) % 3][x]) !=
            __builtin_popcount(adj[k][(k + 2) % 3][x]))
          return false;
    return run(edges[0]);
  }
} tri;
struct DLX {
  static const int MAX = 64000;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[11200], stack[2300], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 11200);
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
      assert(n < 2300);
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
} dlx;

LL gltest = 0;
bool complete(const vector<int> &subset) {
  int item[tn] = {};
  int m = 0;
  gltest++;
  for (int k : subset)
    for (int i : p.face[k]) {
      assert(!item[i]);
      item[i] = -1;
    }
  for (int i = 0; i < tn; i++)
    if (!item[i]) {
      assert(p.rank[i] >= 3);
      item[i] = ++m;
    }
  dlx.init(m);
  for (int k : p.hi) {
    int a[5], n = 0;
    for (int i : p.face[k]) {
      if (item[i] < 0)
        break;
      a[n++] = item[i];
    }
    if (n == 5)
      dlx.add(k, a, 5);
  }
  auto finish = [&](int *s, int n) {
    auto rows = subset;
    rows.insert(rows.end(), s, s + n);
    p.check(rows);
    return true;
  };
  return dlx.dfs(0, finish);
}
} // namespace Support

namespace Support {
struct Orbit {
  vector<int> words, item;
};
struct Pool {
  int orbit[tn];
  int count;
  vector<int> col[tn];
  int rank[tn], type[tn], size[tn];
  vector<int> eq, duplicates, thirds;
  vector<Orbit> data;
  vector<vector<int>> verts;
  void init(const Group &g) {
    fill(orbit, orbit + tn, -1);
    count = 0;
    for (int t = 0; t < tn; t++)
      if (p.rank[t] < 4 && orbit[t] < 0) {
        int r = count++;
        rank[r] = p.rank[t];
        type[r] = top(p.pro[t]);
        size[r] = 0;
        col[r].clear();
        for (auto &a : g) {
          int k = p.v[pcode(a(p.pro[t]))];
          assert(k >= 0);
          if (orbit[k] < 0) {
            orbit[k] = r;
            size[r]++;
          }
          assert(orbit[k] == r);
        }
        if (rank[r] < 3)
          (type[r] == 2 ? duplicates : eq).push_back(r);
        else
          thirds.push_back(r);
      }
    B seen[universe] = {};
    int mult[tn] = {};
    for (int k : p.low)
      if (!seen[k]) {
        Orbit x;
        for (auto &a : g) {
          int w = code(a(p.values[k]));
          if (!seen[w]) {
            seen[w] = 1;
            x.words.push_back(w);
          }
        }
        for (auto w : x.words)
          for (int t : p.face[w]) {
            int j = orbit[t];
            assert(j >= 0);
            if (!mult[j]++)
              x.item.push_back(j);
          }
        bool ok = true;
        for (int z : x.item) {
          if (mult[z] != size[z])
            ok = false;
          mult[z] = 0;
        }
        if (!ok)
          continue;
        int n = data.size();
        data.push_back(move(x));
        for (int j : data.back().item)
          col[j].push_back(n);
      }
    bool mark[60] = {};
    for (int i = 0; i < 60; i++)
      if (!mark[i]) {
        vector<int> z;
        for (auto &a : g) {
          int r = p.image(i, a);
          if (!mark[r]) {
            z.push_back(r);
            mark[r] = true;
          }
        }
        verts.push_back(move(z));
      }
    sort(verts.begin(), verts.end(),
         [](const vector<int> &a, const vector<int> &b) {
           return a.size() < b.size();
         });
  }
};
struct Stats {
  LL nodes = 0, part = 0, choices = 0, pass[61] = {}, calls = 0;
  bool found = false;
};
struct Solve : Pool {
  Stats z;

  int used[tn] = {};
  int banned[4600] = {};
  vector<int> picks;

  bool local(int i) {
    return tri.possible(verts[i][0], [&](int c) { return !used[orbit[c]]; });
  }
  void final() {
    z.choices++;
    int n = 0;
    z.pass[0]++;
    for (auto &v : verts) {
      (void)v;
      if (!local(n))
        return;
      z.pass[++n]++;
    }
    z.calls++;
    vector<int> s;
    for (int i : picks)
      for (int k : data[i].words)
        s.push_back(k);
    if (complete(s))
      z.found = true;
  }
  void take(int i, int d) {
    for (int j : data[i].item) {
      used[j] += d;
      for (int k : col[j])
        banned[k] += d;
    }
  }
  void dfs(int level) {
    if (z.found)
      return;

    z.nodes++;
    int sel = -1, cnt = 5000;
    for (int k : level ? duplicates : eq)
      if (!used[k]) {
        int r = 0;
        for (int a : col[k])
          r += !banned[a];
        if (!r)
          return;
        if (r < cnt) {
          cnt = r;
          sel = k;
        }
      }
    if (sel < 0) {
      if (!level) {
        z.part++;
        dfs(1);
      } else
        final();
      return;
    }
    for (int k : col[sel])
      if (!banned[k]) {
        take(k, 1);
        picks.push_back(k);
        dfs(level);
        picks.pop_back();
        take(k, -1);
      }
  }
  void report() {
    cout << " primary " << eq.size() << " " << duplicates.size() << " sec "
         << thirds.size() << " orbits " << data.size() << " blocks "
         << verts.size();
    cout << " nodes " << z.nodes << " first " << z.part << " choices "
         << z.choices << " pass";
    for (int i = 1; i <= int(verts.size()) && z.pass[i]; i++)
      cout << " " << z.pass[i];
    cout << " further " << z.calls << " found " << z.found << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  void run(const Group &g) {
    init(g);
    dfs(0);
  }
};
} // namespace Support

int main() {
  using namespace Support;
  p.init();
  for (bool outerAction : {false, true}) {
    auto *s = new Solve;
    s->run(group(outerAction));
    cout << (outerAction ? "six subgroups" : "natural");
    s->report();
    assert(!s->z.found);
    delete s;
  }
  cout << "triangle nodes " << tri.nodes << " global calls " << gltest
       << " nodes " << dlx.nodes << endl;
}
