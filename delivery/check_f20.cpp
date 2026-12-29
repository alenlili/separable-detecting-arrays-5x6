#ifdef NDEBUG
#error Keep assertions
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
#include <vector>
using namespace std;
namespace Cy {
using P = array<int, 6>;
constexpr P X{0, 1, 2, 3, 4, 5};
using Q = array<int, 4>;
using F = array<P, 6>;
using U = uint64_t;
using LL = long long;
using Cube = array<unsigned char, 216>;
int tid(int x, int y, int z) { return 36 * x + 6 * y + z; }
int trip(const Q &t) { return tid(t[0], t[1], t[2]); }
Q shift(Q t) { return {t[1], t[2], t[3], t[0]}; }
int mask[6][6];
// Fixed off-diagonal pairs in the six involutions form a simple graph.
// The parity of each degree decides its loop.
struct Graph {
  int code;
  vector<P> aut;
  P fix{};
  vector<P> list[6];
};
vector<Graph> graphs;
int act(int g, const P &p) {
  int v = 0;
  for (int a : X)
    for (int b : X)
      if (a < b && (g & mask[a][b]))
        v |= mask[p[a]][p[b]];
  return v;
}
void initgraphs() {
  int n = 0;
  for (int a : X)
    for (int b : X)
      if (a < b)
        mask[a][b] = mask[b][a] = 1 << n++;
  int used[32768] = {};
  for (int g = 0; g < 32768; g++)
    if (!used[g]) {
      graphs.emplace_back();
      auto &t = graphs.back();
      t.code = g;
      P p = X;
      do {
        int h = act(g, p);
        used[h] = 1;
        if (h == g)
          t.aut.push_back(p);
      } while (next_permutation(p.begin(), p.end()));
      for (int a : X) {
        int s = 0;
        for (int b : X)
          if (g & mask[a][b])
            s |= 1 << b;
        if (__builtin_popcount(s) & 1)
          s |= 1 << a;
        t.fix[a] = s;
      }
      do {
        int s = 0;
        bool ok = true;
        for (int j : X) {
          if (p[j] == j)
            s |= 1 << j;
          if (p[p[j]] != j)
            ok = false;
        }
        if (ok)
          for (int a : X)
            if (s == t.fix[a])
              t.list[a].push_back(p);
      } while (next_permutation(p.begin(), p.end()));
    }
  assert(graphs.size() == 156);
}
struct Row {
  int n;
  Q cols, values, bits;
};
Row moves[336];
int ref[216][6], num;
// A row of this cover is a cyclic orbit. Its columns are the ordered
// triples that occur in that orbit.
void initrows() {
  for (auto &a : ref)
    fill(a, a + 6, -1);
  for (int a : X)
    for (int b : X)
      for (int c : X)
        for (int d : X) {
          Q x{a, b, c, d};
          if (ref[trip(x)][d] >= 0)
            continue;
          Row &r = moves[num];
          Q t = x;
          do {
            int k = trip(t);
            assert(ref[k][t[3]] < 0);
            r.cols[r.n] = k;
            r.values[r.n] = t[3];
            r.bits[r.n] = 1 << t[3];
            r.n++;
            ref[k][t[3]] = num;
            t = shift(t);
          } while (t != x);
          num++;
        }
  assert(num == 336);
}
LL pnodes[7], pwork, pcanon, nodes, solutions, weighted;
struct Engine {
  int cnt[216], pos[216], ord[216];
  int size, st[1296], ns, ops[216], top;
  F p;
  Cube grid;
  vector<P> keep;
  const Graph *g;
  void start() {
    size = 216;
    ns = top = 0;
    for (int i = 0; i < 216; i++) {
      cnt[i] = 63;
      pos[i] = ord[i] = i;
    }
  }
  int cover(int id) {
    int old = ns;
    auto &r = moves[id];
    for (int j = 0; j < r.n; j++) {
      int k = r.cols[j], z = pos[k];
      assert(z < size);
      size--;
      int u = ord[size];
      ops[top++] = z;
      swap(ord[z], ord[size]);
      pos[u] = z;
      pos[k] = size;
      grid[k] = r.values[j];
    }
    for (int j = 0; j < r.n; j++) {
      int k = r.cols[j];
      for (int z = cnt[k]; z; z &= z - 1) {
        int h = ref[k][__builtin_ctz(z)];
        st[ns++] = h;
        auto &w = moves[h];
        for (int i = 0; i < w.n; i++) {
          assert(cnt[w.cols[i]] & w.bits[i]);
          cnt[w.cols[i]] ^= w.bits[i];
        }
      }
    }
    return old;
  }
  void undo(int id, int old) {
    auto &r = moves[id];
    while (ns > old) {
      auto &u = moves[st[--ns]];
      for (int h = 0; h < u.n; h++)
        cnt[u.cols[h]] |= u.bits[h];
    }
    for (int j = 0; j < r.n; j++) {
      int z = ops[--top], u = ord[z], k = ord[size];
      swap(ord[z], ord[size]);
      pos[u] = size;
      pos[k] = z;
      size++;
    }
  }
  template <class Output> void visit(Output &emit) {
    nodes++;
    if (!size) {
      solutions++;
      int fixed = 1;
      for (auto &a : keep) {
        P rev;
        for (int j : X)
          rev[a[j]] = j;
        bool eq = true;
        for (int k = 0; k < 216; k++) {
          int j = tid(rev[k / 36], rev[k / 6 % 6], rev[k % 6]);
          if (a[grid[j]] < grid[k])
            return;
          if (a[grid[j]] > grid[k]) {
            eq = false;
            break;
          }
        }
        if (eq)
          fixed++;
      }
      weighted += 720 / fixed;
      emit(grid);
      return;
    }
    int best = 7, k = -1;
    for (int i = 0; i < size; i++) {
      int v = cnt[ord[i]], n = __builtin_popcount(v);
      if (n < best) {
        best = n;
        k = ord[i];
        if (n <= 1)
          break;
      }
    }
    for (int m = cnt[k]; m; m &= m - 1) {
      int h = ref[k][__builtin_ctz(m)];
      int old = cover(h);
      visit(emit);
      undo(h, old);
    }
  }
  // Keep a single involution table up to simultaneous vertex relabeling.
  bool normalize() {
    keep.clear();
    for (auto &a : g->aut) {
      if (a == X)
        continue;
      F b;
      for (int i : X)
        for (int j : X)
          b[a[i]][a[j]] = a[p[i][j]];
      if (b < p)
        return false;
      if (b == p)
        keep.push_back(a);
    }
    return true;
  }
  template <class Output> void choose(int i, Output &emit) {
    pnodes[i]++;
    if (i == 6) {
      pwork++;
      if (!normalize())
        return;
      pcanon++;
      visit(emit);
      return;
    }
    for (auto &v : g->list[i]) {
      p[i] = v;
      bool ok = true;
      int id[6], old[6], k = 0;
      for (int a : X)
        if (v[a] > a || (v[a] == a && i <= a)) {
          int t = tid(i, a, i);
          if (!(cnt[t] >> v[a] & 1)) {
            ok = false;
            break;
          }
          id[k] = ref[t][v[a]];
          old[k] = cover(id[k]);
          k++;
        }
      if (ok)
        choose(i + 1, emit);
      while (k) {
        k--;
        undo(id[k], old[k]);
      }
    }
  }
  template <class Output> void run(int code, Output &emit) {
    g = &graphs[code];
    start();
    choose(0, emit);
    assert(size == 216 && ns == 0);
  }
};
} // namespace Cy

#define main cover_cli_main
#include "cover.cpp"
#undef main
namespace Frobenius {
using namespace Cy;
using VerifyHoles::fam;
using VerifyHoles::solve;
using VerifyHoles::stats;
using Perm = array<P, 4>;
vector<pair<Perm, int>> twists;
void setup() {
  P p = X;
  do {
    bool ok = true;
    int a = 0, b = 0;
    for (int j : X) {
      ok &= p[p[p[p[j]]]] == j;
      a += p[j] != j;
      b += p[p[j]] != j;
    }
    if (!ok)
      continue;
    Perm v{X, p, P{}, P{}};
    for (int j : X)
      v[2][j] = p[p[j]], v[3][j] = p[p[p[j]]];
    int tag = b ? ((a == 4) ? 4 : 5) : a / 2;
    twists.emplace_back(v, tag);
  } while (next_permutation(p.begin(), p.end()));
  assert(twists.size() == 256);
}
// Read the cyclic array on the ordered slots 1,2,4,3 and undo the twist.
string face(const Cube &h, const Perm &u) {
  string f(216, '?');
  for (int i = 0; i < 216; i++) {
    int a = u[0][i / 36], b = u[1][i / 6 % 6], d = u[2][i % 6], c = u[3][h[i]];
    int v = tid(a, b, c);
    assert(f[v] == '?');
    f[v] = char(48 + d);
  }
  return f;
}
int n = 0;
void report(int t) {
  cout << "groups " << t << " vertices " << n << " reps " << pcanon << " p "
       << pwork << " nodes " << nodes << " solutions " << solutions
       << " weight " << weighted << " t " << double(clock()) / CLOCKS_PER_SEC
       << endl;
  for (int k = 0; k < 6; k++)
    stats[k].show(k);
}
void run(const string &out) {
  initgraphs();
  initrows();
  setup();
  fam.init(5, 6);
  auto check = [&](const Cube &h) {
    n++;
    for (int k = 0; k < 216; k++) {
      Q z{k / 36, k / 6 % 6, k % 6, h[k]};
      z = shift(z);
      assert(h[trip(z)] == z[3]);
    }
    for (const auto &u : twists) {
      auto f = fam.rotate(face(h, u.first));
      if (solve(f, u.second, out)) {
        cout << "Found full solution for representative " << n << endl;
        report(-1);
        exit(0);
      }
    }
    if (n % 50 == 0) {
      cout << "checked " << n << " C4 representatives, t "
           << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  };
  Engine s;
  for (int i = 0; i < 156; i++)
    s.run(i, check);
  report(156);
  assert(n == 1940 && weighted == 788448);
}
} // namespace Frobenius
int main(int argc, char **argv) {
  assert(argc == 2);
  Frobenius::run(argv[1]);
}
