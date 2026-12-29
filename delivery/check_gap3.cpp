#include "diagholes.h"
#include <cstdlib>
using namespace Cycles;
using B = unsigned char;
struct Target {
  uint16_t v[4];
  B bit[4];
};
struct alignas(32) State {
  B a[864];
};
LL beg, endnum, cap, sol = 0, fail = 0, checked = 0;
ofstream dat;
template <int M> struct Solver {
  static constexpr int D = 180 / M, NC = 864 / M, NR = 1296 / M;
  State st[D + 1];
  int forced[2500], path[D];
  Target row[NR];
  uint16_t by[NC][6];
  LL nodes = 0, hits = 0, here = 0;
  W base(int w) const { return W{M * (w / 216), w / 36 % 6, w / 6 % 6, w % 6}; }
  int col(int j, W p) const {
    int k = j;
    int d = M == 1 ? 0 : 3 - p[slots[j][0]] % 3;
    for (int i : slots[j])
      k = (i == slots[j][0] ? k * (6 / M) + p[i] / M : 6 * k + shift(p[i], d));
    return k;
  }
  void init() {
    memset(by, 255, sizeof(by));
    for (int w = 0; w < NR; w++) {
      W p = base(w);
      for (int j : I) {
        int d = M == 1 ? 0 : 3 - p[slots[j][0]] % 3;
        int x = shift(p[j], d), k = col(j, p);
        assert(k < NC && by[k][x] == 65535);
        by[k][x] = w;
        row[w].v[j] = k;
        row[w].bit[j] = 1 << x;
      }
    }
  }
  void setup(W v) {
    auto &a = st[0].a;
    memset(a, 63, NC);
    for (int j : I)
      for (int x = 0; x < 6; x += M)
        for (int y : F) {
          int z = get(squares[v[j]], x, y);
          int t = j * (216 / M) + idx(x / M, y, z);
          a[t] = 0;
          for (int w : by[t])
            for (int l : I)
              if (l != j)
                a[row[w].v[l]] &= ~row[w].bit[l];
        }
  }
  void check() {
    int m = 0;
    auto &a = st[0].a;
    for (int i = 0; i < NC; i++)
      if (a[i]) {
        m++;
        assert(__builtin_popcount(a[i]) >= 3);
      }
    assert(m == 4 * D);
    for (auto &t : row) {
      int z = 0;
      for (int i : I)
        z += bool(a[t.v[i]] & t.bit[i]);
      assert(z == 0 || z == 4);
    }
  }
  void hit() {
    string line;
    B seen[NC] = {};
    for (int w : path) {
      for (int i : I) {
        auto &v = row[w];
        assert(!seen[v.v[i]] && (st[0].a[v.v[i]] & v.bit[i]));
        seen[v.v[i]] = 1;
      }
      for (int j = 0; j < M; j++)
        for (int a : base(w))
          line += '0' + shift(a, j);
    }
    assert(line.size() == 720);
    dat << sol++ << " " << here << " " << line << "\n";
    hits++;
  }
  bool visit(int depth = 0, int high = 0, int start = 0, int shortcut = -1) {
    nodes++;
    if (cap && nodes > cap)
      return true;
    if (depth == D) {
      hit();
      return false;
    }
    const auto &a = st[depth].a;
    while (high && !a[forced[high - 1]])
      high--;
    int k = high ? forced[--high] : shortcut;
    if (k < 0) {
      int best = 7;
      for (int j = start; j < NC; j++)
        if (a[j]) {
          int m = __builtin_popcount(a[j]);
          if (m < best) {
            best = m;
            k = j;
            if (m <= 2)
              break;
          }
        }
      assert(k >= 0);
    }
    assert(a[k]);
    for (unsigned val = a[k]; val; val &= val - 1) {
      int w = by[k][__builtin_ctz(val)];
      const auto &q = row[w];
      auto &b = st[depth + 1].a;
      memcpy(b, a, NC);
      int nx = high, pair = -1;
      bool ok = true;
      for (int i : I) {
        int v = q.v[i];
        b[v] = 0;
        for (unsigned r = a[v] ^ q.bit[i]; r; r &= r - 1) {
          auto &p = row[by[v][__builtin_ctz(r)]];
          for (int s : I)
            if (s != i) {
              int h = p.v[s];
              unsigned m = b[h] ^ p.bit[s];
              if (!m) {
                ok = false;
                break;
              }
              b[h] = m;
              if (!(m & (m - 1)))
                forced[nx++] = h;
              else if (__builtin_popcount(m) == 2)
                pair = h;
            }
          if (!ok)
            break;
        }
        if (!ok)
          break;
      }
      if (!ok)
        continue;
      path[depth] = w;
      int low = start;
      while (low < NC && !b[low])
        low++;
      if (visit(depth + 1, nx, low, pair))
        return true;
    }
    return false;
  }
  void solve() {
    init();
    LL sum = 0, mx = 0;
    int skips = 0;
    auto emit = [&](LL id, W v) {
      if (id < beg || id >= endnum)
        return;
      here = id;
      nodes = hits = 0;
      setup(v);
      if (id < beg + 100 || !(id % 10000))
        check();
      bool abort = visit();
      sum += nodes;
      mx = max(mx, nodes);
      skips += abort;
      checked++;
      fail += hits > 0;
      if (checked <= 10 || !(checked % 1000) || hits) {
        dat.flush();
        cout << "id " << id << " mask";
        for (int i : v)
          cout << " " << i;
        cout << " nodes " << nodes << " hits " << hits << " skipped " << skips
             << " cases " << fail << " total " << sol << " sum " << sum
             << " max " << mx << " time " << double(clock()) / CLOCKS_PER_SEC
             << endl;
      }
    };
    orbit(emit);
    cout << "done " << M << " " << beg << " " << min(endnum, keep) << " tested "
         << checked << " nodes " << sum << " max " << mx << " skipped " << skips
         << " cases " << fail << " total " << sol << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
Solver<1> big;
Solver<3> small;
int main(int argc, char **argv) {
  assert(argc == 6);
  int m = atoi(argv[1]);
  beg = atoll(argv[2]);
  endnum = atoll(argv[3]);
  cap = atoll(argv[4]);
  dat.open(argv[5]);
  assert(dat);
  pairs();
  if (m == 1)
    big.solve();
  else {
    assert(m == 3);
    small.solve();
  }
}
