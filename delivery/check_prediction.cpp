// Two distinct rules predicting an edge from both omissions are impossible.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using LL = long long;
using U = uint64_t;
using P = array<int, 6>;
const P J{0, 1, 2, 3, 4, 5};
P perm[720], inv[720];
U masks[720];
int bt(U a) {
  assert(a);
  return __builtin_ctzll(a);
}
int pc(U a) { return __builtin_popcountll(a); }
int look(const P &t) {
  auto q = lower_bound(perm, perm + 720, t);
  assert(q != perm + 720 && *q == t);
  return q - perm;
}
int keep;
LL nodes;
int mult[720][720], invId[720];
vector<P> fam;
void beginall() {
  P x = J;
  int n = 0;
  do {
    for (int i : J) {
      inv[n][x[i]] = i;
      masks[n] |= U(1) << (6 * i + x[i]);
    }
    perm[n++] = x;
  } while (next_permutation(x.begin(), x.end()));
  assert(n == 720);
  for (int a = 0; a < 720; a++) {
    invId[a] = look(inv[a]);
    for (int b = 0; b < 720; b++) {
      P t;
      for (int i : J)
        t[i] = perm[a][perm[b][i]];
      mult[a][b] = look(t);
    }
  }

  fam.clear();
  nodes = 0;
  vector<int> der;
  for (int i = 0; i < 720; i++)
    if (!(masks[i] & masks[0]))
      der.push_back(i);
  assert(der.size() == 265);
  for (int a : der)
    for (int b : der)
      if (pc(masks[a] & masks[b]) == keep) {
        bool minimal = true;
        for (int h = 0; h < 720; h++) {
          int i = mult[h][mult[a][invId[h]]];
          if (i < a || (i == a && mult[h][mult[b][invId[h]]] < b)) {
            minimal = false;
            break;
          }
        }
        if (minimal)
          fam.push_back({0, a, b, 0, 0, 0});
      }
  cout << "group size " << keep << " pair reps " << fam.size() << endl;
}
U full = (U(1) << 36) - 1;
int label(U w) {
  P p;
  for (int i : J) {
    p[i] = bt(w) - 6 * i;
    w &= w - 1;
  }
  return look(p);
}
const int peaksize = 6 * 6 * 24;
struct Tile {
  P sym;
  U tail;
};
struct Decoder {
  vector<Tile> lines;
  vector<int> base[6];
  P work, order;
  U usedOut;
  int n, invB[peaksize];
  U mat[peaksize];
  vector<int> sub[6];
  void walk(int d, U rem, int avail) {
    if (d == 6) {
      int p = label(rem);
      assert(masks[p] == rem);
      base[p / 120].push_back(lines.size());
      lines.push_back({work, rem});
      usedOut |= rem;
      return;
    }
    int a = order[d];
    for (auto i : sub[a])
      if ((avail & invB[i]) && !(mat[i] & ~rem)) {
        work[a] = i;
        walk(d + 1, rem ^ mat[i], avail ^ invB[i]);
      }
  }
  // The symbol stores all five edges, including the predicted ones.
  void setup(P l, P r) {
    n = 0;
    order = J;
    for (auto &v : sub)
      v.clear();
    for (int a : J)
      for (int b : J) {
        bool both = perm[l[1]][a] == perm[l[2]][a];
        if ((perm[r[1]][b] == perm[r[2]][b]) != both)
          continue;
        int u = 63, v = 63;
        U m = 0;
        for (int k = 0; k <= (both ? 1 : 2); k++) {
          int x = perm[l[k]][a], y = perm[r[k]][b];
          u ^= 1 << x;
          v ^= 1 << y;
          if (k)
            m |= U(1) << (6 * x + y);
        }
        int z = 0;
        P q{};
        for (int j = v; j; j &= j - 1)
          q[z++] = bt(j);
        do {
          U t = m;
          int h = 0;
          for (int j = u; j; j &= j - 1)
            t |= U(1) << (6 * bt(j) + q[h++]);
          assert(pc(t) == 5 && n < peaksize);
          mat[n] = t;
          invB[n] = 1 << b;
          sub[a].push_back(n++);
        } while (next_permutation(q.begin(), q.begin() + z));
      }
    stable_sort(order.begin(), order.end(),
                [&](int i, int j) { return sub[i].size() < sub[j].size(); });
    for (auto &v : base)
      v.clear();
    lines.clear();
    usedOut = 0;
    walk(0, full, 63);
  }
  bool packs(int d, U used) {
    if (d == 6)
      return true;
    for (int i : base[d])
      if (!(lines[i].tail & used) && packs(d + 1, used | lines[i].tail))
        return true;
    return false;
  }
};

struct Arc : Decoder {
  vector<int> active, nextset;
  vector<int> meets[peaksize];
  // Extend a fixed line by possible crossing lines, one per symbol.
  bool cross(P p, int rem, U used) {
    nodes++;
    if (!rem)
      return true;
    int h = -1, mn = 100000;
    for (int q = rem; q; q &= q - 1) {
      int i = bt(q), cnt = 0;
      for (int j : meets[p[i]])
        if (!(used & lines[j].tail))
          cnt++;
      if (cnt == 0)
        return false;
      if (cnt < mn)
        h = i, mn = cnt;
    }
    for (int j : meets[p[h]])
      if (!(used & lines[j].tail))
        if (cross(p, rem ^ (1 << h), used | lines[j].tail))
          return true;
    return false;
  }
  bool prune() {
    active.clear();
    for (int i = 0; i < int(lines.size()); i++)
      active.push_back(i);
    while (true) {
      for (auto &v : meets)
        v.clear();
      for (auto &v : base)
        v.clear();
      for (int j : active) {
        base[label(lines[j].tail) / 120].push_back(j);
        for (int a : lines[j].sym)
          meets[a].push_back(j);
      }
      // All lines selected in one direction must together cover all 36 output
      // pairs with their six omissions.
      if (!packs(0, 0))
        return false;
      nextset.clear();
      for (int j : active)
        if (cross(lines[j].sym, 63, 0))
          nextset.push_back(j);
      if (active.size() == nextset.size())
        return true;
      active.swap(nextset);
    }
  }
};
void check(int common) {
  keep = common;
  beginall();
  Arc v;
  LL tested = 0, six = 0, fulls = 0, packs = 0, z = 0, m = 0, pass = 0, nn = 0,
     most = 0;
  for (int a = 0; a < (int)fam.size(); a++)
    for (int b = a; b < (int)fam.size(); b++) {
      v.setup(fam[a], fam[b]);
      tested++;
      z += v.lines.size();
      m = max<LL>(m, v.lines.size());
      if (v.lines.size() < 6)
        continue;
      six++;
      if (v.usedOut != full)
        continue;
      fulls++;
      if (!v.packs(0, 0))
        continue;
      packs++;
      if (!v.prune())
        continue;
      pass++;
      nn += v.active.size();
      most = max<LL>(most, v.active.size());
    }
  assert(pass == 0);
  cout << "overlap " << keep << " cases " << tested << " lines " << z
       << " peak " << m << " six " << six << " all " << fulls << " packs "
       << packs << " active " << pass << " sum " << nn << " most " << most
       << " nodes " << nodes << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}

// Keep the 12 actual lines of a sample U inside the unrestricted line catalogue
// on its own matching symbols, in all six choices of the input pair.
void control(const char *path) {
  ifstream in(path);
  assert(in);
  array<array<int, 4>, 180> rows;
  for (auto &t : rows) {
    char q, r, s;
    assert(in >> t[0] >> q >> t[1] >> r >> t[2] >> s >> t[3]);
    assert(q == ',' && r == ',' && s == ',');
    for (int i : t)
      assert(0 <= i && i < 6);
  }
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < a; b++) {
      int c = 0;
      while (c == a || c == b)
        c++;
      int d = 6 - a - b - c;
      U grid[36] = {};
      for (auto &t : rows)
        grid[6 * t[a] + t[b]] |= U(1) << (6 * t[c] + t[d]);
      Arc v;
      v.n = 0;
      v.order = J;
      v.usedOut = 0;
      int id[36], fa[36];
      for (int i = 0; i < 36; i++) {
        U w = grid[i];
        assert(pc(w) == 5);
        int x = 63, y = 63;
        for (U j = w; j; j &= j - 1) {
          x ^= 1 << (bt(j) / 6);
          y ^= 1 << (bt(j) % 6);
        }
        assert(pc(x) == 1 && pc(y) == 1);
        int h = 0;
        while (h < v.n && v.mat[h] != w)
          h++;
        if (h == v.n) {
          v.mat[h] = w;
          v.invB[h] = y;
          v.sub[bt(x)].push_back(h);
          v.n++;
        }
        id[i] = h;
        fa[i] = bt(x);
      }
      v.walk(0, full, 63);
      assert(v.prune());
      for (int t = 0; t < 2; t++)
        for (int i : J) {
          P p;
          p.fill(-1);
          for (int j : J) {
            int u = t ? i * 6 + j : j * 6 + i;
            assert(p[fa[u]] < 0);
            p[fa[u]] = id[u];
          }
          bool seen = false;
          for (int h : v.active)
            if (v.lines[h].sym == p)
              seen = true;
          assert(seen);
        }
    }
  cout << "control: 6 grids, 72 lines retained" << endl;
}
int main(int argc, char **argv) {
  for (int t : {0, 2, 3})
    check(t);
  if (argc > 1)
    control(argv[1]);
}
