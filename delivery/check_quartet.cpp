#include "rank_pairs.h"
#include <numeric>
namespace VerifyHoles {
using B = uint64_t;
using LL = long long;
using Word = array<int, 5>;
using Data = array<string, 5>;
using Four = array<int, 4>;
int powi(int x, int d) {
  int a = 1;
  while (d--)
    a *= x;
  return a;
}
struct Family {
  int q, n, all, face, shorter;
  int drop[7776][5];
  Word word[7776];
  bool hole[6480];
  int banned[7776];
  void init(int k, int v) {
    n = k;
    q = v;
    assert(n >= 4 && n <= 5 && q >= 4 && q <= 6);
    all = powi(v, k);
    face = all / q;
    shorter = face / q;
    for (int t = 0; t < all; t++) {
      int a = t;
      for (int i = n - 1; i >= 0; i--) {
        word[t][i] = a % q;
        a /= q;
      }
      for (int i = 0; i < n; i++) {
        int val = i;
        for (int j = 0; j < n; j++)
          if (j != i)
            val = q * val + word[t][j];
        drop[t][i] = val;
      }
    }
  }
  void load(const Data &f) {
    fill(hole, hole + face * n, false);
    for (int i = 0; i < n; i++) {
      assert((int)f[i].size() == shorter);
      int count[4][216] = {};
      for (int b = 0; b < shorter; b++) {
        int color = f[i][b] - '0';
        assert(color >= 0 && color < q);
        int label = b * q + color;
        hole[face * i + label] = true;
        Four y;
        for (int j = n - 2; j >= 0; j--)
          y[j] = label % q, label /= q;
        for (int j = 0; j < n - 1; j++) {
          int p = 0;
          for (int k = 0; k < n - 1; k++)
            if (k != j)
              p = p * q + y[k];
          assert(++count[j][p] == 1);
        }
      }
    }
    for (int w = 0; w < all; w++) {
      int k = 0;
      for (int i = 0; i < n; i++)
        k += hole[drop[w][i]];
      banned[w] = k;
    }
  }
} fam;

void record(const vector<int> &v);
struct Cover {
  int order[6480], pos[6480], n;
  int alt[6480][6], h[7776][5], cnt[7776], mark[7776][5], list[7776], total;
  unsigned choices[6480];
  LL nodes;
  vector<int> chosen;
  void add(int w) {
    cnt[w] = 0;
    list[total++] = w;
  }
  void attach(int w, int i) {
    int a = cnt[w]++;
    int k = __builtin_popcount(choices[i]);
    assert(k < 6);
    h[w][a] = i;
    alt[i][k] = w;
    mark[w][a] = 1 << k;
    choices[i] |= mark[w][a];
  }
  void setup(const Family &f, int fixed = -1, int value = 0) {
    n = total = 0;
    nodes = 0;
    chosen.clear();
    fill(choices, choices + f.face * f.n, 0);
    fill(pos, pos + f.face * f.n, -1);
    for (int w = 0; w < f.all; w++) {
      if (fixed >= 0 && f.word[w][fixed] != value)
        continue;
      bool ok = f.banned[w] == 0;
      if (ok)
        add(w);
      for (int i = 0; i < f.n; i++)
        if (i != fixed) {
          int c = f.drop[w][i];
          if (f.hole[c])
            continue;
          if (pos[c] < 0)
            order[n] = c, pos[c] = n++;
          if (ok)
            attach(w, c);
        }
    }
    int expected = (f.n - (fixed >= 0)) * (f.face - f.shorter);
    if (fixed >= 0)
      expected /= f.q;
    assert(n == expected);
    for (int k = 0; k < n; k++)
      assert(__builtin_popcount(choices[order[k]]) >= f.q - f.n + 1);
  }
  bool dfs() {
    nodes++;
    if (!n) {
      record(chosen);
      return false;
    }
    int l = -1, best = 7;
    for (int i = 0; i < n; i++) {
      int j = order[i], s = __builtin_popcount(choices[j]);
      if (s < best) {
        if (!s)
          return false;
        best = s;
        l = j;
        if (s == 1)
          break;
      }
    }
    assert(l >= 0);
    for (unsigned opt = choices[l]; opt; opt &= opt - 1) {
      int w = alt[l][__builtin_ctz(opt)];
      chosen.push_back(w);
      int a[30], p[5];
      int m = 0;
      for (int i = 0; i < cnt[w]; i++) {
        int c = h[w][i], j = pos[c];
        p[i] = j;
        assert(j < n);
        n--;
        int x = order[n];
        swap(order[j], order[n]);
        pos[c] = n;
        pos[x] = j;
      }
      for (int i = 0; i < cnt[w]; i++) {
        int c = h[w][i];
        for (unsigned r = choices[c]; r; r &= r - 1) {
          int t = alt[c][__builtin_ctz(r)];
          a[m++] = t;
          for (int j = 0; j < cnt[t]; j++)
            choices[h[t][j]] ^= mark[t][j];
        }
      }
      if (dfs())
        return true;
      while (m) {
        int t = a[--m];
        for (int j = 0; j < cnt[t]; j++)
          choices[h[t][j]] ^= mark[t][j];
      }
      for (int i = cnt[w] - 1; i >= 0; i--) {
        int j = p[i], c = order[n], x = order[j];
        swap(order[j], order[n]);
        pos[c] = j;
        pos[x] = n;
        n++;
      }
      chosen.pop_back();
    }
    return false;
  }
} matrix;
} // namespace VerifyHoles

namespace Quartet {
using Point = array<int, 4>;
using Quads = array<Grid, 4>;
using namespace VerifyHoles;
const Point I{0, 1, 2, 3};
U full = (1ULL << 36) - 1;
int lim, target, need;
LL calls[7];
struct Entry {
  P rows;
  U bad;
  int dist;
};
struct PermInfo {
  U mask;
  int id;
};
PermInfo alt[720][720];
int nextcost[7];
void init() {
  for (int q = 0; q < 720; q++) {
    int ix = 0;
    for (int k = 0; k <= 6; k++) {
      for (int j = 0; j < 720; j++)
        if (pc(masks[q] ^ masks[j]) == 2 * k)
          alt[q][ix++] = {masks[j], j};
      nextcost[k] = ix;
    }
    assert(ix == 720);
  }
}
struct Search {
  vector<Entry> ans[16];
  P want, now, open;
  Grid cells;
  int mn;
  U mb[6][64];
  void load(const Grid &A, const Grid &B, bool trans) {
    Grid R;
    for (int x : J)
      for (int y : J) {
        int t = trans ? y : x;
        R[t][A[x][y]] = B[x][y];
        cells[t][A[x][y]] = 6 * x + y;
      }
    for (int i : J) {
      want[i] = look(R[i]);
      mb[i][0] = 0;
      for (int s = 1; s < 64; s++)
        mb[i][s] = mb[i][s & (s - 1)] | (U(1) << cells[i][bt(s)]);
    }
    mn = 100;
    for (auto &v : ans)
      v.clear();
  }
  void add(int d) {
    assert(d >= 0 && d <= lim);
    if (d < 6)
      return; // three-fold intersections exceed 30, already ruled out
    U err = 0;
    for (int i : J) {
      int v = 0;
      if (want[i] != now[i])
        for (int j : J)
          if (perm[want[i]][j] != perm[now[i]][j])
            v |= 1 << j;
      err |= mb[i][v];
    }
    assert(pc(err) == d);
    ans[d].push_back({now, err, d});
    mn = min(mn, d);
  }
  void walk(U used, int left, int e) {
    ++calls[left];
    if (left == 1) {
      U last = used ^ full;
      int l = open[0];
      int d = 6 - pc(last & masks[want[l]]);
      if (d < 2 || d + e > lim)
        return;
      P b;
      for (int j : J) {
        b[j] = bt(last);
        last >>= 6;
        b[j] = b[j] % 6;
      }
      now[l] = look(b);
      assert(masks[now[l]] == (used ^ full));
      add(e + d);
      return;
    }
    int low = 0, hi = -1, best = 0;
    U avail = 0;
    for (int j = 0; j < left; j++) {
      U x = masks[want[open[j]]];
      avail |= x;
      int r = pc(used & x);
      low += max(2, r);
      if (r > hi)
        hi = r, best = j;
    }
    if (low + e > lim || 6 * left - pc(avail & ~used) + e > lim)
      return;
    swap(open[best], open[left - 1]);
    int i = open[left - 1], q = want[i];
    int top = nextcost[min(6, lim - e - low + max(2, hi))];
    for (int a = nextcost[1]; a < top; a++) {
      auto f = alt[q][a];
      if (f.mask & used)
        continue;
      now[i] = f.id;
      walk(used | f.mask, left - 1, e + 6 - pc(masks[q] & f.mask));
    }
    swap(open[best], open[left - 1]);
  }
  void gen() {
    U avail = 0;
    for (int i : want)
      avail |= masks[i];
    if (36 - pc(avail) > lim)
      return;
    for (int d = 0; d < 64; d++) {
      if (pc(d) * 2 > lim)
        continue;
      int left = 0;
      U used = 0;
      for (int i : J) {
        if ((d >> i) & 1)
          open[left++] = i;
        else {
          now[i] = want[i];
          used |= masks[want[i]];
        }
      }
      if (pc(used) != 36 - 6 * left)
        continue;
      if (left)
        walk(used, left, 0);
      else
        add(0);
    }
  }
} a, b;
LL pairs, kept, hits, steps;
ofstream out, raw;
int score, h;
Point triple;
map<array<int, 5>, LL> hist;
Grid draw(const P &p) {
  Grid v;
  for (int i : J)
    v[i] = perm[p[i]];
  return v;
}
void verify(const Grid &A, const Grid &B, const Entry &p, const Entry &q) {
  pairs++;
  int e = pc(p.bad | q.bad);
  h = 36 - e;
  int hi = max(p.dist, q.dist);
  int s0 = 72 - p.dist - q.dist;
  if (5 * (s0 + 72 - 2 * hi) - 8 * h < target)
    return;
  if (144 + 2 * (s0 + 72 - 2 * hi) < target)
    return;
  if (5 * (48 + 8 * h / 3) - 8 * h < target)
    return;
  int i3 = 0, i4 = 0;
  for (int x : J)
    for (int y : J) {
      int z = A[x][y], w = B[x][y];
      i3 += perm[p.rows[x]][z] == perm[q.rows[y]][z];
      i4 += inv[p.rows[x]][w] == inv[q.rows[y]][w];
    }
  if (i3 > 36 - hi || i4 > 36 - hi)
    return;
  triple = {36 - p.dist, 36 - q.dist, i3, i4};
  sort(triple.begin(), triple.end());
  score = 5 * (s0 + i3 + i4) - 8 * h;

  if (score < target)
    return;
  kept++;
  hist[{triple[0], triple[1], triple[2], triple[3], h}]++;
  Data v;
  int k = 0;
  for (auto &s : Quads{draw(q.rows), draw(p.rows), B, A}) {
    for (auto &r : s)
      for (int x : r)
        v[k] += '0' + x;
    k++;
  }
  {
    fam.load(v);
    int tt = 0, cc = 0;
    for (int i = 0; i < 1296; i++) {
      cc += fam.banned[i] == 4;
      tt += fam.banned[i] == 4 ? 4 : fam.banned[i] == 3;
    }
    assert(cc == h && tt == s0 + i3 + i4);
    matrix.setup(fam);
    matrix.dfs();
    steps += matrix.nodes;
    if (kept % 10000 == 0)
      cout << "processed " << kept << " hits " << hits << " time "
           << clock() / double(CLOCKS_PER_SEC) << endl;
  }
}
Grid read(P p) {
  Grid v;
  for (int i : J)
    for (int j : J)
      v[j][perm[p[i]][j]] = i;
  return v;
}
void analyze(P f, P g) {
  countFG++;
  Grid A = read(f), B = read(g);
  const int cap = 144 - need;
  const int base = cap / 4;
  lim = base;
  a.load(A, B, false);
  a.gen();
  b.load(A, B, true);
  b.gen();
  int left = a.mn, right = b.mn;
  // d_small + 3*d_large <= cap. At least one list must contain
  // a distance no larger than base. Rebuild the other list only if needed.
  if (left == 100 && right == 100)
    return;
  int ap = right == 100 ? base : max(base, (cap - right) / 3);
  int bp = left == 100 ? base : max(base, (cap - left) / 3);
  if (ap > base) {
    lim = ap;
    a.load(A, B, false);
    a.gen();
  }
  if (bp > base) {
    lim = bp;
    b.load(A, B, true);
    b.gen();
  }
  for (int i = 6; i <= ap; i++)
    for (int j = 6; j <= bp; j++) {
      if (min(i, j) + 3 * max(i, j) > cap)
        continue;
      for (auto &p : a.ans[i])
        for (auto &q : b.ans[j])
          verify(A, B, p, q);
    }
}
void report() {
  cout << "FG " << c0 << " " << c1 << " " << countFG << " pairs " << pairs
       << " tested " << kept << " nodes " << steps << " hits " << hits
       << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
} // namespace Quartet
void VerifyHoles::record(const vector<int> &v) {
  assert(v.size() == 180);
  Quartet::raw << Quartet::hits++ << " 0 0 0 ";
  Quartet::out << Quartet::score << " " << Quartet::h;
  for (int j : Quartet::triple)
    Quartet::out << " " << j;
  Quartet::out << " ";
  for (int z : v)
    for (int j : Quartet::I) {
      Quartet::out << fam.word[z][j];
      Quartet::raw << fam.word[z][j];
    }
  Quartet::raw << endl;
  Quartet::out << endl;
}
int main(int argc, char **argv) {
  using namespace Quartet;
  assert(argc == 3);
  target = atoi(argv[1]);
  // Set a threshold for 5*S-8*h. Every valid slice satisfies 5*S-8*h <=
  // 2*S+144.
  assert(target >= 330 && target <= 360);
  need = (target - 144 + 1) / 2;
  assert((144 - need - 6) / 3 <= 15);
  string s = argv[2];
  out.open(s + "_slices.dat");
  raw.open(s + "_raw.dat");
  assert(out && raw);
  fam.init(4, 6);
  start();
  init();
  enumerate_pairs(analyze, report);
  for (auto &v : hist) {
    for (int x : v.first)
      cout << x << " ";
    cout << v.second << endl;
  }
  cout << "nodes";
  for (auto v : calls)
    cout << " " << v;
  cout << endl;
  report();
  out.close();
  raw.close();
  assert(out && raw);
}
