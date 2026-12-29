#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <numeric>
using namespace Census;
// Cover the 720 ordinary triples outside the four specified missing squares.
// The bit masks implement the same search as cover.cpp, with exhaustive output.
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
namespace Cut {
using Quad = array<Sq, 4>;

using Ax = array<int, 4>;
const Ax ax = {0, 1, 2, 3};
const int minK = 4;

Sq flip(const Sq &a) {
  Sq b;
  for (int x : J)
    for (int y : J)
      b[y][x] = a[x][y];
  return b;
}
Sq solve(const Sq &a) {
  Sq b;
  for (int x : J)
    for (int y : J)
      b[a[x][y]][x] = y;
  return b;
}
Sq draw(P p) {
  Sq a;
  for (int i : J)
    a[i] = perm[p[i]];
  return a;
}
P pack(const Sq &a) {
  P p;
  for (int i : J)
    p[i] = look(a[i]);
  return p;
}
// Each common edge of the support graph corresponds to a nonempty
// intersection of permutation graphs on a 6 by 6 board.
int comp(P a, P b) {
  int roots = 0;
  U m[6] = {};
  for (int x : a) {
    U w = masks[x];
    for (int y : b)
      if (!apart[x][y])
        w |= masks[y];
    int at = 0;
    for (int i = 0; i < roots; i++)
      if (w & m[i])
        w |= m[i];
      else
        m[at++] = m[i];
    m[at++] = w;
    roots = at;
  }
  return roots;
}
int meet(P a, P b) {
  int n = 0;
  for (int i : a)
    for (int j : b)
      n += i == j;
  return n;
}
bool good(P a, P b, int c) {
  if (c >= 4 && meet(a, b) < 2 * c - 6)
    return false;
  return comp(a, b) >= c;
}
// At least four components imply at least two singleton components.
// Fix the two common permutations and partition the cells left over.
struct Neighbors {
  P orig, chosen;
  set<P> saved;
  vector<P> all;
  vector<int> choices[6];
  void add() {
    P t = chosen;
    sort(t.begin(), t.end());
    if (good(orig, t, minK))
      saved.insert(t);
  }
  void rec(int i, U used) {
    if (i == 6) {
      add();
      return;
    }
    int x = __builtin_ctzll(~used);
    assert(x < 6);
    for (int v : choices[x])
      if (!(used & masks[v])) {
        chosen[i] = v;
        rec(i + 1, used | masks[v]);
      }
  }
  void build(P a, int c) {
    orig = a;
    saved.clear();
    all.clear();
    for (auto &v : choices)
      v.clear();
    for (int i = 0; i < 720; i++)
      choices[perm[i][0]].push_back(i);
    assert(c == 4);
    int k = max(1, 2 * c - 6);
    for (int mask = 1; mask < 64; mask++)
      if (__builtin_popcount(mask) == k) {
        U used = 0;
        int j = 0;
        for (int i : J)
          if ((mask >> i) & 1)
            used |= masks[chosen[j++] = a[i]];
        rec(k, used);
      }

    all.assign(saved.begin(), saved.end());
  }
};
struct Option {
  P word, other;
  int first, second;
};
int mul[720][720], orderfrom[720][720];
void setup() {
  prep();
  classes();
  for (int i = 0; i < 720; i++)
    for (int j = 0; j < 720; j++) {
      P u, v;
      for (int x : J) {
        u[x] = perm[i][perm[j][x]];
        v[x] = inv[i][perm[j][x]];
      }
      mul[i][j] = look(u);
      orderfrom[i][j] = look(v);
    }
}
P times(const P &p, int v) {
  P q;
  for (int i : J)
    q[i] = mul[p[i]][v];
  return q;
}
P turn(P a, int v) {
  P r;
  for (int i : J)
    r[i] = a[perm[v][i]];
  return r;
}
// Align a new square with two given squares at once.  A common
// permutation on the second board determines the order of all six rows.
vector<Option> choices(P a, P b, const Neighbors &all) {
  vector<Option> out;
  for (P t : all.all) {
    Sq s = draw(t);
    P f = Cut::pack(flip(s)), h = Cut::pack(solve(s));
    int q = comp(a, t);
    int cnt[720] = {};
    for (int i : f)
      for (int j : b)
        cnt[orderfrom[i][j]]++;
    for (int v = 0; v < 720; v++) {
      if (cnt[v] < 2 * minK - 6)
        continue;
      P e = times(f, v);
      int r = comp(e, b);
      if (r < minK)
        continue;
      out.push_back({turn(t, v), times(h, v), q, r});
    }
  }
  return out;
}
int classno(const Sq &s) {
  Par t;
  return norm(s, t).orbit;
}
bool canonical1(int i, P p) {
  Sq s = draw(p);
  if (classno(s) < i)
    return false;
  for (auto &a : aut[i]) {
    if (a.p[0] != 0)
      continue;
    Par z = a;
    z.f[0] = J;
    P v = Cut::pack(z.act(s));
    sort(v.begin(), v.end());
    if (v < p)
      return false;
  }
  return true;
}
LL no, nq, nr, nt, ns, nsol, nnodes;

map<P, LL> spectra;
void done(int c, Quad h, P k);
void experiment(int lo, int hi) {
  for (int i = lo; i < hi; i++) {
    Sq l = reps[i];
    P a = Cut::pack(l), b = Cut::pack(flip(l)), d = Cut::pack(solve(l));
    Neighbors p, q, r;
    p.build(a, minK);
    q.build(b, minK);
    r.build(d, minK);
    cout << "start " << i << " lists " << p.all.size() << " " << q.all.size()
         << " " << r.all.size() << endl;
    for (P m : p.all) {
      if (!canonical1(i, m))
        continue;
      ++no;
      Sq z = draw(m);
      int first = comp(a, m);
      auto qs = choices(b, Cut::pack(flip(z)), q);
      auto rs = choices(d, Cut::pack(solve(z)), r);
      nq += qs.size();
      nr += rs.size();
      for (auto &x : qs)
        for (auto &y : rs) {
          nt++;
          if (!good(x.other, y.other, minK))
            continue;
          int last = comp(x.other, y.other);
          P sig = {first, x.first, y.first, x.second, y.second, last};
          Quad h = {l, z, draw(x.word), draw(y.word)};
          done(i, h, sig);
        }
    }
    cout << "end " << i << " p " << no << " q " << nq << " r " << nr
         << " tests " << nt << " profiles " << ns << " sol " << nsol
         << " nodes " << nnodes << " time " << clock() / double(CLOCKS_PER_SEC)
         << endl;
  }
  for (auto &p : spectra) {
    for (int i : p.first)
      cout << i;
    cout << " " << p.second << endl;
  }
}
P fixedrow[4][4];
Ax rest(int u) {
  Ax a{};
  int d = 1;
  a[0] = u;
  for (int i : ax)
    if (i != u)
      a[d++] = i;
  return a;
}
P getlabels(const Ax &q, int j, const Par &z) {
  int a = 1;
  while (a == j)
    a++;
  int b = 6 - j - a;
  P out;
  const P &in = fixedrow[q[j]][q[0]];
  int u = look(z.f[a - 1]), v = look(z.f[b - 1]);
  for (int i : J) {
    int p = in[i];
    if (q[a] > q[b])
      p = look(inv[p]);
    out[i] = mul[v][mul[p][look(inv[u])]];
  }
  return out;
}
// Choose any face in the smallest main class for the initial square,
// then try every normalization of that square. The remaining coordinate
// is relabeled by putting the six rows in the second square in order.
bool canonical(int c, const Quad &h) {
  Par turner[4];
  int orb[4];
  for (int i : ax) {
    Par t;
    auto &entry = norm(h[i], t);
    orb[i] = entry.orbit;
    if (orb[i] < c)
      return false;
    if (orb[i] == c)
      turner[i] = compose(entry.rev, t);
  }
  for (int i : ax) {
    Ax a = rest(i);
    fixedrow[i][a[1]] = Cut::pack(h[i]);
    if (orb[a[2]] == c)
      fixedrow[i][a[2]] = Cut::pack(flip(h[i]));
    if (orb[a[3]] == c)
      fixedrow[i][a[3]] = Cut::pack(solve(h[i]));
  }
  for (int i : ax)
    if (orb[i] == c) {
      Ax u = rest(i);
      for (const auto &g : aut[c]) {
        Par z = compose(g, turner[i]);
        Ax q = {i, u[z.p[0] + 1], u[z.p[1] + 1], u[z.p[2] + 1]};
        P v = getlabels(q, 1, z), t = v;
        sort(t.begin(), t.end());
        if (t < fixedrow[1][0])
          return false;
        if (t > fixedrow[1][0])
          continue;
        P order;
        for (int x : J)
          order[x] = find(v.begin(), v.end(), t[x]) - v.begin();
        for (int j = 2; j <= 3; j++) {
          P y = getlabels(q, j, z), w;
          for (int x : J)
            w[x] = y[order[x]];
          if (w < fixedrow[j][0])
            return false;
          if (w > fixedrow[j][0])
            break;
        }
      }
    }
  return true;
}
int minSum, maxSum;
ofstream out;
P currentsig;
using namespace VerifyHoles;
void done(int c, Quad h, P sig) {
  int sum = accumulate(sig.begin(), sig.end(), 0);
  if (sum < minSum || sum > maxSum)
    return;
  if (!canonical(c, h))
    return;
  ++ns;
  sort(sig.begin(), sig.end());
  spectra[sig]++;
  currentsig = sig;
  Data f;
  for (int i : ax)
    for (auto &r : h[i])
      for (int x : r)
        f[i] += '0' + x;
  fam.load(f);
  matrix.setup(fam);
  matrix.dfs();
  nnodes += matrix.nodes;
  if (!(ns % 500))
    cout << "cases " << ns << " hits " << nsol << " nodes " << nnodes
         << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
} // namespace Cut
void VerifyHoles::record(const vector<int> &v) {
  assert(v.size() == 180);
  Cut::nsol++;
  for (int i : Cut::currentsig)
    Cut::out << i;
  Cut::out << " ";
  for (int w : v)
    for (int j = 0; j < 4; j++)
      Cut::out << fam.word[w][j];
  Cut::out << endl;
}
int main(int argc, char **argv) {
  assert(argc == 4);
  Cut::setup();
  Cut::minSum = atoi(argv[1]);
  Cut::maxSum = atoi(argv[2]);
  assert(Cut::minSum >= 24 && Cut::maxSum <= 36 && Cut::minSum <= Cut::maxSum);
  Cut::out.open(argv[3]);
  assert(Cut::out);
  VerifyHoles::fam.init(4, 6);
  Cut::experiment(0, 12);
  Cut::out.close();
  assert(Cut::out);
}
