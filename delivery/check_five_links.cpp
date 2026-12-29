#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <numeric>
using namespace Census;
// Enumerate all completions of the four squares as in check_four_links.cpp.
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
using Lists = array<P, 4>;
using Ax = array<int, 4>;
const Ax ax = {0, 1, 2, 3};
int minK;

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

// The weak edge joins axes 2,3. We can interchange its ends and
// independently interchange the two remaining axes.
struct Key {
  int main, axis;
  Sq l;
  Par outer;
};
vector<Key> reps17;
int rid[12][3];
void reg17() {
  for (int i = 0; i < 12; i++)
    for (int a = 0; a < 3; a++) {
      int r = a;
      for (auto &g : aut[i])
        r = min(r, g.p[a]);
      if (r == a) {
        Par t;
        t.p = I;
        swap(t.p[0], t.p[a]);
        for (auto &j : t.f)
          j = J;
        rid[i][a] = reps17.size();
        reps17.push_back({i, a, t.act(reps[i]), t});
      } else
        rid[i][a] = rid[i][r];
    }
  assert(reps17.size() == 17);
}
struct Orbit {
  int id;
  vector<Par> iso;
  void build(const Sq &a) {
    Par t;
    auto &e = norm(a, t);
    Par g = compose(e.rev, t);
    int c = e.orbit, pos = find(g.p.begin(), g.p.end(), 0) - g.p.begin();
    id = rid[c][pos];
    iso.clear();
    auto &r = reps17[id];
    for (auto &b : aut[c]) {
      if (b.p[r.axis] != pos)
        continue;
      Par h = compose(r.outer, compose(b, g));
      assert(h.p[0] == 0 && h.act(a) == r.l);
      iso.push_back(h);
    }
    assert(!iso.empty());
  }
};
struct Move {
  int cx, cy;
  P f[4];
  P act(P t, int j) const {
    Sq a = draw(t);
    Sq b;
    for (int w : J)
      for (int x : J)
        b[f[0][w]][f[1][x]] = f[j][cx ? a[x][w] : a[w][x]];
    return Cut::pack(b);
  }
};
vector<Move> stab;
bool small(int i, Orbit &ls, P p) {
  auto l = reps17[i].l;
  Sq z = draw(p);
  Orbit os;
  os.build(z);
  if (os.id < i)
    return false;
  stab.clear();
  for (int cx = 0; cx <= 1; cx++) {
    auto &s = cx ? os : ls;
    if (s.id != i)
      continue;
    for (Par a : s.iso) {
      Move t;
      t.cx = cx;
      t.cy = a.p[1] == 2;
      for (int j : I)
        t.f[1 + j] = a.f[j];
      a.f[0] = J;
      P t0 = Cut::pack(a.act(cx ? l : z)), u = t0;
      sort(u.begin(), u.end());
      if (u < p)
        return false;
      if (u != p)
        continue;
      for (int j : J)
        t.f[0][j] = find(u.begin(), u.end(), t0[j]) - u.begin();
      stab.push_back(t);
    }
  }
  assert(stab.size());
  return true;
}
// The stabilizer acts on two lists of ordered squares, possibly swapping them.
struct MapSet {
  struct Pair {
    bool flip;
    vector<int> left, right;
  };
  vector<Pair> maps;
  void make(const vector<Option> &q, const vector<Option> &r) {
    map<P, int> ix, iy;
    for (int i = 0; i < int(q.size()); i++)
      assert(ix.emplace(q[i].word, i).second);
    for (int i = 0; i < int(r.size()); i++)
      assert(iy.emplace(r[i].word, i).second);
    maps.clear();
    for (auto &h : stab) {
      auto &l = h.cy ? r : q, &u = h.cy ? q : r;
      Pair z;
      z.flip = h.cy;
      for (auto &f : l)
        z.left.push_back(ix.at(h.act(f.word, 3)));
      for (auto &g : u)
        z.right.push_back(iy.at(h.act(g.word, 2)));
      maps.push_back(move(z));
    }
  }
  bool first(int a, int b) const {
    for (auto &m : maps) {
      int x = m.left[m.flip ? b : a];
      if (x < a || (x == a && m.right[m.flip ? a : b] < b))
        return false;
    }
    return true;
  }
};
LL no, nq, nr, nt, ns, nsol, nnodes;
map<P, LL> spectra;
using namespace VerifyHoles;

ofstream out;
P currentsig;
LL freq[7];
void done(int i, Quad h, P sig);
void experiment(int lo, int hi) {
  reg17();
  for (int i = lo; i < hi; i++) {
    Sq l = reps17[i].l;
    Orbit ol;
    ol.build(l);
    assert(ol.id == i);
    P a = Cut::pack(l), b = Cut::pack(flip(l)), d = Cut::pack(solve(l));
    Neighbors p, q, r;
    p.build(a, minK);
    q.build(b, minK);
    r.build(d, minK);
    cout << "start " << i << " main " << reps17[i].main << " axis "
         << reps17[i].axis << " lists " << p.all.size() << " " << q.all.size()
         << " " << r.all.size() << endl;
    for (P m : p.all) {
      if (!small(i, ol, m))
        continue;
      ++no;
      Sq z = draw(m);
      int first = comp(a, m);
      auto qs = choices(b, Cut::pack(flip(z)), q);
      auto rs = choices(d, Cut::pack(solve(z)), r);
      nq += qs.size();
      nr += rs.size();
      if (qs.empty() || rs.empty())
        continue;
      MapSet t;
      t.make(qs, rs);
      for (int v = 0; v < (int)qs.size(); v++)
        for (int w = 0; w < (int)rs.size(); w++) {
          nt++;
          if (!t.first(v, w))
            continue;
          auto &x = qs[v], &y = rs[w];
          int last = comp(x.other, y.other);
          freq[last]++;
          if (last >= 4)
            continue;
          P sig = {first, x.first, y.first, x.second, y.second, last};

          Quad h = {l, z, draw(x.word), draw(y.word)};
          done(i, h, sig);
        }
    }
    cout << "end " << i << " p " << no << " q " << nq << " r " << nr
         << " tests " << nt << " profiles " << ns << " sol " << nsol
         << " nodes " << nnodes << " freq";
    for (int j = 1; j <= 6; j++)
      cout << " " << freq[j];
    cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  for (auto &p : spectra) {
    for (int i : p.first)
      cout << i;
    cout << " " << p.second << endl;
  }
}
void done(int c, Quad h, P sig) {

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
  if (!(ns % 2000))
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
  assert(argc == 4 && 0 <= atoi(argv[1]) && atoi(argv[1]) < atoi(argv[2]) &&
         atoi(argv[2]) <= 17);
  Cut::setup();
  Cut::minK = 4;
  Cut::out.open(argv[3]);
  assert(Cut::out);
  VerifyHoles::fam.init(4, 6);
  Cut::experiment(atoi(argv[1]), atoi(argv[2]));
  Cut::out.close();
  assert(Cut::out);
}
