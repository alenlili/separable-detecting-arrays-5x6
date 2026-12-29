#define main displaced_fixed
#include "check_fixed3.cpp"
#undef main
#include <set>
#include <sstream>

namespace {
using Bits = array<U, 6>;
using Cells = array<unsigned short, 48>;
struct Hasher {
  size_t operator()(const Set &m) const {
    U h = m.a * 0x94d049bb133111ebULL + (m.b + 0xadc37) * 0x9e3779b97f4a7c15ULL;
    return size_t(h ^ (h >> 32));
  }
};
bool operator==(Set a, Set b) { return a.a == b.a && a.b == b.b; }
unordered_map<Set, int, Hasher> whichT;
struct Op {
  Act r;
  array<unsigned short, 343> v;
  int q, l;
  int apply(int k) const {
    Set m;
    for (int u : all[k].list)
      m.include(r[u]);
    return whichT.at(m);
  }
  Bits turn48(const Cells &m, int d = 0) const {
    Bits a{};
    for (int y : m) {
      int z = v[y];
      if (d)
        z = num(turn(tri[z], d));
      a[z / 64] |= U(1) << (z % 64);
    }
    return a;
  }
  Set moved(Set s) const {
    Set m;
    for (int i = 0; i < 108; i++)
      if (s.test(i))
        m.include(r[i]);
    return m;
  }
};
vector<Op> ops;
Set special[2];
vector<int> possible[2][2], fixedops[2];
int mode, nt;
bool f3;
struct Key {
  L t;
  Bits tail;
  bool operator<(const Key &b) const {
    return t != b.t ? t < b.t : tail < b.tail;
  }
};
Cells cells(const Bits &a) {
  Cells m;
  int n = 0;
  for (int k = 0; k < 343; k++)
    if (a[k / 64] >> (k % 64) & 1) {
      assert(n < 48);
      m[n++] = k;
    }
  assert(n == 48);
  return m;
}
Set occupied(int h) {
  Set s{};
  for (int x : F)
    for (int y : F)
      s.include(whichorb[num({x, y, get(squares[h], x, y)})]);
  return s;
}
void allops() {
  special[0] = occupied(0);
  special[1] = occupied(27);
  assert(all.size() == 42768);
  for (int i = 0; i < int(all.size()); i++)
    whichT[all[i].mask] = i;
  assert(whichT.size() == all.size());
  V p = J;
  do {
    for (int e : {0, 18})
      for (int a = e; a < e + 18; a++)
        if (cg[a][0] % 3 == 0)
          for (int b = e; b < e + 18; b++)
            for (int c = e; c < e + 18; c++) {
              L f[3] = {cg[a], cg[b], cg[c]};
              Op g{};
              g.q = e ? 2 : 1;
              g.l = ops.size();
              for (int w = 0; w < 343; w++) {
                V x = tri[w], y;
                for (int j : J)
                  y[j] = x[p[j]] == 6 ? 6 : f[j][x[p[j]]];
                g.v[w] = num(y);
              }
              for (int r = 0; r < 108; r++)
                g.r[r] = whichorb[g.v[space[r].words[0]]];
              for (int i : {0, 1}) {
                Set m = g.moved(special[i]);
                if (m == special[i])
                  fixedops[i].push_back(g.l);
                for (int j : {0, 1})
                  if (!m.hits(special[j]))
                    possible[i][j].push_back(g.l);
              }
              ops.push_back(g);
            }
  } while (next_permutation(p.begin(), p.end()));
  assert(ops.size() == 23328);
  for (int i : {0, 1})
    cout << "root " << i << " fixed " << fixedops[i].size() << " other "
         << possible[i][0].size() << " " << possible[i][1].size() << endl;
}
struct Class {
  int raw, h, id;
  L t;
  Cells tail;
};
vector<Class> classes;
int beginH[3];
Bits parse(const vector<V> &s) {
  assert(s.size() == 30);
  Bits b{};
  auto add = [&](V x) {
    int w = num(x);
    assert(!(b[w / 64] >> (w % 64) & 1));
    b[w / 64] |= U(1) << (w % 64);
  };
  for (auto x : s)
    add(x);
  for (int i : J) {
    bool e[6][6] = {};
    int j = (i + 1) % 3, k = (i + 2) % 3;
    for (auto x : s) {
      assert(!e[x[j]][x[k]]);
      e[x[j]][x[k]] = true;
    }
    for (int a : F)
      for (int c : F)
        if (!e[a][c]) {
          V v{};
          v[i] = 6;
          v[j] = a;
          v[k] = c;
          add(v);
        }
  }
  return b;
}
void normalize(string file) {
  ifstream f(file);
  assert(f);
  int raw, c, h, d, inputs[2] = {};
  string s;
  map<Key, int> existing[2];
  while (f >> raw >> c >> h >> d >> s) {
    if (c != mode)
      continue;
    h = h == 27;
    inputs[h]++;
    assert(s.size() == 720);
    vector<V> y[6];
    for (int j = 0; j < 720; j += 4)
      y[s[j] - 48].push_back({s[j + 1] - 48, s[j + 2] - 48, s[j + 3] - 48});
    Key a{};
    Cells m{};
    for (int j = 0; j < nt; j++) {
      Set t;
      for (int w : cells(parse(y[j])))
        t.include(whichorb[w]);
      a.t[j] = whichT.at(t);
    }
    sort(a.t.begin(), a.t.begin() + nt);
    if (f3) {
      a.tail = parse(y[3]);
      m = cells(a.tail);
      for (int j : J)
        assert(ops[0].turn48(m, j) == parse(y[j + 3]));
    }
    Key z = a;
    for (int n : fixedops[h]) {
      auto &g = ops[n];
      Key b{};
      for (int j = 0; j < nt; j++)
        b.t[j] = g.apply(a.t[j]);
      sort(b.t.begin(), b.t.begin() + nt);
      if (b.t > z.t)
        continue;
      for (int k = 0; k < (f3 ? 3 : 1); k++) {
        if (f3)
          b.tail = g.turn48(m, k);
        if (b < z)
          z = b;
      }
    }
    existing[h].emplace(z, raw);
  }
  assert(f.eof());
  for (int i = 0; i < 2; i++) {
    beginH[i] = classes.size();
    for (auto &u : existing[i]) {
      Cells v{};
      if (f3)
        v = cells(u.first.tail);
      classes.push_back({u.second, i, int(classes.size()), u.first.t, v});
    }
    cout << "raw " << i << " " << inputs[i] << " types " << existing[i].size()
         << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  beginH[2] = classes.size();
}
struct Vertex {
  Set ht;
  Set q[6];
  Bits tail;
  int id, action, phase;
  L p;
  bool disjoint(const Vertex &v) const {
    if (ht.hits(v.ht))
      return false;
    for (int i = 0; i < nt; i++)
      if (q[i].hits(v.q[i]))
        return false;
    if (f3)
      for (int i : F)
        if (tail[i] & v.tail[i])
          return false;
    return true;
  }
  void print(ostream &f) const {
    f << id << " " << action << " " << phase;
    for (int i = 0; i < nt; i++)
      f << " " << p[i];
  }
  string data() const {
    string s;
    auto put = [&](int u, int w) {
      if (count(tri[w].begin(), tri[w].end(), 6))
        return;
      s += char('0' + u);
      for (int j : tri[w])
        s += char('0' + j);
    };
    for (int i = 0; i < nt; i++)
      for (int r = 0; r < 108; r++)
        if (q[i].test(r))
          for (int w : space[r].words)
            put(i, w);
    if (f3)
      for (int w : cells(tail))
        for (int j : J)
          put(3 + j, num(turn(tri[w], j)));
    assert(s.size() == 720);
    return s;
  }
};
Vertex self(const Class &u) {
  Vertex x{};
  x.id = u.id;
  x.p = F;
  x.ht = special[u.h];
  for (int i = 0; i < nt; i++)
    x.q[i] = all[u.t[i]].mask;
  if (f3)
    x.tail = ops[0].turn48(u.tail);
  return x;
}
} // namespace

namespace {
struct Record {
  unsigned short id, g;
  B phase;
  array<B, 6> p;
  Vertex build() const {
    auto &v = classes[id];
    auto &u = ops[g];
    Vertex x{};
    x.id = id;
    x.action = g;
    x.phase = phase;
    x.ht = u.moved(special[v.h]);
    for (int i = 0; i < nt; i++) {
      x.p[i] = p[i];
      x.q[i] = all[u.apply(v.t[p[i]])].mask;
    }
    if (f3)
      x.tail = u.turn48(v.tail, phase);
    return x;
  }
};
LL scanned = 0, hit = 0, total2 = 0, total3 = 0, weight = 0;
ofstream output, logpair;
vector<vector<Record>> nearlist;
struct Sweep {
  int h, a, b, n, nb, s;
  vector<U> marks;
  void init(int t) {
    h = t;
    a = beginH[t];
    b = beginH[t + 1];
    n = b - a;
    nb = (n + 63) / 64;
    s = f3 ? 3 : 1;
    marks.assign(all.size() * s * nb, 0);
    for (int k = 0; k < int(all.size()); k++) {
      Set x = all[k].mask;
      U *w = marks.data() + k * s * nb;
      for (int i = 0; i < n; i++) {
        auto &f = classes[a + i].t;
        for (int j = 0; j < nt; j++)
          if (!x.hits(all[f[j]].mask)) {
            w[s * (i / 64) + (f3 ? j : 0)] |= U(1) << (i % 64);
            if (!f3)
              break;
          }
      }
    }
  }
  Vertex v;
  Set m[6];
  L u;
  Record r{};
  int A;
  void add() {
    if (f3) {
      for (int d : J) {
        Bits y = ops[r.g].turn48(classes[r.id].tail, d);
        bool ok = true;
        for (int j : F)
          if (y[j] & v.tail[j]) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        r.phase = d;
        nearlist[A].push_back(r);
        total2++;
      }
    } else {
      nearlist[A].push_back(r);
      total2++;
    }
    assert(total2 < 12000000);
  }
  void choose(int i, int keep) {
    if (i == nt) {
      add();
      return;
    }
    for (int f = keep; f; f &= f - 1) {
      int j = __builtin_ctz(f);
      if (v.q[i].hits(m[j]))
        continue;
      r.p[i] = j;
      choose(i + 1, keep ^ (1 << j));
    }
  }
  void search(const Class &x, const Op &g, int upto) {
    U *w[6];
    r.id = x.id;
    r.g = g.l;
    for (int j = 0; j < nt; j++) {
      int k = g.apply(x.t[j]);
      m[j] = all[k].mask;
      w[j] = marks.data() + k * s * nb;
    }
    scanned++;
    weight += upto;
    for (int j = 0; j * 64 < upto; j++) {
      U q;
      if (!f3) {
        q = w[0][j] & w[1][j] & w[2][j];
        if (q)
          q &= w[3][j] & w[4][j] & w[5][j];
      } else {
        U *A0 = w[0] + 3 * j, *B0 = w[1] + 3 * j, *C0 = w[2] + 3 * j;
        q = 0;
        for (int k : J) {
          int v1 = (k + 1) % 3, v2 = (k + 2) % 3;
          q |= A0[k] & ((B0[v1] & C0[v2]) | (B0[v2] & C0[v1]));
        }
      }
      if (upto - 64 * j < 64)
        q &= (U(1) << (upto - 64 * j)) - 1;
      for (; q; q &= q - 1) {
        hit++;
        A = a + 64 * j + __builtin_ctzll(q);
        v = self(classes[A]);
        choose(0, (1 << nt) - 1);
      }
    }
  }
  void run(int root) {
    init(root);
    int i = 0;
    for (auto &x : classes) {
      int upto = min(n, x.id - a + 1);
      if (upto <= 0)
        continue;
      for (int k : possible[x.h][h])
        search(x, ops[k], upto);
      i++;
      if (i % 100 == 0 || x.id + 1 == int(classes.size()))
        cout << "root " << root << " i " << i << " images " << scanned
             << " weight " << weight << " hits " << hit << " pairs " << total2
             << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  }
} sweep;
void triples(string file) {
  ofstream triples(file);
  assert(triples);
  LL sum = 0, maxdeg = 0, checks = 0;
  for (int i = 0; i < int(classes.size()); i++) {
    auto &l = nearlist[i];
    Vertex v = self(classes[i]);
    sum += l.size();
    maxdeg = max<LL>(maxdeg, l.size());
    vector<Vertex> t;
    for (auto &r : l) {
      auto x = r.build();
      assert(v.disjoint(x));
      logpair << i << " ";
      x.print(logpair);
      logpair << "\n";
      for (auto &y : t) {
        checks++;
        if (y.disjoint(x)) {
          triples << i << " " << y.id << " " << x.id << " " << v.data() << " "
                  << y.data() << " " << x.data() << "\n";
          total3++;
        }
      }
      t.push_back(x);
    }
  }
  assert(sum == total2);
  cout << "mode " << mode << " classes " << classes.size() << " images "
       << scanned << " tests " << weight << " hits " << hit << " pairs "
       << total2 << " max " << maxdeg << " checks " << checks << " triples "
       << total3 << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace
int main(int argc, char **argv) {
  assert(argc == 4);
  mode = atoi(argv[1]);
  assert(mode == 1 || mode == 2);
  f3 = mode == 2;
  nt = f3 ? 3 : 6;
  pairs();
  start();
  allops();
  normalize(argv[2]);
  string stem = argv[3];
  output.open(stem + ".dat");
  logpair.open(stem + ".pairs");
  assert(output && logpair && classes.size() < 65536);
  for (auto &x : classes)
    output << x.id << " " << x.h << " " << x.raw << " " << mode << " "
           << self(x).data() << "\n";
  output.close();
  nearlist.resize(classes.size());
  for (int i : {0, 1})
    sweep.run(i);
  triples(stem + ".trips");
}
