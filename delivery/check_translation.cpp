#include "cyclic_cut.h"
#define main cover_entry_cli
#include "cover.cpp"
#undef main
#include "cube_actions.h"
namespace Frame {
using namespace Auto;
using Local::H;
constexpr Q K{0, 1, 2, 3};
P sig;
int order, m, normsize, which;
int mult[720][720], rid[720], indexM[720], M[48];
int shard, numshards;
bool countOnly;
string hitfile;
LL cases, expanded, subgroups, tested, control, completed;
LL pass[6];
LL allOrbits, counter;
struct Step {
  Q rot, z;
};
using Key = array<int, 4>;
Key id(const Perm &b) {
  Key v;
  for (int j : K) {
    assert(b.p[j] == j);
    v[j] = look(b.t[j]);
  }
  return v;
}
P times(const P &a, const P &b) {
  P c;
  for (int i : J)
    c[i] = a[b[i]];
  return c;
}
Perm prod(const Perm &a, const Perm &b) {
  Perm z;
  for (int i : K) {
    int u = a.p[i];
    z.p[i] = b.p[u];
    z.t[i] = times(a.t[i], b.t[u]);
  }
  return z;
}
Perm invert(const Perm &a) {
  Perm z;
  for (int i : K) {
    int k = a.p[i];
    z.p[k] = i;
    z.t[k] = inv[look(a.t[i])];
  }
  return z;
}
void init(int p) {
  assert(p == 2 || p == 3);
  order = p;
  which = order - 2;
  for (int i : J)
    sig[i] = i / p * p + (i + 1) % p;
  normsize = 0;
  m = 0;
  for (int i = 0; i < 720; i++) {
    auto &v = perm[i];
    indexM[i] = -1;
    rid[i] = look(inv[i]);
    if (times(sig, v) == times(v, sig)) {
      indexM[i] = m;
      M[m++] = i;
    }
    if (times(sig, v) == times(v, sig) ||
        times(inv[look(sig)], v) == times(v, sig))
      normsize++;
    for (int j = 0; j < 720; j++)
      mult[i][j] = look(times(v, perm[j]));
  }
  assert(m == (p == 2 ? 48 : 18) && normsize == (p == 2 ? 48 : 36) &&
         M[0] == 0);
  Local::init();
  VerifyHoles::fam.init(5, 6);
}
H transform(const string &v, const Perm &r) {
  H z;
  z.fill(6);
  for (int i = 0; i < 216; i++) {
    Q x{i / 36, i / 6 % 6, i % 6, v[i] - 48}, y;
    for (int j : K)
      y[j] = r.t[j][x[r.p[j]]];
    int w = Local::idx(y[0], y[1], y[2]);
    assert(z[w] == 6);
    z[w] = y[3];
  }
  for (int i = 0; i < 216; i++)
    assert(z[i] < 6 &&
           sig[z[i]] == z[Local::idx(sig[i / 36], sig[i / 6 % 6], sig[i % 6])]);
  return z;
}
void report() {
  cout << "seen " << counter << " subgroups " << subgroups << " cases " << cases
       << " expanded " << expanded << " trial " << tested << " visits "
       << Local::fast.nodes << " pass";
  for (auto z : pass)
    cout << " " << z;
  cout << " full " << completed << " controls " << control << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
void verify(const H &z) {
  using Local::fast;
  cases++;
  bool test = (cases <= 10 || cases % 100003 == 0);
  string s;
  if (test) {
    control++;
    for (auto b : z)
      s += char(48 + b);
    auto &f = VerifyHoles::fam;
    f.load(f.rotate(s));
  }
  for (int i : J) {
    tested++;
    fast.setup(z, i);
    if (test) {
      fast.check();
      auto &f = VerifyHoles::fam;
      for (int k = 0; k < 1296; k++) {
        bool v = !f.banned[i * 1296 + k];
        assert(v ==
               bool(fast.st[0].a[Local::row[k].v[0]] & Local::row[k].bit[0]));
      }
    }
    bool seen = fast.visit();
    if (test) {
      VerifyHoles::matrix.setup(VerifyHoles::fam, 0, i);
      assert(seen == VerifyHoles::matrix.dfs());
    }
    if (!seen)
      return;
    pass[i]++;
    fast.verify();
  }
  if (!test)
    for (auto b : z)
      s += char(48 + b);
  completed++;
  if (VerifyHoles::solve(VerifyHoles::fam.rotate(s), 0, hitfile)) {
    report();
    cout << "FOUND " << s << endl;
    exit(0);
  }
}
void scan(const H &base, const vector<Step> &group) {
  // Index triples of commuting permutations by a mixed-radix integer.
  int marked[48 * 48 * 48];
  fill(marked, marked + m * m * m, 0);
  for (int v = 0; v < m * m * m; v++)
    if (!marked[v]) {
      int c[4] = {0, M[v / (m * m)], M[v / m % m], M[v % m]};
      int n = 0;
      for (auto &t : group) {
        int back = rid[mult[c[t.rot[0]]][t.z[0]]];
        int w = 0;
        for (int i = 1; i <= 3; i++) {
          int u = mult[c[t.rot[i]]][t.z[i]];
          int a = indexM[mult[back][u]];
          assert(a >= 0);
          w = w * m + a;
        }
        assert(w >= v);
        if (!marked[w]) {
          n++;
          marked[w] = v + 1;
        }
        assert(marked[w] == v + 1);
      }
      assert(marked[v] && n && 4 * normsize * n % group.size() == 0);
      expanded += 4 * normsize * n / group.size();
      if (countOnly) {
        cases++;
        continue;
      }
      H z;
      for (int a : J)
        for (int b : J) {
          int j = 36 * a + 6 * b;
          int i = 36 * a + 6 * inv[c[1]][b];
          for (int h : J)
            z[j + h] = perm[c[3]][base[i + inv[c[2]][h]]];
        }
      verify(z);
    }
}
// An order-p letter action is conjugated to the same fixed permutation
// on all four positions. Quotient by the symmetries of that action and
// the prescribed cyclic ordering of the five columns.
void process(const string &v, const vector<Perm> &aut) {
  set<Key> todo;
  for (auto b : aut) {
    if (b.classify() != which)
      continue;
    auto k = id(b);
    if (todo.count(k))
      continue;
    subgroups++;
    auto ki = id(invert(b));
    Perm r;
    r.p = K;
    for (int i : K) {
      bool ok = false;
      for (auto &x : perm)
        if (times(x, b.t[i]) == times(sig, x)) {
          r.t[i] = x;
          ok = true;
          break;
        }
      assert(ok);
    }
    vector<Perm> stabilizer;
    for (auto &g : aut) {
      auto c = prod(prod(g, b), invert(g));
      auto u = id(c);
      todo.insert(u);
      todo.insert(id(invert(c)));
      if (u == k || u == ki)
        stabilizer.push_back(prod(prod(r, g), invert(r)));
    }
    Q p = K;
    do {
      vector<Step> keep;
      bool ok = true;
      for (auto &s : stabilizer) {
        int t = 0;
        for (int i : K)
          if (s.p[p[i]] == 0)
            t = i + 1;
        assert(t);
        Q a;
        Step w;
        for (int i : K) {
          int u = w.rot[i] = ((i + 1) * t) % 5 - 1;
          a[i] = s.p[p[u]];
          w.z[i] = look(s.t[p[u]]);
        }
        if (a < p) {
          ok = false;
          break;
        }
        if (a == p)
          keep.push_back(w);
      }
      if (!ok)
        continue;
      int part = allOrbits++ % numshards;
      if (part != shard)
        continue;
      Perm x;
      x.p = p;
      for (int i : K)
        x.t[i] = r.t[p[i]];
      scan(transform(v, x), keep);
    } while (next_permutation(p.begin() + 1, p.end()));
  }
}
void run(int argc, char **argv) {
  assert(argc >= 7);
  prep();
  classes();
  Tester t;
  t.init();
  init(atoi(argv[1]));
  shard = atoi(argv[2]);
  numshards = atoi(argv[3]);
  countOnly = atoi(argv[4]);
  assert(shard >= 0 && shard < numshards);
  hitfile = argv[5];
  string s(216, '0');
  for (int k = 6; k < argc; k++) {
    ifstream f(argv[k], ios::binary);
    assert(f);
    while (f.read(&s[0], 216)) {
      t.one(s);
      if (t.counts[which]) {
        process(s, t.autos);
        counter++;
        if (counter % (order == 2 ? 10 : 100) == 0)
          report();
      }
    }
    assert(f.eof() && !f.gcount());
  }
  report();
  cout << "expected " << stat[which] << " generator orbits " << allOrbits
       << endl;
  assert(total == 264248 && stat[4] == 788448);
  if (numshards == 1)
    assert(stat[which] == expanded);
  assert(which || stat[0] == 118286548992LL);
  assert(which != 1 || stat[1] == 221604336LL);
  assert(stat[2] == 86832);
}
} // namespace Frame
int main(int argc, char **argv) { Frame::run(argc, argv); }
