#include "cyclic_cut.h"
#define main cover_entry_cli
#include "cover.cpp"
#undef main
#include "cube_actions.h"
namespace Frame {
using namespace Auto;
using Local::H;
constexpr Q K{0, 1, 2, 3};
int mult[720][720], rid[720];
int shard, numshards;
bool countOnly;
string hitfile;
LL cases, expanded, subgroups, tested, control, completed;
LL pass[6];
LL allOrbits, counter;
struct Step {
  Q rot, z;
};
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
void init() {
  for (int i = 0; i < 720; i++) {
    rid[i] = look(inv[i]);
    for (int j = 0; j < 720; j++)
      mult[i][j] = look(times(perm[i], perm[j]));
  }
  Local::init();
  VerifyHoles::fam.init(5, 6);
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
// The four slots in each hole are its four nonzero offsets, in
// increasing order. Reversal corresponds to negating the offsets.
constexpr Q reverse4{3, 2, 1, 0};
int invol[76], place[720], tag[720];
LL raw[4], checked[4], localOk[4];

void initRef() {
  int t = 0;
  for (int i = 0; i < 720; i++) {
    place[i] = -1;
    if (rid[i] != i)
      continue;
    invol[t] = i;
    place[i] = t++;
    int h = 0;
    for (int j : J)
      h += perm[i][j] != j;
    tag[i] = h / 2;
  }
  assert(t == 76);
}
H readBase(const string &v, const Perm &r) {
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
    assert(z[i] < 6 && i / 36 == z[Local::idx(z[i], i % 6, i / 6 % 6)]);
  return z;
}
// After simultaneous symbol renaming and choice of the first offset,
// b and the involution z specify the frame. Right multiplication by
// the stabilizer requires renormalization by the permutation back.
void mirror(const H &base, const vector<Step> &group) {
  const int size = 720 * 76;
  int marked[size];
  fill(marked, marked + size, 0);
  for (int v = 0; v < size; v++)
    if (!marked[v]) {
      int b = v / 76, z = invol[v % 76], k = tag[z];
      int c[4] = {0, b, mult[z][b], z};
      int n = 0;
      for (auto &t : group) {
        int a = mult[c[t.rot[0]]][t.z[0]];
        int back = rid[a];
        int d = mult[back][mult[c[t.rot[1]]][t.z[1]]];
        int e = mult[back][mult[z][a]];
        int w = 76 * d + place[e];
        assert(w >= v && place[e] >= 0);
        if (!marked[w]) {
          n++;
          marked[w] = v + 1;
        }
        assert(marked[w] == v + 1);
      }
      assert(marked[v] && n && (2880 * n) % group.size() == 0);
      LL w = (2880 * n) / group.size();
      expanded += w;
      raw[k] += w;
      checked[k]++;
      if (countOnly) {
        cases++;
        continue;
      }
      H h;
      for (int i : J)
        for (int j : J) {
          int p1 = 36 * i + 6 * j, p2 = 36 * i + 6 * inv[b][j];
          for (int j2 : J)
            h[p1 + j2] = perm[z][base[p2 + inv[c[2]][j2]]];
        }
      if (cases % 100003 == 0) {
        for (int i = 0; i < 216; i++) {
          int a = Local::idx(perm[z][h[i]], perm[z][i % 6], perm[z][i / 6 % 6]);
          assert(h[a] == perm[z][i / 36]);
        }
      }
      LL old = pass[0];
      verify(h);
      localOk[k] += pass[0] - old;
    }
}
using Code = array<int, 8>;
Code mark(const Perm &b) {
  Code v;
  for (int i : K) {
    v[i] = b.p[i];
    v[4 + i] = look(b.t[i]);
  }
  return v;
}
// First take involutions over a double transposition up to conjugacy.
// Then r puts the involution in the form of a pure reversal.
void process(const string &v, const vector<Perm> &aut) {
  set<Code> todo;
  for (auto b : aut) {
    if (b.classify() != 3)
      continue;
    auto k = mark(b);
    if (todo.count(k))
      continue;
    subgroups++;
    assert(mark(invert(b)) == k);
    Perm r;
    r.p[0] = 0;
    r.p[3] = b.p[0];
    r.p[1] = 1 + (r.p[3] == 1);
    r.p[2] = b.p[r.p[1]];
    r.t[0] = r.t[1] = J;
    r.t[3] = b.t[0];
    r.t[2] = b.t[r.p[1]];
    vector<Perm> stabilizer;
    for (auto &g : aut) {
      auto c = prod(prod(g, b), invert(g));
      auto u = mark(c);
      todo.insert(u);
      if (u == k) {
        auto s = prod(prod(r, g), invert(r));
        stabilizer.push_back(s);
        for (int i : K) {
          assert(s.p[3 - i] == 3 - s.p[i]);
          assert(s.t[3 - i] == s.t[i]);
        }
      }
    }
    for (Q p : {Q{0, 1, 2, 3}, Q{0, 2, 1, 3}}) {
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
      for (int i : K) {
        x.p[i] = r.p[p[i]];
        x.t[i] = r.t[p[i]];
      }
      mirror(readBase(v, x), keep);
    }
  }
}
void run(int argc, char **argv) {
  assert(argc >= 6);
  prep();
  classes();
  Tester t;
  t.init();
  init();
  initRef();
  shard = atoi(argv[1]);
  numshards = atoi(argv[2]);
  countOnly = atoi(argv[3]);
  assert(shard >= 0 && shard < numshards);
  hitfile = argv[4];
  string s(216, '0');
  for (int k = 5; k < argc; k++) {
    ifstream f(argv[k], ios::binary);
    assert(f);
    while (f.read(&s[0], 216)) {
      t.one(s);
      if (t.counts[3]) {
        process(s, t.autos);
        counter++;
        if (counter % 200 == 0)
          report();
      }
    }
    assert(f.eof() && !f.gcount());
  }
  report();
  cout << "expected " << 76 * stat[3] << " generator orbits " << allOrbits
       << endl;
  assert(total == 264248 && stat[4] == 788448 && stat[3] == 62408747520LL);
  if (numshards == 1)
    assert(76 * stat[3] == expanded);
  for (int k = 0; k < 4; k++)
    cout << "type " << k << " reps " << checked[k] << " expanded " << raw[k]
         << " pass " << localOk[k] << endl;
}
} // namespace Frame
int main(int argc, char **argv) { Frame::run(argc, argv); }
