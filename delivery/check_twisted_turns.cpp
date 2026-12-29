#ifdef NDEBUG
#error Keep assertions enabled.
#endif
// Four-column slices and a Latin cube with a rotation in three axes
// and a single three-cycle on the six symbols of the fourth.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
namespace Tri {
using U = uint64_t;
using LL = long long;
using Word = array<int, 3>;
using P = array<int, 6>;
const P J{0, 1, 2, 3, 4, 5};
int code(Word x) { return 36 * x[0] + 6 * x[1] + x[2]; }
Word rot(Word x) { return {x[1], x[2], x[0]}; }
struct Bits {
  U a, b;
  bool meet(Bits x) const { return (a & x.a) || (b & x.b); }
  Bits operator|(Bits x) const { return {a | x.a, b | x.b}; }
  Bits operator^(Bits x) const { return {a ^ x.a, b ^ x.b}; }
  int pop() const { return __builtin_popcountll(a) + __builtin_popcountll(b); }
  bool operator<(Bits x) const { return a != x.a ? a < x.a : b < x.b; }
  bool operator==(Bits x) const { return a == x.a && b == x.b; }
};
Bits bit(int i) {
  return i < 64 ? Bits{U(1) << i, 0} : Bits{0, U(1) << (i - 64)};
}
U mark(int k) { return U(1) << k; }
const U board = (1ULL << 36) - 1;
vector<Word> tr;
P ax;
int tid[216];
vector<U> uses;
vector<int> cells[36];
vector<P> per;
U signs[720];
vector<Bits> six, seven[720];
vector<Bits> *out;
LL nodes;
void dfs(U a, Bits x) {
  nodes++;
  if (!a) {
    out->push_back(x);
    return;
  }
  int k = __builtin_ctzll(a);
  for (int i : cells[k])
    if (!(uses[i] & ~a))
      dfs(a ^ uses[i], x | bit(i));
}
void build() {
  for (int i : J)
    for (int j : J)
      for (int k : J) {
        Word a{i, j, k}, b = rot(a), c = rot(b);
        if (a > b || a > c)
          continue;
        int m = tr.size();
        tr.push_back(a);
        U u = 0;
        for (auto v : {a, b, c}) {
          tid[code(v)] = m;
          u |= mark(6 * v[0] + v[1]);
        }
        uses.push_back(u);
        for (U v = u; v; v &= v - 1)
          cells[__builtin_ctzll(v)].push_back(m);
      }
  assert(tr.size() == 76);
  out = &six;
  dfs(board, {});
  cout << "six " << six.size() << " nodes " << nodes << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  P p = J;
  LL tot = 0;
  map<int, int> hist;
  do {
    int k = per.size();
    per.push_back(p);
    U z = 0;
    for (int i : J)
      z |= mark(6 * i + p[i]);
    signs[k] = z;
    out = &seven[k];
    dfs(board ^ z, {});
    hist[seven[k].size()]++;
    tot += seven[k].size();
  } while (next_permutation(p.begin(), p.end()));
  cout << "seven " << tot << " nodes " << nodes << " hist";
  for (auto e : hist)
    cout << " " << e.first << "/" << e.second;
  cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}

const Bits full{~U(0), 4095};
template <typename F> void each(Bits p, F f) {
  for (U a = p.a; a; a &= a - 1)
    f(__builtin_ctzll(a));
  for (U a = p.b; a; a &= a - 1)
    f(__builtin_ctzll(a) + 64);
}
int first(Bits p) {
  if (p.a)
    return __builtin_ctzll(p.a);
  return __builtin_ctzll(p.b) + 64;
}
vector<Bits> iso(Bits q) {
  vector<Bits> a;
  for (auto p : per) {
    Bits x{};
    each(q, [&](int j) {
      auto v = tr[j];
      for (int &t : v)
        t = p[t];
      x = x | bit(tid[code(v)]);
    });
    a.push_back(x);
  }
  return a;
}
vector<Bits> reps6;
void classes() {
  set<Bits> t;
  for (auto x : six)
    if (!t.count(x)) {
      auto v = iso(x);
      t.insert(v.begin(), v.end());
      reps6.push_back(x);
    }
  cout << "representatives " << reps6.size() << " size " << t.size() << endl;
}

string write6(Bits p) {
  string z(36, '6');
  each(p, [&](int i) {
    if (i >= 76)
      return;
    auto x = tr[i];
    for (int k = 0; k < 3; k++) {
      z[6 * x[0] + x[1]] = char('0' + x[2]);
      x = rot(x);
    }
  });
  return z;
}
ofstream fout;
const Bits big{~U(0), (U(1) << 48) - 1};
Bits loops{};
Bits sub(Bits x, Bits y) { return {x.a & ~y.a, x.b & ~y.b}; }
Bits cut(Bits x, Bits y) { return {x.a & y.a, x.b & y.b}; }
Bits avoid[112][3];
int arc[112][3];
void init() {
  for (int a : J)
    for (int b : J)
      tr.push_back({a, b, 6});
  for (int i = 0; i < 112; i++) {
    Word x = tr[i];
    if (rot(x) == x) {
      loops = loops | bit(i);
      continue;
    }
    for (int k = 0; k < 3; k++)
      arc[i][k] = 7 * x[k] + x[(k + 1) % 3];
  }
  for (int i = 0; i < 112; i++)
    for (int j = 0; j < 112; j++)
      for (int u = 0; u < 3; u++)
        for (int v = 0; v < 3; v++)
          if (arc[i][u] == arc[j][v] || i == j) {
            int h = (3 + v - u) % 3;
            avoid[i][h] = avoid[i][h] | bit(j);
          }
}
int sel[112];
LL tries, found, hits;
bool onCube;
Bits src[4];
namespace CubeOutput {
struct K {
  array<Bits, 3> R;
  string M;
  bool operator<(const K &u) const { return R != u.R ? R < u.R : M < u.M; }
};
Bits moveB(Bits t, const P &p, int d = 0) {
  Bits u{};
  each(t, [&](int k) {
    auto v = tr[k];
    if (d)
      swap(v[1], v[2]);
    for (auto &z : v)
      z = p[z];
    u = u | bit(tid[code(v)]);
  });
  return u;
}
set<K> cubes;
int labeled;
void emitrow() {
  vector<Word> v;
  each(full ^ (src[0] | src[1] | src[2]), [&](int j) {
    auto q = tr[j];
    for (int i = 0; i < sel[j]; i++)
      q = rot(q);
    v.push_back(q);
  });
  assert(v.size() == 36);
  K b{};
  bool fresh = true;
  set<K> orbs;
  for (auto &p : per)
    for (int d = 0; d < 2; d++) {
      K r{};
      for (int i = 0; i < 3; i++)
        r.R[i] = moveB(src[i], p, d);
      sort(r.R.begin(), r.R.end());
      for (int k = 0; k < 3; k++) {
        r.M = string(36, '6');
        for (Word h : v) {
          if (d)
            swap(h[1], h[2]);
          int z = 6 * p[h[k]] + p[h[(k + 1) % 3]];
          assert(r.M[z] == '6');
          r.M[z] = '0' + p[h[(k + 2) % 3]];
        }
        orbs.insert(r);
        if (fresh || r < b)
          b = r, fresh = false;
      }
    }
  if (cubes.insert(b).second) {
    for (auto x : b.R)
      fout << write6(x) << " ";
    fout << b.M << "\n";
    labeled += orbs.size();
  }
}
} // namespace CubeOutput
void emitrow() {
  for (auto t : src)
    fout << write6(t) << " ";
  string z(36, '6');
  int n = 0;
  each(sub(big, src[0] | src[1] | src[2] | src[3]), [&](int j) {
    auto q = tr[j];
    for (int u = 0; u < sel[j]; u++)
      q = rot(q);
    if (j < 76) {
      int m = 6 * q[0] + q[1];
      assert(z[m] == '6');
      z[m] = '0' + q[2];
      n++;
    }
  });
  assert(n == 30);
  fout << z << "\n";
}
void orient(Bits w, Bits a, Bits b, Bits c) {
  nodes++;
  if (!w.a && !w.b) {
    found++;
    if (onCube)
      CubeOutput::emitrow();
    else
      emitrow();
    return;
  }
  if (!((a | b | c) == w))
    return;
  Bits s = cut(a, b) | cut(a, c) | cut(b, c);
  int i;
  if (s == w) {
    s = cut(a, cut(b, c));
    i = first(s == w ? w : w ^ s);
  } else
    i = first(w ^ s);
  Bits e = bit(i);
  w = w ^ e;
  auto z = avoid[i];
  if (a.meet(e)) {
    sel[i] = 0;
    orient(w, sub(a, z[0]), sub(b, z[1]), sub(c, z[2]));
  }
  if (b.meet(e)) {
    sel[i] = 1;
    orient(w, sub(a, z[2]), sub(b, z[0]), sub(c, z[1]));
  }
  if (c.meet(e)) {
    sel[i] = 2;
    orient(w, sub(a, z[1]), sub(b, z[2]), sub(c, z[0]));
  }
}
void test(Bits w) {
  if (w.meet(loops))
    return;
  tries++;
  int i = first(w);
  auto z = avoid[i];
  sel[i] = 0;
  LL k = found;
  orient(w ^ bit(i), sub(w, z[0]), sub(w, z[1]), sub(w, z[2]));
  if (found > k)
    hits++;
}

void generateCubes() {
  using namespace CubeOutput;
  for (int t = 0; t < 9; t++) {
    auto R = src[0] = reps6[t];
    vector<Bits> opts;
    tries = found = hits = nodes = 0;
    onCube = true;
    for (auto r : six)
      if (!r.meet(R))
        opts.push_back(r);
    for (auto r : opts)
      for (auto s : opts)
        if (r < s && !r.meet(s)) {
          src[1] = r;
          src[2] = s;
          test(full ^ (r | s | R));
        }
    cout << "cube " << t << " opts " << opts.size() << " tries " << tries
         << " hits " << hits << " found " << found << " nodes " << nodes
         << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  cout << "unique " << cubes.size() << " labeled " << labeled
       << " fixed Y order " << labeled * 6 << endl;
}
void generateSlices() {
  for (int t = 0; t < 9; t++) {
    auto R = src[0] = reps6[t];
    vector<Bits> opts;
    onCube = false;
    for (int k = 0; k < 720; k++)
      for (auto a : seven[k])
        if (!a.meet(R)) {
          a.b |= signs[k] << 12;
          opts.push_back(a);
        }
    tries = found = hits = nodes = 0;
    int n = opts.size(), words = (n + 63) / 64;
    vector<U> adj(n * words);
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        if (!opts[i].meet(opts[j]))
          adj[i * words + (j >> 6)] |= mark(j % 64);
    LL c = 0;
    for (int i = 0; i < n; i++) {
      auto x = src[1] = opts[i];
      for (int l = i >> 6; l < words; l++)
        for (U m = adj[i * words + l]; m; m &= m - 1) {
          int j = 64 * l + __builtin_ctzll(m);
          auto y = src[2] = opts[j];
          Bits remaining = big ^ (R | x | y);
          for (int h = l; h < words; h++)
            for (U w = adj[i * words + h] & adj[j * words + h]; w; w &= w - 1) {
              int k = 64 * h + __builtin_ctzll(w);
              auto z = src[3] = opts[k];
              c++;
              test(remaining ^ z);
            }
        }
    }
    fout.flush();
    cout << "face " << t << " opts " << opts.size() << " triples " << c
         << " tries " << tries << " hits " << hits << " found " << found
         << " nodes " << nodes << " time " << double(clock()) / CLOCKS_PER_SEC
         << endl;
  }
}
using Row = array<Bits, 3>;
using V = array<int, 3>;
static const V I{0, 1, 2};
struct Group {
  int p[112], d[112];
  Bits apply(Bits a) const {
    Bits b{};
    each(a, [&](int i) { b = b | bit(p[i]); });
    return b;
  }
  Row move(Row z, int s) const {
    Row ans{};
    for (int k : I)
      each(z[k], [&](int i) {
        Bits &u = ans[(k + s + d[i]) % 3];
        u = u | bit(p[i]);
      });
    return ans;
  }
};
Group shift[720];
int invv[720], idx[343];
int pos(Word a) { return 49 * a[0] + 7 * a[1] + a[2]; }
void setup() {
  fill(idx, idx + 343, -1);
  for (int j = 0; j < 112; j++) {
    Word a = tr[j];
    for (int i = 2; i >= 0; i--) {
      Word z = a;
      for (int k = 0; k < i; k++)
        z = rot(z);
      idx[pos(z)] = 3 * j + i;
    }
  }
  for (int k = 0; k < 720; k++) {
    auto &g = shift[k];
    auto p = per[k];
    P q = J;
    for (int i : J)
      q[p[i]] = i;
    invv[k] = find(per.begin(), per.end(), q) - per.begin();
    assert(invv[k] < 720);
    for (int j = 0; j < 112; j++) {
      Word a = tr[j];
      for (int &v : a)
        if (v != 6)
          v = p[v];
      int r = idx[pos(a)];
      assert(r >= 0);
      g.p[j] = r / 3;
      g.d[j] = r % 3;
    }
  }
}
struct Color {
  Row fixed, mobile;
  Color move(int k, int d = 0, V p = I) const {
    const auto &g = shift[k];
    Color u;
    for (int j : I)
      u.fixed[j] = g.apply(fixed[p[j]]);
    u.mobile = g.move(mobile, d);
    return u;
  }
  bool meet(const Color &v) const {
    for (int j : I)
      if (fixed[j].meet(v.fixed[j]))
        return true;
    for (int j : I)
      if (mobile[j].meet(v.mobile[j]))
        return true;
    return false;
  }
};
Bits join(const Row &z) { return z[0] | z[1] | z[2]; }
Row decode(string s, bool gap) {
  assert(s.size() == 36);
  U used[3] = {};
  Row t{};
  auto put = [&](Word a) {
    int r = idx[pos(a)];
    assert(r >= 0);
    for (int j : I) {
      U v = mark(7 * a[j] + a[(j + 1) % 3]);
      assert(!(used[j] & v));
      used[j] |= v;
    }
    t[r % 3] = t[r % 3] | bit(r / 3);
  };
  for (int i : J)
    for (int j : J) {
      int v = s[i * 6 + j] - '0';
      assert(0 <= v && v <= (gap ? 5 : 6));
      if (v < 6)
        put({i, j, v});
    }
  for (int k : I) {
    assert(__builtin_popcountll(used[k]) == (gap ? 36 : 30));
  }
  if (!gap) {
    for (int k : I)
      for (int i : J)
        for (int j : J)
          if (!(used[k] & mark(7 * i + j))) {
            Word z{};
            z[k] = i;
            z[(k + 1) % 3] = j;
            z[(k + 2) % 3] = 6;
            put(z);
          }
    for (auto m : used)
      assert(m == (mark(48) - 1));
  }
  return t;
}
Bits readfixed(string s, bool gap) {
  auto v = decode(s, gap);
  assert(v[1] == v[2] && cut(v[0], loops) == (v[0] ^ v[1]));
  return v[0];
}
Color read(istream &f, bool gap, Bits start) {
  Color c;
  string s;
  for (int i : I) {
    f >> s;
    assert(f);
    auto u = c.fixed[i] = readfixed(s, gap);
    assert(!start.meet(u));
    start = start | u;
  }
  f >> s;
  assert(f);
  c.mobile = decode(s, gap);
  auto w = join(c.mobile);
  assert(w.pop() == (gap ? 36 : 48) && !w.meet(loops) && !start.meet(w) &&
         ((w | start) == (gap ? full : big)));
  return c;
}
vector<Color> K, face[9];
vector<pair<int, int>>
    canon; // for each member of 'six', anchor and permutation
void load(string n1, string n2) {
  ifstream a(n1), b(n2);
  assert(a && b);
  while (a >> ws && !a.eof()) {
    auto r = read(a, true, Bits{});
    K.push_back(r);
  }
  assert(a.eof());
  string s;
  while (b >> s) {
    auto R = readfixed(s, true);
    int i = find(reps6.begin(), reps6.end(), R) - reps6.begin();
    assert(i < 9);
    auto u = read(b, false, R);
    face[i].push_back(u);
  }
  assert(b.eof());
  LL n = 0, m = 0;
  map<Bits, pair<int, int>> M;
  for (int i = 0; i < 9; i++)
    for (int k = 0; k < 720; k++)
      M.emplace(shift[k].apply(reps6[i]), make_pair(i, k));
  for (auto r : six) {
    auto t = M.at(r);
    canon.push_back(t);
    n += face[t.first].size();
  }
  for (auto &v : face)
    m += v.size();
  cout << "verified cubes " << K.size() << " normalized slices " << m << " all "
       << n << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}

vector<Color> choices[2880];
LL testc, fitR, fitM;
void filter(int s, const Color &H) {
  auto &v = choices[s];
  v.clear();
  auto t = canon[s];
  int i = t.first, k = t.second;
  Color A = H.move(invv[k]);
  assert(A.move(k).fixed == H.fixed && A.move(k).mobile == H.mobile);
  auto &r = A.fixed;
  auto &m = A.mobile;
  for (auto &u : face[i]) {
    testc++;
    auto &f = u.fixed;
    unsigned ok1 = !f[0].meet(r[0]) | ((!f[1].meet(r[0])) << 1) |
                   ((!f[2].meet(r[0])) << 2);
    if (!ok1)
      continue;
    unsigned ok2 = !f[0].meet(r[1]) | ((!f[1].meet(r[1])) << 1) |
                   ((!f[2].meet(r[1])) << 2);
    if (!ok2)
      continue;
    unsigned ok3 = !f[0].meet(r[2]) | ((!f[1].meet(r[2])) << 1) |
                   ((!f[2].meet(r[2])) << 2);
    if (!ok3)
      continue;
    auto &l = u.mobile;
    for (unsigned a = ok1; a; a &= a - 1)
      for (unsigned b = ok2 & ~(a & -a); b; b &= b - 1) {
        unsigned c = 7 ^ (a & -a) ^ (b & -b);
        if (!(ok3 & c))
          continue;
        fitR++;
        for (int d : I)
          if (!l[0].meet(m[d]) && !l[1].meet(m[(d + 1) % 3]) &&
              !l[2].meet(m[(d + 2) % 3])) {
            auto C = u.move(
                k, d, {__builtin_ctz(a), __builtin_ctz(b), __builtin_ctz(c)});
            assert(!C.meet(H));
            v.push_back(C);
            fitM++;
          }
      }
  }
}
int ns;
void search(int b, int e) {
  LL totalpairs = 0, tuples = 0;
  for (int h = b; h < e && h < int(K.size()); h++) {
    ns = six.size();
    testc = fitR = fitM = 0;
    int n = 0;
    LL chk = 0, pairs = 0, tri = 0;
    for (int i = 0; i < ns; i++) {
      filter(i, K[h]);
      n += !choices[i].empty();
    }
    cout << "K " << h << " tests " << testc << " align " << fitR << " faces "
         << fitM << " anchors " << n << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    for (int i = 0; i < ns; i++)
      if (!choices[i].empty())
        for (int j = i + 1; j < ns; j++)
          if (!choices[j].empty() && !six[i].meet(six[j])) {
            chk += choices[i].size() * choices[j].size();
            for (auto &u : choices[i])
              for (auto &v : choices[j])
                if (!u.meet(v)) {
                  pairs++;
                  for (int k = j + 1; k < ns; k++)
                    if (!choices[k].empty() && !six[k].meet(six[i] | six[j]))
                      for (auto &w : choices[k])
                        if (!u.meet(w) && !v.meet(w))
                          tri++;
                }
          }
    totalpairs += pairs;
    tuples += tri;
    cout << "K " << h << " check " << chk << " pairs " << pairs << " triples "
         << tri << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  cout << "pairs " << totalpairs << " triples " << tuples << endl;
  assert(tuples == 0);
}

void run(string prefix) {
  build();
  classes();
  init();
  setup();
  auto c = prefix + "cubes.dat", s = prefix + "slices.dat";
  fout.open(c);
  assert(fout);
  generateCubes();
  fout.close();
  assert(fout);
  fout.open(s);
  assert(fout);
  generateSlices();
  fout.close();
  assert(fout);
  load(c, s);
  search(0, K.size());
}
} // namespace Tri
int main(int argc, char **argv) {
  assert(argc == 2);
  Tri::run(argv[1]);
}
