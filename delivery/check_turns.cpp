#ifdef NDEBUG
#error Assertions are required.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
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

namespace Local {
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
struct Cover {
  vector<Bits> words;
  vector<int> gaps;
  vector<int> pos[76];
  LL nodes[10] = {}, hits = 0;
  int stack[8];
  void add(Bits p, int f) {
    each(p, [&](int j) { pos[j].push_back(words.size()); });
    words.push_back(p);
    gaps.push_back(f);
  }
  void report() {
    cout << " options " << words.size() << " steps";
    for (int i = 0; i < 7; i++)
      cout << " " << nodes[i];
    cout << " hits " << hits << " time " << double(clock()) / CLOCKS_PER_SEC
         << endl;
  }
  void dfs(Bits used, int d) {
    nodes[d]++;
    if (d == 6) {
      assert(used == full);
      hits++;
      return;
    }
    int k = first(full ^ used);
    for (int i : pos[k])
      if (!words[i].meet(used)) {
        stack[d] = i;
        dfs(used | words[i], d + 1);
      }
  }
};

string write6(Bits p) {
  string z(36, '6');
  each(p, [&](int i) {
    auto x = tr[i];
    for (int k = 0; k < 3; k++) {
      z[6 * x[0] + x[1]] = char('0' + x[2]);
      x = rot(x);
    }
  });
  return z;
}
ofstream fout;
// Group the six small tables by the image of symbol 0 under their
// missing permutation. A partition uses one choice from each group.
struct Fast {
  struct Choice {
    Bits x;
    U missing;
  };
  vector<Choice> v[6];
  vector<U> link[6][6], live[6][6];
  int m[6], path[6];
  LL nodes[7] = {};
  Bits initial;
  void add(int k, Bits x) { v[per[k][0]].push_back({x, signs[k]}); }
  void run(Bits p) {
    initial = p;
    for (int i : J) {
      m[i] = (v[i].size() + 63) / 64;
      for (int d = 0; d <= i; d++)
        live[d][i].resize(m[i]);
      for (int a = 0; a < int(v[i].size()); a++)
        live[0][i][a / 64] |= mark(a % 64);
      for (int j = 0; j < i; j++) {
        auto &r = link[j][i];
        r.resize(v[j].size() * m[i]);
        for (int a = 0; a < int(v[j].size()); a++)
          for (int b = 0; b < int(v[i].size()); b++) {
            auto x = v[j][a], y = v[i][b];
            if (!(x.missing & y.missing) && !x.x.meet(y.x))
              r[a * m[i] + b / 64] |= mark(b % 64);
          }
      }
    }
    dfs(0);
  }
  void dfs(int d) {
    nodes[d]++;
    if (d == 6) {
      Bits z = initial;
      U e = 0;
      for (int i : J) {
        auto q = v[i][path[i]];
        z = z | q.x;
        e |= q.missing;
      }
      assert(z == full && e == board);
      if (fout.is_open()) {
        fout << write6(initial);
        for (int i : J)
          fout << " " << write6(v[i][path[i]].x);
        fout << "\n";
      }
      return;
    }
    for (int i = 0; i < m[d]; i++)
      for (U u = live[d][d][i]; u; u &= u - 1) {
        int a = path[d] = 64 * i + __builtin_ctzll(u);
        int j = d + 1;
        for (; j < 6; j++) {
          auto r = link[d][j].data() + a * m[j];
          U w = 0;
          for (int k = 0; k < m[j]; k++)
            w |= (live[d + 1][j][k] = live[d][j][k] & r[k]);
          if (!w)
            break;
        }
        if (j == 6)
          dfs(d + 1);
      }
  }
};
void generate() {
  LL ns = 0, nt = 0;
  for (int i = 0; i < int(reps6.size()); i++) {
    Bits p = reps6[i];
    Cover a;
    Fast b;
    for (auto x : six)
      if (!x.meet(p))
        a.add(x, -1);
    int cnt = 0;
    for (int k = 0; k < 720; k++)
      for (auto x : seven[k])
        if (!x.meet(p))
          b.add(k, x), cnt++;
    set<Bits> t;
    for (auto x : iso(p))
      t.insert(x);
    a.dfs(p, 1);
    b.run(p);
    cout << "class " << i << " size " << p.pop() << " copies " << t.size()
         << " covers " << a.hits << " 7 options " << cnt << " visits";
    for (auto x : b.nodes)
      cout << " " << x;
    cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
    ns += t.size() * a.hits;
    nt += t.size() * b.nodes[6];
  }
  cout << "six based " << ns << " options " << nt << endl;
}

} // namespace Local
using S = uint16_t;
using Record = array<S, 6>;
using Placed = array<S, 7>;
struct Hash {
  size_t operator()(Bits x) const {
    return x.a * 3215340547U + x.b + U(7881259) * (x.a >> 32);
  }
};
vector<Bits> B;
unordered_map<Bits, S, Hash> id;
Record slots;
vector<vector<int>> pieces;
vector<Record> partitions;
void disjoint(Bits used, int d) {
  if (d == 6) {
    assert(used == full);
    partitions.push_back(slots);
    return;
  }
  int v = first(full ^ used);
  for (int k : pieces[v])
    if (!used.meet(six[k])) {
      slots[d] = k;
      disjoint(used | six[k], d + 1);
    }
}
using PermLong = array<unsigned char, 76>;
vector<PermLong> action;
Bits turn(Bits x, const PermLong &f) {
  Bits y{};
  each(x, [&](int i) { y = y | bit(f[i]); });
  return y;
}
void identities() {
  B = six;
  pieces.resize(76);
  for (int i = 0; i < int(six.size()); i++)
    each(six[i], [&](int j) { pieces[j].push_back(i); });
  disjoint({}, 0);
  cout << "partitions " << partitions.size() << endl;
  for (auto &g : seven)
    for (auto p : g)
      B.push_back(p);
  assert(B.size() < 65536);
  for (int i = 0; i < int(B.size()); i++)
    id.emplace(B[i], i);
  assert(id.size() == B.size());
  assert(B.size() == 52128 && six.size() == 2880);
  for (P p : per) {
    PermLong g;
    for (int i = 0; i < 76; i++) {
      auto t = tr[i];
      for (int &a : t)
        a = p[a];
      g[i] = tid[code(t)];
    }
    action.push_back(g);
  }
}
S read(string s) {
  Bits p{};
  assert(s.size() == 36);
  for (int i : J)
    for (int j : J) {
      int c = s[6 * i + j] - '0';
      assert(c >= 0 && c < 7);
      if (c < 6)
        p = p | bit(tid[36 * i + 6 * j + c]);
    }
  return id.at(p);
}
vector<Placed> lines, roots;
vector<vector<int>> owner;
vector<S> repr;
void expand(const char *path) {
  ifstream in(path);
  assert(in);
  map<S, vector<int>> by;
  string s;
  while (in >> s) {
    Placed t;
    t[0] = read(s);
    assert(t[0] < six.size());
    Bits used = B[t[0]];
    for (int i : J) {
      in >> s;
      int h = t[i + 1] = read(s);
      assert(h >= int(six.size()) && !used.meet(B[h]));
      used = used | B[h];
    }
    assert(used == full);
    by[t[0]].push_back(roots.size());
    roots.push_back(t);
  }
  vector<array<bool, 1>> seen(six.size());
  owner.resize(B.size());
  for (auto &kv : by) {
    int a = kv.first;
    for (auto &p : action) {
      S b = id.at(turn(B[a], p));
      if (seen[b][0])
        continue;
      seen[b][0] = 1;
      for (int h : kv.second) {
        Placed f;
        f[0] = b;
        for (int i : J) {
          int x = f[i + 1] = id.at(turn(B[roots[h][i + 1]], p));
          owner[x].push_back(lines.size());
        }
        lines.push_back(f);
        repr.push_back(h);
      }
    }
  }
  int mx = 0, n = 0;
  for (auto &r : owner) {
    mx = max(mx, int(r.size()));
    n += !r.empty();
  }
  assert(roots.size() == 4148 && lines.size() == 1182960);
  cout << "reps " << roots.size() << " lines " << lines.size() << " max " << mx
       << " active " << n << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}

int mul[720][720], inv[720];
int pose(P p) {
  auto i = lower_bound(per.begin(), per.end(), p);
  assert(i != per.end() && *i == p);
  return i - per.begin();
}
const Word W{0, 1, 2};
using Pair = array<int, 2>;
struct Frame {
  Pair p;
  int size, t;
};
vector<Frame> frames;
Pair change(Word d, Word p, int l) {
  Word t;
  for (int i : W)
    t[i] = d[p[i]];
  int r = mul[inv[t[0]]][inv[l]];
  return {mul[mul[l][t[1]]][r], mul[mul[l][t[2]]][r]};
}
int ticket(Pair p) { return p[0] * 720 + p[1]; }
LL area;
void makeframes() {
  for (int i = 0; i < 720; i++)
    for (int j = 0; j < 720; j++) {
      P z;
      for (int h : J)
        z[h] = per[i][per[j][h]];
      mul[i][j] = pose(z);
      if (mul[i][j] == 0)
        inv[i] = j;
    }
  vector<char> seen(720 * 720);
  int cnt = 0;
  for (int i = 0; i < 720; i++)
    for (int j = 0; j < 720; j++)
      if (!seen[720 * i + j]) {
        Word d{0, i, j};
        int a = 0, b = 0;
        for (int l = 0; l < 720; l++)
          for (int r : {0, 1}) {
            Word x = d;
            if (r)
              for (int &h : x)
                h = inv[h];
            Word p = W;
            do {
              int k = ticket(change(x, p, l));
              if (!seen[k])
                a++, seen[k] = 1;
              if (!r && k == 720 * i + j)
                b++;
            } while (next_permutation(p.begin(), p.end()));
          }
        assert(a * b == 4320 || a * b == 8640);
        cnt += a;
        frames.push_back({{i, j}, a, b});
      }
  cout << "frames " << frames.size() << " counted " << cnt << endl;
  assert(cnt == 518400);
}
int f0[720], last[720], kind[55000];
vector<vector<int>> groups;
vector<vector<S>> cons;
LL freq[1200];
void prep() {
  int n = six.size();
  for (int i = 0; i < 720; i++) {
    f0[i] = n;
    for (auto x : seven[i]) {
      assert(B[n] == x);
      kind[n++] = i;
    }
    last[i] = n;
  }
  groups.resize(six.size());
  cons.resize(B.size());
  for (int i = 0; i < int(lines.size()); i++)
    groups[lines[i][0]].push_back(i);
  for (auto &l : lines)
    for (int i : J)
      freq[owner[l[i + 1]].size()]++;
}
// A rotated triple, or a directed missing edge, forbids the entire
// cyclic orbit it meets in the coordinates of the first slice.
struct Collision {
  Bits tris;
  U cut;
};
Collision ban(Bits x, U p, const array<P, 3> &d) {
  Bits z{};
  each(x, [&](int i) {
    Word v = tr[i];
    for (int j : W) {
      Word w;
      for (int k : W)
        w[k] = d[k][v[k]];
      z = z | bit(tid[code(w)]);
      v = rot(v);
    }
  });
  U q = 0;
  for (U a = p; a; a &= a - 1) {
    int k = __builtin_ctzll(a);
    for (int j : W)
      q |= mark(6 * d[j][k / 6] + d[(j + 1) % 3][k % 6]);
  }
  return {z, q};
}
vector<vector<int>> compatible;
vector<int> chosen;

// A second line must contain neighbors of both pivot entries of the first.
int head[55000];
struct Entry {
  int li, next;
};
int tag[1300000];
vector<vector<S>> ext;
Collision before[55000], after[55000];
ofstream pairsout;
int frame_id;
LL tests12, passed12, matched12, hcount;
inline int digit(S a, const Placed &u) {
  auto &x = before[a];
  int v = 0;
  for (int j : J) {
    auto &y = after[u[j + 1]];
    v |= int(!x.tris.meet(y.tris) && !(x.cut & y.cut)) << j;
  }
  return v;
}
int witness[3];
int fulllines = 0;
LL search12;
bool feasible(int i, int j, int, int) {
  tests12++;
  const auto &u = lines[i], &v = lines[j];
  int m[6], seen = 0;
  for (int k : J) {
    int a = m[k] = digit(u[k + 1], v);
    if (!a)
      return false;
    seen |= a;
  }
  passed12++;
  if (seen != 63)
    return false;
  U can = 1;
  const U mask[] = {0x5555555555555555ULL, 0x3333333333333333ULL,
                    0x0f0f0f0f0f0f0f0fULL, 0x00ff00ff00ff00ffULL,
                    0x0000ffff0000ffffULL, 0x00000000ffffffffULL};
  for (int v : m) {
    U w = 0;
    for (int p = v; p; p &= p - 1) {
      int h = p & -p;
      w |= (can & mask[__builtin_ctz(p)]) << h;
    }
    can = w;
    if (!can)
      return false;
  }
  if (!matched12)
    witness[0] = i, witness[1] = j;
  if (pairsout.is_open())
    pairsout << frame_id << ' ' << i << ' ' << j << '\n';
  matched12++;
  return true;
}
void assess(int f) {
  tests12 = passed12 = matched12 = hcount = 0;
  fulllines = 0;
  ext.clear();
  ext.resize(B.size());
  for (int y = 0; y < int(cons.size()); y++)
    for (int x : cons[y])
      ext[x].push_back(y);
  for (int i = six.size(); i < int(B.size()); i++)
    before[i] = {B[i], signs[kind[i]]};
  vector<Entry> stack;
  fill(head, head + B.size(), -1);
  fill(tag, tag + lines.size(), -1);
  for (int r : chosen)
    if (!compatible[r].empty()) {
      stack.clear();
      for (int z : compatible[r])
        for (int j : groups[z])
          for (int k : J) {
            int y = lines[j][k + 1];
            stack.push_back({j, head[y]});
            head[y] = stack.size() - 1;
          }
      for (int i : groups[r]) {
        int k0 = 0, k1 = 1;
        const auto &u = lines[i];
        if (ext[u[1]].size() > ext[u[2]].size())
          swap(k0, k1);
        for (int k = 2; k < 6; k++)
          if (ext[u[k + 1]].size() < ext[u[k1 + 1]].size()) {
            k1 = k;
            if (ext[u[k1 + 1]].size() < ext[u[k0 + 1]].size())
              swap(k0, k1);
          }
        int a = u[k0 + 1], b = u[k1 + 1];
        for (S v : ext[a])
          for (int t = head[v]; t != -1; t = stack[t].next)
            tag[stack[t].li] = i;
        LL last = matched12;
        for (S v : ext[b])
          for (int t = head[v]; t != -1; t = stack[t].next) {
            int j = stack[t].li;
            if (tag[j] != i)
              continue;
            tag[j] = -1;
            feasible(i, j, k0, k1);
          }
        fulllines += last < matched12;
      }
      for (int z : compatible[r])
        for (int j : groups[z])
          for (int k : J)
            head[lines[j][k + 1]] = -1;
    }
  cout << "joined " << f << " tests " << tests12 << " pass " << passed12
       << " compatible " << matched12 << " active " << fulllines;
  if (matched12)
    cout << " witness " << witness[0] << " " << witness[1];
  cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}

void same() {
  pairsout.flush();
  tests12 = passed12 = matched12 = hcount = 0;
  fulllines = 0;
  for (int i = six.size(); i < int(B.size()); i++)
    before[i] = after[i] = {B[i], signs[kind[i]]};
  for (int r : chosen) {
    for (int i : groups[r]) {
      LL last = matched12;
      for (int z : compatible[r])
        for (int j : groups[z])
          feasible(i, j, 0, 1);
      fulllines += last < matched12;
    }
    cout << "basis " << r << " all " << tests12 << " pass " << passed12
         << " compatible " << matched12 << " active " << fulllines << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
}
// Normalize the gap of the first slice only by actions that preserve
// this relative labeling of the two slices.
void collision(int k) {
  frame_id = k;
  Frame e = frames[k];
  Word d{0, e.p[0], e.p[1]};
  array<P, 3> q{J, per[d[1]], per[d[2]]};
  chosen.clear();
  LL used = 0;
  vector<char> seen(six.size());
  vector<PermLong> sym;
  for (int j = 0; j < 720; j++) {
    Word p = W;
    do {
      if (change(d, p, j) == e.p) {
        PermLong a;
        for (int i = 0; i < 76; i++) {
          Word w;
          for (int h : W)
            w[h] = per[j][tr[i][p[h]]];
          a[i] = tid[code(w)];
        }
        sym.push_back(a);
      }
    } while (next_permutation(p.begin(), p.end()));
  }
  for (int i = 0; i < int(six.size()); i++)
    if (!seen[i]) {
      chosen.push_back(i);
      used += groups[i].size();
      for (auto &g : sym)
        seen[id.at(turn(six[i], g))] = 1;
    }
  LL nr = 0, nv = 0, na = 0, nl = 0, nw = 0;
  compatible.assign(six.size(), {});
  for (int j = 0; j < int(six.size()); j++) {
    Bits x = ban(six[j], 0, q).tris;
    for (int i : chosen)
      if (!x.meet(six[i])) {
        compatible[i].push_back(j);
        nr++;
        nv += groups[j].size();
        na += groups[i].size() * groups[j].size();
      }
  }
  if (k == 0) {
    same();
    return;
  }
  for (auto &v : cons)
    v.clear();
  vector<int> h;
  int peak = 0;
  for (int g = 0; g < 720; g++) {
    U z = ban({}, signs[g], q).cut;
    h.clear();
    for (int a = 0; a < 720; a++)
      if (!(z & signs[a]))
        h.push_back(a);
    for (int j = f0[g]; j < last[g]; j++) {
      Bits x = ban(B[j], 0, q).tris;
      after[j] = {x, z};
      LL nq = 0;
      for (int a : h)
        for (int i = f0[a]; i < last[a]; i++)
          if (!x.meet(B[i])) {
            cons[j].push_back(i);
            nq++;
            nl += owner[i].size();
          }
      peak = max(peak, int(nq));
      nw += nq;
      area += nq * owner[j].size();
    }
  }
  cout << "frame " << k << " perm " << d[1] << " " << d[2] << " order " << e.t
       << " bases " << chosen.size() << " lines " << used << " compat " << nr
       << " " << nv << " " << na << " edges " << nw << " peak " << peak
       << " sum " << nl << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  assess(k);
}
int rawmask(int x, const Placed &v) {
  int z = 0;
  for (int i : J)
    if (!B[x].meet(B[v[i + 1]]) && !(signs[kind[x]] & signs[kind[v[i + 1]]]))
      z |= 1 << i;
  return z;
}
template <class F> void perms(int d, P &p, const P &mask, int taken, F &call) {
  if (d == 6) {
    call(p);
    return;
  }
  for (int u = mask[d] & ~taken; u; u &= u - 1) {
    p[d] = __builtin_ctz(u);
    perms(d + 1, p, mask, taken | (u & -u), call);
  }
}
string words(const Placed &v, const P &p, const array<P, 3> &d) {
  string s;
  for (int x : J) {
    int n = 0;
    int k = v[p[x] + 1];
    each(B[k], [&](int t) {
      Word a = tr[t];
      do {
        s += '0' + x;
        for (int i : W)
          s += '0' + d[i][a[i]];
        n++;
        a = rot(a);
      } while (a != tr[t]);
    });
    assert(n == 30);
  }
  assert(s.size() == 720);
  return s;
}
void exportRows(const string &input, const string &dest) {
  ifstream f(input);
  ofstream a(dest + "rep.dat"), b(dest + "pair.dat");
  assert(f && a && b);
  int n = 0, q = 0, h, i, j;
  map<int, int> hist;
  map<string, int> st;
  auto rep = [&](const string &s) {
    auto t = st.emplace(s, st.size());
    if (t.second)
      a << t.first->second << " 0 0 0 " << s << "\n";
    return t.first->second;
  };
  while (f >> h >> i >> j) {
    Frame e = frames.at(h);
    array<P, 3> d{J, per[e.p[0]], per[e.p[1]]};
    auto &x = lines[i], &y = lines[j];
    assert(!B[x[0]].meet(ban(B[y[0]], 0, d).tris));
    P m{}, p{};
    for (int k : J) {
      int t = y[k + 1];
      auto c = ban(B[t], signs[kind[t]], d);
      for (int l : J) {
        int u = x[l + 1];
        if (!B[u].meet(c.tris) && !(signs[kind[u]] & c.cut))
          m[l] |= 1 << k;
      }
    }
    int src = rep(words(x, J, {J, J, J})), before = n;
    auto call = [&](const P &p) {
      int yid = rep(words(y, p, d));
      assert(yid != src);
      b << min(src, yid) << " " << max(src, yid) << " 0 1 2 3 0 0 0 0\n";
      hist[h]++;
      n++;
    };
    perms(0, p, m, 0, call);
    assert(n > before);
    q++;
  }
  assert(f.eof());
  a.close();
  b.close();
  assert(a && b);
  assert(q == 240 && n == 804);
  cout << "pairs " << q << " assignments " << n << " reps " << st.size()
       << " frames";
  for (auto z : hist)
    cout << " " << z.first << "/" << z.second;
  cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}

namespace JoinThird {
LL pairs12, parts, matches12, steps3, edges3, triads, extend, mx, peak;
struct Link {
  int n;
  array<S, 6> cols;
};
vector<Link> lists[2880];
vector<int> rids;
vector<int> possible[2880];
vector<int> indexes;
ofstream fout;
LL skipped;
bool check(const Link &x, const Link &y) {
  for (int i : J) {
    int a = x.cols[i], b = y.cols[i];
    if (B[a].meet(B[b]) || (signs[kind[a]] & signs[kind[b]]))
      return false;
  }
  return true;
}
void examine(int r, int lo, int hi) {
  if (r < lo || r >= hi) {
    skipped += indexes.size();
    indexes.clear();
    return;
  }
  rids.clear();
  auto &x = lines[r];
  int nl = 0;
  for (int s : indexes) {
    auto &y = lines[s];
    assert(!B[x[0]].meet(B[y[0]]));
    P mask{}, p{};
    for (int i : J)
      mask[i] = rawmask(x[i + 1], y);
    int t = y[0];
    auto &a = lists[t];
    if (a.empty())
      rids.push_back(t);
    int k = a.size();
    auto call = [&](P p) {
      Link q;
      q.n = s;
      for (int i : J)
        q.cols[i] = y[p[i] + 1];
      a.push_back(q);
    };
    perms(0, p, mask, 0, call);
    assert(int(a.size()) > k);
    nl += int(a.size()) - k;
    mx = max(mx, LL(a.size()) - k);
    pairs12++;
  }
  matches12 += nl;
  peak = max<LL>(peak, nl);
  indexes.clear();
  for (int a : rids)
    for (int b : possible[a])
      if (!lists[b].empty()) {
        steps3++;
        for (auto &y : lists[a])
          for (auto &z : lists[b]) {
            edges3++;
            if (!check(y, z))
              continue;
            triads++;
            fout << r;
            for (auto h : {y, z}) {
              fout << " " << h.n;
              for (auto t : h.cols)
                fout << " " << t;
            }
            fout << "\n";
          }
      }
  for (int t : rids)
    lists[t].clear();
  parts++;
  if (parts % 100 == 0)
    cout << "base " << r << " parts " << parts << " pairs " << pairs12
         << " permutations " << matches12 << " max " << mx << " peak " << peak
         << " links " << steps3 << " edges " << edges3 << " triples " << triads
         << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
void run(const char *src, const char *dst, int lo, int hi) {
  ifstream f(src);
  assert(f);
  fout.open(dst);
  assert(fout);
  for (int j = 0; j < int(six.size()); j++)
    for (int i = 0; i < j; i++)
      if (!six[i].meet(six[j]))
        possible[i].push_back(j);
  int u = -1, w, i, j;
  while (f >> w >> i >> j) {
    assert(w == 0);
    if (u != i) {
      if (u >= 0)
        examine(u, lo, hi);
      u = i;
    }
    indexes.push_back(j);
  }
  assert(f.eof());
  if (u >= 0)
    examine(u, lo, hi);
  cout << "final parts " << parts << " skipped " << skipped << " pairs "
       << pairs12 << " permutations " << matches12 << " max " << mx << " peak "
       << peak << " links " << steps3 << " edges " << edges3 << " triples "
       << triads << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  fout.close();
  assert(fout);
}
} // namespace JoinThird
namespace Holes {
struct Board {
  U u[4];
  bool meet(const Board &x) const {
    return (u[0] & x.u[0]) | (u[1] & x.u[1]) | (u[2] & x.u[2]) |
           (u[3] & x.u[3]);
  }
  void add(int i) { u[i / 64] |= mark(i % 64); }
};
LL explored, total, mx, checks[7], num, possible, found, live;
struct Squares {
  vector<int> choices[6];
  vector<Board> sets;
  int prev[6];
  P order;
  void dfs(int d, U vals) {
    explored++;
    if (d == 5) {
      U col = board ^ vals;
      for (int a : choices[order[d]])
        if (signs[a] == col) {
          prev[order[d]] = a;
          Board b{};
          for (int i : J)
            for (int j : J)
              b.add(i * 36 + j * 6 + per[prev[i]][j]);
          sets.push_back(b);
          return;
        }
      return;
    }
    int i = order[d];
    for (int x : choices[i])
      if (!(signs[x] & vals)) {
        prev[i] = x;
        dfs(d + 1, vals | signs[x]);
      }
  }
  void build(Bits p) {
    U ban[6] = {};
    int m = 0;
    each(p, [&](int i) {
      Word x = tr[i];
      do {
        ban[x[0]] |= mark(6 * x[1] + x[2]);
        m++;
        x = rot(x);
      } while (x != tr[i]);
    });
    assert(m == 90);
    sets.clear();
    for (int i : J) {
      choices[i].clear();
      for (int j = 0; j < 720; j++)
        if (!(signs[j] & ban[i]))
          choices[i].push_back(j);
    }
    order = J;
    sort(order.begin(), order.end(),
         [&](int i, int j) { return choices[i].size() < choices[j].size(); });
    dfs(0, 0);
    total += sets.size();
    mx = max<LL>(mx, sets.size());
  }
} sq[6];
P order;
int held[6];
Placed tab[3];
ofstream fout;
void hit() {
  found++;
  fout << num;
  for (int i : J)
    for (int x = 0; x < 4; x++)
      fout << " " << sq[i].sets[held[i]].u[x];
  fout << "\n";
}
void cover(int d, Board b) {
  checks[d]++;
  if (d == 6) {
    hit();
    return;
  }
  int i = order[d];
  for (int t = 0; t < int(sq[i].sets.size()); t++) {
    auto &a = sq[i].sets[t];
    if (a.meet(b))
      continue;
    Board c;
    for (int x = 0; x < 4; x++)
      c.u[x] = b.u[x] | a.u[x];
    held[i] = t;
    cover(d + 1, c);
  }
}
void show() {
  cout << "cases " << num << " layer nodes " << explored << " sizes " << total
       << " max " << mx << " possible " << possible << " live " << live
       << " nodes";
  for (auto v : checks)
    cout << " " << v;
  cout << " holes " << found << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
void process(const char *src, const char *dst) {
  ifstream f(src);
  fout.open(dst);
  assert(f && fout);
  int k;
  while (f >> k) {
    num++;
    tab[0] = lines.at(k);
    for (int i : {1, 2}) {
      f >> k;
      tab[i][0] = lines.at(k)[0];
      for (int j : J)
        f >> tab[i][j + 1];
      auto a = lines[k], b = tab[i];
      sort(a.begin() + 1, a.end());
      sort(b.begin() + 1, b.end());
      assert(a == b);
    }
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < i; j++) {
        assert(!B[tab[i][0]].meet(B[tab[j][0]]));
        for (int x : J)
          assert(!(signs[kind[tab[i][x + 1]]] & signs[kind[tab[j][x + 1]]]));
      }
    for (int x : J) {
      Bits z{};
      for (auto &r : tab) {
        Bits q = B[r[x + 1]];
        assert(!q.meet(z));
        z = z | q;
      }
      sq[x].build(z);
    }
    order = J;
    sort(order.begin(), order.end(),
         [&](int i, int j) { return sq[i].sets.size() < sq[j].sets.size(); });
    if (!sq[order[0]].sets.empty()) {
      possible++;
      LL old = found;
      cover(0, {});
      live += found > old;
    }
    if (num % 250 == 0 || num == 1)
      show();
  }
  assert(f.eof());
  fout.close();
  assert(fout);
  show();
}
} // namespace Holes
} // namespace Tri
int main(int argc, char **argv) {
  using namespace Tri;
  assert(argc == 3);
  string mode = argv[1], pref = argv[2], catalog = pref + "base.dat";
  build();
  if (mode == "slices") {
    Local::classes();
    Local::fout.open(catalog);
    assert(Local::fout);
    Local::generate();
    Local::fout.close();
    assert(Local::fout);
    return 0;
  }
  identities();
  expand(catalog.c_str());
  makeframes();
  prep();
  if (mode == "common") {
    string a = pref + "same.dat", b = pref + "three.dat",
           c = pref + "cubes.dat";
    pairsout.open(a);
    assert(pairsout);
    collision(0);
    pairsout.close();
    assert(pairsout);
    assert(matched12 == 1802954);
    JoinThird::run(a.c_str(), b.c_str(), 0, lines.size());
    assert(JoinThird::pairs12 == matched12 && JoinThird::triads == 6059);
    Holes::process(b.c_str(), c.c_str());
    assert(Holes::num == JoinThird::triads && Holes::found == 0);
  } else {
    assert(mode == "different");
    string a = pref + "diff.dat";
    pairsout.open(a);
    assert(pairsout);
    LL total = 0;
    for (int i = 1; i < int(frames.size()); i++) {
      collision(i);
      total += matched12;
    }
    pairsout.close();
    assert(pairsout);
    assert(total == 240);
    exportRows(a, pref);
  }
}
