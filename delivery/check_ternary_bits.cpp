#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
namespace Gap {
using LL = long long;
using U = uint64_t;
using W = array<int, 4>;
using H = array<int, 6>;
const W I = {0, 1, 2, 3};
const int MX = 210;
int bit(int u, int i) { return u >> i & 1; }
int pc(int mask) { return __builtin_popcount(mask); }
int low(int mask) { return __builtin_ctz(mask); }
struct Bits {
  U a[4]{};
  bool empty() const { return !(a[0] | a[1] | a[2] | a[3]); }
  void put(int i) { a[i >> 6] |= U(1) << (i & 63); }
  int pop() const {
    int d = 0;
    for (U m : a)
      d += __builtin_popcountll(m);
    return d;
  }
  int first() const {
    for (int i : I)
      if (a[i])
        return (i << 6) + __builtin_ctzll(a[i]);
    return -1;
  }
  template <class Fn> void each(Fn f) const {
    for (int i : I)
      for (U u = a[i]; u; u &= u - 1)
        f((i << 6) + __builtin_ctzll(u));
  }
  Bits operator&(const Bits &v) const {
    Bits b;
    for (int i : I)
      b.a[i] = a[i] & v.a[i];
    return b;
  }
  bool meet(const Bits &v) const {
    for (int i : I)
      if (a[i] & v.a[i])
        return true;
    return false;
  }
  bool operator==(const Bits &v) const {
    for (int i : I)
      if (a[i] != v.a[i])
        return false;
    return true;
  }
  void add(const Bits &v) {
    for (int i : I)
      a[i] |= v.a[i];
  }
};
struct Bin {
  int set;
  W h;
  H p, pat;
};
struct Database {
  vector<Bin> all;
  Bits full, fst[4][9], snd[6][9], allow[6], no[4][16];
  int mask[4] = {}, pmask[6] = {};
  void add(Bin u) {
    int b = all.size();
    assert(b < 256);
    all.push_back(u);
    full.put(b);
    for (int i : I) {
      int a = u.h[i] + 4;
      fst[i][a].put(b);
      mask[i] |= 1 << a;
      for (int w = 0; w < 16; w++)
        if (!bit(u.set, w) && !bit(u.set, w ^ (1 << i)))
          no[i][w].put(b);
    }
    for (int j = 0; j < 6; j++) {
      int q = u.p[j] + 4;
      snd[j][q].put(b);
      pmask[j] |= 1 << q;
      if (u.pat[j] == 15)
        allow[j].put(b);
    }
  }
} catalog[9];
int dim1[6], dim2[6];
int sgn(int u, int i) { return bit(u, i) ? -1 : 1; }
void gen(int start, int mask) {
  if (mask) {
    Bin a{};
    a.set = mask;
    for (int v = mask; v; v &= v - 1) {
      int w = low(v);
      for (int j : I)
        a.h[j] += sgn(w, j);
      for (int j = 0; j < 6; j++) {
        int x = dim1[j], y = dim2[j];
        a.p[j] += sgn(w, x) * sgn(w, y);
        a.pat[j] |= 1 << (bit(w, x) + 2 * bit(w, y));
      }
    }
    catalog[pc(mask)].add(a);
  }
  for (int w = start; w < 16; w++) {
    bool ok = true;
    for (int i : I)
      if (bit(mask, w ^ (1 << i)))
        ok = false;
    if (ok)
      gen(w + 1, mask | (1 << w));
  }
}
int n;
W tag[MX];
int sizeOf[MX];
Database *db[MX];
using Domains = array<Bits, MX>;
Domains initial;
struct Line {
  int i, j, g;
  vector<int> id;
};
Line lines[54];
vector<int> through[12];
int tagSum(W x) { return x[0] + x[1] + x[2] + x[3]; }
void setup() {
  catalog[0].add(Bin{});
  int t = 0;
  for (int i : I)
    for (int j : I)
      if (i < j)
        dim1[t] = i, dim2[t++] = j;
  gen(0, 0);
  cout << "domains";
  for (int k = 1; k <= 8; k++)
    cout << " " << catalog[k].all.size();
  cout << endl;
  int m = 0;
  for (int w = 0; w < 81; w++) {
    W x{w / 27, w / 9 % 3, w / 3 % 3, w % 3};
    if (tagSum(x) % 3 == 0)
      tag[m++] = x;
  }
  assert(m == 27);
  t = 0;
  for (int g = 0; g < 6; g++)
    for (int a = 0; a < 3; a++)
      for (int b = 0; b < 3; b++) {
        int x = 3 * dim1[g] + a, y = 3 * dim2[g] + b;
        through[x].push_back(t);
        through[y].push_back(t);
        lines[t++] = {x, y, g, {}};
      }
}
int elt(int t, int i) { return i * 3 + tag[t][i]; }
int hval(W t, W x) {
  int f[3] = {};
  for (int j : I)
    f[(x[j] + 3 - t[j]) % 3]++;
  return 4 - 4 * f[0] + 5 * f[0] * (f[0] - 1) / 2 - f[1] * f[2];
}

// A supplied four-column slice is a positive control. Keep its choices
// in the domains but recheck the incidence equations and the pair filters.
bool control = false;
int prescribed[MX] = {};
set<W> knownRows;
string readControl(string name) {
  ifstream f(name);
  assert(f);
  W w;
  char comma;
  int at = 27;
  string s;
  while (f >> w[0] >> comma >> w[1] >> comma >> w[2] >> comma >> w[3]) {
    W t;
    int b = 0;
    for (int i : I) {
      assert(0 <= w[i] && w[i] < 6);
      t[i] = w[i] % 3;
      b |= (w[i] / 3) << i;
    }
    assert(knownRows.insert(w).second);
    if (tagSum(t) % 3 == 0) {
      int j = find(tag, tag + 27, t) - tag;
      assert(j < 27);
      prescribed[j] |= 1 << b;
    } else {
      for (int v : t)
        s += char('0' + v);
      s += " ";
      prescribed[at++] = 1 << b;
    }
  }
  assert(f.eof() && knownRows.size() == 180);
  return s;
}

using List = array<signed char, MX>;
struct Option {
  List h;
};
struct Part {
  int s, i;
  vector<int> ids;
  int range[MX];
  vector<Option> alt;
  List h;
  void enumerate(int d, bool used) {
    if (d == int(ids.size())) {
      alt.push_back({h});
      return;
    }
    int x = ids[d];
    for (int v = range[x]; v; v &= v - 1) {
      int a = low(v) - 4;
      if (a < 0 && !used)
        continue;
      h[x] = a;
      bool ok = true;
      for (int l : through[s]) {
        int b = 0, r = 0;
        for (int j : lines[l].id)
          if (h[j] == 9)
            r += 4 - low(range[j]);
          else
            b += h[j];
        if (abs(b) > r) {
          ok = false;
          break;
        }
      }
      if (ok)
        enumerate(d + 1, used || a != 0);
    }
    h[x] = 9;
  }
  bool init(int k) {
    s = k;
    i = s / 3;
    alt.clear();
    ids.clear();
    h.fill(9);
    if (control) {
      for (int j = 0; j < n; j++)
        if (elt(j, i) == s) {
          ids.push_back(j);
          h[j] = db[j]->all[initial[j].first()].h[i];
        }
      for (int z : through[s]) {
        int sum = 0;
        for (int j : lines[z].id)
          sum += h[j];
        assert(sum == 0);
      }
      alt.push_back({h});
      return true;
    }
    for (int j = 0; j < n; j++)
      if (elt(j, i) == s) {
        ids.push_back(j);
        int r = 0;
        for (int v = db[j]->mask[i]; v; v &= v - 1)
          if (initial[j].meet(db[j]->fst[i][low(v)]))
            r |= 1 << low(v);
        assert(r);
        for (int u = 0; u < 9; u++)
          assert(bit(r, u) == bit(r, 8 - u));
        range[j] = r;
      }
    stable_sort(ids.begin(), ids.end(),
                [&](int a, int b) { return pc(range[a]) < pc(range[b]); });
    enumerate(0, false);
    return !alt.empty();
  }
} part[12];

struct Lim {
  int r, s, k;
};
vector<Lim> nearBy;
int order[12];
LL firstNodes[13] = {}, secondNodes = 0, hits = 0, total = 0;
ofstream answer;
int pos;
int maskOf(int j, int g, const Bits &q) {
  int z = 0;
  for (int v = db[j]->pmask[g]; v; v &= v - 1)
    if (q.meet(db[j]->snd[g][low(v)]))
      z |= 1 << low(v);
  return z;
}
U multi(U u, int m) {
  U a = 0;
  for (int v = m; v; v &= v - 1)
    a |= u << low(v);
  return a;
}
void verify(const Domains &d) {
  vector<W> a;
  int e = 0;
  for (int k = 0; k < n; k++) {
    assert(d[k].pop() == 1);
    int s = db[k]->all[d[k].first()].set;
    for (; s; s &= s - 1) {
      int w = low(s);
      W u{};
      for (int i : I)
        u[i] = tag[k][i] + 3 * bit(w, i);
      a.push_back(u);
      e += tagSum(u) % 3 != 0;
    }
  }
  assert(a.size() == 180 && e == n - 27);
  for (int i : I) {
    int m[216] = {};
    for (auto u : a) {
      int z = 0;
      for (int j : I)
        if (i != j)
          z = z * 6 + u[j];
      assert(!m[z]++);
    }
    for (int j : I)
      if (j > i) {
        int v[36] = {};
        for (auto u : a)
          v[6 * u[i] + u[j]]++;
        for (int h : v)
          assert(h == 5);
      }
  }
  if (control) {
    assert(set<W>(a.begin(), a.end()) == knownRows);
    hits++;
    return;
  }
  sort(a.begin(), a.end());
  answer << total++ << " " << pos << " 0 0 ";
  for (auto u : a)
    for (int x : u)
      answer << x;
  answer << "\n";
  hits++;
}
void last(Domains &d) {
  secondNodes++;
  bool change = true;
  while (change) {
    change = false;
    for (auto &l : lines) {
      int k = l.id.size(), m[16];
      assert(k <= 15);
      U full = 1;
      for (int i = 0; i < k; i++)
        full = multi(full, m[i] = maskOf(l.id[i], l.g, d[l.id[i]]));
      if (!(full >> (4 * k) & 1))
        return;
      for (int i = 0; i < k; i++)
        if (pc(m[i]) >= 2) {
          U rest = 1;
          for (int j = 0; j < k; j++)
            if (i != j)
              rest = multi(rest, m[j]);
          int r = l.id[i];
          Bits u;
          for (int h = m[i]; h; h &= h - 1)
            if (rest >> (4 * k - low(h)) & 1)
              u.add(db[r]->snd[l.g][low(h)]);
          u = u & d[r];
          if (u.empty())
            return;
          if (!(u == d[r]))
            d[r] = u, change = true;
        }
    }
  }
  int best = 1000, j = -1;
  for (int r = 0; r < n; r++) {
    int m = d[r].pop();
    if (m > 1 && m < best)
      best = m, j = r;
  }
  if (j < 0) {
    verify(d);
    return;
  }
  d[j].each([&](int i) {
    Domains t = d;
    t[j] = Bits{};
    t[j].put(i);
    last(t);
  });
}
bool prune(Domains &d) {
  for (auto &a : nearBy) {
    int i = a.r, j = a.s, t = d[j].first();
    assert(t >= 0);
    auto z = db[j]->all[t].set;
    if (d[j].pop() == 1) {
      if (a.k == 4) {
        // Both outside points have equal labels. Require distance >=2 in bits.
        Bits good = d[i];
        for (int b : I)
          good = good & db[i]->no[b][low(z)];
        d[i] = good;
      } else
        d[i] = d[i] & db[i]->no[a.k][low(z)];
      if (d[i].empty())
        return false;
    }
  }
  return true;
}

int flagsFor[6][8][8][8];
struct Geom {
  int h[9][9];
  Bits mm[8];
};
struct PairData {
  int s, t, g, n1, n2, a[3], m;
  Geom cm[3];
  struct Outs {
    int id, x, y;
  };
  vector<Outs> out;
  vector<unsigned short> rel;
  int at(int x, int y) const { return rel[x * n2 + y]; }
  int checkPair(const List &u, const List &v) const {
    int ext[6][4] = {};
    int need = 5;
    for (auto q : out) {
      int c = int(u[q.id] < 0) + 2 * int(v[q.id] < 0);
      if (c == 0)
        need--;
      if (++ext[q.x][c] > 2 || ++ext[q.y][c] > 2)
        return 0;
    }
    if (need < 0)
      return 0;
    int mask[3];
    for (int r = 0; r < 3; r++) {
      int k = a[r], n = sizeOf[k], x = u[k], y = v[k], p = (n + x) / 2,
          q = (n + y) / 2;
      int lo = max({0, q - 2 + max(ext[r][1], ext[r + 3][1]),
                    p - 2 + max(ext[r][2], ext[r + 3][2])});
      int hi = min({2, 2 - max(ext[r][0], ext[r + 3][0]),
                    2 + p + q - n - max(ext[r][3], ext[r + 3][3])});
      if (lo > hi)
        return 0;
      int h = cm[r].h[x + 4][y + 4] & ((2 << hi) - (1 << lo));
      if (!h)
        return 0;
      mask[r] = h;
    }
    return flagsFor[need][mask[0]][mask[1]][mask[2]];
  }
  bool init(const Line &l) {
    s = l.i;
    t = l.j;
    g = l.g;
    n1 = part[s].alt.size();
    n2 = part[t].alt.size();
    for (int r = 0; r < 3; r++) {
      int k = a[r] = l.id[r];
      assert(k < 27);
      auto &d = cm[r];
      d = Geom{};
      initial[k].each([&](int x) {
        auto &e = db[k]->all[x];
        int i = e.h[s / 3], j = e.h[t / 3];
        int z = (sizeOf[k] + i + j + e.p[g]) / 4;
        assert(z >= 0 && z <= 2);
        d.h[4 + i][4 + j] |= 1 << z;
        for (int b = 1; b < 8; b++)
          if (bit(b, z))
            d.mm[b].put(x);
      });
    }
    out.clear();
    for (int k : l.id)
      if (k >= 27) {
        int x = -1, y = -1;
        int m = 0;
        for (int i : I)
          if (i != s / 3 && i != t / 3) {
            for (int j = 0; j < 3; j++)
              if (tag[k][i] == tag[a[j]][i]) {
                if (!m)
                  x = j;
                else
                  y = j + 3;
              }
            m++;
          }
        assert(x >= 0 && y >= 3 && y - x != 3);
        out.push_back({k, x, y});
      }
    rel.resize(n1 * n2);
    bool any = false;
    for (int i = 0; i < n1; i++)
      for (int j = 0; j < n2; j++) {
        int b = rel[i * n2 + j] = checkPair(part[s].alt[i].h, part[t].alt[j].h);
        any |= b != 0;
      }
    return any;
  }
} relation[54];
void pre() {
  for (int x = 1; x < 8; x++)
    for (int y = 1; y < 8; y++)
      for (int z = 1; z < 8; z++)
        for (int i = 0; i <= 2; i++)
          if (bit(x, i))
            for (int j = 0; j <= 2; j++)
              if (bit(y, j))
                for (int k = 0; k <= 2; k++)
                  if (bit(z, k) && i + j + k <= 5)
                    flagsFor[i + j + k][x][y][z] |=
                        (1 << i) | (1 << (3 + j)) | (1 << (6 + k));
}
using Choices = array<vector<int>, 12>;
int assigned[12];
void join(int d, Domains &F, Choices &v) {
  firstNodes[d]++;
  if (d == 12) {
    for (int k = 27; k < n; k++)
      assert(F[k].pop() == 1);
    if (prune(F)) {
      if (control)
        verify(F);
      else
        last(F);
    }
    return;
  }
  int s = -1;
  for (int i = 0; i < 12; i++)
    if (assigned[i] < 0 && (s < 0 || v[i].size() < v[s].size()))
      s = i;
  auto &p = part[s];
  Choices V;
  for (int k : v[s]) {
    Domains t = F;
    auto &h = p.alt[k].h;
    bool ok = true;
    for (int i : p.ids) {
      t[i] = t[i] & db[i]->fst[p.i][h[i] + 4];
      if (t[i].empty()) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    for (int a : through[s]) {
      auto &r = relation[a];
      int u = r.s + r.t - s, j = assigned[u];
      if (j < 0)
        continue;
      int m = s == r.s ? r.at(k, j) : r.at(j, k);
      assert(m);
      for (int z = 0; z < 3; z++) {
        int i = r.a[z];
        t[i] = t[i] & r.cm[z].mm[(m >> (3 * z)) & 7];
        if (t[i].empty()) {
          ok = false;
          break;
        }
      }
      if (!ok)
        break;
    }
    if (!ok || !prune(t))
      continue;
    for (int a : through[s]) {
      auto &r = relation[a];
      int u = r.s + r.t - s;
      if (assigned[u] >= 0)
        continue;
      auto &w = V[u];
      w.clear();
      for (int j : v[u])
        if (s == r.s ? r.at(k, j) : r.at(j, k))
          w.push_back(j);
      if (w.empty()) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    for (int j = 0; j < 3; j++) {
      int u = s / 3 * 3 + j;
      if (s != u && assigned[u] < 0)
        V[u] = v[u];
    }
    assigned[s] = k;
    join(d + 1, t, V);
    assigned[s] = -1;
  }
}
void fast() {
  Choices v;
  for (int i = 0; i < 12; i++) {
    assigned[i] = -1;
    for (int j = 0; j < int(part[i].alt.size()); j++)
      v[i].push_back(j);
  }
  for (int i = 0; i < 54; i++)
    if (!relation[i].init(lines[i]))
      return;
  join(0, initial, v);
}
bool load(string line) {
  stringstream f(line);
  string y;
  n = 27;
  nearBy.clear();
  initial = {};
  while (f >> y) {
    assert(n < MX && y.size() == 4);
    for (int i : I) {
      int b = y[i] - '0';
      assert(b >= 0 && b <= 2);
      tag[n][i] = b;
    }
    assert(tagSum(tag[n]) % 3);
    sizeOf[n++] = 1;
  }
  assert(control || n == 33 || n == 36 || n == 39);
  for (int j = 0; j < 27; j++) {
    int c = 120;
    for (int i = 27; i < n; i++)
      c -= hval(tag[j], tag[i]);
    assert(c >= 0 && c % 18 == 0 && c <= 144);
    sizeOf[j] = c / 18;
  }
  for (int i = 0; i < n; i++) {
    db[i] = &catalog[sizeOf[i]];
    initial[i] = db[i]->full;
  }
  if (control)
    for (int j = 0; j < n; j++) {
      Bits b;
      for (int t = 0; t < int(db[j]->all.size()); t++)
        if (db[j]->all[t].set == prescribed[j])
          b.put(t);
      assert(b.pop() == 1);
      initial[j] = b;
    }
  for (int j = 27; j < n; j++)
    for (int i = 0; i < j; i++) {
      int b = 0;
      for (int k : I)
        if (tag[i][k] != tag[j][k])
          b |= 1 << k;
      if (pc(b) < 2)
        nearBy.push_back({i, j, b ? low(b) : 4});
    }
  for (auto &l : lines) {
    l.id.clear();
    int count = 0;
    for (int i = 0; i < n; i++)
      if (elt(i, l.i / 3) == l.i && elt(i, l.j / 3) == l.j) {
        l.id.push_back(i);
        count += sizeOf[i];
      }
    assert(count == 20);
    if (l.id.size() == 3)
      for (int i : l.id) {
        initial[i] = initial[i] & db[i]->allow[l.g];
        if (initial[i].empty())
          return false;
      }
  }
  for (int i = 0; i < 12; i++) {
    order[i] = i;
    if (!part[i].init(i))
      return false;
  }
  stable_sort(order, order + 12, [](int i, int j) {
    return part[i].alt.size() < part[j].alt.size();
  });
  return true;
}
void run(string file, string res, string probe) {
  setup();
  pre();
  control = true;
  bool ok = load(readControl(probe));
  assert(ok);
  fast();
  assert(hits == 1);
  cout << "control " << hits << " outside rows " << n - 27 << endl;
  control = false;
  fill(firstNodes, firstNodes + 13, 0);
  ifstream f(file);
  assert(f);
  answer.open(res);
  assert(answer);
  LL steps = 0, final = 0, moves = 0;
  string line;
  pos = -1;
  while (getline(f, line)) {
    ++pos;
    hits = secondNodes = 0;
    fill(firstNodes, firstNodes + 13, 0);
    if (load(line))
      fast();
    LL a = 0;
    for (LL v : firstNodes)
      a += v;
    steps += a;
    final += firstNodes[12];
    moves += secondNodes;
    if (hits)
      answer.flush();
    cout << pos << " " << a << " " << firstNodes[12] << " " << secondNodes
         << " hits " << hits << " time " << double(clock()) / CLOCKS_PER_SEC
         << endl;
  }
  answer.close();
  assert(answer);
  cout << "done " << steps << " " << final << " " << moves << " total " << total
       << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Gap
int main(int argc, char **argv) {
  assert(argc == 4);
  Gap::run(argv[1], argv[2], argv[3]);
}
