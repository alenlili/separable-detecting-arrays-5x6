#ifdef NDEBUG
#error Enable assertions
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
namespace Deck {
using P = array<int, 6>;
using T = array<int, 3>;
using Four = array<int, 4>;
using U = uint64_t;
using LL = long long;
constexpr P I{0, 1, 2, 3, 4, 5};

struct Action {
  P p;
  int miss;
  U mask;
};
vector<Action> acts;

void prep() {
  P p = I;
  do {
    for (int x : I) {
      Action g;
      g.p = p;
      g.miss = x;
      g.mask = 0;
      for (int i : I)
        if (i != x)
          g.mask |= U(1) << (6 * i + p[i]);

      acts.push_back(g);
    }
  } while (next_permutation(p.begin(), p.end()));
}
struct Path {
  U a;
  P x, y;
  int m;
  void load(int size, istream &f) {
    m = size;
    a = 0;
    x.fill(m);
    y.fill(m);
    for (int i : I) {
      int r;
      assert(f >> r);
      a |= U(r) << (6 * i);
      for (int j : I)
        if ((r >> j) & 1)
          x[i] -= 5, y[j] -= 5;
    }
  }
  bool allow(int i) {
    auto &p = acts[i];
    U t = p.mask & a;
    int u = x[p.miss], v = y[p.p[p.miss]];
    return t == p.mask && u > 0 && v > 0;
  }
};

inline int low(U v) { return __builtin_ctzll(v); }
inline int pop(U v) { return __builtin_popcountll(v); }
struct Move {
  int pos[12];
  U edge[36];
  U transform(U g) const {
    U h = 0;
    for (; g; g &= g - 1)
      h |= edge[low(g)];
    return h;
  }
};
struct Graph : Path {
  int id;
  vector<Move> sym;
  int deg[36], name[36], nei[36], remap[36];

  vector<int> good;

  void init(int n, int j, istream &f) {
    load(n, f);
    id = j;
    build();
  }
  void reverse(const Graph &v) {
    m = 36 - v.m;
    id = v.id;
    a = ((U(1) << 36) - 1) ^ v.a;
    for (int i : I)
      x[i] = 6 - v.x[i], y[i] = 6 - v.y[i];
    build(false);
  }
  void build(bool au = true) {
    int l = 0;
    for (U z = a; z; z &= z - 1) {
      int k = low(z);
      name[l] = k;
      remap[k] = l++;
    }
    assert(l == m);
    for (int u : x)
      assert(u >= 0 && u <= 6);
    for (int u : y)
      assert(u >= 0 && u <= 6);
    for (int i = 0; i < m; i++) {
      nei[i] = 0;
      int u = name[i];
      for (int j = 0; j < m; j++)
        if (i != j) {
          int v = name[j];
          if (u / 6 == v / 6 || u % 6 == v % 6)
            nei[i] |= 1 << j;
        }
      deg[i] = pop(nei[i]);
    }
    for (int h = 0; h < 4320; h++)
      if (allow(h) && (acts[h].mask & a)) {
        good.push_back(h);
      }
    if (!au)
      return;
    P r = I;
    do {
      bool ok = true;
      for (int i : I)
        if (x[i] != x[r[i]])
          ok = false;
      if (!ok)
        continue;
      P s = I;
      do {
        bool good = true;
        for (int i : I)
          if (y[i] != y[s[i]])
            good = false;
        if (!good)
          continue;
        for (int sw = 0; sw <= 1; sw++) {
          Move u{};
          for (int l : I) {
            u.pos[l] = r[l] + 6 * sw;
            u.pos[6 + l] = s[l] + 6 * (1 - sw);
          }
          int t = 0;
          for (; t < m; t++) {
            int v = name[t],
                k = sw ? 6 * s[v % 6] + r[v / 6] : 6 * r[v / 6] + s[v % 6];
            if (!(a >> k & 1))
              break;
            u.edge[v] = U(1) << k;
          }
          if (t == m)
            sym.push_back(u);
        }
      } while (next_permutation(s.begin(), s.end()));
    } while (next_permutation(r.begin(), r.end()));
    assert(!sym.empty());
  }
};
template <int K> struct Bits {
  U w[K];
  void add(int j) { w[j / 64] |= U(1) << (j % 64); }
  int size() const {
    int x = 0;
    for (U v : w)
      x += pop(v);
    return x;
  }
  void intersect(const Bits<K> &a) {
    for (int j = 0; j < K; j++)
      w[j] &= a.w[j];
  }
};
template <int K> struct Relations {
  using V = Bits<K>;
  V all, hit[36][2], ok[64 * K], first;
  int num;
  void init(Graph &g) {
    all = first = V{};
    num = g.good.size();
    assert(num <= 64 * K);
    for (auto &a : hit)
      for (auto &x : a)
        x = V{};
    for (int j = 0; j < num; j++) {
      U b = acts[g.good[j]].mask;
      int r = acts[g.good[j]].miss, c = acts[g.good[j]].p[r];
      bool best = true;
      for (auto &t : g.sym)
        if (t.transform(b) < b) {
          best = false;
          break;
        }
      if (best)
        first.add(j);
      all.add(j);
      for (int i = 0; i < g.m; i++)
        hit[i][(b >> g.name[i]) & 1].add(j);
      ok[j] = V{};
      for (int u = 0; u < num; u++) {
        auto &v = acts[g.good[u]];
        if ((b & v.mask) || r == v.miss || c == v.p[v.miss])
          continue;
        ok[j].add(u);
      }
    }
  }
};
LL counts[3], calls;

using Sig = array<int, 24>;
map<Sig, vector<int>> records;
LL packed = 0;
// 0: all connected inner signatures, 1: all exterior fillings,
// 2: all connected inner fillings for one retained signature.
int mode = 0;
vector<vector<int>> inner;
Sig signature;
int tested;

void orbit(Graph &a, Graph &b) {
  map<Sig, vector<int>> saved;
  while (!records.empty()) {
    auto v = *records.begin();
    saved.insert(v);
    const Sig &s = v.first;
    for (auto &g : a.sym)
      for (auto &h : b.sym) {
        Sig u{};
        for (int i = 0; i < 12; i++) {
          for (int w = s[i]; w; w &= w - 1)
            u[g.pos[i]] |= 1 << h.pos[low(w)];
          for (int w = s[12 + i]; w; w &= w - 1)
            u[12 + h.pos[i]] |= 1 << g.pos[low(w)];
        }
        records.erase(u);
        if (a.id == b.id) {
          swap_ranges(u.begin(), u.begin() + 12, u.begin() + 12);
          records.erase(u);
        }
      }
    assert(!records.count(s));
  }
  records.swap(saved);
}
ofstream out;
template <int K> struct Search {
  using V = Bits<K>;
  Graph *s[2];
  Relations<K> p[2];
  int n;
  V alive[55][54];
  int select[54];
  LL found;

  void emit(const vector<int> &v) {
    vector<Four> cells;
    int i = 0;
    for (int k = 0; k < 36; k++)
      if (!(s[0]->a >> k & 1)) {
        auto &r = acts[v[i++]];
        for (int c : I)
          if (c != r.miss)
            cells.push_back({k / 6, k % 6, c, r.p[c]});
      }
    for (int j = 0; j < n; j++) {
      int k = s[0]->name[j];
      auto &r = acts[s[1]->good[select[j]]];
      for (int c : I)
        if (c != r.miss)
          cells.push_back({k / 6, k % 6, c, r.p[c]});
    }
    sort(cells.begin(), cells.end());
    assert(cells.size() == 180);
    for (int d = 0; d < 4; d++) {
      set<T> pts;
      for (auto &w : cells) {
        T p;
        int h = 0;
        for (int i = 0; i < 4; i++)
          if (i != d)
            p[h++] = w[i];
        assert(pts.insert(p).second);
      }
      for (int r = d + 1; r < 4; r++) {
        int c[36] = {};
        for (auto &w : cells)
          c[6 * w[d] + w[r]]++;
        for (int x : c)
          assert(x == 5);
      }
    }
    // Check multiplicities of completed permutations on the
    // selected component, for either orientation of the two sides.
    for (int side = 0; side < 2; side++) {
      map<P, int> mult;
      for (int h = 0; h < 12; h++) {
        int u = v[12 * side + h];
        assert(++mult[acts[u].p] <= 3);
      }
    }
    out << (packed - 1) << " " << s[0]->id << " " << s[1]->id << " " << tested
        << " ";
    for (auto &w : cells)
      for (int x : w)
        out << x;
    out << endl;
  }
  void accept() {
    if (mode == 1) {
      found++;
      for (const auto &v : inner) {
        packed++;
        emit(v);
      }
      return;
    }
    U seen = 1, q = 1;
    while (q) {
      int k = low(q);
      q ^= U(1) << k;
      int j = k / n;
      auto &r = *s[1 - j];
      U u = acts[r.good[select[k]]].mask;
      for (; u; u &= u - 1) {
        U b = U(1) << ((1 - j) * n + r.remap[low(u)]);
        if (!(seen & b))
          seen |= b, q |= b;
      }
    }
    if (!mode)
      counts[1]++;
    if (pop(seen) != 2 * n)
      return;
    if (!mode)
      counts[2]++;
    found++;
    Sig sig{};
    vector<int> v;
    for (int j = 0; j < 2; j++)
      for (int i = 0; i < n; i++) {
        int k = s[j]->name[i];
        int r = s[1 - j]->good[select[j * n + i]];
        auto &u = acts[r];
        int miss = (1 << u.miss) | (64 << u.p[u.miss]);
        sig[12 * j + k / 6] |= miss;
        sig[12 * j + 6 + k % 6] |= miss;
        v.push_back(r);
      }
    if (mode == 2) {
      assert(signature == sig);
      inner.push_back(v);
    } else
      records.emplace(sig, v);
  }
  void dfs(int depth, U left, int used, int best) {
    calls++;
    if (!left) {
      accept();
      return;
    }
    int side = best / n, k = best % n, other = 1 - side;
    auto &g = *s[side];
    auto &r = *s[other];
    V t = alive[depth][best];
    if (!mode && !(used >> other & 1) && !(used >> side & 1))
      t.intersect(p[other].first);
    left ^= U(1) << best;
    U same = left & (((U(1) << n) - 1) << (side * n)), opp = left ^ same;
    for (int h = 0; h < K; h++)
      for (U b = t.w[h]; b; b &= b - 1) {
        int i = 64 * h + low(b);
        auto &assigned = acts[r.good[i]];
        int next = -1, rate = 100000;
        bool ok = true;
        for (U a = opp; a; a &= a - 1) {
          int j = low(a), z = j - other * n;
          int flag = (assigned.mask >> r.name[z]) & 1;
          V v = alive[depth][j];
          v.intersect(p[side].hit[k][flag]);
          int c = v.size();
          if (!c) {
            ok = false;
            break;
          }
          alive[depth + 1][j] = v;
          int score = c * 16 - r.deg[z];
          if (score < rate)
            rate = score, next = j;
        }
        if (!ok)
          continue;
        for (U a = same; a; a &= a - 1) {
          int j = low(a), z = j - side * n;
          V v = alive[depth][j];
          if (g.nei[k] >> z & 1)
            v.intersect(p[other].ok[i]);
          int c = v.size();
          if (!c) {
            ok = false;
            break;
          }
          alive[depth + 1][j] = v;
          int score = c * 16 - g.deg[z];
          if (score < rate)
            rate = score, next = j;
        }
        if (!ok)
          continue;
        assert(!left || next >= 0);
        select[best] = i;
        dfs(depth + 1, left, used | (1 << side), next);
      }
  }
  void solve(Graph &a, Graph &b) {
    n = a.m;
    s[0] = &a;
    s[1] = &b;
    found = 0;
    for (int d = 0; d <= 1; d++) {
      p[d].init(*s[d]);
      for (int j = 0; j < n; j++)
        alive[0][(1 - d) * n + j] = p[d].all;
    }
    if (mode) {
      int best = 100000, ind = -1;
      for (int d = 0; d < 2; d++)
        for (int j = 0; j < n; j++) {
          int k = s[d]->name[j];
          int forb = signature[12 * d + k / 6] | signature[12 * d + 6 + k % 6];
          V v{};
          int r = 0;
          for (int h : s[1 - d]->good) {
            auto &a = acts[h];
            int z = (1 << a.miss) | (64 << a.p[a.miss]);
            if (mode == 2) {
              int mask =
                  signature[12 * d + k / 6] & signature[12 * d + 6 + k % 6];
              if ((mask & z) == z)
                v.add(r);
            } else if (!(forb & z))
              v.add(r);
            r++;
          }
          alive[0][n * d + j] = v;
          int rate = v.size() * 16 - s[d]->deg[j];
          if (rate < best)
            best = rate, ind = n * d + j;
        }
      dfs(0, (U(1) << (2 * n)) - 1, 0, ind);
      return;
    }
    int dir = (p[0].first.size() < p[1].first.size());
    auto &q = *s[dir];
    int v = max_element(q.deg, q.deg + n) - q.deg;
    counts[0]++;
    if (p[0].num && p[1].num)
      dfs(0, (U(1) << (2 * n)) - 1, 0, dir * n + v);
  }
};

Graph graphs[11];
const char *names[] = {"1+4+6", "1+10",  "3+4+4", "3+8", "5+6", "7+4",
                       "11",    "4+4+4", "4+8",   "6+6", "12"};
// A path has 2h+1 edges and uses h+1 vertices on each side.
// Put h=-1 for no path. Each subsequent k describes a cycle of length 2k.
void shape(int id, int h, initializer_list<int> cycles) {
  P mask{};
  int beg = h + 1;
  for (int i = 0; i < beg; i++) {
    mask[i] |= 1 << i;
    if (i)
      mask[i] |= 1 << (i - 1);
  }
  for (int k : cycles) {
    for (int i = 0; i < k; i++)
      mask[beg + i] = (1 << (beg + i)) | (1 << (beg + (i + 1) % k));
    beg += k;
  }
  assert(beg == 6);
  stringstream s;
  for (int w : mask)
    s << w << " ";
  graphs[id].init(h < 0 ? 12 : 11, id, s);
}
template <int K> void outside(Graph &a, Graph &b) {
  static Search<K> opt;
  static Search<1> mac;
  tested = 0;
  LL sum = 0;
  for (auto &v : records) {
    signature = v.first;
    tested++;
    mode = 2;
    inner.clear();
    mac.solve(graphs[a.id], graphs[b.id]);
    assert(!inner.empty());
    mode = 1;
    calls = 0;
    opt.solve(a, b);
    sum += calls;
    if (opt.found)
      cout << "extendible " << a.id << " " << b.id << " signature " << tested
           << " choices " << opt.found << " inner " << inner.size() << endl;
  }
  cout << "finished " << a.id << " " << b.id << " tested " << tested
       << " nodes " << sum << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}
void runpair(Graph &a, Graph &b) {
  static Search<1> opt;
  LL old = counts[1];
  records.clear();
  calls = 0;
  mode = 0;
  opt.solve(a, b);
  cout << names[a.id] << " vs " << names[b.id] << " total " << counts[1] - old
       << " connected " << opt.found << " signatures " << records.size()
       << endl;
  if (a.m == 11) {
    if (opt.found)
      assert(a.id == 0 && b.id == 0);
    return;
  }
  if (records.empty())
    return;
  orbit(a, b);
  Graph c, d;
  c.reverse(a);
  d.reverse(b);
  int n = max(c.good.size(), d.good.size());
  if (n <= 256)
    outside<4>(c, d);
  else if (n <= 640)
    outside<10>(c, d);
  else
    outside<15>(c, d);
}
int run(int argc, char **argv) {
  assert(argc == 2);
  out.open(argv[1]);
  assert(out);
  prep();
  shape(0, 0, {2, 3});
  shape(1, 0, {5});
  shape(2, 1, {2, 2});
  shape(3, 1, {4});
  shape(4, 2, {3});
  shape(5, 3, {2});
  shape(6, 5, {});
  shape(7, -1, {2, 2, 2});
  shape(8, -1, {2, 4});
  shape(9, -1, {3, 3});
  shape(10, -1, {6});
  for (int i = 0; i < 11; i++)
    for (int j = i; j < 11; j++)
      if (graphs[i].m == graphs[j].m)
        runpair(graphs[i], graphs[j]);
  out.close();
  assert(out);
  cout << "summary " << packed;
  for (auto c : counts)
    cout << " " << c;
  cout << endl;
  return 0;
}
} // namespace Deck
int main(int argc, char **argv) { return Deck::run(argc, argv); }
