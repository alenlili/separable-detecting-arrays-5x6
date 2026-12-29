#define CENSUS6_LIBRARY
#include "census6.cpp"
#include "rank_labels.h"
#include <cstring>
#include <numeric>
using namespace Census;
using namespace LowTables;
namespace Context {
using V = array<signed char, 36>;
int gcd0(int a, int b) {
  while (b) {
    int c = a % b;
    a = b;
    b = c;
  }
  return a;
}
V projection(const Type &t, V v) {
  V w{};
  int g = 0;
  for (int i = 0; i < 36; i++) {
    U pile = t.pile[t.L[i / 6][i % 6]];
    int z = int(v[i]) - int(v[__builtin_ctzll(pile)]);

    w[i] = z;
    g = gcd0(g, abs(z));
  }
  if (!g)
    return w;
  for (auto z : w)
    if (z) {
      if (z < 0)
        g = -g;
      break;
    }
  for (auto &z : w)
    z /= g;
  return w;
}
V trans(const Type &t, const V &v, const Action &s) {
  auto &h = s.h;
  V x;
  for (int i = 0; i < 36; i++) {
    int a = i / 6, b = i % 6;
    if (h.p[0])
      swap(a, b);
    x[6 * h.f[0][a] + h.f[1][b]] = v[i];
  }
  return projection(t, x);
}
LL hist[7], bad, marked[7];
int indexK;
bool inspect(const Type &t, const Board &v, V &delta, int &co) {
  U rows[6] = {}, columns[6] = {};

  for (int i = 0; i < 36; i++) {
    int x = i / 6, y = i % 6;
    U m = bits[v[i]];
    assert(!(rows[x] & m) && !(columns[y] & m));
    rows[x] |= m;
    columns[y] |= m;
  }
  for (int i : J) {
    assert((rows[i] ^ t.pile[i]) == ((U(1) << 36) - 1));
    assert((columns[i] ^ t.pile[i]) == ((U(1) << 36) - 1));
  }
  V potential[12]{};
  bool known[12] = {};
  int n = 0;
  for (int i = 0; i < 12; i++)
    if (!known[i]) {
      ++n;
      known[i] = true;
      bool change = true;
      while (change) {
        change = false;
        for (int k : v) {
          int r = omitted[k][0], s = omitted[k][1] + 6;
          if (known[r] == known[s])
            continue;
          if (known[s])
            swap(r, s);
          known[s] = true;
          change = true;
          for (int j = 0; j < 36; j++)
            potential[s][j] = int(bits[k] >> j & 1) - potential[r][j];
        }
      }
    }
  delta = V{};
  co = n;
  for (int k : v) {
    int r = omitted[k][0], s = omitted[k][1] + 6;
    V h;
    for (int j = 0; j < 36; j++)
      h[j] = int(bits[k] >> j & 1) - potential[r][j] - potential[s][j];
    auto y = projection(t, h);
    if (y != V{}) {
      if (delta == V{})
        delta = y;
      else if (y != delta)
        return false;
    }
  }
  assert(delta != V{});
  int imp = 0;
  for (int i = 0; i < 36; i++)
    if (delta[i])
      imp |= 1 << t.L[i / 6][i % 6];
  assert(__builtin_popcount(imp) >= 3);
  marked[__builtin_popcount(imp)]++;
  hist[co]++;
  return true;
}
struct Entry {
  Board v;
  int co;
};
map<V, vector<Entry>> batches[17];
void registerAll() {
  for (int i = 0; i < 17; i++) {
    auto &t = types[i];
    auto &m = batches[i];
    for (auto &v : t.found) {
      int co;
      V g;
      if (!inspect(t, v, g, co)) {
        bad++;
        continue;
      }
      V d = g;
      const Action *q = nullptr;
      for (auto &a : t.group) {
        auto e = trans(t, g, a);
        if (e < d) {
          d = e;
          q = &a;
        }
      }
      m[d].push_back({q ? q->act(v) : v, co});
    }
    cout << "registered " << i << " boards " << t.found.size() << " batches "
         << m.size() << endl;
    t.found.clear();
  }
}
using Line = array<Short, 6>;
int get(Board const &b, int a, int y) {
  return a < 6 ? b[6 * a + y] : b[6 * y + a - 6];
}
struct List {
  int b;
  array<int, 12> ids;
};
struct Slot {
  int board, axis;
  array<int, 6> next;
};
struct Node {
  Line line;
  int label;
  vector<Slot> crossing;
};
struct Cluster {
  const Type &t;
  V g;
  vector<Board> boards;
  vector<List> info;
  vector<Node> names;
  map<Line, int> id;
  Cluster(const Type &t, const V &g) : t(t), g(g) {}
  void add(Board v, int co) {
    int at = boards.size();
    boards.push_back(v);
    List z;
    z.b = co;
    for (int h = 0; h < 12; h++) {
      Line r;
      for (int y : J)
        r[y] = get(v, h, y);
      sort(r.begin(), r.end());
      auto u = id.emplace(r, id.size());
      if (u.second)
        names.push_back({r, h % 6, {}});
      int k = z.ids[h] = u.first->second;
      assert(names[k].label == h % 6);
    }
    for (int h = 0; h < 12; h++) {
      auto &q = names[z.ids[h]];
      Slot a;
      a.board = at;
      a.axis = h;
      for (int y : J) {
        int col = (h < 6 ? 6 : 0) + y;
        int i = lower_bound(q.line.begin(), q.line.end(), get(v, h, y)) -
                q.line.begin();
        a.next[i] = z.ids[col];
      }
      q.crossing.push_back(a);
    }
    info.push_back(z);
  }
  vector<int> roots;
  void build(const vector<Entry> &v) {
    set<Board> done;
    vector<const Action *> stabs;
    for (auto &a : t.group)
      if (trans(t, g, a) == g)
        stabs.push_back(&a);
    for (auto &p : v) {
      roots.push_back(boards.size());
      add(p.v, p.co);
      done.insert(p.v);
      for (auto a : stabs) {
        auto q = a->act(p.v);
        if (done.insert(q).second)
          add(q, p.co);
      }
    }
  }
};
LL touched, phases, full, kept, counts[7], numGroups, maxclass, capSlots;
struct Joint {
  const Cluster &c;
  using Order = array<int, 6>;
  using Side = array<int, 12>;

  using Bag = array<vector<int>, 6>;
  struct Groups {
    vector<Order> seq;
    vector<unsigned char> active;
    Bag neigh;
  };
  vector<Side> marks;
  vector<Groups> sides;
  vector<vector<int>> where;
  vector<int> used;
  Joint(const Cluster &a) : c(a) {
    int n = c.names.size();
    sides.resize(n);
    marks.resize(c.boards.size());
    where.assign(n, vector<int>(4320, -1));
    for (int i = 0; i < n; i++)
      for (int j : J)
        where[i][c.names[i].line[j]] = j;
    for (int i = 0; i < n; i++) {
      auto &v = sides[i];
      map<Order, int> dict;
      for (auto &b : c.names[i].crossing) {
        int id = dict.size();
        auto z = dict.emplace(b.next, id);
        if (z.second)
          v.seq.push_back(b.next);
        marks[b.board][b.axis] = z.first->second;
      }
      capSlots = max<LL>(capSlots, dict.size());
      v.active.resize(v.seq.size());
    }
  }
  void init(const vector<int> &v) {
    for (auto &z : sides) {
      fill(z.active.begin(), z.active.end(), 0);
      for (auto &w : z.neigh)
        w.clear();
    }
    used.clear();
    vector<unsigned char> shown(c.names.size());
    for (int i : v)
      for (int j = 0; j < 12; j++) {
        int h = c.info[i].ids[j];
        auto &z = sides[h];
        if (!shown[h])
          used.push_back(h), shown[h] = 1;
        int k = marks[i][j];
        if (z.active[k])
          continue;
        z.active[k] = 1;
        for (int p : J)
          z.neigh[p].push_back(z.seq[k][p]);
      }
    for (int h : used)
      for (auto &v : sides[h].neigh) {
        sort(v.begin(), v.end());
        v.erase(unique(v.begin(), v.end()), v.end());
      }
  }
  void step(int x) {
    auto &z = sides[x];
    vector<int> avail;
    for (int i = 0; i < int(z.active.size()); i++)
      if (z.active[i])
        avail.push_back(i);
    int n = avail.size();
    touched += n;
    vector<int> id(c.names.size(), -1);
    array<vector<vector<U>>, 6> allowed;
    array<vector<int>, 6> idx;
    int blocks = (n + 63) / 64;
    for (int k : J) {
      idx[k].assign(n, 0);
      auto &q = z.neigh[k];
      for (int h = 0; h < int(q.size()); h++)
        id[q[h]] = h;
      int v = c.names[x].line[k];
      vector<vector<U>> slots(q.size(), vector<U>(blocks));
      for (int i = 0; i < n; i++) {
        int r = idx[k][i] = id[z.seq[avail[i]][k]];
        slots[r][i / 64] |= U(1) << (i % 64);
      }
      allowed[k].assign(q.size(), vector<U>(blocks));
      for (int r = 0; r < int(q.size()); r++) {
        int m = q[r], u = where[m][v];
        assert(u >= 0);
        for (int t : sides[m].neigh[u])
          if (id[t] >= 0) {
            auto &a = allowed[k][r], &b = slots[id[t]];
            for (int j = 0; j < blocks; j++)
              a[j] |= b[j];
          }
      }
      for (int f : q)
        id[f] = -1;
    }
    for (int i = 0; i < n; i++) {
      int b = 0;
      for (; b < blocks; b++) {
        U y = ~U(0);
        for (int k : J) {
          y &= allowed[k][idx[k][i]][b];
          if (!y)
            break;
        }
        if (y)
          break;
      }
      if (b == blocks)
        z.active[avail[i]] = 0;
    }
  }
  void run(vector<int> &v) {
    full += v.size();
    while (!v.empty()) {
      init(v);
      phases++;
      for (int i : used)
        step(i);
      int n = 0;
      for (int i : v) {
        int j = 0;
        for (; j < 12; j++)
          if (!sides[c.info[i].ids[j]].active[marks[i][j]])
            break;
        if (j == 12)
          v[n++] = i;
      }
      if (n == int(v.size()))
        break;
      v.resize(n);
    }
    kept += v.size();
    if (v.size())
      numGroups++;
    for (int i : v)
      counts[c.info[i].b]++;
    maxclass = max<LL>(maxclass, v.size());
  }
};
LL num, boards, lines, largest, largestLine, largestC;
int rainbow[4320];
LL eliminated, globally, glbad, linefail, remain, reg, totaltest;
LL histo[37];
void check(Cluster &c, Joint &q, const vector<int> &v) {
  for (int i = 0; i < 4320; i++) {
    int m = 0;
    for (U v = bits[i]; v; v &= v - 1) {
      int j = __builtin_ctzll(v);
      m |= 1 << c.t.L[j / 6][j % 6];
    }
    rainbow[i] = __builtin_popcount(m) == 5;
  }

  bool good = true;
  auto count = [](const Line &line) {
    int r = 0;
    for (auto a : line)
      r += rainbow[a];
    return r;
  };
  for (int i = 0; i < (int)c.boards.size(); i++) {
    int s = 0;
    for (int k : c.boards[i])
      s += rainbow[k];
    histo[s]++;
    int j = 0;
    for (; j < 12; j++)
      if (count(c.names[c.info[i].ids[j]].line) != 1)
        break;
    if (j < 12)
      good = false, glbad++;
  }
  if (good)
    globally++;
  if (v.empty()) {
    eliminated++;
    return;
  }
  reg++;
  totaltest += v.size();
  int n = 0;
  for (int i : v) {
    int j = 0;
    for (; j < 12; j++)
      if (count(c.names[c.info[i].ids[j]].line) != 1)
        break;
    if (j < 12)
      linefail++, n++;
  }
  if (n)
    remain++;
  cout << "batch " << indexK << " tests " << v.size() << " failed " << n
       << " pre " << good << endl;
}
void analyze(const Type &t, const V &g, const vector<Entry> &v) {
  Cluster c(t, g);
  c.build(v);
  Joint q(c);
  vector<int> v1(c.boards.size());
  iota(v1.begin(), v1.end(), 0);
  q.run(v1);
  check(c, q, v1);
  num++;
  boards += c.boards.size();
  lines += c.names.size();
  largest = max(largest, LL(c.boards.size()));
  largestC = max(largestC, LL(v.size()));
  for (auto &q : c.names)
    largestLine = max(largestLine, LL(q.crossing.size()));
}
void report() {
  cout << "slots " << touched << " peak " << capSlots << " passes " << phases
       << " boards " << full << " left " << kept << " groups " << numGroups
       << " max " << maxclass << " k";
  for (auto i : counts)
    cout << " " << i;
  cout << endl;
  cout << "batches " << num << " boards " << boards << " line types " << lines
       << " largest " << largest << " class " << largestC << " degree "
       << largestLine << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}

// An orthogonal mate would partition the grid into six transversals.
LL sequences, transversals;
void extend(const vector<U> *R, int r, U used) {
  sequences++;
  if (r == 6) {
    assert(false);
    abort();
  }
  for (U z : R[r])
    if (!(used & z))
      extend(R, r + 1, used | z);
}
void noMates() {
  for (int i = 0; i < 17; i++) {
    vector<U> R[6];
    auto &t = types[i];
    for (int p = 0; p < 720; p++) {
      int h = 0;
      for (int r : J)
        h |= 1 << t.L[r][perm[p][r]];
      if (h == 63)
        R[perm[p][0]].push_back(masks[p]), transversals++;
    }
    extend(R, 0, 0);
  }
  cout << "orthogonal mates 0 transversals " << transversals << " nodes "
       << sequences << endl;
}

int run(int argc, char **argv) {
  assert(argc >= 2);
  prep();
  prepare();
  noMates();
  for (int k = 1; k < argc; k++) {
    ifstream in(argv[k]);
    assert(in);
    int i;
    Board a;
    while (in >> i) {
      assert(i >= 0 && i < 17);
      for (auto &h : a) {
        in >> h;
        assert(h < 4320);
      }
      assert(in);
      types[i].found.insert(a);
    }
    assert(in.eof());
  }
  registerAll();
  cout << "bad " << bad << " k";
  for (auto z : hist)
    cout << " " << z;
  cout << " active";
  for (auto z : marked)
    cout << " " << z;
  cout << endl;
  for (int i = 0; i < 17; i++) {
    indexK = i;
    for (auto &e : batches[i])
      analyze(types[i], e.first, e.second);
    report();
  }
  cout << "globalgood " << globally << " bad " << glbad << " dead "
       << eliminated << " live " << reg << " boards " << totaltest << " fail "
       << linefail << " remain " << remain << " numbers";
  for (int i = 0; i <= 36; i++)
    if (histo[i])
      cout << " " << i << "/" << histo[i];
  cout << endl;
  assert(!bad && boards == 303189 && !linefail && !remain);
  return 0;
}
} // namespace Context
int main(int argc, char **argv) { return Context::run(argc, argv); }
