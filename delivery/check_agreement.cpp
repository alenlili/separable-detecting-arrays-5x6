#ifdef NDEBUG
#error Use assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
namespace Marks {
using LL = long long;
using U = uint64_t;
using P = array<int, 6>;
using T = array<int, 3>;
using W = array<int, 18>;
constexpr P J{0, 1, 2, 3, 4, 5};
constexpr T I{0, 1, 2};
int pc(U v) { return __builtin_popcountll(v); }
int bit(U v) { return __builtin_ctzll(v); }
bool line(const T &a, const T &b) {
  return int(a[0] == b[0]) + int(a[1] == b[1]) + int(a[2] == b[2]) >= 2;
}
using Sq = array<P, 6>;
using Three = array<U, 3>;
struct Point {
  T at;
  int count;
};
struct Model {
  int id, shape, n;
  Three absent;
  vector<Point> pts;
  bool read(istream &f, int b) {
    if (!(f >> shape >> n))
      return false;

    assert(n <= 20 && b <= 3 && b >= 2);
    pts.resize(n);
    absent.fill(0);
    for (int i : I)
      for (int j = 0; j < b; j++) {
        int k;
        assert(f >> k);
        assert(k >= 0 && k < 36);
        absent[i] |= U(1) << k;
      }
    for (auto &t : pts) {
      for (int &y : t.at)
        assert(f >> y);
      assert(f >> t.count);
      assert(0 < t.count && t.count < 5);
    }
    return true;
  }
};
struct Scheme {
  int res;
  W need;
};
struct Type {
  U mask;
  int res;
};
ofstream save;
LL prof[7], tested, valid, generated, answers;
struct Painter {
  vector<Scheme> sch;
  U use[18], target, force[20], allforce;
  U H[3][36];
  T val[36];

  int n;
  vector<Type> list[36];
  Type chosen[6];
  int want[20];
  int site[20], id;
  string record;
  void init(const Model &m) {
    id = m.id;
    n = m.n;
    W base;
    base.fill(1);
    for (int i = 0; i < 36; i++) {
      if (m.absent[0] >> i & 1) {
        base[i / 6]--;
        base[6 + i % 6]--;
      }
      if (m.absent[1] >> i & 1)
        base[12 + i % 6]--;
    }
    for (int i = 0; i < n; i++) {
      site[i] = 36 * m.pts[i].at[0] + 6 * m.pts[i].at[1] + m.pts[i].at[2];
      want[i] = m.pts[i].count;
    }
    vector<int> conflict(n);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        if (line(m.pts[i].at, m.pts[j].at))
          conflict[i] |= 1 << j;
    for (int s = 0; s < 1 << n; s++) {
      W v = base;
      bool ok = true;
      for (int h = s; h; h &= h - 1) {
        int k = bit(h);
        if (s & conflict[k]) {
          ok = false;
          break;
        }
        for (int x : I)
          v[6 * x + m.pts[k].at[x]]++;
      }
      if (!ok || *min_element(v.begin(), v.end()) < 0)
        continue;
      sch.push_back({s, v});
    }
  }
  W need;
  // One potential diagonal pair. Choose its missing marks on H.
  void gen(U avail, U part, int s) {
    int score = 100, x = -1;
    for (int k = 0; k < 6; k++)
      if (need[k]) {
        int a = pc(use[k] & avail);
        if (a < need[k])
          return;
        if (a < score)
          score = a, x = k;
      }
    if (x < 0) {
      assert(part);
      for (int k = 6; k < 18; k++)
        assert(!need[k]);
      Type t{part, s};
      for (U a = part; a; a &= a - 1)
        list[bit(a)].push_back(t);
      generated++;
      return;
    }
    for (U a = avail & use[x]; a; a &= a - 1) {
      int k = bit(a);
      avail ^= U(1) << k;
      U next = avail;
      for (int v : val[k])
        if (!--need[v])
          next &= ~use[v];
      gen(next, part | (U(1) << k), s);
      for (int v : val[k])
        need[v]++;
    }
  }
  void log() {
    answers++;
    save << id << " " << record << " " << n;
    for (int i = 0; i < n; i++)
      save << " " << site[i];
    for (auto &t : chosen)
      save << " " << t.res << " " << t.mask;
    save << "\n";
  }
  int ord[36], length;
  // Pick six pair types. Each H mark is used once, and the residual
  // multiplicities at the sites are consumed exactly.
  void dfs(int depth, int i, U left, int sat) {
    prof[depth]++;
    if (depth == 6) {
      if (left)
        return;
      for (int k = 0; k < n; k++)
        assert(want[k] == 0);
      log();
      return;
    }
    if (!left)
      return;
    while (!(left >> ord[i] & 1)) {
      i++;
      assert(i < length);
    }
    for (auto &el : list[ord[i]])
      if (!(el.mask & ~left) && !(el.res & sat)) {
        int next = sat;
        for (int w = el.res; w; w &= w - 1) {
          int k = bit(w);
          if (!--want[k])
            next |= 1 << k;
        }
        chosen[depth] = el;
        dfs(depth + 1, i + 1, left ^ el.mask, next);
        for (int w = el.res; w; w &= w - 1)
          want[bit(w)]++;
      }
  }
  void run(const Sq &S) {
    tested++;
    record.clear();
    fill_n(use, 18, 0);
    for (auto &v : H)
      fill_n(v, 36, 0);
    target = 0;
    length = 0;
    for (int x : J)
      for (int y : J) {
        int i = 6 * x + y, z = S[x][y];
        record += '0' + z;
        if (z == 6)
          continue;
        U h = U(1) << i;
        target |= h;
        ord[length++] = i;
        list[i].clear();
        val[i] = {x, y + 6, z + 12};
        for (int a : val[i])
          use[a] |= h;
        H[0][i] = H[1][6 * x + z] = H[2][6 * y + z] = h;
      }
    // A residual match of color i forces i to be missing at every H
    // point that shares a coordinate line with the match.
    allforce = 0;
    for (int k = 0; k < n; k++) {
      int i = site[k] / 6, y = i % 6, z = site[k] % 6, x = i / 6;
      assert(S[x][y] != z);
      force[k] = H[0][i] | H[1][6 * x + z] | H[2][6 * y + z];
      if (force[k] && want[k] > 1)
        return;
      allforce |= force[k];
    }
    for (auto &el : sch) {
      U part = 0;
      for (int w = el.res; w; w &= w - 1)
        part |= force[bit(w)];
      bool ok = true;
      for (int w = ((1 << n) - 1) ^ el.res; w; w &= w - 1)
        if (force[bit(w)] & part) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      U free = target ^ allforce;
      for (int i = 0; i < 18; i++) {
        need[i] = el.need[i] - pc(part & use[i]);
        if (need[i] < 0) {
          ok = false;
          break;
        }
        if (!need[i])
          free &= ~use[i];
      }
      if (ok)
        gen(free, part, el.res);
    }
    for (U w = target; w; w &= w - 1)
      if (list[bit(w)].empty())
        return;
    valid++;
    sort(ord, ord + length,
         [&](int a, int b) { return list[a].size() < list[b].size(); });
    dfs(0, 0, target, 0);
  }
};
struct Row {
  P p;
  U mask;
};
// Generate partial Latin squares from their three missing projections.
struct Enumerate {
  int bad[3] = {};
  vector<Row> choose[6];
  Sq sq;
  Painter obj;
  void dfs(int x, U used) {
    if (x == 6) {
      obj.run(sq);
      return;
    }
    for (auto &w : choose[x]) {
      if ((w.mask & used) || (x > bad[0] && w.p[0] < sq[x - 1][0]))
        continue;
      sq[x] = w.p;
      dfs(x + 1, w.mask | used);
    }
  }
  void run(const Model &m) {
    obj.init(m);
    for (int i = 0; i < 36; i++) {
      if (m.absent[0] >> i & 1) {
        bad[0] = max(bad[0], 1 + i / 6);
        bad[1] = max(bad[1], 1 + i % 6);
      }
      if (m.absent[1] >> i & 1)
        bad[2] = max(bad[2], 1 + i % 6);
    }
    for (int x : J) {
      int noD = (m.absent[0] >> (6 * x)) & 63,
          noE = (m.absent[1] >> (6 * x)) & 63;
      P p = J;
      do {
        Row v;
        v.mask = 0;
        int y = 0, t = bad[2];
        bool ok = true;
        for (int d : J)
          if (noD >> d & 1) {
            if (!(noE >> p[d] & 1) || p[d] < y) {
              ok = false;
              break;
            }
            y = p[d] + 1;
            v.p[d] = 6;
          } else {
            if (noE >> p[d] & 1) {
              ok = false;
              break;
            }
            // Normalize the good D and E symbols on the first row.
            if (x == 0) {
              if (d > bad[1] && p[d] < p[d - 1]) {
                ok = false;
                break;
              }
              if (p[d] >= bad[2] && p[d] != t++) {
                ok = false;
                break;
              }
            }
            v.p[d] = p[d];
            v.mask |= U(1) << (6 * d + p[d]);
          }
        if (ok && !(v.mask & m.absent[2])) {
          for (auto &z : m.pts)
            if (x == z.at[0] && v.p[z.at[1]] == z.at[2]) {
              ok = false;
              break;
            }
          if (ok)
            choose[x].push_back(v);
        }
      } while (next_permutation(p.begin(), p.end()));
    }
    dfs(0, m.absent[2]);
  }
};
void show(int id, int shape, size_t sz) {
  cout << id << " " << shape << " schemes " << sz << " tested " << tested
       << " valid " << valid << " forms " << generated << " nodes";
  for (auto z : prof)
    cout << " " << z;
  cout << " hits " << answers << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
  save.flush();
}
int run(int argc, char **argv) {
  assert(argc == 4);
  ifstream f(argv[1]);
  assert(f);
  save.open(argv[2]);
  assert(save);
  int b = atoi(argv[3]);
  int k = 0;
  Model m;
  while (m.read(f, b)) {
    m.id = k++;

    Enumerate g;
    g.run(m);
    show(m.id, m.shape, g.obj.sch.size());
  }
  assert(f.eof() && ((b == 2 && k == 3) || (b == 3 && k == 64)));
  return 0;
}
} // namespace Marks
#define CENSUS6_LIBRARY
#include "census6.cpp"
namespace AgreeExtra {
using namespace Census;
using Board = array<U, 4>;
void add(Board &x, int k) { x[k / 64] |= U(1) << (k % 64); }
bool hit(const Board &a, const Board &b) {
  for (int k = 0; k < 4; k++)
    if (a[k] & b[k])
      return true;
  return false;
}
Board join(Board a, const Board &b) {
  for (int k = 0; k < 4; k++)
    a[k] |= b[k];
  return a;
}
struct Selector {
  vector<U> rows[6];
  P ord;
  U sel[6];
  vector<Board> all;
  void dfs(int d, U used) {
    if (d == 6) {
      Board v{};
      for (int c : J)
        for (U z = sel[c]; z; z &= z - 1)
          add(v, 36 * c + __builtin_ctzll(z));
      all.push_back(v);
      return;
    }
    int t = ord[d];
    for (U v : rows[t])
      if (!(v & used)) {
        sel[t] = v;
        dfs(d + 1, v | used);
      }
  }

  void setup(const string &l, U force, const vector<int> &res, int s) {
    all.clear();
    for (int c : J) {
      U yes = 0, no = 0;
      for (int d : J) {
        int k = 6 * c + d;
        if (l[k] == '6')
          continue;
        U m = U(1) << (6 * d + l[k] - '0');
        if (force >> k & 1)
          yes |= m;
        else
          no |= m;
      }
      for (int k = 0; k < (int)res.size(); k++)
        if ((s >> k & 1) && res[k] / 36 == c)
          no |= U(1) << (res[k] % 36);
      rows[c].clear();
      for (U w : masks)
        if ((w & yes) == yes && !(w & no))
          rows[c].push_back(w);
    }
    ord = J;
    sort(ord.begin(), ord.end(),
         [&](int i, int j) { return rows[i].size() < rows[j].size(); });
    dfs(0, 0);
  }
};
LL nodes[7] = {}, total = 0, taken = 0;
using Six = array<Board, 6>;
struct Complete {
  Selector options[6];
  P order;
  Six sel;
  U hits[6];
  int sr[6];
  int n;
  vector<int> p;
  bool dfs(int depth, const Board &used) {
    nodes[depth]++;
    if (depth == 6)
      return true;
    int i = order[depth];
    for (auto &v : options[i].all)
      if (!hit(used, v)) {
        sel[i] = v;
        if (dfs(depth + 1, join(used, v)))
          return true;
      }
    return false;
  }
  // For a fixed value of the omitted input, list the possible Latin
  // squares.  Different input values must use disjoint squares.
  bool run(istream &f, const string &l) {
    assert(l.size() == 36);
    assert(f >> n);
    p.resize(n);
    for (int &v : p)
      assert(f >> v);
    for (int i : J)
      assert(f >> sr[i] >> hits[i]);
    order = J;
    sort(order.begin(), order.end(), [&](int i, int j) {
      return __builtin_popcountll(hits[i]) > __builtin_popcountll(hits[j]);
    });
    for (int i : order) {
      options[i].setup(l, hits[i], p, sr[i]);
      taken++;
      size_t k = options[i].all.size();
      total += k;
      if (!k)
        return false;
    }
    sort(order.begin(), order.end(), [&](int i, int j) {
      return options[i].all.size() < options[j].all.size();
    });
    return dfs(0, Board{});
  }
};
// Plant an additive Latin cube on H, independently of the observed colors.
// This checks the generation of all six lists and the disjointness search.
int control(int argc, char **argv) {
  assert(argc == 2);
  prep();
  ifstream f(argv[1]);
  assert(f);
  int id, n;
  string l;
  assert(f >> id >> l >> n);
  vector<int> pts(n);
  for (int &j : pts)
    assert(f >> j);
  int count = 0;
  for (auto &p : perm) {
    U v[6] = {};
    int s[6] = {};
    auto value = [&](int i) { return (i / 36 + i / 6 % 6 + p[i % 6]) % 6; };
    for (int j = 0; j < 36; j++)
      if (l[j] != '6')
        v[value(6 * j + l[j] - '0')] |= U(1) << j;
    bool ok = true;
    for (int i : J)
      if (__builtin_popcountll(v[i]) < 4)
        ok = false;
    if (!ok)
      continue;
    for (int k = 0; k < n; k++)
      for (int i : J)
        if (value(pts[k]) != i)
          s[i] |= 1 << k;
    Complete h;
    h.order = J;
    for (int i : J) {
      h.options[i].setup(l, v[i], pts, s[i]);
      auto &pool = h.options[i].all;
      Board target{};
      for (int z = 0; z < 216; z++)
        if (value(z) == i)
          add(target, z);
      auto it = find(pool.begin(), pool.end(), target);
      assert(it != pool.end());
      iter_swap(pool.begin(), it);
    }
    assert(h.dfs(0, Board{}));
    if (++count == 12)
      break;
  }
  cout << "planted " << count << " lists " << 6 * count << endl;
  assert(count == 12);
  return 0;
}
int run(int argc, char **argv) {
  assert(argc == 3);
  prep();
  ifstream f(argv[1]);
  assert(f);
  ofstream dst(argv[2]);
  assert(dst);
  string s;
  int n = 0, id;
  LL solutions = 0;
  while (f >> id >> s) {
    Complete h;
    bool res = h.run(f, s);
    n++;
    if (res) {
      dst << n - 1 << " " << id << " " << s;
      for (auto &v : h.sel)
        for (U u : v)
          dst << " " << u;
      dst << endl;
      solutions++;
    }
    if (n <= 3 || n % 100 == 0 || res) {
      cout << n << " pattern " << id << " sizes";
      for (auto &q : h.options)
        cout << " " << q.all.size();
      cout << " solutions " << solutions << " t "
           << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  }
  cout << "sum " << n;
  for (auto c : nodes)
    cout << " " << c;
  cout << " tables " << taken << " " << total << " solutions " << solutions
       << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
  assert(f.eof() && n > 0);
  return solutions ? 1 : 0;
}
} // namespace AgreeExtra
int main(int argc, char **argv) {
  assert(argc >= 2);
  if (string(argv[1]) == "marks")
    return Marks::run(argc - 1, argv + 1);
  if (string(argv[1]) == "cubes")
    return AgreeExtra::run(argc - 1, argv + 1);
  if (string(argv[1]) == "control")
    return AgreeExtra::control(argc - 1, argv + 1);
  return 2;
}
