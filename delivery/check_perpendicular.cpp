#ifdef NDEBUG
#error need assertions
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using LL = long long;
using Byte = unsigned char;
using P = array<int, 6>;
using W = array<int, 4>;
using V = array<int, 3>;
using T = array<Byte, 49>; // map first two inputs to last, (star,star)->star
using S = array<T, 6>;     // fixed first axis, six T slices
using R = vector<W>;
const P J{0, 1, 2, 3, 4, 5};
const W I{0, 1, 2, 3};
int code(W w) {
  int a = 0;
  for (int x : w)
    a = a * 7 + x;
  return a;
}
R complete(string t) {
  assert(t.size() == 720);
  R r;
  int cnt[2401] = {};
  for (int i = 0; i < 720; i += 4) {
    W w;
    for (int j : I) {
      w[j] = t[i + j] - '0';
      assert(w[j] >= 0 && w[j] < 6);
    }
    r.push_back(w);
    for (int j : I) {
      int y = w[j];
      w[j] = 6;
      assert(!(cnt[code(w)]++));
      w[j] = y;
    }
  }
  for (int k = 0; k < 2401; k++) {
    W w{k / 343, k / 49 % 7, k / 7 % 7, k % 7};
    if (count(w.begin(), w.end(), 6) == 1 && !cnt[k])
      r.push_back(w);
  }
  assert(r.size() == 324);
  return r;
}
W order(int u) {
  W w{};
  w[0] = u;
  int j = 1;
  for (int a : I)
    if (a != u)
      w[j++] = a;
  return w;
}
S orient(const R &r, W p) {
  S s;
  for (T &t : s) {
    t.fill(7);
    t[48] = 6;
  }
  for (auto w : r)
    if (w[p[0]] < 6) {
      auto &c = s[w[p[0]]][w[p[1]] * 7 + w[p[2]]];
      assert(c == 7);
      c = w[p[3]];
    }
  for (T t : s)
    for (int i = 0; i < 7; i++) {
      int a = 0, b = 0;
      for (int j = 0; j < 7; j++)
        a |= 1 << t[i * 7 + j], b |= 1 << t[j * 7 + i];
      assert(a == 127 && b == 127);
    }
  return s;
}
struct Moves {
  int q[3][7]; // send x by perm; put T(x,star) and y with T(x,y)=star beside x
  void init(T t, const P &perm) {
    for (int x : J) {
      q[0][x] = perm[x];
      q[2][t[x * 7 + 6]] = perm[x];
      for (int y : J)
        if (t[x * 7 + y] == 6)
          q[1][y] = perm[x];
    }
    for (int j = 0; j < 3; j++)
      q[j][6] = 6;
  }
  T put(const T &t) const {
    T v;
    for (int x = 0; x <= 6; x++)
      for (int y = 0; y <= 6; y++)
        v[7 * q[0][x] + q[1][y]] = q[2][t[7 * x + y]];
    return v;
  }
  Moves inv() const {
    Moves a;
    for (int j = 0; j < 3; j++)
      for (int x = 0; x <= 6; x++)
        a.q[j][q[j][x]] = x;
    return a;
  }
  S apply(const S &s) const {
    S o;
    for (int i : J)
      o[i] = put(s[i]);
    sort(o.begin() + 1, o.end());
    return o;
  }
};
vector<R> refs;
map<T, set<S>> indexer;
void build(const vector<string> &paths) {
  for (string path : paths) {
    ifstream f(path);
    assert(f);
    int id, a, b, c;
    string s;
    while (f >> id >> a >> b >> c >> s)
      refs.push_back(complete(s));
    assert(f.eof());
  }
  for (auto &r : refs)
    for (int u : I) {
      S s = orient(r, order(u));
      for (int a : J) {
        Moves h;
        h.init(s[a], J);
        indexer[h.put(s[a])];
      }
    }
  LL hit = 0, kept = 0;
  for (auto &r : refs) {
    W p = I;
    do {
      S s = orient(r, p);
      for (int a : J) {
        swap(s[0], s[a]);
        P q = J;
        do {
          Moves h;
          h.init(s[0], q);
          auto it = indexer.find(h.put(s[0]));
          if (it == indexer.end())
            continue;
          hit++;
          kept += it->second.insert(h.apply(s)).second;
        } while (next_permutation(q.begin(), q.end()));
        swap(s[0], s[a]);
      }
    } while (next_permutation(p.begin(), p.end()));
  }
  cout << "setup " << refs.size() << " " << indexer.size() << " " << hit << " "
       << kept << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}

#define CENSUS6_LIBRARY
#include "census6.cpp"
using Census::Par;
using Census::Sq;
using U = uint64_t;
using FiveT = array<T, 5>;

using Duo = array<S, 2>;
using K = array<Sq, 6>;
S rearrange(const S &s, V p) {
  S t;
  for (int i : J)
    for (int x = 0; x < 7; x++)
      for (int y = 0; y < 7; y++) {
        V a{x, y, s[i][7 * x + y]};
        t[i][7 * a[p[0]] + a[p[1]]] = a[p[2]];
      }
  return t;
}
Duo canonical(S a, S b) {
  assert(a[0] == b[0]);
  V p{0, 1, 2};
  Duo key{};
  key[0][0].fill(255);
  do {
    S u = rearrange(a, p), v = rearrange(b, p);
    P perm = J;
    do {
      Moves h;
      h.init(u[0], perm);
      if (h.put(u[0]) > key[0][0])
        continue;
      Duo t{h.apply(u), h.apply(v)};
      if (t[1] < t[0])
        swap(t[0], t[1]);
      if (t < key)
        key = t;
    } while (next_permutation(perm.begin(), perm.end()));
  } while (next_permutation(p.begin(), p.end()));
  return key;
}

set<Duo> both;
// A and B are fixed, respectively, in the first and the second slice.
// Recover the coordinates of the T layer in the first slice.
void meet(const vector<string> &paths) {
  build(paths);
  LL compatible = 0;
  for (auto &r : refs)
    for (int u : I) {
      S a = orient(r, order(u));
      for (int b : J) {
        swap(a[0], a[b]);
        Moves h;
        h.init(a[0], J);
        auto it = indexer.find(h.put(a[0]));
        assert(it != indexer.end());
        auto inv = h.inv();
        for (auto &t : it->second) {
          S v = inv.apply(t);
          assert(v[0] == a[0]);
          both.insert(canonical(a, v));
          compatible++;
        }
        swap(a[0], a[b]);
      }
    }
  cout << "matches " << compatible << " normalized " << both.size() << endl;
}
Sq behind(const S &s) {
  Sq L{};
  for (int u : J)
    for (int v : J) {
      int z = 63;
      for (auto &r : s)
        z &= ~(1 << r[7 * u + v]);
      assert(__builtin_popcount(z) == 1);
      L[u][v] = __builtin_ctz(z);
    }
  return L;
}
struct Attempt {
  S s;
  Sq L;
  set<K> store;
  LL count = 0;
};
vector<Attempt> task;
struct Pair {
  int a, b;
};
vector<Pair> jobs;
struct Query {
  int target;
  P p;
  Par forward;
};
// In the representative of a Latin square face, pack 12 sets of
// five forbidden T layers in 60 bits. For each row permutation, mark
// the forbidden layers it avoids on that row.
struct Dict {
  int c;
  map<FiveT, int> labels;
  vector<FiveT> lists;
  vector<vector<Query>> q;
  vector<U> packed;
  LL faces = 0, passed = 0, count = 0;
  int chunks;
  void add(int which, const S &t, int fixed, Par u) {
    FiveT w;
    int at = 0;
    P p{};
    map<T, int> label;
    for (int j : J)
      if (j != fixed) {
        T r;
        r.fill(7);
        for (int x : J)
          for (int y : J) {
            int z = t[j][7 * x + y];
            if (z == 6)
              continue;
            V a{x, y, z};
            r[7 * u.f[0][a[u.p[0]]] + u.f[1][a[u.p[1]]]] = u.f[2][a[u.p[2]]];
          }
        w[at++] = r;
        assert(label.emplace(r, j).second);
      }
    sort(w.begin(), w.end());
    auto tt = labels.emplace(w, int(lists.size()));
    if (tt.second) {
      lists.push_back(w);
      q.emplace_back();
    }
    for (int i = 0; i < 5; i++)
      p[i] = label.at(w[i]);
    q[tt.first->second].push_back({which, p, Census::inverse(u)});
  }
  void prep() {
    chunks = (q.size() + 11) / 12;
    cout << "table " << c << " items " << lists.size() << " blocks " << chunks
         << endl;
    packed.resize(6 * 720 * chunks);
    for (int d = 0; d < (int)lists.size(); d++) {
      auto &w = lists[d];
      int base = d / 12, j = d % 12;
      for (int l = 0; l < 5; l++)
        for (int i : J) {
          U test = 0;
          for (int x : J)
            if (w[l][i * 7 + x] < 6)
              test |= U(1) << (6 * x + w[l][i * 7 + x]);
          U bit = U(1) << (5 * j + l);
          for (int p = 0; p < 720; p++)
            if (!(test & Census::masks[p]))
              packed[(720 * i + p) * chunks + base] |= bit;
        }
    }
  }
};
Dict ds[12];

map<pair<S, Sq>, int> codes;
int gettask(const S &s, Sq L) {
  auto r = codes.emplace(make_pair(s, L), task.size());
  if (!r.second)
    return r.first->second;
  Par h;
  auto &entry = Census::norm(L, h);
  auto w = Census::compose(entry.rev, h);
  int c = entry.orbit;
  assert(w.act(L) == Census::reps[c]);
  for (auto &p : Census::aut[c])
    ds[c].add(task.size(), s, 0, Census::compose(p, w));
  task.push_back({s, L, {}, 0});
  return r.first->second;
}
void initc(int argc, char **argv) {
  Census::prep();
  Census::classes();
  for (int c = 0; c < 12; c++)
    ds[c].c = c;
  assert(argc >= 3);
  meet(vector<string>(argv + 2, argv + argc));
  for (auto &b : both) {
    auto &s = b[0];
    auto &t = b[1];
    jobs.push_back({gettask(s, behind(t)), gettask(t, behind(s))});
  }
  LL n = 0;
  for (auto &d : ds)
    n += d.lists.size();
  cout << "pair classes " << jobs.size() << " tasks " << task.size()
       << " items " << n << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}

struct CheckH {
  const U *mask[5][6];

  int perm[5];
  Sq squares[5];

  inline U pull(int p, int index) {
    return mask[p][0][index] & mask[p][1][index] & mask[p][2][index] &
           mask[p][3][index] & mask[p][4][index] & mask[p][5][index];
  }
  void match(Dict &d, int item, int choice[5], int avail, int at) {
    if (at == 5) {
      d.count++;
      for (auto &r : d.q[item]) {
        auto &t = task[r.target];
        K cube;
        cube[0] = t.L;
        for (int i = 0; i < 5; i++)
          cube[r.p[perm[i]]] = r.forward.act(squares[i]);
        for (int u : J)
          for (int v : J) {
            int b = 0;
            for (int l : J) {
              int z = cube[l][u][v];
              b |= 1 << z;
              assert(t.s[l][u * 7 + v] != z);
            }
            assert(b == 63);
          }
        t.count++;
        t.store.insert(cube);
      }
      return;
    }
    for (int z = avail & choice[at]; z; z &= z - 1) {
      perm[at] = __builtin_ctz(z);
      match(d, item, choice, avail ^ (z & -z), at + 1);
    }
  }
  void run(Dict &d, const Census::Stack &s, int k, const Par &w) {
    // Normalize the marked face. For each of the other five faces,
    // six row tests intersect to give its allowed positions.
    d.faces++;
    int m = 0;
    for (int t : J)
      if (t != k) {
        squares[m] = w.act(s[t]);
        P a = Census::pack(squares[m]);
        for (int i : J)
          mask[m][i] = d.packed.data() + (720 * i + a[i]) * d.chunks;
        m++;
      }
    const U low = 0x84210842108421ULL;
    static_assert(__builtin_popcountll(low) == 12, "low");
    for (int i = 0; i < d.chunks; i++) {
      U q[5];
      U z = q[0] = pull(0, i);
      if (!z)
        continue;
      U v = z | z >> 1;
      U keep = low & (v | (v >> 2) | (z >> 4));
      for (int j = 1; j < 5 && keep; j++) {
        q[j] = z = pull(j, i);
        U a = z | z >> 1;
        keep &= a | (a >> 2) | (z >> 4);
      }
      for (; keep; keep &= keep - 1) {
        int b = __builtin_ctzll(keep), ch[5];
        d.passed++;
        for (int j = 0; j < 5; j++)
          ch[j] = (q[j] >> b) & 31;
        match(d, 12 * i + b / 5, ch, 31, 0);
      }
    }
  }
  void inspect(char *b) {
    Census::Stack r[4];
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          int z = *b++ - '0';
          assert(z >= 0 && z < 6);
          r[0][i][j][k] = r[1][j][i][k] = r[2][k][i][j] = z;
          r[3][z][i][j] = k;
        }
    for (int j : I)
      for (int i : J) {
        Par h;
        auto &x = Census::norm(r[j][i], h);
        Dict &d = ds[x.orbit];
        if (!d.chunks)
          continue;
        run(d, r[j], i, Census::compose(x.rev, h));
      }
  }
};
void classify(int argc, char **argv) {
  initc(argc, argv);
  for (auto &d : ds)
    d.prep();
  LL total = 0;
  for (int i = 0; i < 12; i++) {
    ifstream f(string(argv[1]) + "/c" + to_string(i) + ".bin", ios::binary);
    assert(f);
    char b[216];
    CheckH q;
    while (f.read(b, 216)) {
      q.inspect(b);
      total++;
    }
    assert(f.eof() && !f.gcount());
    LL s = 0;
    for (auto &d : ds)
      s += d.count;
    cout << "end " << i << " read " << total << " got " << s << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  assert(total == 264248);
  for (auto &d : ds)
    if (d.chunks)
      cout << "orb " << d.c << " faces " << d.faces << " passed " << d.passed
           << " hit " << d.count << endl;

  LL non = 0, best = 0, totalc = 0;
  for (int j = 0; j < (int)jobs.size(); j++) {
    auto &u = task[jobs[j].a];
    auto &v = task[jobs[j].b];
    LL a = u.store.size(), b = v.store.size();
    if (!a || !b)
      continue;
    non++;
    totalc += a * b;
    best = max(best, a * b);
    cout << "both " << j << " " << jobs[j].a << " " << jobs[j].b << " " << a
         << " " << b << " combos " << a * b << endl;
  }
  cout << "passing " << non << " combos " << totalc << " max " << best << endl;
}
namespace Dlx {
struct Solver {
  static constexpr int LIM = 18000;
  int above[LIM], below[LIM], col[LIM], row[LIM], prior[LIM], next[LIM],
      sz[LIM];
  int total, mandatory;
  long long nodes = 0;
  int chosen[330];
  void init(int need, int all) {
    total = all + 1;
    mandatory = need;
    for (int i = 0; i <= all; i++) {
      above[i] = below[i] = i;
      prior[i] = i <= need ? i - 1 : i;
      next[i] = i <= need ? i + 1 : i;
      sz[i] = 0;
    }
    prior[0] = need;
    next[need] = 0;
  }
  void add(int r, const vector<int> &t) {
    int a = total;
    for (int c : t) {
      int x = total++;
      assert(x < LIM && c >= 1 && c < a);
      col[x] = c;
      row[x] = r;
      above[x] = above[c];
      below[x] = c;
      below[above[x]] = x;
      above[c] = x;
      sz[c]++;
      prior[x] = x - 1;
      next[x] = x + 1;
    }
    prior[a] = total - 1;
    next[total - 1] = a;
  }
  void cover(int c) {
    next[prior[c]] = next[c];
    prior[next[c]] = prior[c];
    for (int x = below[c]; x != c; x = below[x])
      for (int y = next[x]; y != x; y = next[y]) {
        below[above[y]] = below[y];
        above[below[y]] = above[y];
        sz[col[y]]--;
      }
  }
  void uncover(int c) {
    for (int x = above[c]; x != c; x = above[x])
      for (int y = prior[x]; y != x; y = prior[y]) {
        below[above[y]] = above[below[y]] = y;
        sz[col[y]]++;
      }
    next[prior[c]] = prior[next[c]] = c;
  }
  template <class Accept> bool dfs(int n, Accept &test) {
    nodes++;
    if (!next[0])
      return test(chosen, n);
    int c = next[0];
    for (int j = next[c]; j; j = next[j])
      if (sz[j] < sz[c]) {
        c = j;
        if (sz[c] <= 1)
          break;
      }
    if (!sz[c])
      return false;
    cover(c);
    for (int x = below[c]; x != c; x = below[x]) {
      for (int y = next[x]; y != x; y = next[y])
        cover(col[y]);
      int h = n;
      if (row[x] >= 0)
        chosen[h++] = row[x];
      if (dfs(h, test))
        return true;
      for (int y = prior[x]; y != x; y = prior[y])
        uncover(col[y]);
    }
    uncover(c);
    return false;
  }
};
} // namespace Dlx

Dlx::Solver solver;
struct Point {
  int x, y, z;
  array<int, 3> edge;
};
vector<Point> points;
void initialize() {
  int labels[4][49] = {};
  int n = 0;
  for (int x = 0; x < 7; x++)
    for (int y = 0; y < 7; y++)
      for (int z = 0; z < 7; z++) {
        if ((x == 6) + (y == 6) + (z == 6) > 1)
          continue;
        Point p{x, y, z, {}};
        int k = 0;
        for (int t : {7 * x + y, 7 * x + z, 7 * y + z}) {
          int &v = labels[k][t];
          if (!v)
            v = ++n;
          p.edge[k++] = v;
        }
        points.push_back(p);
      }
  assert(points.size() == 324 && n == 144);
}
// Check one further A layer. B=0 supplies 48 fixed points and
// B=star supplies 36. Assign the remaining points to B=1,...,5.
int solve(const Attempt &u, const Attempt &v, const K &uh, const K &vh, int a) {
  int n = 0;
  solver.init(960, 960);
  solver.nodes = 0;
  for (int i = 0; i < (int)points.size(); i++) {
    auto p = points[i];
    int x = p.x, y = p.y, z = p.z;
    if (v.s[a][7 * x + y] == z || (x < 6 && y < 6 && vh[a][x][y] == z))
      continue;
    ++n;
    for (int b = 1; b < 6; b++) {
      if (u.s[b][7 * x + y] == z || (x < 6 && y < 6 && uh[b][x][y] == z))
        continue;
      vector<int> arr{n};
      for (int c : p.edge)
        arr.push_back(240 + (b - 1) * 144 + c);
      solver.add(i * 6 + b, arr);
    }
  }
  assert(n == 240);

  auto accept = [&](int *c, int n) {
    assert(n == 240);
    return true;
  };
  bool cut = solver.dfs(0, accept);
  return cut;
}

int main(int argc, char **argv) {
  classify(argc, argv);
  initialize();
  LL checked = 0, soluble = 0, nodes = 0;
  for (auto p : jobs) {
    auto &u = task[p.a];
    auto &v = task[p.b];
    for (auto &uh : u.store)
      for (auto &vh : v.store) {
        checked++;
        soluble += solve(u, v, uh, vh, 1);
        nodes += solver.nodes;
      }
  }
  cout << "checked " << checked << " soluble " << soluble << " nodes " << nodes
       << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  return soluble != 0;
}
