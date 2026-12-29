#define TRI_LIBRARY
#include "check_tri_norm.cpp"
#include "tri_slice.h"
// Use only verified automorphisms to identify equivalent relative column
// orders.
namespace Stacking {
struct Motion {
  W p, g;
  bool operator<(const Motion &m) const {
    return p < m.p || (p == m.p && g < m.g);
  }
  Motion mul(const Motion &m) const {
    Motion a;
    for (int i : I) {
      a.p[i] = m.p[p[i]];
      a.g[i] = comp[g[i]][m.g[p[i]]];
    }
    return a;
  }
  Motion inverse() const {
    Motion u;
    for (int i : I) {
      u.p[p[i]] = i;
      u.g[p[i]] = inv[g[i]];
    }
    return u;
  }
};
vector<Motion> auts[100];
void prepare() {
  Four::init();
  for (auto &sl : all) {
    Normal::Chart q;
    q.prepare(sl.k, sl.h);
    Normal::Slice z;
    for (int i = 0; i < 180; i++)
      z[i] = number(sl.cells[i]);
    assert(is_sorted(z.begin(), z.end()));
    auto m = q.signs(z);
    auto v = Normal::motions(q, q);
    for (auto &u : v) {
      auto w = u.image(m) ^ m;
      int y;
      q.minimize(w, y);
      if (w || u.apply(z, y) != z)
        continue;
      Motion t;
      t.p = u.p;
      for (int i : I) {
        V a;
        for (int j : J) {
          int d = u.perm[i][j % 3];
          a[j] = d + 3 * (j / 3 ^ (y >> (3 * i + d) & 1));
        }
        t.g[i] = num(a);
        assert(t.g[i] < 48);
      }
      for (auto &a : sl.cells) {
        W b;
        for (int i : I)
          b[i] = group[t.g[i]][a[t.p[i]]];
        assert(sl.z[b[0]][b[1]][b[2]] == b[3]);
      }
      auts[sl.id].push_back(t);
    }
    assert(auts[sl.id].size() * sl.deg == v.size() * 4);
  }
}

using LL = long long;
using Index = uint16_t;
using Q = array<Index, 720>;
using Vec = array<U, 720>;
constexpr int N = 720;
struct Map {
  int a, b;
  int value(int x) const { return comp[a][comp[x][inv[b]]]; }
  Map after(Map d) const { return Map{comp[a][d.a], comp[b][d.b]}; }
  Map rev() const { return Map{inv[a], inv[b]}; }
};
// Relabel a single deficit square, keeping the two-symbol parts intact.
struct LineNorm {
  int type;
  W g{};
};
vector<V> normal;
map<V, LineNorm> memo;
LineNorm reduced(V key) {
  auto it = memo.find(key);
  if (it != memo.end())
    return it->second;
  V best;
  best.fill(720);
  W g{};
  for (int i = 0; i < 48; i++)
    for (int j = 0; j < 48; j++) {
      int k = comp[i][inv[key[group[inv[j]][0]]]];
      V q;
      for (int t : J)
        q[t] = comp[k][comp[key[group[inv[j]][t]]][inv[i]]];
      if (q < best)
        best = q, g = {i, j, k, 0};
    }
  int id = find(normal.begin(), normal.end(), best) - normal.begin();
  if (id == int(normal.size()))
    normal.push_back(best);
  LineNorm r{id, g};
  memo.emplace(key, r);
  return r;
}
using Defect = array<LineNorm, 4>;
Defect getdef(const Slice &s) {
  Defect c;
  for (int i : I) {
    int x[3], k = 0;
    for (int j : I)
      if (j != i)
        x[k++] = j;
    V row[6];
    for (auto &a : row)
      a.fill(-1);
    for (auto &t : s.cells)
      if (t[i] == 6) {
        row[t[x[1]]][t[x[0]]] = t[x[2]];
      }
    V key;
    for (int j : J) {
      for (int z : row[j])
        assert(z >= 0);
      key[j] = num(row[j]);
      assert(key[j] < 48);
    }
    LineNorm h = reduced(key);
    c[i].type = h.type;
    for (int j = 0; j < 3; j++)
      c[i].g[x[j]] = h.g[j];
  }
  return c;
}
Vec pattern{};
struct Set {
  U forbid;
  uint32_t start;
  int n;
};
// Maps of the first two symbols index all maps of the third that avoid a
// collision.
struct Relation {
  vector<Set> v;
  int id[720][720];
  vector<Index> pool;
  vector<Index> non[720];
  int family;
  void create(int a, int b, int tag) {
    family = tag;
    const V &u = normal[a], &w = normal[b];
    map<U, int> seen;
    v.push_back({0, 0, 0});
    LL edges = 0;
    int largest = 0;
    for (int i = 0; i < N; i++) {
      U mask[6][6];
      for (int s : J)
        for (int t : J)
          mask[s][t] = pattern[comp[u[t]][comp[i][inv[w[s]]]]];
      for (int j = 0; j < N; j++) {
        U m = 0;
        for (int s : J)
          m |= mask[s][group[j][s]];
        auto found = seen.find(m);
        int idx;
        if (found == seen.end()) {
          uint32_t start = pool.size();
          for (int d = 0; d < N; d++)
            if (!(pattern[d] & m))
              pool.push_back(d);
          int n = int(pool.size() - start);
          if (n) {
            idx = v.size();
            v.push_back({m, start, n});
          } else
            idx = 0;
          largest = max(largest, n);
          seen.emplace(m, idx);
        } else
          idx = found->second;
        id[i][j] = idx;
        if (idx)
          non[i].push_back(j), edges += v[idx].n;
      }
    }
    int cells = 0;
    for (auto &s : non)
      cells += s.size();
    cout << "family " << tag << " cells " << cells << " candidates " << edges
         << " masks " << v.size() << " saved " << pool.size() << " largest "
         << largest << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
Relation *rel[4][4];
vector<W> roles;
Defect defs[72][24];

struct Task {
  int a, b, index;
};
vector<Task> jobs;
void plan() {
  prepare();
  assert(all.size() == 72);
  W p = I;
  do {
    roles.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (int a = 0; a < 72; a++)
    for (int k = 0; k < 24; k++) {
      Slice r;
      r.reorder(all[a], roles[k]);
      defs[a][k] = getdef(r);
    }
  for (int a = 0; a < 72; a++)
    for (int b = a; b < 72; b++)
      for (int k = 0; k < 24; k++) {
        Motion m{roles[k], W{}};
        W best = m.p;
        for (auto &ga : auts[a])
          for (auto &gb : auts[b]) {
            auto t = ga.mul(m).mul(gb);
            best = min(best, t.p);
            if (a == b)
              best = min(best, t.inverse().p);
          }
        if (best == m.p)
          jobs.push_back({a, b, k});
      }
  cout << "orbits " << jobs.size() << " kinds " << normal.size() << " memo "
       << memo.size() << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  for (int i = 0; i < N; i++)
    for (int j : J)
      pattern[i] |= U(1) << (j * 6 + group[i][j]);
  assert(normal.size() <= 4);
  for (int i = 0; i < (int)normal.size(); i++)
    for (int j = 0; j < (int)normal.size(); j++) {
      rel[i][j] = new Relation;
      rel[i][j]->create(i, j, i * normal.size() + j);
    }
}
struct Counts {
  LL pairs = 0, trips = 0, last = 0, candidates = 0, hits = 0, found = 0;
  LL passed[5] = {}, answers[5] = {};
  void print(int job) {
    cout << "jobs " << job << " pairs " << pairs << " triples " << trips
         << " live " << last << " tries " << candidates << " holes " << hits
         << " aligned";
    for (LL x : passed)
      cout << " " << x;
    cout << " found " << found << " aligned";
    for (LL x : answers)
      cout << " " << x;
    cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
Counts Global;
ofstream output;
// Use the map coordinates of missing-axis 3 for columns 0,1,2,
// and missing-axis 2 for column 3. Tables move between these coordinates.
struct Orbit {
  Relation *r[4];
  Map t[4][4], raw[4];
  Q step[4][4], decode[4], last[3][3];
  Vec marks[3][3];
  int z[6][6][6], w[6][6][6];
  V to[4][720];
  Task task;
  W p;
  void setup(Task q) {
    task = q;
    p = roles[q.index];
    const auto &u = defs[q.a][0], &v = defs[q.b][q.index];
    for (int i : I) {
      r[i] = rel[u[i].type][v[i].type];
      for (int j : I)
        if (j != i)
          t[i][j] = Map{u[i].g[j], v[i].g[j]};
    }
    for (int j : I) {
      raw[j] = t[j == 3 ? 2 : 3][j].rev();
      for (int a = 0; a < N; a++) {
        for (int i : I)
          if (i != j)
            step[i][j][a] = t[i][j].after(raw[j]).value(a);
        decode[j][a] = raw[j].value(a);
        copy_n(group[decode[j][a]].begin(), 6, to[j][a].begin());
      }
    }
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++)
        for (int a = 0; a < N; a++) {
          int d = t[j][3].after(t[i][3].rev()).value(a);
          last[i][j][a] = d;
          marks[i][j][a] = pattern[d];
        }
    Slice b;
    b.reorder(all[q.b], p);
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          z[i][j][k] = all[q.a].z[i][j][k];
          w[i][j][k] = b.z[i][j][k];
          assert(z[i][j][k] >= 0 && w[i][j][k] >= 0);
        }
  }
  void test(int a, int b, int c, int d) {
    Global.hits++;
    int same = (a < 48) + (b < 48) + (c < 48) + (d < 48);
    Global.passed[same]++;
    auto &g0 = to[0][a];
    auto &g1 = to[1][b];
    auto &g2 = to[2][c];
    auto &g3 = group[decode[3][d]];
    for (int i : J)
      for (int j : J) {
        int *s = z[g0[i]][g1[j]], *v = w[i][j];
        for (int k : J)
          if (s[g2[k]] == g3[v[k]])
            return;
      }
    Global.found++;
    Global.answers[same]++;
    W h{decode[0][a], decode[1][b], decode[2][c], decode[3][d]};
    for (auto &row : all[task.b].cells) {
      W u;
      for (int j : I)
        u[j] = group[h[j]][row[p[j]]];
      assert(all[task.a].z[u[0]][u[1]][u[2]] != u[3]);
    }
    output << task.a << " " << task.b;
    for (int x : p)
      output << " " << x;
    for (int x : h)
      output << " " << x;
    output << "\n";
  }
  template <int i, int j, int k>
  inline void cross(int a, int b, int c, const Set &x, const Set &y,
                    const Set &z) {
    auto t = r[i]->pool.data() + x.start;
    Global.candidates += x.n;
    for (int q = 0; q < x.n; q++) {
      auto v = t[q];
      if ((marks[i][j][v] & y.forbid) || (marks[i][k][v] & z.forbid))
        continue;
      test(a, b, c, last[i][2][v]);
    }
  }
  void solve() {
    const Set *options[4];
    for (int i : I)
      options[i] = r[i]->v.data();
    for (int a = 0; a < N; a++) {
      const int *f1 = r[1]->id[step[1][0][a]], *f2 = r[2]->id[step[2][0][a]];
      int id1[N];
      for (int c = 0; c < N; c++)
        id1[c] = f1[step[1][2][c]];
      for (int b : r[3]->non[a]) {
        int z2 = f2[step[2][1][b]];
        if (!z2)
          continue;
        Global.pairs++;
        auto &z = options[2][z2];
        auto &w = options[3][r[3]->id[a][b]];
        const int *f0 = r[0]->id[step[0][1][b]];
        auto v = r[3]->pool.data() + w.start;
        Global.trips += w.n;
        for (int j = 0; j < w.n; j++) {
          int c = v[j];
          int z1 = id1[c];
          if (!z1)
            continue;
          int z0 = f0[step[0][2][c]];
          if (!z0)
            continue;
          auto &x = options[0][z0];
          auto &y = options[1][z1];
          Global.last++;
          if (x.n <= y.n && x.n <= z.n)
            cross<0, 1, 2>(a, b, c, x, y, z);
          else if (y.n <= z.n)
            cross<1, 0, 2>(a, b, c, y, x, z);
          else
            cross<2, 0, 1>(a, b, c, z, x, y);
        }
      }
    }
  }
};
struct Ref {
  int a, b;
  Motion m;
  bool operator<(const Ref &r) const {
    if (a != r.a)
      return a < r.a;
    if (b != r.b)
      return b < r.b;
    return m < r.m;
  }
};
void reduce(string name, string out) {
  set<Ref> seen;
  int n = 0;
  Pair z;
  ifstream f(name);
  assert(f);
  ofstream result(out);
  assert(result);
  while (z.read(f)) {
    n++;
    Motion m{z.p, z.h}, best = m;
    for (auto &s : auts[z.a])
      for (auto &t : auts[z.b]) {
        auto v = s.mul(m).mul(t);
        best = min(best, v);
        if (z.a == z.b)
          best = min(best, v.inverse());
      }
    z.p = best.p;
    z.h = best.g;
    z.expand();
    seen.insert({z.a, z.b, best});
  }
  map<int, int> freq;
  for (auto &p : seen) {
    result << p.a << " " << p.b;
    for (auto r : p.m.p)
      result << " " << r;
    int same = 0;
    for (auto v : p.m.g) {
      result << " " << v;
      same += v < 48;
    }
    freq[same]++;
    result << "\n";
  }
  cout << "read " << n << " reduced " << seen.size() << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  for (auto p : freq)
    cout << p.first << " aligned axes: " << p.second << endl;
}
void run(string in, string raw, string out, int start, int limit) {
  init(in);
  plan();
  output.open(raw);
  assert(output);
  int k = 0;
  for (auto q : jobs) {
    if (k < start) {
      k++;
      continue;
    }
    if (limit > 0 && k >= start + limit)
      break;
    Orbit st;
    st.setup(q);
    st.solve();
    k++;
    if ((k - start) % 100 == 0 || k - start <= 5 || k == int(jobs.size())) {
      output.flush();
      Global.print(k);
    }
  }
  Global.print(k);
  output.close();
  assert(output);
  reduce(raw, out);
}
} // namespace Stacking
int main(int argc, char **argv) {
  assert(argc >= 4);
  Stacking::run(argv[1], argv[2], argv[3], argc > 4 ? atoi(argv[4]) : 0,
                argc > 5 ? atoi(argv[5]) : 0);
  return 0;
}
