#include "tri_slice.h"
// For each remaining ordinary face, enumerate 48-sets covering all 144 lines,
// then check for a partition into four such sets. Finally synchronize colors.
namespace Stacking {
using LL = long long;
using Bit = array<U, 3>;
using Root = array<int, 3>;
using LS = array<unsigned char, 48>;
using Choice = array<int, 4>;
using Plane = array<int, 36>;
struct Table {
  int id;
  Plane p[6];
  bool read(istream &f) {
    string word;
    if (!(f >> id >> word))
      return false;
    assert(word.size() == 216);
    for (int a : J)
      for (int x = 0; x < 36; x++) {
        int v = word[36 * a + x] - '0';
        assert(v >= 0 && v < 6);
        p[a][x] = v;
      }
    return true;
  }
};
int index(int i, int j, int k) { return 49 * i + 7 * j + k; }
Root coords(int x) { return {x / 49, x / 7 % 7, x % 7}; }
bool disjoint(const Bit &a, const Bit &b) {
  return !((a[0] & b[0]) | (a[1] & b[1]) | (a[2] & b[2]));
}
int first(U z) { return __builtin_ctzll(z); }
struct Problem {
  int pos[343], inv[192], seen, n;
  int cubes[144][4], count[144];
  Root triple[192];
  Bit ban[192];
  int degree[144];
  int used[144], times;
  int active[192], sel[48];
  int avail[144], unused[144];
  vector<Bit> solutions;
  LL nodes, links, success;
  void create(const Pair &p, int d, const Plane &h) {
    fill(pos, pos + 343, -1);
    fill(count, count + 144, 0);
    for (int i = 0; i < 343; i++) {
      auto r = coords(i);
      if ((r[0] == 6) + (r[1] == 6) + (r[2] == 6) <= 1)
        pos[i] = 0;
    }
    for (const Slice *s : {static_cast<const Slice *>(&all[p.a]), &p.v}) {
      int c = 0;
      for (auto &r : s->cells)
        if (r[0] == d) {
          int t = index(r[1], r[2], r[3]);
          assert(pos[t] == 0);
          pos[t] = -1;
          c++;
        }
      assert(c == 48);
    }
    for (int i : J)
      for (int j : J) {
        int t = index(i, j, h[6 * i + j]);
        assert(pos[t] == 0);
        pos[t] = -1;
      }
    n = 0;
    for (int k = 0; k < 343; k++)
      if (pos[k] == 0) {
        int u = n++;
        pos[k] = u;
        inv[u] = k;
        auto r = coords(k);
        for (int j = 0; j < 3; j++) {
          int a = 48 * j + 7 * r[(j + 1) % 3] + r[(j + 2) % 3];
          assert(a < 48 * (j + 1) && count[a] < 4);
          cubes[a][count[a]++] = u;
          triple[u][j] = a;
        }
      }
    assert(n == 192);
    for (int z : count)
      assert(z == 4);
    for (int i = 0; i < 192; i++) {
      Bit t{};
      for (int c : triple[i])
        for (int v : cubes[c])
          t[v >> 6] |= U(1) << (v & 63);
      ban[i] = t;
    }
  }
  int head[5], prev[144], next[144];
  int empty;
  void remove(int c) {
    int d = degree[c], x = prev[c], y = next[c];
    if (x < 0)
      head[d] = y;
    else
      next[x] = y;
    if (y >= 0)
      prev[y] = x;
  }
  void add(int c) {
    int d = degree[c], y = head[d];
    prev[c] = -1;
    next[c] = y;
    if (y >= 0)
      prev[y] = c;
    head[d] = c;
  }
  void walk(int depth, Bit open, Bit picked) {
    nodes++;
    if (head[0] >= 0)
      return;
    if (depth == 48) {
      solutions.push_back(picked);
      return;
    }
    int d = 1;
    while (d <= 4 && head[d] < 0)
      d++;
    assert(d <= 4);
    int c = head[d];
    int n = 0;
    for (int row : cubes[c])
      if (open[row >> 6] >> (row & 63) & 1) {
        n++;
        for (int t : triple[row])
          remove(t), used[t] = 1;
        Bit t = open, b = picked;
        b[row >> 6] |= U(1) << (row & 63);
        int affected[30];
        int m = 0;
        for (int k = 0; k < 3; k++) {
          U z = open[k] & ban[row][k];
          t[k] ^= z;
          for (; z; z &= z - 1) {
            int y = 64 * k + first(z);
            for (int v : triple[y])
              if (!used[v]) {
                affected[m++] = v;
                remove(v);
                degree[v]--;
                add(v);
              }
          }
        }
        if (head[0] < 0)
          walk(depth + 1, t, b);
        while (m) {
          int v = affected[--m];
          remove(v);
          degree[v]++;
          add(v);
        }
        for (int t : triple[row])
          used[t] = 0, add(t);
      }
    assert(n == d);
  }
  void generate() {
    fill(head, head + 5, -1);
    fill(used, used + 144, 0);
    for (int i = 0; i < 144; i++) {
      degree[i] = 4;
      add(i);
    }
    nodes = 0;
    solutions.clear();
    walk(0, Bit{~U(0), ~U(0), ~U(0)}, Bit{});
  }
  vector<Choice> classes;
  void partition(bool firstOnly = false) {
    classes.clear();
    links = success = 0;
    int n = solutions.size();
    vector<int> group[4];
    for (int i = 0; i < n; i++) {
      int m = 0;
      for (int j : I) {
        int x = cubes[0][j];
        if (solutions[i][x >> 6] >> (x & 63) & 1)
          group[j].push_back(i), m++;
      }
      assert(m == 1);
    }
    W ord = I;
    sort(ord.begin(), ord.end(),
         [&](int i, int j) { return group[i].size() < group[j].size(); });
    for (int a : group[ord[0]]) {
      vector<int> rest[3];
      bool ok = true;
      for (int k = 0; k < 3; k++) {
        for (int b : group[ord[k + 1]])
          if (disjoint(solutions[a], solutions[b]))
            rest[k].push_back(b), links++;
        if (rest[k].empty()) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      for (int b : rest[0])
        for (int c : rest[1])
          if (disjoint(solutions[b], solutions[c])) {
            Bit t{};
            for (int k = 0; k < 3; k++)
              t[k] = ~(solutions[a][k] | solutions[b][k] | solutions[c][k]);
            int d = -1;
            for (int z : rest[2])
              if (solutions[z] == t) {
                assert(d < 0);
                d = z;
              }
            assert(d >= 0);
            success++;
            classes.push_back({a, b, c, d});
            if (firstOnly)
              return;
          }
    }
  }
  using Big = array<U, 6>;
  vector<array<Big, 4>> images;
  void convert() {
    images.clear();
    for (auto a : classes) {
      array<Big, 4> q{};
      for (int i : I)
        for (int j = 0; j < 3; j++)
          for (U w = solutions[a[i]][j]; w; w &= w - 1) {
            int x = inv[64 * j + first(w)];
            q[i][x / 64] |= U(1) << (x % 64);
          }
      images.push_back(q);
    }
  }
};
bool hit(const Problem::Big &a, const Problem::Big &b) {
  for (int i : J)
    if (a[i] & b[i])
      return true;
  return false;
}

using Tuple = array<Problem::Big, 4>;
struct Assembly {
  vector<Tuple> alt[6];
  V order;
  int ord[6];
  W color[6];
  LL nodes[7] = {}, comp = 0;
  bool dfs(int depth) {
    nodes[depth]++;
    if (depth == 6)
      return true;
    int a = order[depth];
    W h = I;
    for (int x = 0; x < (int)alt[a].size(); x++) {
      const Tuple &z = alt[a][x];
      int allowed[4] = {15, 15, 15, 15};
      for (int t = 0; t < depth; t++) {
        int b = order[t];
        const Tuple &w = alt[b][ord[b]];
        for (int i : I)
          for (int j : I)
            if (allowed[i] >> j & 1) {
              comp++;
              if (hit(z[j], w[color[b][i]]))
                allowed[i] ^= 1 << j;
            }
      }
      if (!allowed[0] || !allowed[1] || !allowed[2] || !allowed[3])
        continue;
      h = I;
      ord[a] = x;
      do {
        bool ok = true;
        for (int i : I)
          if (!(allowed[i] >> h[i] & 1)) {
            ok = false;
            break;
          }
        if (ok) {
          color[a] = h;
          if (dfs(depth + 1))
            return true;
        }
      } while (depth && next_permutation(h.begin(), h.end()));
    }
    return false;
  }
  bool solve() {
    order = J;
    stable_sort(order.begin(), order.end(),
                [&](int i, int j) { return alt[i].size() < alt[j].size(); });
    return dfs(0);
  }
  void dump(const Pair &p, const string &file) {
    ofstream f(file);
    assert(f);
    int n = 0;
    auto emit = [&](W x, int y) {
      for (int i : x)
        if (i == 6)
          return;
      for (int i : x)
        f << i << ",";
      f << y << "\n";
      n++;
    };
    for (auto &x : all[p.a].cells)
      emit(x, 0);
    for (auto &x : p.v.cells)
      emit(x, 1);
    for (int a : J)
      for (int i : I) {
        auto &b = alt[a][ord[a]][color[a][i]];
        for (int j : J)
          for (U w = b[j]; w; w &= w - 1) {
            auto r = coords(64 * j + first(w));
            emit({a, r[0], r[1], r[2]}, i + 2);
          }
      }
    assert(n == 1080);
  }
};

void control(int id) {
  Pair p;
  p.a = id;
  const auto &s = all.at(id);
  Plane missing;
  fill(missing.begin(), missing.end(), -1);
  p.v.n = 0;
  for (auto &line : p.v.z)
    for (auto &row : line)
      for (int &i : row)
        i = -1;
  for (auto x : s.cells) {
    if (x[0] == 6)
      missing[6 * x[1] + x[2]] = x[3];
    else
      x[0] = (x[0] + 5) % 6;
    p.v.set(x);
  }
  for (int x : missing)
    assert(x >= 0 && x < 6);
  Assembly ass;
  for (int a : J) {
    Problem g;
    g.create(p, a, missing);
    g.generate();
    g.partition();
    g.convert();
    vector<Problem::Big> expected;
    for (int z = 2; z < 6; z++) {
      Problem::Big t{};
      for (auto x : s.cells)
        if (x[0] == (a + z) % 6) {
          int i = index(x[1], x[2], x[3]);
          t[i >> 6] |= U(1) << (i & 63);
        }
      expected.push_back(t);
    }
    sort(expected.begin(), expected.end());
    int found = 0;
    for (auto &v : g.images) {
      vector<Problem::Big> test(v.begin(), v.end());
      sort(test.begin(), test.end());
      if (test == expected) {
        found++;
        ass.alt[a].push_back(v);
      }
    }
    cout << "control " << id << " layer " << a << " nodes " << g.nodes
         << " colors " << g.solutions.size() << " links " << g.links
         << " splits " << g.success << " intended " << found << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    assert(found == 1);
  }
  bool ok = ass.solve();
  assert(ok);
  ass.alt[5] = ass.alt[1];
  ass.alt[4] = ass.alt[1];
  ass.alt[3] = ass.alt[1];
  ass.alt[2] = ass.alt[1];
  ok = ass.solve();
  assert(!ok);
  cout << "control passed" << endl;
}
void validate(const Table &t) {
  int v[4][216] = {};
  for (int a : J)
    for (int b : J)
      for (int c : J) {
        W x = {a, b, c, t.p[a][6 * b + c]};
        for (int i : I) {
          int k = 0;
          for (int j : I)
            if (i != j)
              k = 6 * k + x[j];
          assert(v[i][k]++ == 0);
        }
      }
}
void run(const string &pairs, const string &cube, const string &output, int lim,
         bool detail) {
  ifstream in(pairs), f(cube);
  assert(in && f);
  // Keep permutations only. An expanded slice is much larger and is
  // only needed for the current identifier in the cube file.
  struct Description {
    int a, b;
    W p, h;
  };
  vector<Description> descriptions;
  Pair pair;
  while (pair.read(in))
    descriptions.push_back({pair.a, pair.b, pair.p, pair.h});
  Table t;
  int cnt = 0;
  LL level[7] = {}, nodes[7] = {}, edges = 0, finds = 0, links = 0, classes = 0,
     visits = 0, cachehits = 0;
  map<Plane, vector<Tuple>> cached[6];
  int last = -1;
  LL nstored = 0;
  auto stats = [&]() {
    cout << "cases " << cnt << " survived";
    for (auto x : level)
      cout << " " << x;
    cout << " cache " << cachehits << " DFS " << visits << " colors " << finds
         << " links " << links << " parts " << classes;
    cout << " stack";
    for (auto x : nodes)
      cout << " " << x;
    cout << " comparisons " << edges << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  };
  while ((lim <= 0 || cnt < lim) && t.read(f)) {
    validate(t);
    assert(t.id >= 0);
    if (last != t.id) {
      const auto &d = descriptions.at(t.id);
      pair.a = d.a;
      pair.b = d.b;
      pair.p = d.p;
      pair.h = d.h;
      pair.expand();
    }
    if (t.id != last || nstored > 20000) {
      for (auto &v : cached)
        v.clear();
      nstored = 0;
      last = t.id;
    }
    cnt++;
    level[0]++;
    Assembly ass;
    bool ok = true;
    for (int a : J) {
      auto it = cached[a].find(t.p[a]);
      if (it == cached[a].end()) {
        Problem g;
        g.create(pair, a, t.p[a]);
        g.generate();
        g.partition();
        g.convert();
        visits += g.nodes;
        finds += g.solutions.size();
        links += g.links;
        classes += g.success;
        if (detail)
          cout << t.id << " " << a << " nodes " << g.nodes << " colors "
               << g.solutions.size() << " links " << g.links << " splits "
               << g.success << " time " << double(clock()) / CLOCKS_PER_SEC
               << endl;
        nstored += g.images.size() + 1;
        it = cached[a].emplace(t.p[a], move(g.images)).first;
      } else
        cachehits++;
      if (it->second.empty()) {
        ok = false;
        break;
      }
      level[a + 1]++;
      ass.alt[a] = it->second;
    }
    if (ok) {
      bool found = ass.solve();
      for (int i = 0; i <= 6; i++)
        nodes[i] += ass.nodes[i];
      edges += ass.comp;
      if (found) {
        cout << "found at " << t.id << ", cube number " << cnt << endl;
        ass.dump(pair, output);
        stats();
        return;
      }
    }
    if ((cnt & (cnt - 1)) == 0 || !(cnt % 1000))
      stats();
  }
  stats();
}
} // namespace Stacking
int main(int argc, char **argv) {
  using namespace Stacking;
  assert(argc >= 3);
  init(argv[1]);
  if (argc == 3) {
    control(atoi(argv[2]));
    return 0;
  }
  assert(argc >= 5);
  run(argv[2], argv[3], argv[4], argc > 5 ? atoi(argv[5]) : 0,
      argc > 6 ? atoi(argv[6]) != 0 : false);
  return 0;
}
