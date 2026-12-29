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
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
namespace Binary {
using U = uint64_t;
using LL = long long;
using W = array<int, 4>;
using A = array<int, 3>;
using C = array<A, 4>;
using B = array<int, 6>;
const W I = {0, 1, 2, 3};
const A J = {0, 1, 2};

const int p[] = {1, 3, 9, 27, 81};
int eCount = 8;
int labels[12] = {0, 0, 3, 5, 9, 6, 10, 12};
int pc(int x) { return __builtin_popcount(x); }
int low(int x) { return __builtin_ctz(x); }
int dig(int x, int i) { return x / p[i] % 3; }
int cut(int x, int i) { return x % p[i] + x / (p[i] * 3) * p[i]; }
int flag(int x, int j) { return (x >> j) & 1; }
U key(int i, int j) { return U(1) << (4 * (3 * i + j)); }
struct Layer {
  int mask;
  U sums;
};
vector<Layer> layers[10];
unordered_map<U, vector<int>> indexBySums[10];
void prep(int i, int mask, int n, U sums) {
  if (n + 9 - i < 6)
    return;
  if (i == 9) {
    layers[n].push_back({mask, sums});
    indexBySums[n][sums].push_back(mask);
    return;
  }
  prep(i + 1, mask, n, sums);
  for (int s : J) {
    int forbid = 0;
    for (int a : J)
      forbid |=
          (1 << (9 * s + 3 * (i / 3) + a)) | (1 << (9 * s + 3 * a + i % 3));
    if (!(mask & forbid))
      prep(i + 1, mask | (1 << (9 * s + i)), n + 1,
           sums + key(0, i % 3) + key(1, i / 3) + key(2, s));
  }
}
map<C, vector<A>> shapes;
const vector<A> &generate(C m) {
  auto it = shapes.find(m);
  if (it != shapes.end())
    return it->second;
  auto &v = shapes[m];
  U target = 0;
  for (int i : J)
    for (int j : J)
      target += key(i, j) * m[i][j];
  auto &ix = indexBySums[m[3][2]];
  for (auto &x : layers[m[3][0]])
    for (auto &y : layers[m[3][1]])
      if (!(x.mask & y.mask)) {
        auto t = ix.find(target - x.sums - y.sums);
        if (t != ix.end())
          for (int z : t->second)
            if (!(z & (x.mask | y.mask)))
              v.push_back({x.mask, y.mask, z});
      }
  cout << "sizes";
  for (auto &t : m) {
    cout << " ";
    for (int a : t)
      cout << a;
  }
  cout << " count " << v.size() << endl;
  return v;
}
using Mark = array<int, 4>;
vector<Mark> cases;
int orig[4][10];
void marks() {
  prep(0, 0, 0, 0);
  for (int i : I) {
    int k = 0;
    for (int m = 0; m < 256; m++)
      if (pc(m) == 3) {
        bool ok = true;
        for (int j = 0; j < 8; j++)
          if (flag(m, j) && flag(labels[j], i))
            ok = false;
        if (ok)
          orig[i][k++] = m;
      }
    assert(k == 10);
  }
  set<Mark> seen;
  for (int k = 0; k < 10000; k++) {
    Mark m;
    int a = k;
    for (int i : I)
      m[i] = orig[i][a % 10], a /= 10;
    if (seen.count(m))
      continue;
    W q = I;
    do {
      for (int swap = 0; swap < 2; swap++) {
        Mark n{};
        for (int j = 0; j < 8; j++) {
          int y = 0;
          for (int i : I)
            y |= flag(labels[j], q[i]) << i;
          int g = j < 2 ? j ^ swap : find(labels, labels + 8, y) - labels;
          assert(g < 8);
          for (int i : I)
            n[i] |= flag(m[q[i]], j) << g;
        }
        seen.insert(n);
      }
    } while (next_permutation(q.begin(), q.end()));
    cases.push_back(m);
  }
  assert(seen.size() == 10000);
  cout << "cases " << cases.size() << endl;
}
int E[12];
bool construct(W q) {
  fill(E, E + 8, 0);
  for (int i : I) {
    int a = 0, b = 1;
    for (int j = 0; j < 8; j++) {
      if (flag(labels[j], i))
        E[j] += p[i] * a++;
      else if (!flag(q[i], j))
        E[j] += p[i] * b++;
    }
    assert(a == 3 && b == 3);
  }
  for (int j = 0; j < 8; j++)
    for (int k = 0; k < j; k++) {
      int diff = 0;
      for (int i : I)
        diff += flag(labels[j] ^ labels[k], i) || dig(E[j], i) != dig(E[k], i);
      if (diff <= 1)
        return false;
    }
  return true;
}
struct Option {
  B lack;
  array<unsigned char, 22> points;
};
struct Block {
  int tag, n;
  B other, need;
  vector<Option> opt;
  void extend(int b) {
    tag = b;
    opt.clear();
    assert(pc(b) % 2 == (eCount == 8));
    int ban[4] = {};
    C m{};
    for (int i : I)
      for (int j : J) {
        int e = 0, r = 0;
        for (int a = 0; a < eCount; a++)
          if (!flag(b ^ labels[a], i) && dig(E[a], i) == j) {
            e++;
            r += (pc(b ^ labels[a]) == 3);
          }
        assert(e == 1 || e == 3 || (eCount == 12 && e == 5));
        m[i][j] = (15 - e) / 2 + r;
      }
    for (int j = 0; j < eCount; j++)
      if (pc(b ^ labels[j]) == 1) {
        int i = low(b ^ labels[j]);
        ban[i] |= 1 << cut(E[j], i);
      }
    n = m[0][0] + m[0][1] + m[0][2];
    assert(n >= 20 && n <= 22);
    if (eCount == 8)
      assert(n == (pc(b) == 1 ? 21 : 22));
    C sorted{};
    W pos = I;
    array<A, 4> perm;
    for (int i : I) {
      perm[i] = J;
      sort(perm[i].begin(), perm[i].end(),
           [&](int x, int y) { return m[i][x] < m[i][y]; });
      for (int k : J)
        sorted[i][k] = m[i][perm[i][k]];
      assert(sorted[i][0] >= 6 && sorted[i][2] <= 8);
      assert(sorted[i][0] + sorted[i][1] + sorted[i][2] == n);
    }
    sort(pos.begin(), pos.end(),
         [&](int i, int j) { return sorted[i] < sorted[j]; });
    C norm;
    for (int i : I)
      norm[i] = sorted[pos[i]];
    int mv[81];
    for (int r = 0; r < 81; r++) {
      int u = 0;
      for (int i : I)
        u += p[pos[i]] * perm[pos[i]][dig(r, i)];
      mv[r] = u;
    }
    int idxs[81][6], t = 0;
    for (int j : I)
      for (int i : I)
        if (i < j) {
          int a = 15 ^ (1 << i) ^ (1 << j);
          other[t] = b ^ a;
          need[t] = 0;
          for (int u = 0; u < 9; u++)
            need[t] += 1 << (3 * u);
          for (int r = 0; r < 81; r++)
            idxs[r][t] = 3 * (dig(r, i) + 3 * dig(r, j));
          for (int z = 0; z < eCount; z++)
            if (((b ^ labels[z]) & (15 ^ a)) == 0)
              need[t] += 1 << idxs[E[z]][t];
          t++;
        }
    for (auto &x : generate(norm)) {
      Option o{};
      bool ok = true;
      int at = 0;
      for (int j : J)
        for (int h = x[j]; h && ok; h &= h - 1) {
          int u = mv[low(h) + j * 27];
          for (int i : I)
            if (flag(ban[i], cut(u, i))) {
              ok = false;
              break;
            }
          if (ok)
            o.points[at++] = u;
        }
      if (!ok)
        continue;
      assert(at == n);
      int three = 0;
      for (int i = 0; i < 9; i++)
        three += 3 << (3 * i);
      for (int i = 0; i < 6 && ok; i++) {
        int val = three;
        for (int j = 0; j < n; j++)
          val -= 1 << idxs[o.points[j]][i];
        for (int j = 0; j < 9; j++)
          if (((val >> (3 * j)) & 7) > ((need[i] >> (3 * j)) & 7)) {
            ok = false;
            break;
          }
        o.lack[i] = val;
      }
      if (ok)
        opt.push_back(o);
    }
  }
} block[16];

using Range = array<vector<int>, 16>;
int tags[] = {1, 2, 4, 7, 8, 11, 13, 14};
LL nodes[9] = {};
int choice[16];
LL hits;
int recognized;
set<W> controlRows;
ofstream sols;
void found() {
  hits++;
  vector<W> pts;
  auto add = [&](int b, int r) {
    W a;
    for (int i : I)
      a[i] = dig(r, i) + 3 * flag(b, i);
    pts.push_back(a);
  };
  for (int j = 0; j < eCount; j++)
    add(labels[j], E[j]);
  for (int b : tags) {
    auto &g = block[b];
    auto &o = g.opt[choice[b]];
    for (int j = 0; j < g.n; j++)
      add(b, o.points[j]);
  }
  assert(pts.size() == 180);
  for (int i : I)
    for (int j : I)
      if (j < i) {
        int v[6][6] = {};
        for (auto w : pts)
          v[w[i]][w[j]]++;
        for (auto &r : v)
          for (int n : r)
            assert(n == 5);
      }
  for (int i : I) {
    int y[216] = {};
    for (auto w : pts) {
      int u = 0;
      for (int j : I)
        if (j != i)
          u = 6 * u + w[j];
      assert(!y[u]++);
    }
  }
  if (eCount == 12) {
    recognized += set<W>(pts.begin(), pts.end()) == controlRows;
    return;
  }
  sort(pts.begin(), pts.end());
  sols << hits - 1 << " 0 0 0 ";
  for (auto w : pts)
    for (int t : w)
      sols << t;
  sols << "\n";
}
void dfs(Range &r, int used, int d) {
  nodes[d]++;
  if (d == 8) {
    found();
    return;
  }
  int i = -1;
  for (int k : tags)
    if (!flag(used, k) && (i < 0 || r[k].size() < r[i].size()))
      i = k;
  auto &g = block[i];
  Range next;
  for (int a : r[i]) {
    auto &u = g.opt[a];
    bool ok = true;
    for (int z = 0; z < 6; z++) {
      int b = g.other[z];
      if (flag(used, b))
        continue;
      auto &v = next[b];
      v.clear();
      int want = g.need[z] - u.lack[z];
      assert(block[b].other[z] == i && block[b].need[z] == g.need[z]);
      for (int m : r[b])
        if (block[b].opt[m].lack[z] == want)
          v.push_back(m);
      if (v.empty()) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    if (!flag(used, 15 ^ i))
      next[15 ^ i] = r[15 ^ i];
    choice[i] = a;
    dfs(next, used | (1 << i), d + 1);
  }
}

void control(string path) {
  ifstream f(path);
  assert(f);
  int n = 0;
  W row;
  char comma;
  while (f >> row[0] >> comma >> row[1] >> comma >> row[2] >> comma >> row[3]) {
    int b = 0, x = 0;
    for (int i : I) {
      assert(row[i] >= 0 && row[i] < 6);
      b |= (row[i] / 3) << i;
      x += row[i] % 3 * p[i];
    }
    controlRows.insert(row);
    n++;
    if (pc(b) % 2) {
      assert(eCount < 12);
      labels[eCount] = b;
      E[eCount] = x;
      eCount++;
    }
  }
  assert(f.eof() && n == 180 && controlRows.size() == 180 && eCount == 12);
  for (auto &t : tags)
    t ^= 1;
  Range r;
  for (int b : tags) {
    auto &g = block[b];
    g.extend(b);
    for (int j = 0; j < int(g.opt.size()); j++)
      r[b].push_back(j);
  }
  dfs(r, 0, 0);
  cout << "control " << recognized << " hits " << hits << endl;
  assert(recognized == 1);
}
void run(int from, int end) {
  int pass = 0;
  for (int i = from; i < int(cases.size()) && i < end; i++) {
    if (!construct(cases[i]))
      continue;
    Range r;
    bool ok = true;
    for (int b : tags) {
      auto &g = block[b];
      g.extend(b);
      for (int j = 0; j < int(g.opt.size()); j++)
        r[b].push_back(j);
      if (g.opt.empty())
        ok = false;
    }
    if (ok)
      dfs(r, 0, 0);
    pass++;
    cout << "case " << i << " sizes";
    for (int b : tags)
      cout << " " << block[b].opt.size();
    cout << " hits " << hits << " time " << double(clock()) / CLOCKS_PER_SEC
         << endl;
  }
  cout << "pass " << pass << " nodes";
  for (auto v : nodes)
    cout << " " << v;
  cout << " hits " << hits << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
} // namespace Binary
int main(int argc, char **argv) {
  using namespace Binary;
  assert(argc == 3);
  sols.open(argv[1]);
  assert(sols);
  marks();
  run(0, cases.size());
  sols.close();
  assert(sols);
  assert(hits == 0);
  eCount = 0;
  control(argv[2]);
}
