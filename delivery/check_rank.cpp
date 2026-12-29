#ifdef NDEBUG
#error Keep assertions enabled for verification
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using B = unsigned char;
using Perm = array<B, 6>;
using Space = array<Perm, 5>;
using VI = vector<int>;
const Perm id = {1, 2, 3, 4, 5, 6};
int inv[7] = {0, 1, 4, 5, 2, 3, 6};

vector<Perm> all, ray;
bool zero(Perm p) {
  for (B x : p)
    if (x)
      return false;
  return true;
}
Perm erase(Perm v, const Perm &b, int j) {
  int c = (7 - v[j]) % 7;
  for (int i = 0; i < 6; i++)
    v[i] = (v[i] + c * b[i]) % 7;
  return v;
}
Perm reduce(Perm v, const Space &x) {
  for (int j = 0; j < 5; j++)
    if (x[j][j] && v[j])
      v = erase(v, x[j], j);
  return v;
}
bool add(Space &x, Perm v) {
  v = reduce(v, x);
  if (zero(v))
    return false;
  int k = 0;
  while (!v[k])
    k++;
  assert(k < 5);
  int c = inv[v[k]];
  for (B &z : v)
    z = z * c % 7;
  for (int j = 0; j < 5; j++)
    if (x[j][k])
      x[j] = erase(x[j], v, k);
  x[k] = v;
  return true;
}
set<Space> spaces[5];
void prepare(int upto) {
  Perm p = id;
  do {
    all.push_back(p);
    if (p[0] == 1)
      ray.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  Space init{};
  add(init, id);
  spaces[1].insert(init);
  for (int d = 2; d <= upto; d++)
    for (auto z : spaces[d - 1])
      for (auto p : ray) {
        Space b = z;
        if (add(b, p))
          spaces[d].insert(b);
      }
}

struct Strip {
  array<int, 7> a;
};
struct RowSolver {
  Space V;
  VI perm;
  vector<Strip> lines;
  VI by[7][720];
  int masks[6];
  Strip active;
  long long calls = 0;
  int next[720][7][6];
  void setup(Space z) {
    perm.clear();
    V = z;
    for (int i = 0; i < 720; i++)
      if (zero(reduce(all[i], z)))
        perm.push_back(i);
    for (int i : perm)
      for (int h = 0; h < 7; h++)
        for (int j = 0; j < 6; j++)
          next[i][h][j] = 1 << ((all[i][j] + h) % 7);
  }
  void walk(int h) {
    calls++;
    if (h == 7) {
      lines.push_back(active);
      return;
    }
    for (int i : perm) {
      auto &row = next[i][h];
      bool ok = true;
      for (int j = 0; j < 6; j++)
        if (row[j] & masks[j]) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      active.a[h] = i;
      for (int j = 0; j < 6; j++)
        masks[j] ^= row[j];
      walk(h + 1);
      for (int j = 0; j < 6; j++)
        masks[j] ^= row[j];
    }
  }
  void compute(bool full) {
    lines.clear();
    fill(masks, masks + 6, 0);
    if (full) {
      walk(0);
      for (auto &u : by)
        for (auto &c : u)
          c.clear();
      for (int i = 0; i < (int)lines.size(); i++)
        for (int j = 0; j < 7; j++)
          by[j][lines[i].a[j]].push_back(i);
    } else {
      active.a[0] = 0;
      for (int j = 0; j < 6; j++)
        masks[j] = 1 << id[j];
      walk(1);
    }
  }
} G;

int R[7], C[7], grid[7][7], row[7], col[7], bound[7][720], usedR[6], usedC[6];
long long dfsrow[8], dfscol[8], fills, built;

void found() {
  built++;
  int n = 0;
  bool truth[1296] = {}, p3[4][216] = {};
  long long pc[4][4][36] = {};
  for (int i = 1; i <= 6; i++)
    for (int j = 1; j <= 6; j++) {
      int k = grid[i][j];
      int x = G.lines[R[i]].a[k];
      assert(G.lines[C[j]].a[k] == x);
      for (int v = 0; v < 6; v++) {
        int z = (k + all[x][v]) % 7;
        if (!z)
          continue;
        int a[] = {i - 1, j - 1, v, z - 1};
        n++;
        int b = 0;
        for (int r : a)
          b = b * 6 + r;
        truth[b] = true;
        for (int l = 0; l < 4; l++) {
          int t = 0;
          for (int h = 0; h < 4; h++)
            if (h != l)
              t = t * 6 + a[h];
          assert(!p3[l][t]);
          p3[l][t] = true;
          for (int h = 0; h < l; h++)
            pc[l][h][a[l] * 6 + a[h]]++;
        }
      }
    }
  assert(n == 180);
  for (int l = 0; l < 4; l++)
    for (int j = 0; j < l; j++)
      for (long long v : pc[l][j])
        assert(v == 5);
  cout << "unexpected rank at most 3" << endl;
  exit(3);
}
void fillgrid(int left) {
  fills++;
  if (!left) {
    found();
    return;
  }
  int m = 7, r = 0, c = 0, f = 0;
  for (int i = 2; i <= 6; i++)
    for (int j = 1; j <= 6; j++)
      if (!grid[i][j]) {
        int v = 126 & ~(row[i] | col[j]), mask = 0;
        for (; v; v &= v - 1) {
          int h = __builtin_ctz(v);
          if (G.lines[R[i]].a[h] == G.lines[C[j]].a[h])
            mask |= 1 << h;
        }
        int n = __builtin_popcount(mask);
        if (!n)
          return;
        if (n < m) {
          m = n;
          r = i;
          c = j;
          f = mask;
        }
      }
  for (int t = f; t; t &= t - 1) {
    int h = __builtin_ctz(t);
    grid[r][c] = h;
    row[r] |= 1 << h;
    col[c] |= 1 << h;
    fillgrid(left - 1);
    row[r] ^= 1 << h;
    col[c] ^= 1 << h;
    grid[r][c] = 0;
  }
}
void use(int *mask, const Perm &p) {
  for (int j = 0; j < 6; j++)
    mask[j] ^= 1 << p[j];
}
bool fits(int *mask, const Perm &p) {
  for (int j = 0; j < 6; j++)
    if (mask[j] >> p[j] & 1)
      return false;
  return true;
}
void rows(int t) {
  dfsrow[t]++;
  if (t == 7) {
    for (int j = 1; j <= 6; j++) {
      grid[1][j] = j;
      col[j] = 1 << j;
    }
    fillgrid(30);
    return;
  }
  int k = 7;
  while (k > 1 && (usedR[0] >> (k - 1) & 1))
    k--;
  assert(k > 1);
  for (int u : G.perm)
    if (all[u][0] == k - 1 && fits(usedR, all[u])) {
      use(usedR, all[u]);
      for (int j : G.by[0][u]) {
        auto &x = G.lines[j].a;
        bool ok = true;
        for (int h = 1; h <= 6; h++)
          if (!bound[h][x[h]]) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        R[t] = j;
        for (int h = 1; h <= 6; h++)
          bound[h][x[h]]--;
        rows(t + 1);
        for (int h = 1; h <= 6; h++)
          bound[h][x[h]]++;
      }
      use(usedR, all[u]);
    }
}
void columns(int j) {
  dfscol[j]++;
  auto &x = G.lines[R[1]].a;
  if (j == 7) {
    for (int h = 1; h <= 6; h++) {
      for (int s = 1; s <= 6; s++)
        bound[h][G.lines[C[s]].a[h]]++;
      assert(bound[h][x[h]] > 0);
      bound[h][x[h]]--;
    }
    rows(2);
    for (int h = 1; h <= 6; h++) {
      bound[h][x[h]]++;
      for (int s = 1; s <= 6; s++)
        bound[h][G.lines[C[s]].a[h]]--;
    }
    return;
  }
  for (int b : G.by[j][x[j]]) {
    int p = G.lines[b].a[0];
    if (!fits(usedC, all[p]))
      continue;
    C[j] = b;
    use(usedC, all[p]);
    columns(j + 1);
    use(usedC, all[p]);
  }
}

int main() {
  const int d = 3;
  prepare(d);
  cout << "spaces " << d << " " << spaces[d].size() << endl;
  int i = 0, non = 0;
  long long strips = 0, maxstrips = 0;
  auto stats = [&]() {
    cout << "checked " << i << " pass " << non << " nonconstant " << strips
         << " max " << maxstrips << " calls " << G.calls << " cols ";
    for (auto x : dfscol)
      cout << x << " ";
    cout << "rows ";
    for (auto x : dfsrow)
      cout << x << " ";
    cout << " fills " << fills << " found " << built << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  };
  for (auto &z : spaces[d]) {
    i++;
    G.setup(z);
    G.compute(false);
    assert(G.lines.size() >= 1);
    if (G.lines.size() > 1) {
      non++;
      strips += G.lines.size() - 1;
      maxstrips = max(maxstrips, (long long)G.lines.size() - 1);
      {
        G.compute(true);
        for (int r : G.by[0][0]) {
          auto &seq = G.lines[r].a;
          if (*max_element(seq.begin(), seq.end()) == 0)
            continue;
          R[1] = r;
          use(usedR, id);
          columns(1);
          use(usedR, id);
        }
      }
    }
  }
  stats();
  assert(spaces[3].size() == 1827 && i == 1827 && non == 434 && strips == 3234);
  assert(dfscol[7] == 1523474 && dfsrow[7] == 208302 && !built);
  cout << "No slice of rank at most three." << endl;
}
