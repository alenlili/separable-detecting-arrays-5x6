#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
namespace C54 {
using U = uint64_t;
using X = array<int, 5>;
using P = array<unsigned char, 81>;
using W = array<unsigned char, 243>;
using S = array<int, 3>;
using L = array<int, 6>;
int pot[6] = {1, 3, 9, 27, 81, 243};
X row[243];
S perm[6];
L cover[81];
P base, current;
map<P, int> type;
vector<P> rep;
map<P, set<W>> seen;
vector<W> rep5;
ofstream dst;
U checked, nodes;
vector<P> all(int k) {
  assert(1 <= k && k <= 4);
  if (k == 1) {
    vector<P> v;
    for (int i = 0; i <= 2; i++)
      for (int j = 0; j <= 2 - i; j++) {
        P a{};
        a[0] = i;
        a[1] = j;
        a[2] = 2 - i - j;
        v.push_back(a);
      }
    return v;
  }
  auto small = all(k - 1);
  vector<P> v;
  int m = pot[k - 1];
  for (auto &a : small)
    for (auto &b : small) {
      P c{};
      bool ok = true;
      for (int j = 0; j < m; j++) {
        int z = 2 - a[j] - b[j];
        if (z < 0) {
          ok = false;
          break;
        }
        c[j] = a[j];
        c[m + j] = b[j];
        c[2 * m + j] = z;
      }
      if (ok)
        v.push_back(c);
    }
  return v;
}
template <class Fn> void group(Fn visit) {
  array<int, 4> a = {0, 1, 2, 3};
  do {
    for (int u = 0; u < 1296; u++) {
      int z = u;
      int f[4][3];
      for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 3; j++)
          f[i][j] = pot[a[i]] * perm[z % 6][j];
        z /= 6;
      }
      array<int, 81> mv;
      for (int j = 0; j < 81; j++) {
        auto x = row[j];
        mv[j] = f[0][x[0]] + f[1][x[1]] + f[2][x[2]] + f[3][x[3]];
      }
      visit(mv);
    }
  } while (next_permutation(a.begin(), a.end()));
}
vector<array<int, 81>> action;
void init() {
  S p = {0, 1, 2};
  int n = 0;
  do {
    perm[n++] = p;
  } while (next_permutation(p.begin(), p.end()));
  for (int i = 0; i < 243; i++) {
    auto &x = row[i];
    for (int j = 0; j < 5; j++)
      x[j] = i / pot[j] % 3;
    if (i >= 81)
      continue;
    int h = 0;
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < j; k++) {
        cover[i][h] = h * 9 + 3 * x[j] + x[k];
        h++;
      }
  }
  group([](const array<int, 81> &mv) { action.push_back(mv); });
  auto v = all(4);
  for (auto &q : v)
    if (!type.count(q)) {
      int t = rep.size();
      rep.push_back(q);
      for (auto &mv : action) {
        P z;
        for (int i = 0; i < 81; i++)
          z[mv[i]] = q[i];
        type[z] = t;
      }
    }
  assert(v.size() == type.size());
  cout << "four columns, index 2: " << v.size() << " classes " << rep.size()
       << endl;
}
void add(W g) {
  if (!seen[base].insert(g).second)
    return;
  int id = rep5.size();
  cout << "new " << id << " repeated " << count(g.begin(), g.end(), 2)
       << " projections";
  rep5.push_back(g);
  for (int v = 0; v < 243; v++)
    for (int i = 0; i < g[v]; i++) {
      for (int c : row[v])
        dst << c;
    }
  dst << endl;
  for (int j = 0; j < 5; j++) {
    W w{};
    for (int i = 0; i < 243; i++)
      if (g[i]) {
        int v = i + (pot[4] - pot[j]) * (row[i][j] - row[i][4]);
        w[v] = g[i];
      }
    P p;
    for (int i = 0; i < 81; i++)
      p[i] = w[i] + w[i + 81] + w[i + 162];
    auto t = type.at(p);
    cout << " " << t;
    auto &b = rep[t];
    for (auto &mv : action) {
      int k = 0;
      while (k < 81 && b[mv[k]] == p[k])
        k++;
      if (k < 81)
        continue;
      for (auto &f : perm) {
        W v;
        for (int x = 0; x < 3; x++)
          for (int z = 0; z < 81; z++)
            v[81 * f[x] + mv[z]] = w[81 * x + z];
        seen[b].insert(v);
      }
    }
  }
  cout << endl;
}
// Each slice is a multiset subarray of base. Enumerate the two
// entries above each of the nine (column 1,column 0) assignments.
int cap[54];
int opt[9][9], deg[9], track[9];
vector<P> list;
bool place(int i) {
  auto &a = cover[i];
  for (int k = 1; k < 6; k++)
    if (!cap[a[k]])
      return false;
  for (int k = 1; k < 6; k++)
    cap[a[k]]--;
  current[i]++;
  return true;
}
void undo(int i) {
  current[i]--;
  for (int k = 1; k < 6; k++)
    cap[cover[i][k]]++;
}
void dfs(int d) {
  nodes++;
  if (d == 9) {
    list.push_back(current);
    return;
  }
  int k = track[d];
  for (int i = 0; i < deg[k]; i++) {
    int h = opt[k][i];
    if (!place(h))
      continue;
    for (int j = i + (base[h] == 1); j < deg[k]; j++) {
      int e = opt[k][j];
      if (!place(e))
        continue;
      dfs(d + 1);
      undo(e);
    }
    undo(h);
  }
}
void solve(int k) {
  base = rep[k];
  list.clear();
  fill_n(deg, 9, 0);
  fill_n(cap, 54, 2);
  for (int i = 0; i < 81; i++)
    if (base[i]) {
      int j = cover[i][0];
      opt[j][deg[j]++] = i;
    }
  iota(track, track + 9, 0);
  sort(track, track + 9, [](int i, int j) { return deg[i] < deg[j]; });
  dfs(0);
  cout << "test " << k << " lists " << list.size() << " nodes " << nodes
       << " time " << (double)clock() / CLOCKS_PER_SEC << endl;
  vector<array<U, 4>> masks;
  for (auto &w : list) {
    array<U, 4> sig{};
    for (int i = 0; i < 81; i++)
      if (w[i]) {
        sig[i / 64] |= U(1) << (i % 64);
        if (w[i] == base[i])
          sig[2 + i / 64] |= U(1) << (i % 64);
      }
    masks.push_back(sig);
  }
  U local = 0;
  for (int i = 0; i < (int)list.size(); i++) {
    const auto &a = masks[i];
    for (int j = i; j < (int)list.size(); j++) {
      const auto &b = masks[j];
      if ((a[0] & b[2]) | (a[1] & b[3]) | (a[2] & b[0]) | (a[3] & b[1]))
        continue;
      local++;
      W w;
      for (int h = 0; h < 81; h++) {
        w[h] = list[i][h];
        w[h + 81] = list[j][h];
        assert(base[h] >= w[h] + w[h + 81]);
        w[h + 162] = base[h] - w[h] - w[h + 81];
      }
      add(w);
    }
  }
  checked += local;
  cout << "result " << k << " feasible " << local << " ordered "
       << seen[base].size() << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
} // namespace C54
int main(int argc, char **argv) {
  using namespace C54;
  assert(argc == 2);
  dst.open(argv[1]);
  assert(dst);
  init();
  for (int k = 0; k < (int)rep.size(); k++)
    solve(k);
  cout << "count " << checked << " final " << rep5.size() << endl;
  assert(rep5.size() == 4);
}
