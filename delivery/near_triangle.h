#pragma once
// Shared definitions for the three missing Latin squares of a section.
#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <numeric>
namespace Near {
using namespace Census;
Sq swapout(Sq a, int q) {
  Sq b;
  for (int i : J)
    for (int j : J) {
      T x{i, j, a[i][j]};
      b[x[(q + 1) % 3]][x[(q + 2) % 3]] = x[q];
    }
  return b;
}
int common(const Sq &a, const Sq &b) {
  int c[6][6] = {}, n = 0;
  for (int i : J)
    for (int j : J)
      n += c[a[i][j]][b[i][j]]++;
  return n;
}
struct Mates {
  int price[720];
  vector<int> opt[6];
  int floor[7], ord[6], p[6];
  int goal;
  vector<pair<P, int>> list;
  void dfs(int depth, U used, int cost) {
    if (depth == 6) {
      list.push_back({packBoard(), cost});
      return;
    }
    int row = ord[depth];
    for (int j : opt[row]) {
      if (cost + price[j] + floor[depth + 1] > goal)
        break;
      if (used & masks[j])
        continue;
      p[row] = j;
      dfs(depth + 1, used | masks[j], cost + price[j]);
    }
  }
  P packBoard() const {
    Sq a;
    for (int i : J)
      for (int j : J)
        a[j][perm[p[i]][j]] = i;
    return pack(a);
  }
  void build(const Sq &a, int limit) {
    goal = limit;
    list.clear();
    for (int i : J)
      opt[i].clear();
    for (int h = 0; h < 720; h++) {
      int n[6] = {}, z = 0;
      for (int j : J)
        z += n[a[j][perm[h][j]]]++;
      price[h] = z;
      opt[perm[h][0]].push_back(h);
    }
    for (auto &v : opt)
      sort(v.begin(), v.end(),
           [&](int i, int j) { return price[i] < price[j]; });
    iota(ord, ord + 6, 0);
    sort(ord, ord + 6,
         [&](int i, int j) { return price[opt[i][0]] > price[opt[j][0]]; });
    floor[6] = 0;
    for (int j = 5; j >= 0; j--)
      floor[j] = floor[j + 1] + price[opt[ord[j]][0]];
    dfs(0, 0, 0);
  }
};
Mates db[12][3];
void mates() {
  for (int k = 0; k < 12; k++)
    for (int p : I)
      db[k][p].build(swapout(reps[k], p), 2);
}
// Change order and labels on the two arguments of a candidate mate.
// Output labels of that mate can always be chosen freely.
vector<Sq> generate(const Sq &a) {
  Par h;
  auto &r = norm(a, h);
  Par b = compose(r.rev, h);
  assert(b.act(a) == reps[r.orbit]);
  int k = 0;
  while (b.p[k] != 2)
    k++;
  int u = (k + 1) % 3, v = (k + 2) % 3;
  vector<Sq> out;
  for (auto &e : db[r.orbit][k].list) {
    assert(e.second == 2);
    auto w = unpack(e.first);
    Sq g;
    for (int i : J)
      for (int j : J) {
        int y = b.f[u][b.p[u] ? j : i], z = b.f[v][b.p[v] ? j : i];
        g[i][j] = w[y][z];
      }
    assert(common(g, a) == 2);
    out.push_back(g);
  }
  return out;
}
using Key = array<int, 14>;
// edge[i][j][x][d] is the symbol of column j in the missing
// square on i,j,D, with symbols x and d on i and D.
struct Face3 {
  Sq edge[3][3];
  void add(int i, int j, const Sq &a) {
    edge[i][j] = a;
    for (int b : J)
      for (int d : J)
        edge[j][i][a[b][d]][d] = b;
  }
  void load(const Sq &B, const Sq &A, const Sq &H) {
    add(2, 1, B);
    add(2, 0, A);
    add(1, 0, H);
  }
  void load(const Key &o) {
    P q, r;
    copy_n(o.begin() + 2, 6, q.begin());
    copy_n(o.begin() + 8, 6, r.begin());
    load(swapout(reps[o[0]], o[1]), unpack(q), unpack(r));
  }
  Key canon() {
    Key ans;
    ans.fill(1000);
    for (int i : I) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      Par h;
      auto &r = norm(edge[j][k], h);
      if (ans[0] < r.orbit)
        continue;
      Par b = compose(r.rev, h);
      for (auto &f : aut[r.orbit]) {
        Par g = compose(f, b);
        int t = 0;
        while (g.p[t] != 1)
          t++;
        int o = (t + 1) % 3, u = (t + 2) % 3;
        if (ans[0] == r.orbit && ans[1] < o)
          continue;
        int x = g.p[u] == 0 ? j : k, y = x == j ? k : j;
        Sq C, B;
        P w;
        auto &A = edge[x][i];
        auto &H = edge[y][i];
        int x0 = inv[look(g.f[u])][0];
        for (int d : J)
          w[A[x0][d]] = g.f[t][d];
        for (int a : J)
          for (int d : J) {
            C[g.f[u][a]][g.f[t][d]] = w[A[a][d]];
            B[g.f[o][a]][g.f[t][d]] = w[H[a][d]];
          }
        Key key;
        key[0] = r.orbit;
        key[1] = o;
        auto q = pack(C), p = pack(B);
        copy(q.begin(), q.end(), key.begin() + 2);
        copy(p.begin(), p.end(), key.begin() + 8);
        ans = min(ans, key);
      }
    }
    return ans;
  }
  int score(int i) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    return common(edge[i][j], edge[i][k]);
  }
};

} // namespace Near
