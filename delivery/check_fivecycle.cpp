#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
namespace Dlx {

struct Solver {
  static constexpr int LIM = 7200;
  int above[LIM], below[LIM], col[LIM], row[LIM], prior[LIM], next[LIM],
      sz[LIM];
  int total, mandatory;
  long long nodes = 0;
  int chosen[1024];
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
#include <ctime>
#include <fstream>
#include <map>
#include <set>
using W = array<int, 4>;
const W I{0, 1, 2, 3};
using LL = long long;
using R = array<int, 3>;
Dlx::Solver ds;
map<W, int> line;
vector<W> points;
W step(W x, int a = 1) {
  for (int &i : x)
    if (i < 5)
      i = (i + a) % 5;
  return x;
}
W canon(W x) {
  for (int v : x)
    if (v < 5)
      return step(x, 5 - v);
  return x;
}
LL total;
ofstream out;
R normalize(R q, W p, int k) {
  int e[4][4] = {};
  int t = 0;
  for (int a = 1; a < 4; a++)
    for (int b = a + 1; b < 4; b++)
      e[a][b] = q[t++], e[b][a] = 5 - e[a][b];
  t = 0;
  for (int a = 1; a < 4; a++)
    for (int b = a + 1; b < 4; b++)
      q[t++] = (10 + e[p[0]][p[a]] + e[p[a]][p[b]] - e[p[0]][p[b]]) * k % 5;
  return q;
}
bool minimal(R q) {
  W p = I;
  do {
    for (int h = 1; h < 5; h++)
      if (normalize(q, p, h) < q)
        return false;
  } while (next_permutation(p.begin(), p.end()));
  return true;
}

int stabilize(const vector<W> &rows, R r) {
  int e[4][4] = {}, t = 0;
  for (int i = 1; i < 4; i++)
    for (int j = i + 1; j < 4; j++)
      e[i][j] = r[t++], e[j][i] = 5 - e[i][j];
  W p = I;
  int same = 0;
  do {
    for (int h = 1; h < 5; h++)
      if (normalize(r, p, h) == r) {
        vector<W> w;
        for (auto &x : rows) {
          W y;
          for (int i : I)
            y[i] = (x[p[i]] == 5) ? 5 : ((x[p[i]] + 5 - e[p[0]][p[i]]) * h) % 5;
          w.push_back(y);
        }
        sort(w.begin(), w.end());
        if (w < rows)
          return 0;
        same += (w == rows);
      }
  } while (next_permutation(p.begin(), p.end()));
  return same;
}

LL rawtotal = 0;
void solve(R r) {
  int c[4][4] = {};
  c[1][2] = r[0];
  c[1][3] = r[1];
  c[2][3] = r[2];
  int m = line.size();
  ds.init(m, m);
  ds.nodes = 0;
  for (int i = 0; i < int(points.size()); i++) {
    W x = points[i];
    vector<int> finite;
    bool star = false;
    for (int a : I) {
      if (x[a] < 5)
        finite.push_back(a);
      if (x[a] == 6)
        star = true;
    }
    if (!star && finite.size() == 2) {
      int a = finite[0], b = finite[1];
      if (x[b] != c[a][b])
        continue;
    }
    if (!star && finite.size() <= 1)
      continue;
    vector<int> idx;
    bool ok = true;
    for (int j : I) {
      W z = x;
      z[j] = 7;
      z = canon(z);
      if (step(z) == z && step(x) != x)
        ok = false;
      idx.push_back(line.at(z));
    }
    if (ok)
      ds.add(i, idx);
  }
  LL old = total;
  auto visit = [&](int *sel, int d) {
    assert(d * 4 == m && m == 272);
    vector<W> rows;
    for (int j = 0; j < d; j++) {
      W w = points[sel[j]];
      if (*max_element(w.begin(), w.end()) == 6)
        continue;
      assert(step(w) != w);
      for (int i = 0; i < 5; i++)
        rows.push_back(step(w, i));
    }
    assert(rows.size() == 180);
    sort(rows.begin(), rows.end());
    rawtotal++;
    int s = stabilize(rows, r);
    if (!s)
      return false;
    out << total << " 0 0 " << 5 * s << " ";
    for (auto &w : rows)
      for (int u : w)
        out << u;
    out << "\n";
    total++;
    return false;
  };
  ds.dfs(0, visit);
  out.flush();
  assert(out);
  cout << r[0] << r[1] << r[2] << " nodes " << ds.nodes << " hits "
       << total - old << " partial " << rawtotal << " total " << total
       << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  out.open(argv[1]);
  assert(out);
  for (int t = 0; t < 2401; t++) {
    int k = t;
    W x;
    for (int &i : x)
      i = k % 7, k /= 7;
    if (count(x.begin(), x.end(), 6) > 1 || canon(x) != x)
      continue;
    points.push_back(x);
    for (int j : I) {
      W z = x;
      z[j] = 7;
      z = canon(z);
      int h = line.size() + 1;
      line.emplace(z, h);
    }
  }
  cout << "orbits " << points.size() << " lines " << line.size() << endl;
  for (int a = 0; a < 125; a++) {
    R r{a / 25, a / 5 % 5, a % 5};
    if (minimal(r))
      solve(r);
  }
}
