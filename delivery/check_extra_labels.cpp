#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
// A signed list of words is used only to prescribe triple counts.
// We enumerate simple supports and test a necessary condition on weights.
namespace Support {
using U = uint64_t;
using X = array<int, 5>;
using P = array<unsigned char, 81>;
using S = array<int, 3>;
using M = array<int, 81>;
using L = array<int, 6>;
using B = array<U, 2>;
int pot[6] = {1, 3, 9, 27, 81, 243};
X row[243];
S perm[6];
L cover[81];
vector<M> acts;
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
      M mv;
      for (int j = 0; j < 81; j++) {
        auto x = row[j];
        mv[j] = f[0][x[0]] + f[1][x[1]] + f[2][x[2]] + f[3][x[3]];
      }
      acts.push_back(mv);
    }
  } while (next_permutation(a.begin(), a.end()));
}
using D = vector<pair<int, int>>;
int weight(const D &v) {
  int n = 0;
  for (auto &x : v)
    n += x.second;
  return n;
}
// Arrays of dimension k with axis sums 2 plus the projected excess.
vector<P> all(int k, const D &e) {
  if (k == 1) {
    vector<P> v;
    int z = 2 + weight(e);
    assert(z >= 0);
    for (int i = 0; i <= z; i++)
      for (int j = 0; j <= z - i; j++) {
        P a{};
        a[0] = i;
        a[1] = j;
        a[2] = z - i - j;
        v.push_back(a);
      }
    return v;
  }
  int m = pot[k - 1], need[27];
  fill_n(need, m, 2);
  D split[3];
  for (auto &p : e) {
    auto x = p.first;
    need[x % m] += p.second;
    split[x / m].push_back({x % m, p.second});
  }
  S q = {0, 1, 2};
  sort(q.begin(), q.end(),
       [&](int x, int y) { return weight(split[x]) < weight(split[y]); });
  auto A = all(k - 1, split[q[0]]), B = all(k - 1, split[q[1]]);
  vector<P> v;
  for (auto &a : A)
    for (auto &b : B) {
      P r{};
      bool ok = true;
      for (int j = 0; j < m; j++) {
        int h = need[j] - a[j] - b[j];
        if (h < 0) {
          ok = false;
          break;
        }
        r[j + m * q[0]] = a[j];
        r[j + m * q[1]] = b[j];
        r[j + m * q[2]] = h;
      }
      if (ok)
        v.push_back(r);
    }
  return v;
}
int cap[54], degree[9], chooseN[9], opts[9][9], ord[9];
B cur;
U nodes, raw, live;
int marks;
vector<B> choices[2];
void run(int d, int next, int rem) {
  nodes++;
  if (d == 9) {
    choices[marks].push_back(cur);
    return;
  }
  int g = ord[d];
  if (rem == 0) {
    if (d == 8)
      run(9, 0, 0);
    else
      run(d + 1, 0, chooseN[ord[d + 1]]);
    return;
  }
  for (int i = next; i <= degree[g] - rem; i++) {
    int t = opts[g][i];
    auto &h = cover[t];
    if (!cap[h[1]] || !cap[h[2]] || !cap[h[3]] || !cap[h[4]] || !cap[h[5]])
      continue;
    for (int j = 1; j < 6; j++)
      cap[h[j]]--;
    cur[t >> 6] ^= U(1) << (t & 63);
    run(d, i + 1, rem - 1);
    cur[t >> 6] ^= U(1) << (t & 63);
    for (int j = 1; j < 6; j++)
      cap[h[j]]++;
  }
}
void fill_choices(const P &p, int more, int k) {
  choices[k].clear();
  marks = k;
  fill_n(degree, 9, 0);
  fill_n(cap, 54, 2);
  fill_n(chooseN, 9, 2);
  if (more >= 0) {
    chooseN[cover[more][0]]++;
    for (int z : cover[more])
      cap[z]++;
  }
  for (int i = 0; i < 81; i++)
    if (p[i]) {
      int k = cover[i][0];
      opts[k][degree[k]++] = i;
    }
  iota(ord, ord + 9, 0);
  sort(ord, ord + 9, [](int i, int j) {
    return degree[i] - chooseN[i] < degree[j] - chooseN[j];
  });
  run(0, 0, chooseN[ord[0]]);
}
int expected[10][27];
bool possible(const vector<int> &v) {
  int Q = v.size(), h = 0;
  vector<vector<int>> graph(Q), rows;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++) {
        vector<int> z[27];
        for (int r = 0; r < Q; r++) {
          auto &x = row[v[r]];
          int a = 9 * x[i] + 3 * x[j] + x[k];
          z[a].push_back(r);
        }
        for (int j = 0; j < 27; j++)
          assert(int(z[j].size()) == expected[h][j]);
        h++;
        for (auto &e : z) {
          assert(e.size() >= 2);
          if (e.size() == 2) {
            graph[e[0]].push_back(e[1]);
            graph[e[1]].push_back(e[0]);
          } else
            rows.push_back(e);
        }
      }
  int side[60] = {}, half[60] = {};
  for (int x = 0; x < Q; x++)
    if (!side[x]) {
      vector<int> queue{x};
      side[x] = 1;
      bool odd = false;
      for (int i = 0; i < (int)queue.size(); i++) {
        int a = queue[i];
        for (int y : graph[a]) {
          if (side[y] == side[a])
            odd = true;
          if (!side[y])
            side[y] = -side[a], queue.push_back(y);
        }
      }
      if (odd)
        for (int y : queue)
          half[y] = 1;
    }
  for (auto &v : rows) {
    int s = 0;
    for (int i : v)
      s += half[i];
    if (s >= 2)
      return false;
  }
  return true;
}
int excess;
void solve(P p, int m1, int m2) {
  B one{}, two{}, three{};
  for (int t = 0; t < 81; t++)
    if (p[t]) {
      assert(p[t] <= 3);
      (p[t] == 1 ? one : p[t] == 2 ? two : three)[t >> 6] |= U(1) << (t & 63);
    }
  bool more = m1 != m2;
  fill_choices(p, m2, 0);
  if (choices[0].empty())
    return;
  if (more)
    fill_choices(p, m1, 1);
  auto &a = choices[0], &b = choices[int(more)];
  for (int i = 0; i < int(a.size()); i++) {
    auto &x = a[i];
    if ((three[0] & ~x[0]) | (three[1] & ~x[1]))
      continue;
    for (int j = more ? 0 : i; j < int(b.size()); j++) {
      auto &y = b[j];
      if ((three[0] & ~y[0]) | (three[1] & ~y[1]) | (x[0] & y[0] & one[0]) |
          (x[1] & y[1] & one[1]) | (two[0] & ~(x[0] | y[0])) |
          (two[1] & ~(x[1] | y[1])))
        continue;
      vector<int> v;
      for (int r = 0; r < 81; r++) {
        int m = (x[r / 64] >> (r % 64)) & 1, n = (y[r / 64] >> (r % 64)) & 1;
        if (m)
          v.push_back(r + 162);
        if (n)
          v.push_back(r + 81);
        assert(p[r] - m - n == 0 || p[r] - m - n == 1);
        if (p[r] - m - n)
          v.push_back(r);
      }
      assert(int(v.size()) == 54 + excess);
      raw++;
      if (possible(v)) {
        if (live++ < 2 && excess) {
          cout << "LIVE";
          for (int t : v)
            cout << " " << t;
          cout << endl;
        }
      }
    }
  }
}
int profileId = -1, from = -1, until = 1000;
void do_case(const D &extra, string title) {
  int id = profileId++;
  if (id < from || id >= until)
    return;
  excess = weight(extra);
  int h = 0;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < j; k++) {
        fill_n(expected[h], 27, 2);
        for (auto a : extra) {
          auto &x = row[a.first];
          expected[h][9 * x[i] + 3 * x[j] + x[k]] += a.second;
        }
        for (int z : expected[h])
          assert(z >= 2);
        h++;
      }
  int m[3] = {-1, -1, -1};
  D e;
  map<int, int> tot;
  for (auto &a : extra) {
    int k = a.first / 81;
    if (k) {
      assert(a.second == 1 && m[k] == -1);
      m[k] = a.first % 81;
    }
    e.push_back({a.first % 81, a.second});
    tot[a.first] += a.second;
  }
  vector<M> group;
  for (auto &mv : acts) {
    map<int, int> y;
    for (auto &a : extra)
      y[mv[a.first % 81] + 81 * (a.first / 81)] += a.second;
    if (y == tot)
      group.push_back(mv);
  }
  auto w = all(4, e);
  int classes = 0;
  set<P> done;
  nodes = raw = live = 0;
  for (auto &p : w)
    if (*max_element(p.begin(), p.end()) <= 3 && !done.count(p)) {
      for (auto &mv : group) {
        P a;
        for (int j = 0; j < 81; j++)
          a[mv[j]] = p[j];
        done.insert(a);
      }
      solve(p, m[1], m[2]);
      classes++;
    }
  cout << id << " " << title << " order " << group.size() << " all " << w.size()
       << " kept " << done.size() << " classes " << classes << " nodes "
       << nodes << " supports " << raw << " live " << live << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  if (excess == 0)
    assert(group.size() == 31104 && classes == 7 && live == raw && raw > 0);
  else
    assert(live == 0);
}
// Profiles for excess 3. A part counts coordinates sharing a rare symbol
// occurrence.
void part(int full, int fixed, int rem, int upper, vector<int> parts) {
  if (rem == 0) {
    int r = parts.size();
    if (r > 3 && full)
      return;
    int n = max(r, 3);
    D e;
    string title = "3-" + to_string(full) + "-" + to_string(fixed) + "-";
    for (int x : parts)
      title += to_string(x);
    for (int i = 0; i < n; i++) {
      int v = 0, j = 0;
      for (; j < full; j++)
        v += i * pot[j];
      for (int u = 0; u < r; u++)
        for (int k = 0; k < parts[u]; k++)
          v += (u == i) * pot[j++];
      assert(j + fixed == 5);
      e.push_back({v, 1});
    }
    if (r > 3)
      e.push_back({0, 3 - r});
    do_case(e, title);
    return;
  }
  for (int i = 1; i <= min(rem, upper); i++) {
    parts.push_back(i);
    part(full, fixed, rem - i, i, parts);
    parts.pop_back();
  }
}
} // namespace Support
int main(int argc, char **argv) {
  using namespace Support;
  assert(argc == 1 || argc == 3);
  if (argc == 3)
    from = atoi(argv[1]), until = atoi(argv[2]);
  init();
  do_case({}, "control");
  do_case({{0, 1}}, "1");
  for (int r = 0; r <= 5; r++)
    do_case({{0, 1}, {(pot[r] - 1) / 2, 1}}, "2-" + to_string(r));
  for (int i = 0; i <= 5; i++)
    for (int k = 0; k <= 5 - i; k++)
      part(i, k, 5 - i - k, 5, {});
  cout << "end " << profileId << endl;
}
