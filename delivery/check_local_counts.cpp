// Count actual projected orbits of sizes one through four.
// Compile with assertions enabled.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using LL = long long;
using Row = array<int, 4>;
constexpr Row I = {0, 1, 2, 3};
using Three = array<int, 3>;
struct Orbit {
  LL count;
  vector<string> rows;
};
// Count equality patterns of four columns while retaining stars.
vector<Orbit> data4;
vector<Row> u, k;
using Face = vector<Three>;
vector<Face> faces;

vector<Row> read(const string &s, bool cube) {
  int len = cube ? 216 : 180;
  assert(s.size() == len * 4);
  vector<Row> a;
  for (int j = 0; j < len; j++) {
    Row v;
    for (int p : I) {
      v[p] = s[4 * j + p] - '0';
      assert(v[p] >= 0 && v[p] < 6);
    }
    a.push_back(v);
  }
  if (!cube) {
    for (int i : I)
      for (int j : I)
        if (i < j) {
          int f[36] = {};
          for (auto x : a)
            f[6 * x[i] + x[j]]++;
          for (int w : f)
            assert(w == 5);
        }
  }
  for (int i : I) {
    int ct[216] = {};
    Face g;
    for (int j = 0; j < len; j++) {
      int h = 0;
      for (int l : I)
        if (l != i)
          h = 6 * h + a[j][l];
      assert(!ct[h]);
      ct[h]++;
    }
    for (int h = 0; h < 216; h++)
      if (!ct[h]) {
        assert(!cube);
        Three z = {h / 36, h / 6 % 6, h % 6};
        g.push_back(z);
        Row x;
        x[i] = 6;
        int r = 0;
        for (int l : I)
          if (l != i)
            x[l] = z[r++];
        a.push_back(x);
      }
    if (!cube) {
      assert(g.size() == 36);
      faces.push_back(g);
    }
  }
  assert(a.size() == (cube ? 216 : 324));
  return a;
}
string norm(const Face &s) {
  assert(s.size() == 36);
  string best(36, '9');
  Three p = {0, 1, 2};
  do {
    int w[6][6];
    for (auto &r : w)
      fill_n(r, 6, -1);
    for (auto x : s) {
      int &v = w[x[p[0]]][x[p[1]]];
      assert(v < 0);
      v = x[p[2]];
    }
    for (int i = 0; i < 6; i++) {
      int a = 0, b = 0;
      for (int j = 0; j < 6; j++) {
        a |= 1 << w[i][j];
        b |= 1 << w[j][i];
      }
      assert(a == 63 && b == 63);
    }
    int perm[6] = {0, 1, 2, 3, 4, 5};
    do {
      for (int r = 0; r < 6; r++) {
        int g[6];
        for (int j = 0; j < 6; j++)
          g[w[r][perm[j]]] = j;
        string a(36, '9');
        for (int i = 0; i < 6; i++) {
          int row = g[w[i][perm[0]]];
          for (int j = 0; j < 6; j++)
            a[6 * row + j] = char('0' + g[w[i][perm[j]]]);
        }
        if (a < best)
          best = a;
      }
    } while (next_permutation(perm, perm + 6));
  } while (next_permutation(p.begin(), p.end()));
  return best;
}
void compatibility() {
  map<string, int> a, b;
  for (auto &s : faces)
    a[norm(s)]++;
  for (int j : I) {
    string common;
    for (int i = 0; i < 6; i++) {
      Face f;
      for (auto x : k)
        if (x[j] == i) {
          Three y;
          int n = 0;
          for (int h : I)
            if (h != j)
              y[n++] = x[h];
          f.push_back(y);
        }
      string key = norm(f);
      b[key]++;
      if (common.empty())
        common = key;
      assert(common == key);
    }
  }
  assert(a.size() == b.size());
  for (auto &q : a) {
    cout << "face " << q.first << " counts " << q.second << " " << b[q.first]
         << endl;
    assert(6 * q.second == b[q.first]);
  }
}

int remap[2401], m;
void setup(int k) {
  int p = 1;
  for (int j = 0; j < k; j++)
    p *= 7;
  map<int, int> labels;
  for (int i = 0; i < p; i++) {
    int names[7] = {-1, -1, -1, -1, -1, -1, 6}, n = 0, code = 0, b = i;
    for (int j = 0; j < k; j++) {
      int x = b % 7;
      b /= 7;
      if (names[x] < 0)
        names[x] = n++;
      code = 7 * code + names[x];
    }
    int id = labels.size();
    remap[i] = labels.emplace(code, id).first->second;
  }
  m = labels.size();
  assert(m <= 52);
}
int address(Row x) {
  return ((remap[x[0]] * m + remap[x[1]]) * m + remap[x[2]]) * m + remap[x[3]];
}
vector<uint16_t> table;
vector<LL> total, required;
void encode(int i, bool star) {
  auto &v = data4[i].rows;
  int num = 0, cut = -1;
  for (int j = 0; j < 5; j++) {
    bool common = (v[0][j] == '6') == star;
    for (auto &s : v)
      if (s[j] != v[0][j])
        common = false;
    if (common)
      num++, cut = j;
  }
  if (!num)
    return;
  required[i] = data4[i].count * num;
  vector<int> u(v.size());
  iota(u.begin(), u.end(), 0);
  do {
    Row a = {};
    for (int l : u) {
      int z = 0;
      for (int j = 0; j < 5; j++)
        if (j != cut) {
          a[z] = 7 * a[z] + v[l][j] - '0';
          z++;
        }
    }
    auto p = I;
    do {
      Row w;
      for (int j : I)
        w[j] = a[p[j]];
      auto &b = table[address(w)];
      assert(!b || b == i + 1);
      b = i + 1;
    } while (next_permutation(p.begin(), p.end()));
  } while (next_permutation(u.begin(), u.end()));
}
template <int r> void countsets(const vector<Row> &rows, int start, Row x) {
  for (int i = start; i <= int(rows.size()) - r; i++) {
    Row p;
    for (int j : I)
      p[j] = 7 * x[j] + rows[i][j];
    countsets<r - 1>(rows, i + 1, p);
  }
}
template <> void countsets<0>(const vector<Row> &, int, Row x) {
  int j = table[address(x)];
  assert(j);
  total[j - 1]++;
}
template <int d> int audit(const vector<Row> &rows, bool star) {
  setup(d);
  int n = data4.size();
  assert(n < 65535);
  total.assign(n, 0);
  required.assign(n, 0);
  table.assign(m * m * m * m, 0);
  for (int i = 0; i < n; i++)
    if (data4[i].rows.size() == d)
      encode(i, star);
  countsets<d>(rows, 0, Row{});
  int q = 0;
  LL t = 0;
  for (int i = 0; i < n; i++) {
    if (total[i] * (star ? 5 : 30) != required[i]) {
      cerr << "index " << i << " k " << d << " type " << star << " got "
           << total[i] << " required " << required[i] << endl;
      for (auto &w : data4[i].rows)
        cerr << w << " ";
      cerr << endl;
      assert(false);
    }
    q += !!required[i];
    t += total[i];
  }
  cout << (star ? "K" : "U") << " size " << d << " tested " << t << " classes "
       << q << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  return q;
}
void check(bool star) {
  auto &a = star ? k : u;
  int t = audit<1>(a, star);
  t += audit<2>(a, star);
  t += audit<3>(a, star);
  t += audit<4>(a, star);
  cout << "all " << (star ? "K" : "U") << " classes " << t << endl;
}
int main(int argc, char **argv) {
  assert(argc == 3);
  ifstream f(argv[1]);
  assert(f);
  string s;
  while (getline(f, s)) {
    istringstream a(s);
    LL value;
    assert(a >> value && value > 0);
    vector<string> v;
    string w;
    while (a >> w) {
      assert(w.size() == 5);
      v.push_back(w);
    }
    assert(v.size() <= 4);
    data4.push_back({value, v});
  }
  assert(data4.size() == 17420);
  ifstream g(argv[2]);
  assert(g >> s);
  u = read(s, false);
  assert(g >> s);
  k = read(s, true);
  compatibility();
  check(true);
  check(false);
  cout << "all local orbit totals matched" << endl;
}
