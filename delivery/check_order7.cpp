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
#include <vector>
using namespace std;
namespace Order7 {
using P = array<unsigned char, 7>;
using Q = array<int, 3>;
using Square = array<P, 7>;
using LL = long long;
constexpr P id = {0, 1, 2, 3, 4, 5, 6};
constexpr Q three = {0, 1, 2};
vector<P> per, rev;
struct Row {
  P r, low;
  vector<int> maps;
};
vector<Row> opt[7];
int order[823543];
int idx(const P &v) {
  int k = 0;
  for (int x : v)
    k = k * 7 + x;
  return k;
}
// A reduced square has A(x,0)=A(0,x)=x. Precompute how small
// each other row can become by simultaneous renaming of the symbols
// with that row sent to row 1.
void prepare() {
  P p = id;
  do {
    P b;
    for (int i : id)
      b[p[i]] = i;
    per.push_back(p);
    rev.push_back(b);
  } while (next_permutation(p.begin() + 1, p.end()));
  p = id;
  do {
    bool ok = true;
    for (int x : id)
      if (p[x] == x)
        ok = false;
    if (!ok)
      continue;
    Row w;
    w.r = p;
    w.low.fill(7);
    for (int k = 0; k < 720; k++)
      if (per[k][p[0]] == 1) {
        P v;
        for (int x : id)
          v[per[k][x]] = per[k][p[x]];
        if (v < w.low) {
          w.low = v;
          w.maps.clear();
        }
        if (v == w.low)
          w.maps.push_back(k);
      }
    auto &a = opt[p[0]];
    order[idx(p)] = a.size();
    a.push_back(w);
  } while (next_permutation(p.begin(), p.end()));
}
Square tab;
int used[7];
// Return one plus the number of ties, or zero on a smaller image.
int small(const Square &b) {
  int n = 0;
  for (int x = 1; x <= 6; x++) {
    auto &w = opt[x][order[idx(b[x])]];
    assert(w.r == b[x]);
    if (w.low < tab[1])
      return 0;
    if (w.low > tab[1])
      continue;
    for (int k : w.maps) {
      auto &r = rev[k];
      auto &g = per[k];
      for (int i = 2; i < 7; i++)
        for (int j = 1; j < 7; j++) {
          auto a = g[b[r[i]][r[j]]];
          if (a < tab[i][j])
            return 0;
          if (a > tab[i][j])
            goto next;
        }
      n++;
    next:;
    }
  }
  return n + 1;
}
// Restore reduced form after changing the roles of row, column, symbol.
int canonical(int aut) {
  Q a = three;
  while (next_permutation(a.begin(), a.end())) {
    Square c, v;
    for (int x : id)
      for (int y : id) {
        int p[] = {x, y, tab[x][y]};
        c[p[a[0]]][p[a[1]]] = p[a[2]];
      }
    for (int x : id)
      for (int y : id)
        v[c[x][0]][c[0][y]] = c[x][y];
    int t = small(v);
    if (!t)
      return 0;
    aut += t - 1;
  }
  return aut;
}
LL raw, semi, maincnt, subtotal;
ofstream out;
void extend(int x) {
  if (x == 7) {
    raw++;
    int a = small(tab);
    if (!a)
      return;
    semi++;
    a = canonical(a - 1);
    if (!a)
      return;
    assert(4320 % a == 0);
    subtotal += 4320 / a;
    maincnt++;
    if (out)
      for (auto &p : tab)
        for (int i : p)
          out << i;
    if (out)
      out << "\n";
    return;
  }
  for (auto &w : opt[x]) {
    if ((x == 1 ? w.low != w.r : w.low < tab[1]))
      continue;
    auto &r = w.r;
    for (int j = 1; j <= 6; j++)
      if (used[j] >> r[j] & 1)
        goto next;
    tab[x] = r;
    for (int j = 1; j <= 6; j++)
      used[j] ^= 1 << r[j];
    extend(x + 1);
    for (int j = 1; j <= 6; j++)
      used[j] ^= 1 << r[j];
  next:;
  }
}
void all(const char *path) {
  prepare();
  out.open(path);
  assert(out);
  tab[0] = id;
  extend(1);
  out.close();
  assert(out);
  cout << "generated " << raw << " reduced after symbol group " << semi
       << " after role group " << maincnt << " expanded " << subtotal
       << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  assert(subtotal == 16942080 && maincnt == 4260);
}
} // namespace Order7
namespace Differences {
using P = array<int, 3>;
using LL = long long;
int ord(int src, int i, int j) {
  assert(i != j && 0 <= i && i < 6 && 0 <= j && j < 6);
  return 30 * src + 5 * i + j - (j > i);
}
// Equate directed differences. Each component remembers the pairs
// (axis, starting symbol) already present. Two distinct outgoing
// differences at the same symbol cannot have the same value.
struct UF {
  int p[90], from[90];
  void init() {
    for (int j = 0; j < 90; j++)
      p[j] = j, from[j] = 1 << (j / 5);
  }
  int find(int a) {
    while (p[a] != a)
      a = p[a] = p[p[a]];
    return a;
  }
  bool join(int a, int b) {
    a = find(a);
    b = find(b);
    if (a == b)
      return true;
    if (from[a] & from[b])
      return false;
    p[b] = a;
    from[a] |= from[b];
    return true;
  }
  int count() {
    int n = 0;
    for (int i = 0; i < 90; i++)
      n += p[i] == i;
    return n;
  }
};
struct Rule {
  int a, b, c, d;
  unsigned w;
};
Rule r[180];
int ns = 0;
P edge[30];
// Two undeleted triples with one coordinate in common identify two
// directed differences, and likewise their negatives.
void build(string s) {
  ns = 0;
  int n = 0;
  assert(s.size() == 49);
  for (int x = 1; x <= 6; x++)
    for (int y = 1; y <= 6; y++)
      if (s[x * 7 + y] != '0')
        edge[n++] = {x - 1, y - 1, s[x * 7 + y] - '1'};
  assert(n == 30);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < 3; k++)
        if (edge[i][k] == edge[j][k]) {
          int a = (k + 1) % 3, b = (k + 2) % 3;
          int x = edge[i][a], y = edge[j][a], u = edge[i][b], v = edge[j][b];
          r[ns++] = {ord(a, x, y), ord(b, v, u), ord(a, y, x), ord(b, u, v),
                     (1u << i) | (1u << j)};
        }
  assert(ns == 180);
}
map<int, LL> ct;
int tryerr(unsigned bad, UF &f) {
  f.init();
  for (auto &w : r)
    if (!(w.w & bad))
      if (!f.join(w.a, w.b) || !f.join(w.c, w.d))
        return 0;
  return f.count();
}
ofstream out;
constexpr int maxdel = 4;
LL cnt[10], hit[10], done;

void one(const string &s, int h) {
  build(s);
  UF f;

  auto test = [&](unsigned z) {
    int k = __builtin_popcount(z);
    cnt[k]++;

    int t = tryerr(z, f);
    if (t) {
      ct[k * 100 + t]++;
      hit[k]++;
      out << h << " " << z << " " << t << "\n";
    }
  };
  test(0);
  if (maxdel >= 1)
    for (int i = 0; i < 30; i++)
      test(1u << i);
  if (maxdel >= 2)
    for (int i = 0; i < 30; i++)
      for (int j = 0; j < i; j++)
        test((1u << i) | (1u << j));
  if (maxdel >= 3)
    for (int i = 0; i < 30; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++)
          test((1u << i) | (1u << j) | (1u << k));
  if (maxdel >= 4)
    for (int i = 0; i < 30; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++)
          for (int l = 0; l < k; l++)
            test((1u << i) | (1u << j) | (1u << k) | (1u << l));
  done++;
}
void run(int argc, char **argv) {
  assert(argc == 3);
  ifstream in(argv[1]);
  out.open(argv[2]);
  assert(in && out);
  string s;
  while (in >> s)
    one(s, done);
  out.close();
  assert(out && in.eof() && done == 4260);
  cout << "total " << done << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
  for (int k = 0; k <= maxdel; k++)
    cout << k << " " << cnt[k] << " " << hit[k] << endl;
  for (auto z : ct)
    cout << "removed " << z.first / 100 << " classes " << z.first % 100
         << " count " << z.second << endl;
}
} // namespace Differences
int main(int argc, char **argv) {
  assert(argc == 3);
  Order7::all(argv[1]);
  Differences::run(argc, argv);
}
