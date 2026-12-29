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
#include <vector>
using namespace std;
namespace Ternary {
using U = uint64_t;
using LL = long long;
using W = array<int, 4>;

using Words = array<unsigned char, 12>;
using K = array<signed char, 33>;
using Option = array<int, 27>;
const W I = {0, 1, 2, 3};
int sum(const W &x) { return x[0] + x[1] + x[2] + x[3]; }
int index(const W &x) { return 27 * x[0] + 9 * x[1] + 3 * x[2] + x[3]; }
vector<W> T, Y;
int id[81];
vector<W> perm;
K value[54], all;
int e;
int moveT[54][24][54];
K operator+(const K &a, const K &b) {
  K c;
  for (int i = 0; i < 33; i++)
    c[i] = a[i] + b[i];
  return c;
}
K operator-(const K &a, const K &b) {
  K c;
  for (int i = 0; i < 33; i++)
    c[i] = a[i] - b[i];
  return c;
}
int unit;
void build() {
  W u = I;
  do {
    perm.push_back(u);
  } while (next_permutation(u.begin(), u.end()));
  for (int i = 0; i < 81; i++) {
    W x{i / 27, i / 9 % 3, i / 3 % 3, i % 3};
    if (sum(x) % 3)
      id[index(x)] = Y.size(), Y.push_back(x);
    else
      T.push_back(x);
  }
  unit = id[27];
  for (int j = 0; j < 54; j++) {
    W y = Y[j];
    auto &p = value[j];
    for (int i = 1; i < 4; i++) {
      int a = (y[0] + y[i]) % 3, b = (a + 9 - sum(y)) % 3;
      if (a < 2)
        p[2 * i - 2 + a]++;
      if (b < 2)
        p[2 * i - 2 + b]--;
    }
    for (int t = 0; t < 27; t++) {
      int f[3] = {};
      for (int i : I)
        f[(3 + y[i] - T[t][i]) % 3]++;
      int h = 4 - 4 * f[0] + 5 * f[0] * (f[0] - 1) / 2 - f[1] * f[2];
      assert((h - 1) % 3 == 0);
      p[6 + t] = (h - 1) / 3;
      all[6 + t] = (120 - e) / 3;
    }
    for (int k = 0; k < 24; k++)
      for (int t = 0; t < 54; t++) {
        W w;
        for (int i : I) {
          int z = perm[k][i];
          w[i] = (sum(y) * (Y[t][z] - y[z]) + 18 + !i) % 3;
        }
        assert(sum(w) % 3);
        moveT[j][k][t] = id[index(w)];
      }
  }
}

U key(const K &m) {
  U k = 0;
  for (int i = 0; i < 6; i++) {
    // Raw sum per component in [-5,5]. A request outside this range
    // cannot occur. Mark it by a sentinel distinct from every valid key.
    if (m[i] < -5 || m[i] > 5)
      return ~U(0);
    k = 11 * k + 5 + m[i];
  }
  for (int i = 6; i < 21; i++)
    k = 6 * k + (60 + m[i]) % 6;
  return k;
}
Words canonical(const Words &w) {
  Words best = w;
  sort(best.begin(), best.begin() + e);
  for (int a = 0; a < e; a++) {
    int y = w[a];
    if (a > 0 && w[a] == w[a - 1])
      continue;
    for (int k = 0; k < 24; k++) {
      auto d = moveT[y][k];
      Words r{};
      for (int i = 0; i < e; i++)
        r[i] = d[w[i]];
      sort(r.begin(), r.begin() + e);
      if (r < best)
        best = r;
    }
  }
  return best;
}
LL pref, allInt, cap, hist[9];
set<Words> seen;
map<Option, int> table;
void accept(Words w, const K &delta) {
  pref++;
  Option n{};
  for (int i = 0; i < 6; i++)
    assert(!delta[i]);
  for (int i = 0; i < 27; i++) {
    int t = delta[i + 6];
    if (t < 0 || t > 48 || t % 6)
      return;
    n[i] = t / 6;
  }
  allInt++;
  for (int j = 0; j < 27; j++) {
    int count[4] = {};
    for (int a = 0; a < e; a++) {
      W y = Y[w[a]];
      int s = 0;
      for (int t : I)
        if (T[j][t] != y[t])
          s |= 1 << t;
      if (__builtin_popcount(s) == 1 && ++count[__builtin_ctz(s)] > 8 - n[j])
        return;
    }
  }
  cap++;
  // Remove duplicates under permutations fixing the distinguished first point.
  for (int k = 0; k < 24; k++) {
    Words q{};
    q[0] = unit;
    for (int i = 1; i < e; i++)
      q[i] = moveT[unit][k][w[i]];
    sort(q.begin() + 1, q.begin() + e);
    if (q < w)
      return;
  }
  for (int x : I)
    for (int y : I)
      if (x < y) {
        int m[3][3] = {};
        for (int g = 0; g < 27; g++)
          m[T[g][x]][T[g][y]] += n[g];
        for (int a = 0; a < e; a++)
          m[Y[w[a]][x]][Y[w[a]][y]]++;
        for (auto &row : m)
          for (int h : row)
            assert(h == 20);
      }
  if (seen.insert(canonical(w)).second) {
    hist[*min_element(n.begin(), n.end())]++;
    sort(n.begin(), n.end());
    table[n]++;
  }
}
struct Entry {
  U key;
  int next;
  array<unsigned char, 5> f;
};
vector<Entry> rec;
vector<int> tab;
int ix(U k) { return ((k * 0x9e3779b97f4a7c15ULL) >> 32) & (tab.size() - 1); }
int half, baseA, baseB;
Words current;
K need;
template <bool Insert> void scan(int first, int last, int at, K s) {
  if (at == half) {
    U k = key(s);
    if (k == ~U(0))
      return;
    int h = ix(k);
    if (Insert) {
      Entry z{};
      z.key = k;
      z.next = tab[h];
      for (int j = 0; j < half; j++)
        z.f[j] = current[baseA + j];
      tab[h] = rec.size();
      rec.push_back(z);
    } else
      for (int m = tab[h]; m >= 0; m = rec[m].next)
        if (rec[m].key == k) {
          Words w = current;
          K t = s;
          for (int j = 0; j < half; j++) {
            int a = w[baseA + j] = rec[m].f[j];
            t = t - value[a];
          }
          // Without a central point, the two halves must be in sorted order.
          if (w[half] > w[half + 1])
            continue;
          accept(w, t);
        }
    return;
  }
  for (int j = first; j <= last; j++) {
    current[(Insert ? baseA : baseB) + at] = j;
    scan<Insert>(j, last, at + 1, Insert ? s + value[j] : s - value[j]);
  }
}
int binom(int n, int u) {
  LL r = 1;
  for (int i = 0; i < u; i++)
    r = r * (n - i) / (i + 1);
  return int(r);
}
void split(int m) {
  current = {};
  current[0] = unit;
  need = all - value[unit];
  half = (e - 1) / 2;
  assert(half <= 5);
  int lo = 0, hi = 53;
  if (m >= 0) {
    current[half + 1] = m;
    need = need - value[m];
    lo = hi = m;
  }
  bool lower = hi + 1 <= 54 - lo;
  baseA = lower ? 1 : e - half;
  baseB = lower ? e - half : 1;
  int len = binom(min(hi + 1, 54 - lo) + half - 1, half), size = 1;
  while (size < len * 2)
    size *= 2;
  tab.assign(size, -1);
  rec.clear();
  scan<true>(lower ? 0 : lo, lower ? hi : 53, 0, K{});
  assert(int(rec.size()) == len);
  scan<false>(lower ? lo : 0, lower ? 53 : hi, 0, need);
}

void run(string name) {
  build();
  if (e % 2)
    split(-1);
  else
    for (int m = 0; m < 54; m++)
      split(m);
  cout << "e " << e << " hash " << pref << " integral " << allInt << " caps "
       << cap << " representatives " << seen.size() << " minima";
  for (auto x : hist)
    cout << " " << x;
  cout << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  for (auto &a : table) {
    for (int x : a.first)
      cout << x;
    cout << " " << a.second << endl;
  }
  ofstream f(name);
  assert(f);
  for (auto w : seen) {
    for (int j = 0; j < e; j++) {
      for (int v : Y[w[j]])
        f << v;
      f << " ";
    }
    f << "\n";
  }
  f.close();
  assert(f);
}
} // namespace Ternary
int main(int argc, char **argv) {
  assert(argc == 3);
  Ternary::e = atoi(argv[1]);
  assert(Ternary::e == 6 || Ternary::e == 9 || Ternary::e == 12);
  Ternary::run(argv[2]);
}
