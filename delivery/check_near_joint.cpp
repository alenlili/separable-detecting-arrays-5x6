#ifdef NDEBUG
#error Do not turn off assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Small = unsigned char;
using Word = array<int, 4>;
using P6 = array<Small, 7>;
using Rows = vector<Word>;
using Map = array<P6, 4>;
using U = unsigned long long;
P6 s6[720];
int np;
vector<Word> s4;
int key(Word a) { return ((a[0] * 7 + a[1]) * 7 + a[2]) * 7 + a[3]; }
Word reorder(Word a, Word p) { return {a[p[0]], a[p[1]], a[p[2]], a[p[3]]}; }

void init() {
  P6 a = {0, 1, 2, 3, 4, 5, 6};
  do {
    s6[np++] = a;
  } while (next_permutation(a.begin(), a.begin() + 6));
  Word b = {0, 1, 2, 3};
  do {
    s4.push_back(b);
  } while (next_permutation(b.begin(), b.end()));
}
Rows complete(Rows r) {
  assert(r.size() == 180);
  int count[2401] = {};
  bool seen[2401] = {};
  for (Word a : r) {
    assert(!seen[key(a)]);
    seen[key(a)] = 1;
    for (int i = 0; i < 4; i++) {
      Word w = a;
      w[i] = 6;
      assert(!(count[key(w)]++));
    }
  }
  for (int u = 0; u < 2401; u++) {
    Word a = {u / 343, u / 49 % 7, u / 7 % 7, u % 7};
    if (std::count(a.begin(), a.end(), 6) == 1 && !count[u])
      r.push_back(a);
  }
  assert(r.size() == 324);
  return r;
}
struct Layer {

  int H[4][6][6]; // H0 and H1 take (c,d); H2 and H3 take (a,b)
  bool occ[2401];
  void read(const Rows &in, Word order) {
    memset(occ, 0, sizeof occ);
    memset(H, -1, sizeof H);
    for (Word x : in) {
      Word w = reorder(x, order);
      occ[key(w)] = true;
      int a = w[0], b = w[1], c = w[2], d = w[3];
      if (d == 6) {
        assert(H[3][a][b] == -1);
        H[3][a][b] = c;
      }
      if (c == 6) {
        assert(H[2][a][b] == -1);
        H[2][a][b] = d;
      }
      if (b == 6) {
        assert(H[1][c][d] == -1);
        H[1][c][d] = a;
      }
      if (a == 6) {
        assert(H[0][c][d] == -1);
        H[0][c][d] = b;
      }
    }
  }
};
// Candidate permutations for one coordinate from two fixed coordinates.
struct Allowed {
  int n[6], ord[6], mask[6];
  P6 perm, v[720];
  int tot;
  void build(const int src[6][6], const int target[6][6], const P6 &a,
             const P6 &b) {
    for (int i = 0; i < 6; i++)
      mask[i] = 63;
    for (int i = 0; i < 6; i++) {
      const int *s = src[i], *d = target[a[i]];
      for (int j = 0; j < 6; j++)
        mask[s[j]] &= ~(1 << d[b[j]]);
    }
    int all = 0;
    tot = 0;
    for (int i = 0; i < 6; i++) {
      if (!mask[i])
        return;
      all |= mask[i];
      ord[i] = i;
      n[i] = __builtin_popcount(mask[i]);
    }
    if (all != 63)
      return;
    for (int i = 1; i < 6; i++)
      for (int j = i; j > 0 && n[ord[j]] < n[ord[j - 1]]; j--)
        swap(ord[j], ord[j - 1]);
    perm[6] = 6;
    go(0, 63);
  }
  void go(int dep, int bits) {
    if (dep == 6) {
      v[tot++] = perm;
      return;
    }
    int a = ord[dep];
    for (int m = mask[a] & bits; m; m &= m - 1) {
      int k = __builtin_ctz(m);
      perm[a] = k;
      go(dep + 1, bits ^ (1 << k));
    }
  }
};

#include <bitset>
#include <fstream>
#include <string>
using LL = long long;
Rows ref;
void read(const char *file) {
  ifstream f(file);
  assert(f);
  string tag, s;
  while (f >> tag && tag != "slice")
    getline(f, s);
  f >> s;
  assert(s.size() == 720);
  Rows r;
  for (int j = 0; j < 180; j++) {
    Word v;
    for (int k = 0; k < 4; k++) {
      v[k] = s[4 * j + k] - '0';
      assert(v[k] >= 0 && v[k] < 6);
    }
    r.push_back(v);
  }
  for (int j = 0; j < 4; j++)
    for (int k = 0; k < j; k++) {
      int freq[36] = {};
      for (auto v : r)
        freq[6 * v[j] + v[k]]++;
      for (int x : freq)
        assert(x == 5);
    }
  ref = complete(r);
}
void parallel() {
  Layer X, Y;
  Y.read(ref, s4[0]);
  LL ct[5] = {};
  for (auto p : s4) {
    X.read(ref, p);
    Rows ordinary;
    for (int i = 0; i < 180; i++)
      ordinary.push_back(reorder(ref[i], p));
    Allowed g, h;
    for (auto &a : s6)
      for (auto &b : s6) {
        g.build(X.H[3], Y.H[3], a, b);
        if (!g.tot)
          continue;
        h.build(X.H[2], Y.H[2], a, b);
        if (!h.tot)
          continue;
        ct[0]++;
        ct[1] += g.tot * h.tot;
        for (int u = 0; u < g.tot; u++)
          for (int v = 0; v < h.tot; v++) {
            const P6 &c = g.v[u], &d = h.v[v];
            for (int i = 0; i < 6; i++)
              for (int j = 0; j < 6; j++)
                if (a[X.H[1][i][j]] == Y.H[1][c[i]][d[j]])
                  goto fail;
            ct[2]++;
            for (int i = 0; i < 6; i++)
              for (int j = 0; j < 6; j++)
                if (b[X.H[0][i][j]] == Y.H[0][c[i]][d[j]])
                  goto fail;
            ct[3]++;
            for (auto &w : ordinary)
              if (Y.occ[((a[w[0]] * 7 + b[w[1]]) * 7 + c[w[2]]) * 7 + d[w[3]]])
                goto fail;
            ct[4]++;
          fail:;
          }
      }
  }
  cout << "parallel";
  for (auto x : ct)
    cout << " " << x;
  cout << " t " << clock() / double(CLOCKS_PER_SEC) << endl;
  assert(!ct[4]);
}
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
namespace Dlx {
struct Solver {
  static constexpr int LIM = 18000;
  int above[LIM], below[LIM], col[LIM], row[LIM], prior[LIM], next[LIM],
      sz[LIM];
  int total, mandatory;
  long long nodes = 0;
  int chosen[330];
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
using Five = array<int, 5>;
struct Item {
  int k;
  Word u, p;
};
int enc[4][2401];
vector<Item> items;
Dlx::Solver sl;
vector<int> certain;

using Set = bitset<2401>;
Word roles[3] = {{1, 2, 3, 4}, {3, 4, 2, 0}, {4, 1, 0, 3}};
int countCols;
void prep() {
  for (int w = 0; w < 2401; w++) {
    Word x = {w / 343, w / 49 % 7, w / 7 % 7, w % 7}, p;
    if (count(x.begin(), x.end(), 6) > 1)
      continue;
    for (int i = 0; i < 4; i++) {
      auto b = x;
      b[i] = 6;
      int &k = enc[i][key(b)];
      if (!k)
        k = ++countCols;
      p[i] = k;
    }
    items.push_back({w, x, p});
  }
  assert(countCols == 1296 && items.size() == 2160);
}
void crossed() {
  constexpr int t = 3, a = 1, m = 3;
  Set done;
  for (int i = 0; i < m; i++) {
    auto b = roles[i];
    int ct = 0;
    int j = find(b.begin(), b.end(), t) - b.begin();
    assert(j < 4);
    for (Word w : ref)
      if (w[j] == a) {
        Five h = {};
        Word z;
        ct++;
        for (int r = 0; r < 4; r++)
          h[b[r]] = w[r];
        for (int l = 0, k = 0; l < 5; l++)
          if (l != t)
            z[k++] = h[l];
        done.set(key(z));
      }
    assert(ct == 48);
  }
  bool occ[1300] = {};
  int names[1300] = {}, n = 0;
  for (auto &w : items)
    if (done.test(w.k)) {
      for (int c : w.p) {
        assert(!occ[c]);
        occ[c] = true;
      }
    }
  for (int c = 1; c <= 1296; c++)
    if (!occ[c])
      names[c] = ++n;
  sl.init(n, n);
  sl.nodes = 0;
  int countin = 0;
  for (auto &w : items) {
    vector<int> id;
    for (int c : w.p)
      if (!occ[c])
        id.push_back(names[c]);
    if (id.size() != 4)
      continue;
    sl.add(w.k, id);
    countin++;
  }
  auto accept = [](int *, int) { return true; };
  bool yes = sl.dfs(0, accept);
  cout << "crossed fixed " << done.count() << " remain " << n << " items "
       << countin << " nodes " << sl.nodes << " found " << yes << " t "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  assert(done.count() == 124 && n == 800 && countin == 830 && !yes);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  init();
  read(argv[1]);
  parallel();
  prep();
  crossed();
}
