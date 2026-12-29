#define SDA_UNION_LIBRARY
#include "check_union.cpp"
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
namespace Needle {
using U = uint32_t;
using LL = long long;
using Array = array<int, 4>;
using Cell = array<U, 3>;
const Array E = {1, 3, 4, 7}, Pow = {1, 3, 9, 27};
int wt(U m) { return __builtin_popcount(m); }
int take(U &u) {
  int a = __builtin_ctz(u);
  u &= u - 1;
  return a;
}
int det(int a, int b) { return (a % 3 * (b / 3) - a / 3 * (b % 3) + 6) % 3; }
int add(int a, int b) {
  return (a % 3 + b % 3) % 3 + 3 * ((a / 3 + b / 3) % 3);
}
int dig[81][4], proj[81][4];
int Z[8][81];
int trip[4][27][3];
Cell Q[8][9];
U one(int i) { return 1u << i; }
int bit(int i) { return 1 << i; }
int count(Cell q) { return wt(q[0]) + wt(q[1]) + wt(q[2]); }
void put(Cell &q, int x) { q[x % 3] |= one(x / 3); }
bool has(const Cell &q, int x) { return (q[x % 3] >> (x / 3) & 1) != 0; }
U project(const Cell &q, int i) {
  if (i == 0)
    return q[0] | q[1] | q[2];
  U x = 0;
  for (int j = 0; j < 3; j++)
    for (U u = q[j]; u;)
      x |= one(proj[j + 3 * take(u)][i]);
  return x;
}
bool latin(const Cell &h) {
  int n = count(h);
  for (int i = 0; i < 4; i++)
    if (wt(project(h, i)) != n)
      return false;
  return true;
}
int orient(int i, int s) { return i > 0 && ((s >> (i - 1)) & 1) ? 2 : 1; }
int neg(int z) { return add(z, z); }
void init() {
  for (int x = 0; x < 81; x++) {
    for (int i = 0; i < 4; i++) {
      dig[x][i] = x / Pow[i] % 3;
      int y = proj[x][i] = x % Pow[i] + x / Pow[i] / 3 * Pow[i];
      trip[i][y][dig[x][i]] = x;
    }
    for (int s = 0; s < 8; s++) {
      int z = 0;
      for (int i = 0; i < 4; i++)
        for (int t = orient(i, s) * dig[x][i]; t--;)
          z = add(z, E[i]);
      Z[s][x] = z;
      put(Q[s][z], x);
    }
  }
  for (auto &a : Q)
    for (auto &x : a)
      assert(count(x) == 9 && latin(x));
}
Cell lift(int s, int mask) {
  Cell y{};
  for (int j = 0; j < 9; j++)
    if ((mask >> j) & 1)
      for (int k = 0; k < 3; k++)
        y[k] |= Q[s][j][k];
  return y;
}
struct Face {
  int s, m;
  Cell y, h;
  U oneMask[4], twoMask[4], threeMask[4], p[4];
  void initMasks() {
    y = lift(s, m);
    for (int i = 0; i < 4; i++) {
      p[i] = project(h, i);
      U a[3] = {};
      for (int z = 0; z < 27; z++) {
        int k = 0;
        for (int j = 0; j < 3; j++)
          k += has(y, trip[i][z][j]);
        if (k)
          a[k - 1] |= one(z);
      }
      oneMask[i] = a[0];
      twoMask[i] = a[1];
      threeMask[i] = a[2];
    }
  }
};
vector<Face> high;
void fillhi() {
  // For a neutral axis 0 and full axis 1, choose the high point 0.
  int mask = bit(0) | bit(3) | bit(6) | bit(4) | bit(7);
  int v[9];
  int n = 0;
  for (int x = 0; x < 81; x++)
    if (Z[0][x] == 0)
      v[n++] = x;
  assert(n == 9);
  for (int m = 0; m < 512; m++)
    if (wt(m) == 3) {
      Cell c{};
      int link[3][2];
      int j = 0;
      for (int i = 0; i < 9; i++) {
        int x = v[i];
        if (!(m >> i & 1)) {
          put(c, x);
          continue;
        }
        for (int a : {2, 3}) {
          int z = trip[a][proj[x][a]][(dig[x][a] + 1) % 3];
          assert(Z[0][z] == E[a]);
          put(c, z);
        }
        for (int a = 1; a < 3; a++)
          link[j][a - 1] = trip[1][proj[x][1]][(dig[x][1] + a) % 3];
        j++;
      }
      for (int k = 0; k < 8; k++) {
        auto h = c;
        for (int i = 0; i < 3; i++)
          put(h, link[i][k >> i & 1]);
        if (!latin(h))
          continue;
        Face a{};
        a.s = 0;
        a.m = mask;
        a.h = h;
        a.initMasks();
        assert(count(h) == 15);
        high.push_back(a);
      }
    }
}
void testlo() {
  int st[8] = {}, freq[8][7] = {}, all[8] = {};
  for (int s = 0; s < 8; s++)
    for (int y = 0; y < 27; y++) {
      int m = 0;
      for (int j = 0; j < 3; j++)
        m |= bit(y / Pow[j] % 3 + 3 * j);
      if (det(add(y / 3 % 3 + 3, neg(y % 3)), add(y / 9 + 6, neg(y % 3))) == 0)
        continue;
      auto v = lift(s, m);
      assert(count(v) == 27);
      for (auto &a : high) {
        U p = ((1u << 27) - 1) ^ a.p[0];
        Cell h{};
        for (int i = 0; i < 3; i++)
          h[i] = p & v[i];
        assert(count(h) == 12);
        all[s]++;
        if (!latin(h))
          continue;
        st[s]++;
        int l = 0;
        for (int z = 0; z < 9; z++)
          if (m >> z & 1) {
            int r = 0;
            for (int j = 0; j < 3; j++)
              r += wt(Q[s][z][j] & h[j]);
            assert(r >= 3 && r <= 6);
            l = max(l, r);
          }
        freq[s][l]++;
      }
    }
  for (int s = 0; s < 8; s++) {
    assert(all[s] == 1188 && st[s] == (s == 0 || s == 7 ? 180 : 0));
    cout << "signs " << s << " full " << all[s] << " fit " << st[s]
         << " by max ";
    for (auto x : freq[s])
      cout << x << " ";
    cout << endl;
  }
}
} // namespace Needle
namespace Split {
struct Mix {
  Plan q;
  Mask s{}, stop{}, src{}, ord{};
  int root;
  Ax order;
  World *w[16];

  struct Cut {
    int n;
    Ax along;
    PairIndex *p;
  } cut[16]{};
  vector<bool> allowed[16];
  vector<int> start;
  const Item *v[16];
  ofstream *dst;
  set<Mask> memo;
  LL steps[17]{}, end = 0, seen = 0;
  int kind;
  void prepare(int mode, int oroot, Ax myorder) {
    kind = mode;
    q = makeplans().at(25);
    assert(q.r == 1 && q.h == 15);
    root = oroot;
    order = myorder;
    if (mode)
      s[0] = 1;
    if (mode == 2)
      s[6] = 1;
    for (int b = 0; b < 16; b += 2)
      if (wt(b) & 1) {
        for (int i = 1; i < 4; i++)
          s[b] += s[b ^ (1 << i)];
        s[b] = s[b] >= 2;
      }
    for (int b = 0; b < 16; b++) {
      w[b] = get(q.size[b], q.need[b]);
      for (int i = 1; i < 4; i++)
        if (s[b] != s[b ^ (1 << i)])
          stop[b] |= 1 << i;
      for (auto &a : w[b]->items) {
        bool ok = true;
        for (int i : I)
          if (stop[b] >> i & 1) {
            auto *t = counts[i][a.m];
            int lo = 1, hi = w[b]->n == 3 ? 1 : 2;
            for (int j = 0; j < 3; j++)
              if (t[j] < lo || t[j] > hi)
                ok = false;
          }
        allowed[b].push_back(ok);
      }
    }
    for (int k = 0; k < 16; k++) {
      int b = root;
      for (int i : I)
        if (k >> i & 1)
          b ^= 1 << order[i];
      src[k] = b;
      ord[b] = k;
      Cut &c = cut[b];
      for (int i : I)
        if (((b ^ root) >> i & 1) && !(stop[b] >> i & 1))
          c.along[c.n++] = i;
      if (k && !c.n) {
        assert(wt(k) > 1);
        continue;
      }
      if (c.n >= 2)
        c.p = fetch(w[b], c.along[0], c.along[1]);
    }
    for (int j = 0; j < (int)w[root]->items.size(); j++)
      if (allowed[root][j]) {
        auto &a = w[root]->items[j];
        bool ok = true;
        for (int p : {1, 2})
          for (int t : V) {
            Vec f;
            for (int u : V)
              f[plus3(times3(u, p), t)] = a.z[u];
            if (pack(f) < a.code)
              ok = false;
          }
        if (ok)
          start.push_back(j);
      }
  }
  void out() {
    end++;
    Mask m;
    for (int i = 0; i < 16; i++)
      m[i] = v[i]->m;
    if (memo.size() > 300000)
      memo.clear();
    if (!memo.insert(m).second)
      return;
    seen++;
    *dst << kind;
    for (int i : m)
      *dst << " " << i;
    *dst << "\n";
  }
  void dfs(int k) {
    steps[k]++;
    if (k == 16) {
      out();
      return;
    }
    int b = src[k];
    auto &c = cut[b];
    auto &u = *w[b];
    Ax sig;
    for (int j = 0; j < c.n; j++) {
      int i = c.along[j];
      sig[j] = v[b ^ (1 << i)]->sig[i];
    }
    if (c.n == 1) {
      int i = c.along[0];
      int d = 9 - u.n - w[b ^ (1 << i)]->n;
      auto &t = mates[d][sig[0]];
      for (int j = 0; j < t.n; j++) {
        auto it = u.head[i].find(t.option[j]);
        if (it == u.head[i].end())
          continue;
        for (int l = it->second; l; l = u.link[i][l - 1]) {
          auto &a = u.items[l - 1];
          if (!allowed[b][l - 1])
            continue;
          if (wt(k) == 1 && !(a.trmin >> i & 1))
            continue;
          v[b] = &a;
          dfs(k + 1);
        }
      }
    } else if (c.n) {
      int key = 9999 - (100 * ab(sig[0]) + ab(sig[1]));
      for (int l = c.p->head[key]; l; l = c.p->next[l - 1]) {
        if (!allowed[b][l - 1])
          continue;
        auto &a = u.items[l - 1];
        bool ok = true;
        for (int j = 0; j < c.n; j++) {
          int x = a.sig[c.along[j]], y = sig[j];
          if (x % 1000 + y % 1000 != 999 || !valid[x / 1000][y / 1000])
            ok = false;
        }
        if (ok) {
          v[b] = &a;
          dfs(k + 1);
        }
      }
    } else {
      for (int j = 0; j < int(u.items.size()); j++)
        if (allowed[b][j]) {
          v[b] = &u.items[j];
          dfs(k + 1);
        }
    }
  }
  void run(int mode, ostream &log, ofstream &f, int fixed) {
    dst = &f;
    prepare(mode, fixed, {1, 2, 3, 0});
    log << "mode " << kind << " signs ";
    for (auto x : s)
      log << x;
    log << " allowed ";
    for (int i = 0; i < 16; i++)
      log << count(allowed[i].begin(), allowed[i].end(), true) << " ";
    log << "starts " << start.size() << endl;
    for (int j : start) {
      v[root] = &w[root]->items[j];
      dfs(1);
    }
    f.flush();
    log << "by step ";
    for (auto x : steps)
      log << x << " ";
    log << " end " << end << " distinct " << seen << " time "
        << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
} // namespace Split
namespace Split {
struct Trit {
  U a, b;
  Trit operator-() const { return {b, a}; }
  U supp() const { return a | b; }
  void add(Trit y) {
    U u = ~(a | b), v = ~(y.a | y.b);
    U x = (a & v) | (y.a & u) | (b & y.b);
    b = (b & v) | (y.b & u) | (a & y.a);
    a = x;
  }
  void mark(int j, int k) {
    if (k == 1)
      a |= U(1) << j;
    if (k == 2)
      b |= U(1) << j;
  }
};
constexpr int N = 576;
constexpr int CP = 1296;
const Ax stride{216, 36, 6, 1};
int enc(const Ax &a) { return 216 * a[0] + 36 * a[1] + 6 * a[2] + a[3]; }
Ax dec(int v) { return {v / 216, v / 36 % 6, v / 6 % 6, v % 6}; }
struct Row9 {
  Trit v[9]{};
  void mark(int j, int sign = 1) { v[j >> 6].mark(j & 63, sign); }
  bool neg(int j) const { return (v[j >> 6].b >> (j & 63)) & 1; }
  int leading() const {
    for (int i = 0; i < 9; i++)
      if (v[i].supp())
        return i * 64 + first(v[i].supp());
    return -1;
  }
  int last() const {
    for (int i = 8; i >= 0; i--)
      if (v[i].supp())
        return i * 64 + 63 - __builtin_clzll(v[i].supp());
    return -1;
  }
  void flip() {
    for (auto &t : v)
      t = -t;
  }
  void add(const Row9 &x, bool neg, int from = 0) {
    if (neg) {
      for (int i = from; i < 9; i++)
        v[i].add(-x.v[i]);
    } else {
      for (int i = from; i < 9; i++)
        v[i].add(x.v[i]);
    }
  }
};
struct Full {
  int var[CP], word[N], d = 0;
  Row9 piv[N];
  U used[9]{};
  vector<Row9> test;

  int rank = 0, n = 0;

  void add(Row9 a) {
    while (true) {
      int j = a.leading();
      if (j < 0)
        return;
      int k = j >> 6;
      U b = U(1) << (j & 63);
      if (used[k] & b) {
        a.add(piv[j], !a.neg(j), k);
      } else {
        if (a.neg(j))
          a.flip();
        piv[j] = a;
        used[k] |= b;
        rank++;
        return;
      }
    }
  }
  void reduce(Row9 &a) const {
    for (int i = 0; i < 9; i++)
      while (U t = a.v[i].supp() & used[i]) {
        int j = i * 64 + first(t);
        a.add(piv[j], !a.neg(j), i);
      }
  }
  void construct() {
    for (int w = 0; w < CP; w++)
      if (var[w] >= 0) {
        assert(d < N);
        word[d] = w;
        var[w] = d++;
      }
    assert(d == N);
    int l[4] = {}, c = 0;
    for (int i : I)
      for (int w = 0; w < CP; w++)
        if (w / stride[i] % 6 == 0) {
          int k = 0;
          Row9 a;
          int id[6];
          for (int j = 0; j < 6; j++) {
            int q = var[w + j * stride[i]];
            if (q >= 0) {
              id[k++] = q;
              a.mark(q);
            }
          }
          assert(k == 2 || k == 3);
          l[k]++;
          if (k == 3)
            add(a);
          else
            test.push_back(a);
          Row9 b;
          b.mark(id[0]);
          b.mark(id[1], 2);
          test.push_back(b);
        }
    assert(l[2] == 288 && l[3] == 576);
    for (int i : I)
      for (int j : I)
        if (i < j)
          for (int w = 0; w < CP; w++)
            if (w / stride[i] % 6 == 0 && w / stride[j] % 6 == 0) {
              Row9 a;
              int h = 0;
              c++;
              for (int r = 0; r < 6; r++)
                for (int s = 0; s < 6; s++) {
                  int q = var[w + r * stride[i] + s * stride[j]];
                  if (q >= 0)
                    a.mark(q), h++;
                }
              assert(h == 16);
              add(a);
            }
    assert(c == 216);
  }

  bool zero() {
    construct();
    for (auto row : test) {
      reduce(row);
      if (row.leading() < 0)
        return true;
    }
    return false;
  }
};
void testMixed(const string &path) {
  ifstream f(path);
  assert(f);
  int n, ct[3] = {};
  Mask m;
  while (f >> n) {
    assert(n == 1 || n == 2);
    for (int &v : m) {
      assert(bool(f >> v));
      assert(v >= 0 && v < 512);
    }
    Full a;
    for (int x = 0; x < 1296; x++) {
      auto w = dec(x);
      int b = 0;
      for (int i : I)
        if (w[i] >= 3)
          b |= 1 << i;
      int flip = n == 1 ? b == 0 : b == 0 || b == 2 || b == 4 || b == 6;
      int z = (w[0] * (1 + flip) + w[2] + w[3]) % 3 +
              3 * ((w[1] + w[2] + 2 * w[3]) % 3);
      a.var[x] = (m[b] >> z & 1) ? 1 : -1;
    }
    assert(a.zero());
    ct[n]++;
  }
  assert(ct[1] == 540 && ct[2] == 5100);
  for (int i : {1, 2})
    cout << "mode " << i << " forced zero " << ct[i] << endl;
}
} // namespace Split

int main(int argc, char **argv) {
  assert(argc == 2);
  Needle::init();
  Needle::fillhi();
  assert(Needle::high.size() == 66);
  Needle::testlo();
  Split::init();
  Split::initmatch();
  Split::relations();
  {
    ofstream f(argv[1]);
    assert(f);
    for (int i = 1; i <= 2; i++) {
      Split::Mix a;
      a.run(i, cout, f, 1);
    }
    assert(f.good());
  }
  Split::testMixed(argv[1]);
}
