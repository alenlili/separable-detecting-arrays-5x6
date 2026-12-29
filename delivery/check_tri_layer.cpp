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
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using LL = long long;
using B = unsigned char;
using P = array<int, 6>;
using A = array<int, 4>;
using W = array<int, 3>;
using L = array<B, 36>;
using R = array<B, 30>;
using V = vector<int>;
const P id = {0, 1, 2, 3, 4, 5};
const A axes = {0, 1, 2, 3};
int low(U x) { return __builtin_ctzll(x); }
int key(int i, int j, int k) { return 36 * i + 6 * j + k; }
int number(A x) { return 216 * x[0] + key(x[1], x[2], x[3]); }
int key(W v) { return key(v[0], v[1], v[2]); }
W decode(int m) { return {m / 36, m / 6 % 6, m % 6}; }
P inv(P p) {
  P q;
  for (int i : id)
    q[p[i]] = i;
  return q;
}
P mul(P a, P b) {
  for (int &j : b)
    j = a[j];
  return b;
}
void put(L &f, int x, int y, int z) {
  assert(f[6 * x + y] == 6);
  f[6 * x + y] = z;
}
void check(L f) {
  for (int i : id) {
    int a = 0, b = 0;
    for (int j : id)
      a |= 1 << f[6 * i + j], b |= 1 << f[6 * j + i];
    assert(a == 63 && b == 63);
  }
}
struct Board {
  U a[4] = {};
  void add(int t) { a[t / 64] |= U(1) << (t % 64); }
  bool hit(const Board &b) const {
    return (a[0] & b.a[0]) | (a[1] & b.a[1]) | (a[2] & b.a[2]) |
           (a[3] & b.a[3]);
  }
  Board operator|(const Board &b) const {
    Board t;
    for (int i : axes)
      t.a[i] = a[i] | b.a[i];
    return t;
  }
};
// Three perfect matchings are omitted: for one 30-point layer the three
// forbidden pairs have the form y=A(x), z=B(x), z=C(y). Relabel the
// three alphabets to obtain y=x, z=x, z=g(y), up to conjugation of g.
struct Pool {
  P g, row, col;
  vector<R> all;
  R current;
  int size;
  vector<U> ban[216];
  void rec(int a, int k) {
    if (a == 36) {
      assert(k == 30);
      all.push_back(current);
      return;
    }
    int x = a / 6, y = a % 6;
    if (x == y) {
      rec(a + 1, k);
      return;
    }
    for (int v = 63 & ~(row[x] | col[y]); v; v &= v - 1) {
      int b = v & -v;
      current[k] = key(x, y, __builtin_ctz(v));
      row[x] ^= b;
      col[y] ^= b;
      rec(a + 1, k + 1);
      row[x] ^= b;
      col[y] ^= b;
    }
  }
  void build(P v) {
    g = v;
    for (int x : id) {
      row[x] = 1 << x;
      col[x] = 1 << g[x];
    }
    rec(0, 0);
    size = (all.size() + 63) / 64;
    assert(0 < size && size <= 512);
    for (auto &x : ban)
      x.assign(size, 0);
    for (int i = 0; i < int(all.size()); i++)
      for (int t : all[i])
        ban[t][i >> 6] |= U(1) << (i & 63);
  }
};
struct Conj {
  P f;
  Pool *pool;
};
Pool group[11];
map<P, Conj> which;
void make() {
  P p = id;
  int n = 0;
  do {
    if (which.count(p))
      continue;
    auto &q = group[n++];
    q.build(p);
    P r = id;
    do {
      which[mul(r, mul(p, inv(r)))] = {r, &q};
    } while (next_permutation(r.begin(), r.end()));
  } while (next_permutation(p.begin(), p.end()));
  assert(n == 11 && which.size() == 720);
}
struct Convert {
  Pool *pool;
  int back[216], forward[216];
  void set(P a, P b, P c) {
    auto &v = which.at(mul(inv(b), mul(c, a)));
    P u = v.f, w = mul(a, u), z = mul(b, u);
    pool = v.pool;
    assert(mul(c, w) == mul(z, pool->g));
    for (int i : id)
      for (int j : id)
        for (int k : id) {
          int h = key(i, j, k), g = key(u[i], w[j], z[k]);
          back[g] = h;
          forward[h] = g;
        }
  }
  void list(const L &h, vector<Board> &out) const {
    int n = pool->size;
    U bad[512];
    const U *mask[36];
    for (int a = 0; a < 36; a++)
      mask[a] = pool->ban[back[6 * a + h[a]]].data();
    for (int i = 0; i < n; i++)
      bad[i] = mask[0][i] | mask[1][i] | mask[2][i] | mask[3][i];
    for (int t = 4; t < 36; t += 4) {
      const U *a = mask[t], *b = mask[t + 1], *c = mask[t + 2],
              *d = mask[t + 3];
      for (int i = 0; i < n; i++)
        bad[i] |= a[i] | b[i] | c[i] | d[i];
    }
    bad[n - 1] |= ~U(0) << ((pool->all.size() - 1) % 64) << 1;
    out.clear();
    for (int i = 0; i < n; i++)
      for (U v = ~bad[i]; v; v &= v - 1) {
        Board b;
        for (int w : pool->all[64 * i + low(v)])
          b.add(forward[w]);
        out.push_back(b);
      }
  }
};

namespace Four {
using V = array<int, 4>;
using Mat = array<V, 4>;
constexpr V I{0, 1, 2, 3};
int pw[] = {1, 3, 9, 27, 81};
V trit[81];
int line[81][4], cell[108][3];
void init() {
  for (int t = 0; t < 81; t++)
    for (int i : I) {
      int p = pw[i], a = trit[t][i] = t / p % 3;
      int l = line[t][i] = 27 * i + t % p + p * (t / (3 * p));
      cell[l][a] = t;
    }
}
int form(const Mat &a, int i, const V &v) {
  int z = 12;
  for (int j : I)
    z += a[i][j] * v[j];
  return z % 3;
}
Mat make(int x) {
  Mat a = {};
  for (int i : I)
    for (int j : I)
      if (i != j) {
        if (i == 0 || !j || (i == 1 && j == 2))
          a[i][j] = 1;
        else {
          a[i][j] = (x & 1) ? -1 : 1;
          x >>= 1;
        }
      }
  assert(!x);
  return a;
}
V normalize(Mat &a) {
  V s = a[0];
  s[0] = a[1][0] * a[1][2] * s[2];
  for (int i : I) {
    int j = i ? 0 : 1;
    int q = a[i][j] * s[j];
    for (int k : I)
      a[i][k] *= q * s[k];
  }
  return s;
}
struct Profile {
  int x, h;
  Mat a;
  int tau[108], r[81], mask[81];
  void setup(int k, int c) {
    x = k;
    h = c;
    a = make(x);
    for (int l = 0; l < 108; l++)
      tau[l] = form(a, l / 27, trit[cell[l][0]]) == trit[h][l / 27];
    for (int t = 0; t < 81; t++) {
      int m = 0;
      for (int i : I)
        if (tau[line[t][i]])
          m |= 1 << i;
      mask[t] = m;
      r[t] = __builtin_popcount(m);
    }
  }
};
vector<pair<int, int>> types() {
  vector<pair<int, int>> ans;
  for (int x = 0; x < 32; x++) {
    Mat a = make(x);
    V p = I;
    bool ok = true;
    do {
      Mat b;
      for (int i : I)
        for (int j : I)
          b[i][j] = a[p[i]][p[j]];
      normalize(b);
      if (b > a) {
        ok = false;
        break;
      }
    } while (next_permutation(p.begin(), p.end()));
    if (!ok)
      continue;
    bool done[81] = {};
    for (int h = 0; h < 81; h++)
      if (!done[h]) {
        ans.push_back({x, h});
        for (auto &t : trit)
          for (int s : {1, 2}) {
            int z = 0;
            for (int i : I)
              z += pw[i] * ((s * trit[h][i] + form(a, i, t)) % 3);
            done[z] = true;
          }
      }
  }
  return ans;
}
} // namespace Four
using Trio = array<int, 3>;
const Trio tri{0, 1, 2};
int flipidx[216];
struct Unit {
  Board a, b, t;
  int k;
};
struct Group {
  vector<Unit> s;
};
bool eq(const Board &a, const Board &b) {
  for (int k : axes)
    if (a.a[k] != b.a[k])
      return false;
  return true;
}
struct BH {
  size_t operator()(const Board &a) const {
    U h = 0;
    for (auto v : a.a)
      h = (h ^ v) * U(0x9e3779b97f4a7c15ULL);
    return (h ^ (h >> 32)) & 0xffffffffu;
  }
};
bool operator==(const Board &a, const Board &b) { return eq(a, b); }
struct Item {
  Trio p;
};
ofstream cert;
int best = 181;
string left_, right_;
struct Job : Four::Profile {
  int f0;
  L f;
  Group g[3];
  Board target;
  LL npool, nlinks, nhits;
  int trans[3][3][3];
  void init4(int x, int h) {
    setup(x, h);
    for (int i : tri)
      for (int v : tri)
        for (int j : tri) {
          int u = i == 0 ? 2 : 1;
          int w = i == 2 ? 2 : 3;
          assert(u != w && u != i + 1 && w != i + 1);
          trans[i][v][j] =
              (15 + a[i + 1][w] * (Four::trit[h][i + 1] - a[i + 1][0] * v -
                                   a[i + 1][u] * j)) %
              3;
        }
  }
  int zval(int i, int j) const {
    return (15 + a[0][3] * (Four::trit[h][0] - a[0][1] * i - a[0][2] * j)) % 3;
  }
  vector<int> signs() {
    int pivot[9] = {};
    int count = 0;
    for (int u : tri)
      for (int t : tri) {
        int w = 0;
        for (int i : tri)
          for (int j : tri) {
            Trio v{i, j, zval(i, j)};
            if (v[u] == t)
              w |= 1 << (3 * i + j);
          }
        while (w) {
          int b = __builtin_ctz(w);
          if (pivot[b])
            w ^= pivot[b];
          else {
            pivot[b] = w;
            count++;
            break;
          }
        }
      }
    assert(count == 7);
    vector<int> res;
    for (int h = 0; h < 512; h++) {
      bool ok = true;
      for (int k = 0; k < 9; k++)
        if (pivot[k] && (h >> k & 1))
          ok = false;
      if (ok)
        res.push_back(h);
    }
    return res;
  }
  void fix0(int l) {
    f0 = l;
    target = Board{};
    f.fill(6);
    for (int x : id)
      for (int y : id) {
        int a = x % 3, b = y % 3;
        int z = zval(a, b) + 3 * (x / 3 ^ y / 3 ^ (l >> (3 * a + b) & 1));
        put(f, x, y, z);
        for (int c : id)
          if (c != z)
            target.add(key(x, y, c));
      }
    check(f);
  }
  void single(int d, int k, vector<Board> &v) {
    P m[3];
    for (int i : tri)
      for (int j : id)
        m[i][j] = trans[i][d][j % 3] + 3 * ((k >> (3 * i + j % 3) & 1) ^ j / 3);
    Convert cv;
    cv.set(m[2], m[1], m[0]);
    cv.list(f, v);
    npool += v.size();
  }
  void build(int d) {
    auto &b = g[d];
    b.s.clear();
    vector<Board> a, c;
    for (int k = 0; k < 256; k++) {
      single(d, k, a);
      single(d, k ^ 511, c);
      for (auto &x : a)
        for (auto &y : c)
          if (!x.hit(y))
            b.s.push_back({x, y, x | y, k});
    }
  }
  map<Trio, vector<Item>> all;

  struct Fast {
    struct Entry {
      Board t;
      int idx;
      bool operator<(const Entry &v) const { return idx < v.idx; }
    };
    struct Bin {
      int offs[100001] = {};
      vector<Entry> dat;
    };
    Bin *boxes;
    int id[64], pb[10], choices[10][3], tr[5], tags[5];
    int read(const Board &b, int e) {
      int w = 6 * tr[e], j = w >> 6, y = w & 63;
      int m = (b.a[j] >> y) & 63;
      if (y > 58)
        m |= (b.a[j + 1] << (64 - y)) & 63;
      int u = tags[e];
      return (m & ((1 << u) - 1)) | ((m >> (u + 1)) << u);
    }
    int code(const Board &b) {
      int z = 0;
      for (int e = 0; e < 5; e++) {
        int v = read(b, e);
        assert(__builtin_popcount(v) == 2);
        z = 10 * z + id[v];
      }
      return z;
    }
    void build(Group &a, Group &b, L &f) {
      int used = 0;
      int cols = 0, rows = 0;
      for (int r = 0; r < 36 && used < 5; r++) {
        if ((rows >> (r / 6) & 1) || (cols >> (r % 6) & 1))
          continue;
        tr[used] = r;
        tags[used] = f[r];
        if (__builtin_popcount(read(a.s[0].t, used)) != 2 ||
            __builtin_popcount(read(b.s[0].t, used)) != 2)
          continue;
        used++;
        rows |= 1 << (r / 6);
        cols |= 1 << (r % 6);
      }
      assert(used == 5);
      int n = 0;
      for (int i = 0; i < 32; i++)
        if (__builtin_popcount(i) == 2)
          id[i] = n, pb[n++] = i;
      for (int i = 0; i < 10; i++) {
        int z = 0;
        for (int j = 0; j < 10; j++)
          if (!(pb[i] & pb[j]))
            choices[i][z++] = j;
        assert(z == 3);
      }
      boxes = new Bin[2];
      for (int l = 0; l < 2; l++) {
        auto &s = l ? b.s : a.s;
        auto &z = boxes[l];
        for (auto &w : s)
          z.offs[code(w.t) + 1]++;
        for (int k = 1; k <= 100000; k++)
          z.offs[k] += z.offs[k - 1];
        z.dat.resize(s.size());
        vector<int> left(z.offs, z.offs + 100000);
        for (int i = 0; i < int(s.size()); i++)
          z.dat[left[code(s[i].t)]++] = {s[i].t, i};
      }
    }
    template <class Callback> void run(Callback cb) {
      auto &a = boxes[0], &b = boxes[1];
      for (int t = 0; t < 100000; t++) {
        if (a.offs[t] == a.offs[t + 1])
          continue;
        for (int v0 : choices[t / 10000])
          for (int v1 : choices[t / 1000 % 10])
            for (int v2 : choices[t / 100 % 10])
              for (int v3 : choices[t / 10 % 10])
                for (int v4 : choices[t % 10]) {
                  int u = v0 * 10000 + v1 * 1000 + v2 * 100 + v3 * 10 + v4;
                  int lo = b.offs[u], hi = b.offs[u + 1];
                  if (lo == hi)
                    continue;
                  for (int i = a.offs[t]; i < a.offs[t + 1]; i++) {
                    auto &s = a.dat[i];
                    for (int j = lo; j < hi; j++) {
                      auto &w = b.dat[j];
                      if ((s.t.a[0] & w.t.a[0]) || (s.t.a[1] & w.t.a[1]) ||
                          (s.t.a[2] & w.t.a[2]) || (s.t.a[3] & w.t.a[3]))
                        continue;
                      cb(s.idx, w.idx);
                    }
                  }
                }
      }
      delete[] boxes;
    }
  };
  void join() {
    Trio order = tri;
    sort(order.begin(), order.end(),
         [&](int a, int b) { return g[a].s.size() < g[b].s.size(); });
    auto &a = g[order[0]], &b = g[order[1]], &c = g[order[2]];
    if (a.s.empty())
      return;
    unordered_multimap<Board, int, BH> index;
    for (int i = 0; i < int(c.s.size()); i++)
      index.emplace(c.s[i].t, i);
    Fast fast;
    fast.build(a, b, f);
    fast.run([&](int i, int j) {
      nlinks++;
      auto &t = a.s[i].t;
      auto &u = b.s[j].t;
      assert(!t.hit(u));
      Board need;
      for (int k : axes)
        need.a[k] = target.a[k] ^ t.a[k] ^ u.a[k];
      auto it = index.equal_range(need);
      for (auto v = it.first; v != it.second; v++) {
        Item s;
        Trio r;
        s.p[order[0]] = i;
        s.p[order[1]] = j;
        s.p[order[2]] = v->second;
        for (int j : tri)
          r[j] = g[j].s[s.p[j]].k;
        all[r].push_back(s);
        nhits++;
      }
    });
  }
  Board complement(const Board &u) {
    Board v;
    for (int k : axes)
      for (U z = u.a[k]; z; z &= z - 1)
        v.add(flipidx[k * 64 + low(z)]);
    return v;
  }

  string encode(const Item &x, bool reverse = false) {
    A count{};
    int triple[4][216] = {}, pair[4][4][36] = {};
    vector<int> cells;
    for (int j : tri) {
      auto &u = g[j].s[x.p[j]];
      for (int a = 0; a < 2; a++) {
        Board b = a ? u.b : u.a;
        for (int k : axes)
          for (U z = b.a[k]; z; z &= z - 1) {
            int t = 64 * k + low(z);
            assert(t < 216);
            int q = j + 3 * a;
            if (reverse) {
              t = flipidx[t];
              q = (q + 3) % 6;
            }
            W w = decode(t);
            A r{q, w[0], w[1], w[2]};
            cells.push_back(number(r));
            for (int i : axes) {
              int idx = 0;
              for (int m : axes)
                if (m != i)
                  idx = 6 * idx + r[m];
              triple[i][idx]++;
              for (int m = 0; m < i; m++)
                pair[i][m][6 * r[i] + r[m]]++;
            }
          }
      }
    }
    assert(cells.size() == 180);
    for (int i : axes) {
      for (int n : triple[i])
        assert(n <= 1);
      for (int m = 0; m < i; m++)
        for (int n : pair[i][m])
          assert(n == 5);
    }
    sort(cells.begin(), cells.end());
    string z;
    for (int w : cells)
      for (int c : {216, 36, 6, 1})
        z += char('0' + w / c % 6);
    return z;
  }
  void analyze() {
    LL seen = 0, good = 0, fit = 0, maxcount = 0, ntest = 0;
    int mn = 181;
    for (auto &v : all) {
      auto &t = v.second;
      seen += t.size();
      maxcount = max(maxcount, LL(t.size()));
      bool found = false;
      for (auto &x : t) {
        string one = encode(x);
        cert << this->x << " " << h << " " << f0 << " " << v.first[0] << " "
             << v.first[1] << " " << v.first[2] << " " << one << "\n";
        Board ca[3], cb[3];
        for (int j : tri) {
          auto &u = g[j].s[x.p[j]];
          ca[j] = complement(u.b);
          cb[j] = complement(u.a);
        }
        for (auto &y : t) {
          ntest++;
          int overlap = 0;
          for (int j : tri) {
            auto &u = g[j].s[y.p[j]];
            for (int k : axes) {
              overlap += __builtin_popcountll(ca[j].a[k] & u.a.a[k]) +
                         __builtin_popcountll(cb[j].a[k] & u.b.a[k]);
            }
          }
          if (overlap < best) {
            best = overlap;
            left_ = one;
            right_ = encode(y, true);
          }
          mn = min(mn, overlap);
          if (!overlap) {
            good++;
            found = true;
          }
        }
      }
      fit += found;
    }
    assert(seen == nhits);
    cout << " pts " << seen << " keys " << all.size() << " max " << maxcount
         << " pairs " << good << " sign " << fit << " ntest " << ntest
         << " min " << mn;
  }
  void run(int x, int h) {
    init4(x, h);
    for (int b : signs()) {

      fix0(b);
      all.clear();
      npool = nlinks = nhits = 0;
      for (int j : tri)
        build(j);
      cout << x << " " << h << " f " << b << " pls " << npool << " s";
      for (auto &z : g)
        cout << " " << z.s.size();
      cout << " t " << double(clock()) / CLOCKS_PER_SEC << flush;
      join();
      cout << " links " << nlinks;
      analyze();
      cout << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  cert.open(argv[1]);
  assert(cert);
  make();
  Four::init();
  for (int z = 0; z < 216; z++) {
    auto w = decode(z);
    for (auto &i : w)
      i = (i + 3) % 6;
    flipidx[z] = key(w);
  }
  for (auto p : Four::types()) {
    Job s;
    s.run(p.first, p.second);
  }
  cert.flush();
  assert(cert);
  cert.close();
  cout << "minimum " << best << "\nleft " << left_ << "\nright " << right_
       << "\n";
  assert(best == 12);
  return 0;
}
