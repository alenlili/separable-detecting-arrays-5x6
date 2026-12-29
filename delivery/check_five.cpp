#include "point5.h"
#define PLANES_LIBRARY
#include "check_planes7.cpp"
// Ordinary values 1..5 are the five retained letters, 6 the omitted
// ordinary letter. Zero is the added star in a 48-point square.
// The mask stores only triples outside [1,5]^3. All other occupied
// triples are determined by the layer's Latin square and the mask.
using namespace Cyclic;
using LL = long long;
bool finite3(int w) { return w / 49 % 6 && w / 7 % 7 % 6 && w % 7 % 6; }
int sid[343], sw[199];
struct Item {
  U m[4];
  bool conflict(const Item &b) const {
    return (m[0] & b.m[0]) | (m[1] & b.m[1]) | (m[2] & b.m[2]) |
           (m[3] & b.m[3]);
  }
  void put(int v) { m[v >> 6] |= U(1) << (v & 63); }
};
using Vec = vector<Item>;
using VI = vector<int>;
Vec P5[5];
string rows[5];
int type(int w) {
  return (w / 49 % 6 > 0) + (w / 7 % 7 % 6 > 0) + (w % 7 % 6 > 0);
}
void gen5() {
  setup();
  int n = 0;
  for (int i = 0; i < 3; i++)
    for (int w : allowed)
      if (type(w) == i)
        sid[w] = n, sw[n++] = w;
  assert(n == 199 && sid[342] < 64);
}
void fill5(int i) {
  auto &l = rows[i];
  auto &F = solver[0];
  F.init(144);
  for (int w : allowed)
    if (!finite3(w) || l[5 * (w / 49 - 1) + (w / 7 % 7 - 1)] - '0' + 1 == w % 7)
      F.add(w, covers[w], 3);
  auto emit = [&](int *z, int n) {
    assert(n == 48);
    Item v{};
    for (int k = 0; k < n; k++) {
      int w = z[k];
      if (!finite3(w))
        v.put(sid[w]);
    }
    P5[i].push_back(v);
    return false;
  };
  F.dfs(0, emit);
  cout << i << " " << l << " " << P5[i].size() << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
struct Bits {
  unsigned char sh[36];
  int n;
  Bits() {}
  Bits(const Item &v) {
    n = 0;
    for (int i = 0; i < 4; i++)
      for (U b = v.m[i]; b; b &= b - 1)
        sh[n++] = 64 * i + __builtin_ctzll(b);
    assert(n >= 4 && n <= 33);
  }
};
struct Table {
  vector<U> cell;
  Vec data;
  vector<Bits> bits;
  int width;
  void build() {
    bits.clear();
    bits.reserve(data.size());
    width = (int(data.size()) + 63) / 64;
    width = (width + 3) & -4;
    cell.assign(width * 199, 0);
    for (int i = 0; i < int(data.size()); i++) {
      bits.emplace_back(data[i]);
      const Bits &t = bits.back();
      for (int j = 0; j < t.n; j++)
        cell[t.sh[j] * width + (i >> 6)] |= U(1) << (i & 63);
    }
  }
  void filter(const Bits &t, U *__restrict out) const {
    const U *ptr[36];
    int n = t.n;
    for (int i = 0; i < n; i++)
      ptr[i] = cell.data() + t.sh[i] * width;
    int i = 0;
    for (int j = 0; j < width; j++)
      out[j] = ptr[0][j] | ptr[1][j] | ptr[2][j] | ptr[3][j];
    for (i = 4; i + 8 <= n; i += 8) {
      for (int j = 0; j < width; j++)
        out[j] |= ptr[i][j] | ptr[i + 1][j] | ptr[i + 2][j] | ptr[i + 3][j] |
                  ptr[i + 4][j] | ptr[i + 5][j] | ptr[i + 6][j] | ptr[i + 7][j];
    }
    for (; i < n; i++)
      for (int j = 0; j < width; j++)
        out[j] |= ptr[i][j];
    for (int j = 0; j < width; j++)
      out[j] = ~out[j];
    int rem = data.size() & 63, r = data.size() >> 6;
    if (rem)
      out[r++] &= (U(1) << rem) - 1;
    while (r < width)
      out[r++] = 0;
  }
};
Table all[5], nearby[5];
struct Adj {
  vector<U> v;
  int w;
  U *operator[](int i) { return &v[i * w]; }
  void create(const Table &A, const Table &B) {
    w = B.width;
    v.resize(w * A.bits.size());
    for (int i = 0; i < int(A.bits.size()); i++)
      B.filter(A.bits[i], (*this)[i]);
  }
} ac, ad, bc, bd;
void loadrow(int t, const Item &u) {
  auto &r = pool[t];
  int n = 0;
  r.m = Mask{};
  auto add = [&](int w) {
    r.r[n++] = w;
    r.m.set(w);
  };
  for (int i = 0; i < 4; i++)
    for (U b = u.m[i]; b; b &= b - 1)
      add(sw[64 * i + __builtin_ctzll(b)]);
  for (int x = 1; x <= 5; x++)
    for (int y = 1; y <= 5; y++) {
      int z = rows[t][5 * (x - 1) + y - 1] - '0' + 1;
      if (!r.m.test(encode(x, y, 6)) && !r.m.test(encode(x, y, 0)))
        add(encode(x, y, z));
    }
  assert(n == 48);
#ifdef FIVE_LIBRARY
  int ct[145] = {};
  for (int w : r.r)
    for (int k : xyz)
      ct[covers[w][k]]++;
  for (int i = 1; i <= 144; i++)
    assert(ct[i] == 1);
#endif
}
LL edgecnt, quadcnt, quintcnt;
double dtimer[6];
void runanchor(const Item &u) {
  static vector<U> temp;
  auto tstart = clock();
  Bits m(u);
  for (int j = 1; j <= 4; j++) {
    auto &L = nearby[j];
    L.data.clear();
    auto &G = all[j];
    temp.resize(G.width);
    G.filter(m, temp.data());
    for (int k = 0; k < G.width; k++)
      for (U b = temp[k]; b; b &= b - 1)
        L.data.push_back(G.data[64 * k + __builtin_ctzll(b)]);
    if (L.data.empty())
      return;
    L.build();
  }
  array<int, 4> axes = {1, 2, 3, 4};
  sort(axes.begin(), axes.end(), [](int a, int b) {
    return nearby[a].data.size() < nearby[b].data.size();
  });
  Table &A = nearby[axes[0]], &B = nearby[axes[1]], &C = nearby[axes[2]],
        &D = nearby[axes[3]];
  auto at = clock();
  dtimer[0] += at - tstart;
  ac.create(A, C);
  ad.create(A, D);
  bc.create(B, C);
  bd.create(B, D);
  dtimer[1] += clock() - at;
  at = clock();
  VI res(64 * C.width);
  temp.resize(B.width);
  for (int a = 0; a < int(A.bits.size()); a++) {
    B.filter(A.bits[a], temp.data());
    auto *av = ac[a];
    auto *au = ad[a];
    for (int k = 0; k < B.width; k++)
      for (U v = temp[k]; v; v &= v - 1) {
        int b = 64 * k + __builtin_ctzll(v);
        edgecnt++;
        int count = 0;
        auto *bv = bc[b];
        auto *bu = bd[b];
        for (int l = 0; l < C.width; l++)
          for (U q = av[l] & bv[l]; q; q &= q - 1)
            res[count++] = 64 * l + __builtin_ctzll(q);
        if (!count)
          continue;
        for (int l = 0; l < D.width; l++)
          for (U q = au[l] & bu[l]; q; q &= q - 1) {
            int d = 64 * l + __builtin_ctzll(q);
            for (int j = 0; j < count; j++) {
              int c = res[j];
              quadcnt++;
              if (!C.data[c].conflict(D.data[d])) {
                quintcnt++;
                loadrow(0, u);
                loadrow(axes[0], A.data[a]);
                loadrow(axes[1], B.data[b]);
                loadrow(axes[2], C.data[c]);
                loadrow(axes[3], D.data[d]);
                test({0, 1, 2, 3, 4});
              }
            }
          }
      }
  }
  dtimer[2] += clock() - at;
}

using Index = std::array<int, 199>;
vector<Index> symm;
void sym(const string &s, int sz) {
  using namespace Pointed;
  vector<Move> g;
  auto key = canonical(points(s), 0, 0, &g);
  assert(key == s && int(g.size()) == sz);
  for (auto &h : g) {
    assert(h.p[0] == 0 && h.f[0][0] == 0);
    for (auto v : points(s)) {
      auto w = h.apply(v);
      assert(w[3] == s[Pointed::key(w)] - '0');
    }
    Index ind;
    for (int i = 0; i < 199; i++) {
      int t = sw[i], arr[4] = {1, t / 49, t / 7 % 7, t % 7};
      int w = 0;
      for (int j = 1; j < 4; j++) {
        int x = arr[h.p[j]];
        if (x && x < 6)
          x = h.f[j][x - 1] + 1;
        w = w * 7 + x;
      }
      ind[i] = sid[w];
      assert(sw[ind[i]] == w);
    }
    symm.push_back(ind);
  }
}
bool least(const Item &v) {
  Bits b(v);
  for (auto &h : symm) {
    Item u{};
    for (int i = 0; i < b.n; i++)
      u.put(h[b.sh[i]]);
    if (lexicographical_compare(u.m, u.m + 4, v.m, v.m + 4))
      return false;
  }
  return true;
}
#ifndef FIVE_LIBRARY
int main(int argc, char **argv) {
  assert(argc >= 4 && argc <= 7);
  int mode = argc >= 5 ? atoi(argv[4]) : 0;
  int from = argc >= 6 ? atoi(argv[5]) : 0;
  int until = argc >= 7 ? atoi(argv[6]) : 1000000;
  assert(mode >= 0 && mode <= 2 && from >= 0 && until >= from);
  int root = atoi(argv[2]);
  assert(root >= 0 && root < 34);
  ifstream f(argv[1]);
  assert(f);
  string s;
  int id, parent, alpha, mu;
  for (int k = 0; k <= root; k++) {
    f >> id >> parent >> alpha >> mu >> s;
    assert(f && id == k && s.size() == 125);
  }
  gen5();
  pool.resize(5);
  for (int k = 0; k < 5; k++)
    rows[k] = s.substr(25 * k, 25);
  sym(s, alpha);
  out.open(argv[3]);
  assert(out);
  for (int j = 0; j < 5; j++) {
    fill5(j);
    if (j) {
      all[j].data.swap(P5[j]);
      all[j].build();
    }
  }
  int m = 0, n = 0;
  vector<int> starts;
  for (int i = 0; i < int(P5[0].size()); i++)
    if (mode == 2 || int(P5[0][i].m[0] >> sid[342] & 1) == 1 - mode) {
      n++;
      if (least(P5[0][i]))
        starts.push_back(i);
    }
  cout << "type " << root << " group " << alpha << " anchors " << n
       << " starts " << starts.size() << endl;
  auto show = [&]() {
    cout << "n " << m << " edges " << edgecnt << " cd " << quadcnt << " quints "
         << quintcnt << " got " << calls[6] << " times";
    for (int i = 0; i < 3; i++)
      cout << " " << dtimer[i] / CLOCKS_PER_SEC;
    cout << " elapsed " << clock() / double(CLOCKS_PER_SEC) << endl;
  };
  // Mode 0 includes only (6,6,6) anchors. Mode 1 complements that list.
  // Mode 2 uses all anchors. The optional interval is zero-based, half-open.
  until = min(until, int(starts.size()));
  assert(from <= until);
  cout << "mode " << mode << " interval " << from << " " << until << endl;
  m = from;
  for (int it = from; it < until; it++) {
    auto x = starts[it];
    runanchor(P5[0][x]);
    m++;
    if (!(m & (m - 1)) || !(m % 1000)) {
      out.flush();
      show();
    }
  }
  out.close();
  assert(out);
  cout << "result " << root << " " << n << " " << m << " " << quintcnt << " "
       << calls[6] << endl;
  show();
  stats(0);
}
#endif
