#ifdef __AVX2__
#include <immintrin.h>
#endif
#define TWO_SIGNS
#include "sign_squares.h"
namespace Lines {
using SI = uint16_t;
using Codes = array<SI, 7>;
struct Item {
  K data;
  Codes key;
};
struct Bucket {
  vector<Item> items;
  vector<int> roots, order;

} table[7];
SI labels[7][823543];
int qpow[7] = {1, 7, 49, 343, 2401, 16807, 117649};
int indexPatterns;
struct Pattern {
  int x[7];
} patterns[8100];
int axis[5];
bool whole;
LL ordinal, hits;
int starcode(int z) { return encode(0, 1, z); }
void initrow(int k) {
  setTarget(k);
  indexPatterns = 1;
  int t = 0;
  for (int a = 1; a <= 6; a++)
    if (a != target[0][1])
      axis[t++] = a;
  whole = iso.size() >= 5;
  if (!whole) {
    int size = 0;
    for (int j = 0; j < 5; j++) {
      int w = starcode(axis[j]), r = 0;
      for (auto &a : iso)
        r += a[w] == w;
      if (r > size) {
        swap(axis[0], axis[j]);
        size = r;
      }
    }
    int w = starcode(axis[0]);
    iso.erase(remove_if(iso.begin(), iso.end(),
                        [&](const Move &m) { return m[w] != w; }),
              iso.end());
  }
  for (int j : id) {
    P t = id;
    do {
      bool ok = true;
      int v = 0;
      if (j && par(t) != aim[1])
        continue;
      if (!j && t[0])
        continue;
      for (int i : id) {
        if ((i || j) && target[i][j] == t[i])
          ok = false;
        v += qpow[i] * t[i];
      }
      if (!ok)
        continue;
      int h = indexPatterns++;
      assert(h < 8100 && labels[j][v] == 0);
      labels[j][v] = h;
      for (int i : id)
        patterns[h].x[i] = encode(i, j, t[i]);
    } while (next_permutation(t.begin(), t.end()));
  }
}
inline Codes codeK(const K &b, int &z) {
  int q[7] = {};
  each(b, [&](int w) { q[w / 7 % 7] += qpow[w / 49] * (w % 7); });
  Codes v;
  for (int j : id) {
    v[j] = labels[j][q[j]];
    assert(v[j]);
  }
  z = q[1] % 7;
  return v;
}
void insert(const K &b, int ord, bool first) {
  int z;
  auto v = codeK(b, z);
  assert(z && z != target[0][1]);
  auto &t = table[z];
  if (first)
    t.roots.push_back(t.items.size());
  t.order.push_back(ord);
  t.items.push_back({b, v});
}
void addTable(K b, const L &y) {
  hits++;
  if (!whole) {
    int z = y[0][1];
    if (z != axis[0]) {
      if (z == axis[1] || z == axis[2])
        insert(b, 0, false);
      return;
    }
  }
  if (iso.size() == 1) {
    insert(b, ordinal++, true);
    return;
  }
  static K ls[180];
  int n = 0;
  for (auto &m : iso) {
    K c{};
    each(b, [&](int w) {
      int t = m[w];
      c[t / 64] |= 1ULL << (t % 64);
    });
    if (c < b)
      return;
    if (whole)
      ls[n++] = c;
  }
  if (whole) {
    sort(ls, ls + n);
    n = unique(ls, ls + n) - ls;
    assert(ls[0] == b);
    for (int i = 0; i < n; i++)
      insert(ls[i], ordinal, i == 0);
  } else
    insert(b, ordinal, true);
  ordinal++;
}
LL triangles, unfiltered, loops, valid4, slots5, overlap;
static constexpr int Batch = 1024, Width = Batch / 64;
alignas(64) U pres[343][Width], ok[8100][Width];
void build(const vector<Item> &items, int st, int end) {
  memset(pres, 0, sizeof(pres));
  for (int j = st; j < end; j++) {
    int d = j - st;
    each(items[j].data, [&](int w) { pres[w][d / 64] |= 1ULL << (d % 64); });
  }
  for (int i = 1; i < indexPatterns; i++) {
    const auto &v = patterns[i].x;
    for (int k = 0; k < Width; k++)
      ok[i][k] =
          ~(pres[v[0]][k] | pres[v[1]][k] | pres[v[2]][k] | pres[v[3]][k] |
            pres[v[4]][k] | pres[v[5]][k] | pres[v[6]][k]);
  }
}
void filter(const Codes &t, int start, int end, int lo, vector<int> &out) {
  const U *a = ok[t[0]], *b = ok[t[1]], *c = ok[t[2]], *d = ok[t[3]],
          *e = ok[t[4]], *f = ok[t[5]], *g = ok[t[6]];
  auto add = [&](int k, U m) {
    while (m) {
      int v = start + 64 * k + __builtin_ctzll(m);
      if (v >= lo && v < end)
        out.push_back(v);
      m &= m - 1;
    }
  };
#ifdef __AVX2__
  using X = __m256i;
  for (int k = 0; k < Width; k += 4) {
    auto load = [&](const U *r) {
      return _mm256_load_si256((const X *)(r + k));
    };
    auto ab = _mm256_and_si256(load(a), load(b));
    auto cd = _mm256_and_si256(load(c), load(d));
    auto ef = _mm256_and_si256(load(e), load(f));
    auto z = _mm256_and_si256(_mm256_and_si256(ab, cd),
                              _mm256_and_si256(ef, load(g)));
    if (!_mm256_testz_si256(z, z)) {
      U mask[4];
      _mm256_storeu_si256((X *)mask, z);
      for (int j = 0; j < 4; j++)
        add(j + k, mask[j]);
    }
  }
#else
  for (int k = 0; k < Width; k++)
    add(k, a[k] & b[k] & c[k] & d[k] & e[k] & f[k] & g[k]);
#endif
}
using Neighbors = vector<vector<int>>;
void neighbors(const Bucket &B, const Bucket &C, int l, int u, Neighbors &out) {
  out.clear();
  out.resize(u - l);
  vector<int> begin(u - l, 0);
  if (whole)
    for (int i = l; i < u; i++)
      begin[i - l] =
          int(lower_bound(C.order.begin(), C.order.end(), B.order[B.roots[i]]) -
              C.order.begin());
  int n = C.items.size();
  for (int a = (begin[0] / Batch) * Batch; a < n; a += Batch) {
    int end = min(a + Batch, n);
    build(C.items, a, end);
    for (int i = l; i < u && begin[i - l] < end; i++) {
      int x = B.roots[i];
      filter(B.items[x].key, a, end, begin[i - l], out[i - l]);
    }
  }
  // For a representative in each batch, compare all possible neighbours
  // against the disjointness of the original 48 positions.
  if (l < u) {
    int i = (l + u) / 2;
    auto x = B.roots[i];
    vector<int> direct;
    for (int j = 0; j < n; j++)
      if ((!whole || C.order[j] >= B.order[x]) &&
          !conflict(B.items[x].data, C.items[j].data))
        direct.push_back(j);
    assert(direct == out[i - l]);
  }
}
LL full = 0;
ofstream good;
void solution() {
  int count = 0;
  string msg;
  for (int r = 0; r < 6; r++) {
    L q{};
    for (int w : Cyclic::s[r]) {
      int x = w / 49, y = w / 7 % 7, z = w % 7;
      q[x][y] = z;
      if (x && y && z) {
        msg += char(48 + r);
        msg += char(47 + x);
        msg += char(47 + y);
        msg += char(47 + z);
      }
    }
    check(q);
    auto g = profile(q);
    bool match = g[1] == aim[1] && g[2] == aim[2];
    assert(r >= 4 || match);
    count += match;
  }
  assert(msg.size() == 720);
  slots5 += count >= 5;
  good << full << " " << count << " " << aim[1] << " " << aim[2] << " " << msg
       << "\n";
  if (count == 6) {
    full++;
    cout << "TWO UNIFORM " << full << endl;
  }
}
void scan(const Item &B, const Bucket &C, const Bucket &D, const vector<int> &x,
          const vector<int> &y) {
  if (x.empty() || y.empty())
    return;
  save(1, B.data);
  static vector<K> buf;
  buf.clear();
  for (int h : y) {
    const auto &v = D.items[h].data;
    assert(!conflict(v, B.data));
    buf.push_back(v);
  }
  triangles += x.size() + y.size();
  loops += x.size() * y.size();
  for (int i : x) {
    const K &a = C.items[i].data;
    assert(!conflict(a, B.data));
#ifdef __AVX2__
    auto p = _mm256_loadu_si256((const __m256i *)&a);
#endif
    for (auto &b : buf) {
#ifdef __AVX2__
      auto q = _mm256_loadu_si256((const __m256i *)&b);
      if (!_mm256_testz_si256(p, q) || ((a[4] & b[4]) | (a[5] & b[5])))
        continue;
#else
      if (conflict(a, b))
        continue;
#endif
      valid4++;
      save(2, a);
      save(3, b);
      test({0, 1, 2, 3});
    }
  }
}
int run(int k, int lo, int stop) {
  assert(lo >= 0 && stop >= lo);
  initrow(k);
  int num = whole ? 5 : 1;
  cout << "fix " << k << " mode " << whole << " group " << iso.size()
       << " rows " << indexPatterns << endl;
  for (int j = k; j < int(types.size()); j++) {
    for (auto &r : types[j].forms)
      gen.run(r);
  }
  good.flush();
  int work = 0, total = 0;
  for (int z : axis) {
    work += table[z].roots.size();
    total += table[z].items.size();
    cout << "slot " << z << " n " << table[z].items.size() << " work "
         << table[z].roots.size() << endl;
  }
  if (whole)
    assert(hits == total);
  assert(work > 0);
  cout << "anchor " << k << " hits " << hits << " work " << work << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  pool.resize(4);
  save(0, bits(target));
  on_solution = solution;
  int pre = 0;
  double seconds[3] = {};
  for (int j = 0; j < num; j++) {
    auto &B = table[axis[j]];
    int c0 = j == 0 ? 1 : 0, d0 = j < 2 ? 2 : 1;
    auto &C = table[axis[c0]];
    auto &D = table[axis[d0]];
    int l = max(0, lo - pre), u = min(int(B.roots.size()), stop - pre);
    while (l < u) {
      int v = min(l + 16384, u);
      Neighbors a, b;
      auto t = clock();
      neighbors(B, C, l, v, a);
      neighbors(B, D, l, v, b);
      auto m = clock();
      seconds[0] += (m - t) / double(CLOCKS_PER_SEC);
      for (int i = l; i < v; i++)
        scan(B.items[B.roots[i]], C, D, a[i - l], b[i - l]);
      seconds[1] += (clock() - m) / double(CLOCKS_PER_SEC);
      good.flush();
      l = v;
      cout << "checkpoint " << k << " " << l + pre << " of " << work
           << " triples " << triangles << " tests " << loops << " quads "
           << valid4 << " solutions " << calls[6] << " five " << slots5
           << " uniform " << full << " times " << seconds[0] << " "
           << seconds[1] << " total " << clock() / double(CLOCKS_PER_SEC)
           << endl;
    }
    pre += B.roots.size();
  }
  assert(pre == work);
  cout << "done " << k << " " << lo << " " << min(stop, pre) << " of " << pre
       << " solutions " << calls[6] << " five " << slots5 << " uniform " << full
       << endl;
  return 0;
}
} // namespace Lines
int main(int argc, char **argv) {
  assert(argc >= 2);
  Lines::init(argv[1]);
  cout << "total classes " << Lines::types.size() << endl;
  if (argc < 4)
    return 0;
  Lines::good.open(argv[3]);
  assert(Lines::good);
  int code = Lines::run(atoi(argv[2]), argc >= 5 ? atoi(argv[4]) : 0,
                        argc >= 6 ? atoi(argv[5]) : 10000000);
  Lines::good.close();
  assert(Lines::good);
  return code;
}
