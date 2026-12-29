#define main displaced_pairs
#include "gap3pair.cpp"
#undef main
namespace {
using Code = array<U, 26>;
int bit[2401];
void positions() {
  int m = 0;
  fill(bit, bit + 2401, -1);
  for (int k = 0; k < 2401; k++) {
    W p{k / 343, k / 49 % 7, k / 7 % 7, k % 7};
    int n = count(p.begin(), p.end(), 6);
    if (n > 1)
      continue;
    int &v = bit[k];
    if (n == 0) {
      v = 320;
      int s = 0;
      for (int r : p)
        s = 6 * s + r;
      v += s;
      continue;
    }
    int i = find(p.begin(), p.end(), 6) - p.begin();
    int j = slots[i][0], t = 3 - p[j] % 3;
    int q = p[j] / 3;
    for (int c : {1, 2})
      q = 6 * q + shift(p[slots[i][c]], t);
    v = i * 72 + q;
    m++;
  }
  assert(m == 864);
}
Code translate(const Slice &v, const M &g) {
  Code x{};
  for (auto &p : v.cells) {
    int n = 0;
    for (int i : I)
      n = 7 * n + group[g.h[i]][p[g.p[i]]];
    int k = bit[n];
    assert(k >= 0 && k < 1616);
    x[k >> 6] |= U(1) << (k % 64);
  }
  int z = 0;
  for (U r : x)
    z += __builtin_popcountll(r);
  assert(z == 228);
  return x;
}
inline bool hits(const Code &x, const Code &y) {
  for (int i = 0; i < 26; i++)
    if (x[i] & y[i])
      return true;
  return false;
}
struct Entry {
  int k;
  M g;
};
struct Ref {
  int k;
  M g;
  Code c;
};
vector<vector<Entry>> data;
ofstream output;
struct Summary {
  LL rows = 0, candidates = 0, attempts = 0, free = 0, triple = 0;
  void show(int i) {
    cout << "class " << i << " rows " << rows << " neighbors " << candidates
         << " attempts " << attempts << " gaps " << free << " triples "
         << triple << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
} sum;
bool read(string d, string f) {
  pairs();
  init();
  positions();
  ifstream file(d);
  assert(file);
  int h, i, j, r;
  string s;
  while (file >> i >> j >> r >> h >> s) {
    assert(i == int(lib.size()));
    Source b{};
    b.build(i, j, r, s);
    lib.push_back(move(b));
  }
  assert(file.eof() && lib.size() == Stacking::all.size());
  for (int n = 0; n < int(lib.size()); n++) {
    swap(lib[n], lib[0]);
    assert(!run<true>(lib[0], 1));
    assert(int(lib[0].aut.size()) == Stacking::all[n].deg);
    swap(lib[n], lib[0]);
  }
  data.resize(lib.size());
  ifstream in(f);
  assert(in);
  M g;
  while (in >> i >> j) {
    for (int &u : g.p)
      in >> u;
    for (int &u : g.h)
      in >> u;
    assert(in && i >= 0 && i <= j && j < int(data.size()));
    data[i].push_back({j, g});
  }
  return in.eof();
}
void show(const M &g) {
  for (int j : g.p)
    output << " " << j;
  for (int j : g.h)
    output << " " << j;
}

using Four = array<uint16_t, 4>;
Four gap_id(const Code &c) {
  Four v{};
  for (int i : I) {
    U k = 0;
    for (int j = 0; j < 12; j++) {
      int b = i * 72 + 6 * j, d = b % 64;
      U m = c[b >> 6] >> d;
      if (d > 58)
        m |= c[(b >> 6) + 1] << (64 - d);
      m &= 63;
      assert(m && !(m & (m - 1)));
      k = (k << 3) | __builtin_ctzll(m);
    }
    v[i] = which.at(k);
  }
  return v;
}
void indexed(int i, const vector<Ref> &norm, const vector<Ref> &all) {
  if (norm.empty())
    return;
  int n = int(all.size()), stride = (n + 63) / 64;
  vector<U> mark(288 * stride), keep(648 * 4 * stride);
  vector<int> kinds;
  for (int j = 0; j < n; j++) {
    kinds.push_back(all[j].k);
    for (int p = 0; p < 5; p++)
      for (U r = all[j].c[p]; r; r &= r - 1) {
        int a = 64 * p + __builtin_ctzll(r);
        assert(a < 288);
        mark[a * stride + j / 64] |= U(1) << (j % 64);
      }
  }
  assert(is_sorted(kinds.begin(), kinds.end()));
  for (int k = 0; k < 648; k++)
    for (int h : I) {
      const U *w[12];
      for (int p = 0; p < 12; p++)
        w[p] = mark.data() + stride * (72 * h + 6 * p + squares[k][p]);
      U *r = keep.data() + (k * 4 + h) * stride;
      for (int j = 0; j < stride; j++)
        r[j] = ~(w[0][j] | w[1][j] | w[2][j] | w[3][j] | w[4][j] | w[5][j] |
                 w[6][j] | w[7][j] | w[8][j] | w[9][j] | w[10][j] | w[11][j]);
      if (n % 64)
        r[stride - 1] &= (U(1) << (n % 64)) - 1;
    }
  for (auto &v : norm) {
    auto a = gap_id(v.c);
    const U *m[4];
    for (int j : I)
      m[j] = keep.data() + (a[j] * 4 + j) * stride;
    int lo = lower_bound(kinds.begin(), kinds.end(), v.k) - kinds.begin();
    sum.attempts += n - lo;
    for (int d = lo / 64; d < stride; d++) {
      U ok = m[0][d] & m[1][d] & m[2][d] & m[3][d];
      if (!ok)
        continue;
      if (d == lo / 64)
        ok &= ~U(0) << (lo % 64);
      for (; ok; ok &= ok - 1) {
        int h = 64 * d + __builtin_ctzll(ok);
        assert(h >= lo && h < n);
        auto &y = all[h];
        assert(y.k >= v.k);
        sum.free++;
        for (int p = 0; p < 5; p++)
          assert(!(v.c[p] & y.c[p]));
        if (hits(v.c, y.c))
          continue;
        output << i << " " << v.k << " " << y.k;
        show(v.g);
        show(y.g);
        output << "\n";
        sum.triple++;
      }
    }
  }
}

void enumerate(int i) {
  auto &b = lib[i];
  Code a = translate(b.u, M{});
  vector<Ref> norm, all;
  set<Code> seen;
  for (auto &r : data[i]) {
    int j = r.k;
    Ref y{j, r.g, translate(lib[j].u, r.g)};
    assert(!hits(a, y.c));
    norm.push_back(y);
    sum.rows++;
    for (int e = 0; e < 1 + (j == i); e++) {
      M g = e ? r.g.reverse() : r.g;
      for (auto &v : b.aut) {
        M t = v.after(g);
        Code c = translate(lib[j].u, t);
        assert(!hits(a, c));
        if (seen.insert(c).second)
          all.push_back({j, t, c});
      }
    }
  }
  sum.candidates += all.size();
  indexed(i, norm, all);
  output.flush();
}
} // namespace
int main(int argc, char **argv) {
  assert(argc >= 4);
  Stacking::init(argv[1]);
  assert(read(argv[1], argv[2]));
  output.open(argv[3]);
  assert(output);
  int beg = argc >= 5 ? atoi(argv[4]) : 0,
      end = argc >= 6 ? atoi(argv[5]) : data.size();
  for (int i = beg; i < end; i++) {
    enumerate(i);
    if (i < beg + 4 || !((i + 1) % 20) || i + 1 == end)
      sum.show(i + 1);
  }
}
