#include "tri_slice.h"
#include <immintrin.h>
// A Latin cube avoids both selected slices exactly when its six Latin
// squares are eligible in their layers and pairwise disjoint.
namespace Stacking {
using LL = long long;
int first(U z) { return __builtin_ctzll(z); }
U pattern[720];
bool nohit[720][720];

using Board = array<U, 4>;
struct Layer {
  int forbid[6][6];
  vector<int> choices[6];
  vector<V> squares;
  vector<Board> bits;
  vector<U> ban[216];
  int nsize;
  void set(const Slice &a, const Slice &b, int i) {
    for (auto &x : forbid)
      fill(x, x + 6, 0);
    for (auto d : {&a, &b}) {
      int n = 0;
      for (int j = 0; j < 180; j++) {
        auto x = d->cells[j];
        if (x[0] != i)
          continue;
        int &k = forbid[x[1]][x[2]];
        assert(!(k >> x[3] & 1));
        k |= 1 << x[3];
        n++;
      }
      assert(n == 30);
    }
    for (int r : J) {
      choices[r].clear();
      U mask = 0;
      for (int y : J)
        mask |= U(forbid[r][y]) << (6 * y);
      for (int i = 0; i < 720; i++)
        if (!(mask & pattern[i]))
          choices[r].push_back(i);
    }
  }
  struct Slot {
    U pat;
    int a, b, c;
  };
  vector<Slot> triple(int r, int s, int t) {
    vector<Slot> ans;
    for (int a : choices[r])
      for (int b : choices[s])
        if (nohit[a][b]) {
          U mask = pattern[a] | pattern[b];
          for (int c : choices[t])
            if (!(mask & pattern[c]))
              ans.push_back({mask | pattern[c], a, b, c});
        }
    return ans;
  }
  void gen() {
    auto f = triple(0, 1, 2), g = triple(3, 4, 5);
    int ln = 1;
    while (ln < int(f.size() * 2))
      ln *= 2;
    vector<int> head(ln, -1), next(f.size());
    auto idx = [&](U w) {
      return int(((w * 0xd6e8feb86659fd93ULL) >> 32) & (ln - 1));
    };
    for (int i = 0; i < int(f.size()); i++) {
      int k = idx(f[i].pat);
      next[i] = head[k];
      head[k] = i;
    }
    squares.clear();
    bits.clear();
    for (auto &p : g) {
      U need = ((U(1) << 36) - 1) ^ p.pat;
      for (int j = head[idx(need)]; j >= 0; j = next[j])
        if (f[j].pat == need) {
          auto &q = f[j];
          V v{q.a, q.b, q.c, p.a, p.b, p.c};
          squares.push_back(v);
          Board h{};
          for (int r : J)
            for (int y : J) {
              int w = 36 * r + 6 * y + group[v[r]][y];
              h[w >> 6] |= U(1) << (w & 63);
            }
          bits.push_back(h);
        }
    }
  }

  struct Table {
    vector<U> ok[6][720];
  };
  Table *tab = nullptr;
  ~Layer() { delete tab; }
  void load(const Layer &a) {
    nsize = (bits.size() + 63) / 64;
    for (auto &v : ban)
      v.assign(nsize, 0);
    for (int i = 0; i < int(bits.size()); i++)
      for (int j : I)
        for (U t = bits[i][j]; t; t &= t - 1)
          ban[j * 64 + first(t)][i >> 6] |= U(1) << (i & 63);
    assert(!tab);
    tab = new Table;
    for (int j : J)
      for (int p : a.choices[j]) {
        auto &v = tab->ok[j][p];
        v.resize(nsize);
        if (!nsize)
          continue;
        const U *y[6];
        for (int k : J)
          y[k] = ban[36 * j + 6 * k + group[p][k]].data();
        for (int i = 0; i < nsize; i++)
          v[i] = ~(y[0][i] | y[1][i] | y[2][i] | y[3][i] | y[4][i] | y[5][i]);
        if (bits.size() % 64)
          v[nsize - 1] &= (U(1) << (bits.size() % 64)) - 1;
      }
    for (auto &v : ban)
      vector<U>().swap(v);
  }
  void candidates(const V &p, vector<int> &v) const {
    const U *mask[6];
    for (int i : J)
      mask[i] = tab->ok[i][p[i]].data();
    v.clear();
    int i = 0;
    auto add = [&](int i, U t) {
      for (U r = t; r; r &= r - 1)
        v.push_back(64 * i + first(r));
    };
    for (; i + 4 <= nsize; i += 4) {
      auto load = [&](int j) {
        return _mm256_loadu_si256((const __m256i *)(mask[j] + i));
      };
      auto a = _mm256_and_si256(load(0), load(1));
      auto b = _mm256_and_si256(load(2), load(3));
      auto c = _mm256_and_si256(load(4), load(5));
      auto z = _mm256_and_si256(_mm256_and_si256(a, b), c);
      if (_mm256_testz_si256(z, z))
        continue;
      U r[4];
      _mm256_storeu_si256((__m256i *)r, z);
      for (int j : I)
        add(i + j, r[j]);
    }
    for (; i < nsize; i++)
      add(i, mask[0][i] & mask[1][i] & mask[2][i] & mask[3][i] & mask[4][i] &
                 mask[5][i]);
  }
};
inline __m256i readboard(const Board &u) {
  return _mm256_loadu_si256((const __m256i *)u.data());
}
inline bool hit(const Board &a, const Board &b) {
  return !_mm256_testz_si256(readboard(a), readboard(b));
}
struct Completion {
  Layer w[6];
  V order, who;
  vector<int> open[7][6];
  LL nodes[7] = {};
  LL scans = 0;
  LL count = 0;
  ostream *dst = nullptr;
  int id;

  void dfs(int k) {

    nodes[k]++;
    if (k == 6) {
      array<V, 6> q;
      for (int r : J)
        q[r] = w[r].squares[who[r]];
      count++;
      (*dst) << id << " ";
      for (auto &layer : q)
        for (int y : layer)
          for (int k : J)
            (*dst) << group[y][k];
      (*dst) << "\n";
      return;
    }
    int best = k;
    for (int j = k + 1; j < 6; j++)
      if (open[k][order[j]].size() < open[k][order[best]].size())
        best = j;
    swap(order[k], order[best]);
    int t = order[k];
    for (int u : open[k][t]) {
      who[t] = u;
      auto &b = w[t].bits[u];
      int j = k + 1;
      for (; j < 6; j++) {
        int d = order[j];
        auto &v = open[k + 1][d];
        v.clear();
        for (int i : open[k][d])
          if (!hit(w[d].bits[i], b))
            v.push_back(i);
        scans += open[k][d].size();
        if (v.empty())
          break;
      }
      if (j == 6)
        dfs(k + 1);
    }
    swap(order[k], order[best]);
  }

  vector<Board> arena[6];
  void step() {
    nodes[1]++;
    stable_sort(order.begin() + 1, order.end(), [&](int i, int j) {
      return open[1][i].size() < open[1][j].size();
    });
    for (int k = 2; k < 6; k++) {
      int j = order[k];
      auto &v = arena[j];
      v.clear();
      v.reserve(open[1][j].size());
      for (int a : open[1][j])
        v.push_back(w[j].bits[a]);
    }
    int r = order[1];
    for (int x : open[1][r]) {
      auto a = readboard(w[r].bits[x]);
      int k = 2;
      for (; k < 6; k++) {
        auto &v = arena[order[k]];
        int m = v.size();
        int j = 0;
        for (; j + 4 <= m; j += 4) {
          int b = _mm256_testz_si256(a, readboard(v[j])) |
                  _mm256_testz_si256(a, readboard(v[j + 1])) |
                  _mm256_testz_si256(a, readboard(v[j + 2])) |
                  _mm256_testz_si256(a, readboard(v[j + 3]));
          if (b)
            break;
        }
        for (; j < m; j++)
          if (_mm256_testz_si256(a, readboard(v[j])))
            break;
        if (j == m)
          break;
      }
      if (k != 6)
        continue;
      for (k = 2; k < 6; k++) {
        int j = order[k];
        auto &v = arena[j];
        auto &out = open[2][j];
        out.clear();
        for (int u = 0; u < int(v.size()); u++)
          if (_mm256_testz_si256(a, readboard(v[u])))
            out.push_back(open[1][j][u]);
        assert(!out.empty());
      }
      who[r] = x;
      dfs(2);
    }
  }

  void solve(Pair &p) {
    order = J;
    for (int i : J) {
      w[i].set(all[p.a], p.v, i);
      w[i].gen();
    }
    sort(order.begin(), order.end(),
         [&](int a, int b) { return w[a].bits.size() < w[b].bits.size(); });
    for (int i = 1; i < 6; i++)
      w[order[i]].load(w[order[0]]);
    int t = order[0];
    for (int i = 0; i < int(w[t].bits.size()); i++) {
      nodes[0]++;
      who[t] = i;
      auto &b = w[t].bits[i];
      int j = 1;
      for (; j < 6; j++) {
        int d = order[j];
        w[d].candidates(w[t].squares[i], open[1][d]);
        if (open[1][d].empty())
          break;
      }
      if (j == 6) {
        V save = order;
        step();
        order = save;
      }
    }
  }
};
void run(string name, string file, int from, int end) {
  for (int i = 0; i < 720; i++) {
    for (int k : J)
      pattern[i] |= U(1) << (6 * k + group[i][k]);
    for (int j = 0; j <= i; j++)
      nohit[i][j] = nohit[j][i] = !(pattern[i] & pattern[j]);
  }
  ifstream f(name);
  assert(f);
  Pair pair;
  int n = 0;
  ofstream dst(file);
  assert(dst);
  while (n < end && pair.read(f)) {
    if (n < from) {
      ++n;
      continue;
    }
    Completion g;
    g.id = n;
    g.dst = &dst;
    g.solve(pair);
    dst.flush();
    cout << n++ << " " << pair.a << " " << pair.b << " layers";
    for (auto &w : g.w)
      cout << " " << w.bits.size();
    cout << " nodes";
    for (auto t : g.nodes)
      cout << " " << t;
    cout << " checks " << g.scans << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    assert(g.count == g.nodes[6]);
  }
}
} // namespace Stacking
int main(int argc, char **argv) {
  using namespace Stacking;
  assert(argc >= 4);
  init(argv[1]);
  run(argv[2], argv[3], argc > 4 ? atoi(argv[4]) : 0,
      argc > 5 ? atoi(argv[5]) : 100000000);
  return 0;
}
