#include "near_triangle.h"
#include <immintrin.h>
namespace Near {
using Board = array<U, 4>;
using V = P;
constexpr array<int, 4> lanes{0, 1, 2, 3};
int first(U z) { return __builtin_ctzll(z); }
struct Layer {
  vector<int> choices[6];
  P missB, missC;
  U forbidden;
  U shape[6][720];
  vector<V> squares;
  vector<Board> bits;
  vector<U> ban[216];
  int nsize;
  void set(const Face3 &p, int d) {
    forbidden = 0;
    for (int b : J)
      forbidden |= U(1) << (6 * b + p.edge[1][2][b][d]);
    for (int a : J) {
      int b = missB[a] = p.edge[0][1][a][d];
      int c = missC[a] = p.edge[0][2][a][d];
      for (int h = 0; h < 720; h++)
        if (perm[h][b] == c) {
          U m = masks[h] ^ (U(1) << (6 * b + c));
          shape[a][h] = m;
          if (!(m & forbidden))
            choices[a].push_back(h);
        }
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
        if (!(shape[r][a] & shape[s][b])) {
          U mask = shape[r][a] | shape[s][b];
          for (int c : choices[t])
            if (!(mask & shape[t][c]))
              ans.push_back({mask | shape[t][c], a, b, c});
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
      U need = ((U(1) << 36) - 1) ^ p.pat ^ forbidden;
      for (int j = head[idx(need)]; j >= 0; j = next[j])
        if (f[j].pat == need) {
          auto &q = f[j];
          V v{q.a, q.b, q.c, p.a, p.b, p.c};
          squares.push_back(v);
          Board h{};
          for (int r : J)
            for (int y : J) {
              if (y == missB[r])
                continue;
              int w = 36 * r + 6 * y + perm[v[r]][y];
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
      for (int j : lanes)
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
        int n = 0;
        for (int k : J)
          if (k != a.missB[j])
            y[n++] = ban[36 * j + 6 * k + perm[p][k]].data();
        for (int i = 0; i < nsize; i++)
          v[i] = ~(y[0][i] | y[1][i] | y[2][i] | y[3][i] | y[4][i]);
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
      for (int j : lanes)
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
      count++;
      (*dst) << id << " ";
      for (int d : J)
        for (int a : J)
          for (int b : J)
            if (b != w[d].missB[a])
              (*dst) << a << b << perm[w[d].squares[who[d]][a]][b] << d;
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

  // A necessary disjoint triangle in three other layers, after fixing
  // the first layer. No other layers are fixed by this filter.
  bool triple(int j, int k, int l) {
    int u[] = {j, k, l};
    if (open[1][u[0]].size() > open[1][u[1]].size())
      swap(u[0], u[1]);
    if (open[1][u[1]].size() > open[1][u[2]].size())
      swap(u[1], u[2]);
    if (open[1][u[0]].size() > open[1][u[1]].size())
      swap(u[0], u[1]);
    int r = u[0], s = u[1], t = u[2];
    auto &v = arena[s], &z = arena[t];
    v.clear();
    z.clear();
    for (int x : open[1][s])
      v.push_back(w[s].bits[x]);
    for (int x : open[1][t])
      z.push_back(w[t].bits[x]);
    int n = v.size(), m = z.size();
    for (int x : open[1][r]) {
      auto a = readboard(w[r].bits[x]);
      int g = 0;
      for (; g < n; g++) {
        if (g % 4 == 0 && g + 4 <= n) {
          int b = _mm256_testz_si256(a, readboard(v[g])) |
                  _mm256_testz_si256(a, readboard(v[g + 1])) |
                  _mm256_testz_si256(a, readboard(v[g + 2])) |
                  _mm256_testz_si256(a, readboard(v[g + 3]));
          if (!b) {
            g += 3;
            continue;
          }
        }
        auto y = readboard(v[g]);
        if (!_mm256_testz_si256(a, y))
          continue;
        auto two = _mm256_or_si256(a, y);
        int h = 0;
        for (; h + 4 <= m; h += 4) {
          int b = _mm256_testz_si256(two, readboard(z[h])) |
                  _mm256_testz_si256(two, readboard(z[h + 1])) |
                  _mm256_testz_si256(two, readboard(z[h + 2])) |
                  _mm256_testz_si256(two, readboard(z[h + 3]));
          if (b)
            return true;
        }
        for (; h < m; h++)
          if (_mm256_testz_si256(two, readboard(z[h])))
            return true;
      }
    }
    return false;
  }
  void solve(const Face3 &p) {
    order = J;
    for (int i : J) {
      w[i].set(p, i);
      w[i].gen();
    }
    sort(order.begin(), order.end(),
         [&](int a, int b) { return w[a].bits.size() < w[b].bits.size(); });
    for (int i = 1; i < 6; i++)
      w[order[i]].load(w[order[0]]);
    int t = order[0];
    if (w[t].bits.empty())
      return;
    LL av[6] = {};
    for (int k = 1; k < 6; k++) {
      int i = order[k];
      // Sampling is used only to choose the order of the five lists.
      for (int j = 0; j < 32; j++) {
        w[i].candidates(w[t].squares[j * w[t].squares.size() / 32], open[1][i]);
        av[i] += open[1][i].size();
      }
    }
    sort(order.begin() + 1, order.end(),
         [&](int x, int y) { return av[x] < av[y]; });
    constexpr int siz = 128;
    vector<int> use[3][siz];
    for (auto &v : arena)
      v.reserve(500);
    for (int start = 0; start < int(w[t].bits.size()); start += siz) {
      int lim = min(siz, int(w[t].bits.size()) - start);
      for (int h = 0; h < 3; h++) {
        auto &W = w[order[h + 1]];
        for (int j = 0; j < lim; j++)
          W.candidates(w[t].squares[start + j], use[h][j]);
      }
      for (int j = 0; j < lim; j++) {
        nodes[0]++;
        for (int h = 0; h < 3; h++)
          open[1][order[h + 1]].swap(use[h][j]);
        int i = who[t] = start + j;
        if (triple(order[1], order[2], order[3])) {
          w[order[4]].candidates(w[t].squares[i], open[1][order[4]]);
          w[order[5]].candidates(w[t].squares[i], open[1][order[5]]);
          V save = order;
          step();
          order = save;
        }
        for (int h = 0; h < 3; h++)
          open[1][order[h + 1]].swap(use[h][j]);
      }
    }
  }
};
void run(string name, string file, int from, int end) {
  ifstream f(name);
  assert(f);
  ofstream dst(file);
  assert(dst);
  int n = 0, m;
  Key key;
  LL nodes[7] = {}, scans = 0;
  while (n < end && (f >> key[0])) {
    for (int i = 1; i < 14; i++)
      assert(f >> key[i]);
    assert(f >> m);
    if (n < from) {
      ++n;
      continue;
    }
    Face3 p;
    p.load(key);
    assert(p.canon() == key);
    auto g = new Completion;
    g->id = n;
    g->dst = &dst;
    g->solve(p);
    dst.flush();
    cout << n++ << " " << key[0] << " " << key[1] << " layers";
    for (auto &w : g->w)
      cout << " " << w.bits.size();
    cout << " nodes";
    for (int i = 0; i <= 6; i++)
      cout << " " << g->nodes[i], nodes[i] += g->nodes[i];
    cout << " scans " << g->scans << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
    scans += g->scans;
    delete g;
  }
  cout << "sum " << n << " nodes";
  for (LL k : nodes)
    cout << " " << k;
  cout << " scans " << scans << " time " << double(clock()) / CLOCKS_PER_SEC
       << endl;
}
} // namespace Near
int main(int argc, char **argv) {
  using namespace Near;
  assert(argc >= 3);
  prep();
  classes();
  run(argv[1], argv[2], argc > 3 ? atoi(argv[3]) : 0,
      argc > 4 ? atoi(argv[4]) : 100000);
  return 0;
}
