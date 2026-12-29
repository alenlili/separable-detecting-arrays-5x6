#include <immintrin.h>
#include <sstream>
#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <numeric>
namespace Near {
using namespace Census;
Sq swapout(Sq a, int q) {
  Sq b;
  for (int i : J)
    for (int j : J) {
      T x{i, j, a[i][j]};
      b[x[(q + 1) % 3]][x[(q + 2) % 3]] = x[q];
    }
  return b;
}
int common(const Sq &a, const Sq &b) {
  int c[6][6] = {}, n = 0;
  for (int i : J)
    for (int j : J)
      n += c[a[i][j]][b[i][j]]++;
  return n;
}
struct Mates {
  int price[720];
  vector<int> opt[6];
  int floor[7], ord[6], p[6];
  int goal;
  vector<pair<P, int>> list;
  void dfs(int depth, U used, int cost) {
    if (depth == 6) {
      list.push_back({packBoard(), cost});
      return;
    }
    int row = ord[depth];
    for (int j : opt[row]) {
      if (cost + price[j] + floor[depth + 1] > goal)
        break;
      if (used & masks[j])
        continue;
      p[row] = j;
      dfs(depth + 1, used | masks[j], cost + price[j]);
    }
  }
  P packBoard() const {
    Sq a;
    for (int i : J)
      for (int j : J)
        a[j][perm[p[i]][j]] = i;
    return pack(a);
  }
  void build(const Sq &a, int limit) {
    goal = limit;
    list.clear();
    for (int i : J)
      opt[i].clear();
    for (int h = 0; h < 720; h++) {
      int n[6] = {}, z = 0;
      for (int j : J)
        z += n[a[j][perm[h][j]]]++;
      price[h] = z;
      opt[perm[h][0]].push_back(h);
    }
    for (auto &v : opt)
      sort(v.begin(), v.end(),
           [&](int i, int j) { return price[i] < price[j]; });
    iota(ord, ord + 6, 0);
    sort(ord, ord + 6,
         [&](int i, int j) { return price[opt[i][0]] > price[opt[j][0]]; });
    floor[6] = 0;
    for (int j = 5; j >= 0; j--)
      floor[j] = floor[j + 1] + price[opt[ord[j]][0]];
    dfs(0, 0, 0);
  }
};
Mates db[12][3];
void mates() {
  for (int k = 0; k < 12; k++)
    for (int p : I)
      db[k][p].build(swapout(reps[k], p), 2);
}
// Change order and labels on the two arguments of a candidate mate.
// Output labels of that mate can always be chosen freely.
vector<Sq> generate(const Sq &a) {
  Par h;
  auto &r = norm(a, h);
  Par b = compose(r.rev, h);
  assert(b.act(a) == reps[r.orbit]);
  int k = 0;
  while (b.p[k] != 2)
    k++;
  int u = (k + 1) % 3, v = (k + 2) % 3;
  vector<Sq> out;
  for (auto &e : db[r.orbit][k].list) {
    assert(e.second == 2);
    auto w = unpack(e.first);
    Sq g;
    for (int i : J)
      for (int j : J) {
        int y = b.f[u][b.p[u] ? j : i], z = b.f[v][b.p[v] ? j : i];
        g[i][j] = w[y][z];
      }
    assert(common(g, a) == 2);
    out.push_back(g);
  }
  return out;
}
using Key = array<int, 14>;
struct Face3 {
  Sq edge[3][3];
  void add(int i, int j, const Sq &a) {
    edge[i][j] = a;
    for (int b : J)
      for (int d : J)
        edge[j][i][a[b][d]][d] = b;
  }
  void load(const Sq &B, const Sq &A, const Sq &H) {
    add(2, 1, B);
    add(2, 0, A);
    add(1, 0, H);
  }
  void load(const Key &o) {
    P q, r;
    copy_n(o.begin() + 2, 6, q.begin());
    copy_n(o.begin() + 8, 6, r.begin());
    load(swapout(reps[o[0]], o[1]), unpack(q), unpack(r));
  }
  Key canon() {
    Key ans;
    ans.fill(1000);
    for (int i : I) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      Par h;
      auto &r = norm(edge[j][k], h);
      if (ans[0] < r.orbit)
        continue;
      Par b = compose(r.rev, h);
      for (auto &f : aut[r.orbit]) {
        Par g = compose(f, b);
        int t = 0;
        while (g.p[t] != 1)
          t++;
        int o = (t + 1) % 3, u = (t + 2) % 3;
        if (ans[0] == r.orbit && ans[1] < o)
          continue;
        int x = g.p[u] == 0 ? j : k, y = x == j ? k : j;
        Sq C, B;
        P w;
        auto &A = edge[x][i];
        auto &H = edge[y][i];
        int x0 = inv[look(g.f[u])][0];
        for (int d : J)
          w[A[x0][d]] = g.f[t][d];
        for (int a : J)
          for (int d : J) {
            C[g.f[u][a]][g.f[t][d]] = w[A[a][d]];
            B[g.f[o][a]][g.f[t][d]] = w[H[a][d]];
          }
        Key key;
        key[0] = r.orbit;
        key[1] = o;
        auto q = pack(C), p = pack(B);
        copy(q.begin(), q.end(), key.begin() + 2);
        copy(p.begin(), p.end(), key.begin() + 8);
        ans = min(ans, key);
      }
    }
    return ans;
  }
  int score(int i) {
    int j = (i + 1) % 3, k = (i + 2) % 3;
    return common(edge[i][j], edge[i][k]);
  }
};
struct Match {
  Sq a;
  int k;
  Par iso;
  void set(const Sq &b) {
    a = b;
    Par h;
    auto &r = norm(a, h);
    k = r.orbit;
    iso = compose(r.rev, h);
  }
};
struct Wedges {
  using H = array<int, 13>;
  H key(int o, const Sq &A, const Sq &B) {
    auto a = pack(A), b = pack(B);
    H q;
    q[0] = o;
    copy(a.begin(), a.end(), q.begin() + 1);
    copy(b.begin(), b.end(), q.begin() + 7);
    return q;
  }
  P remap(Sq &w) {
    P r = inv[look(w[0])];
    for (auto &u : w)
      for (auto &j : u)
        j = r[j];
    return r;
  }
  struct Sym {
    bool swap;
    P left, right;
  };
  vector<Sym> sy;
  bool minimal(const Sq &F, const Sq &A, const Sq &B, int o) {
    sy.clear();
    Par h;
    auto &r = norm(F, h);
    Par p = compose(r.rev, h);
    auto best = key(o, A, B);
    for (auto &g : aut[r.orbit]) {
      Par t = compose(g, p);
      int d = 0;
      while (t.p[d] != 1)
        d++;
      int m = (d + 1) % 3, n = (d + 2) % 3;
      if (m < o)
        return false;
      if (m > o)
        continue;
      bool s = t.p[n] != 0;
      assert(t.p[n] == (s ? 2 : 0));
      Sq X, Y;
      for (int i : J)
        for (int j : J) {
          X[t.f[n][i]][t.f[d][j]] = (s ? B : A)[i][j];
          Y[t.f[m][i]][t.f[d][j]] = (s ? A : B)[i][j];
        }
      P x = remap(X), y = remap(Y);
      H e = key(m, X, Y);
      if (e < best)
        return false;
      if (e == best)
        sy.push_back({s, x, y});
    }
    assert(sy.size());
    return true;
  }
  bool canon(const P &r) {
    for (auto &v : sy) {
      P q;
      auto &p = v.swap ? inv[look(r)] : r;
      for (int i : J)
        q[v.right[i]] = v.left[p[i]];
      if (q < r)
        return false;
    }
    return true;
  }
  vector<Match> extensions(const Sq &A, bool outputB) {
    // A(T,D), finding F_D, a relation on A,B,C.
    Sq d;
    for (int t : J)
      for (int j : J)
        d[A[t][j]][t] = j;
    vector<Match> list;
    for (auto g : generate(d)) {
      Sq c;
      if (outputB)
        c = g;
      else
        for (int a : J)
          for (int b : J)
            c[a][g[a][b]] = b;
      list.emplace_back();
      list.back().set(c);
    }
    return list;
  }
};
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
};
struct Pool {
  vector<array<unsigned char, 30>> points;
  vector<U> valid[216];
  int len;
  void make(P h) {
    Face3 p;
    for (int j : J)
      p.edge[0][1][j][0] = p.edge[0][2][j][0] = j, p.edge[1][2][j][0] = h[j];
    Layer t;
    t.set(p, 0);
    t.gen();
    int n = t.bits.size();
    len = (n + 255) / 256 * 4;
    for (auto &a : valid)
      a.assign(len, ~U(0));
    points.resize(n);
    for (int i = 0; i < n; i++) {
      int w = 0;
      for (int j : lanes)
        for (U r = t.bits[i][j]; r; r &= r - 1) {
          int k = j * 64 + first(r);
          points[i][w++] = k;
          valid[k][i >> 6] ^= U(1) << (i & 63);
        }
      assert(w == 30);
    }
    for (auto &a : valid)
      for (int i = n; i < 64 * len; i++)
        a[i >> 6] &= ~(U(1) << (i & 63));
  }
};
struct Form {
  int id;
  P p;
};
Form reducePerm[720];
map<int, Pool> cache;
void prepare() {
  LL sum = 0;
  for (int k = 0; k < 720; k++) {
    int best = 720;
    P a;
    for (auto &p : perm) {
      P q;
      for (int j : J)
        q[p[j]] = p[perm[k][j]];
      int w = look(q);
      if (w < best) {
        best = w;
        a = p;
      }
    }
    reducePerm[k] = {best, a};
    if (!cache.count(best))
      cache[best].make(perm[best]);
    sum += cache.at(best).points.size();
  }
  assert(sum == 16942080 && cache.size() == 11);
  cout << "pools " << cache.size() << " sum " << sum << endl;
}
struct Filter {
  const Pool *family;
  vector<int> choices;
  vector<Board> masks;
  P ca, cb, cc;
  int back[216];
  void set(const Face3 &t, int d) {
    P u;
    for (int b : J)
      u[t.edge[1][0][b][d]] = t.edge[2][0][t.edge[1][2][b][d]][d];
    auto h = reducePerm[look(u)];
    family = &cache.at(h.id);
    ca = h.p;
    for (int j : J)
      cb[j] = ca[t.edge[1][0][j][d]], cc[j] = ca[t.edge[2][0][j][d]];
    for (int i : J)
      for (int j : J)
        for (int k : J)
          back[36 * ca[i] + 6 * cb[j] + cc[k]] = 36 * i + 6 * j + k;
  }
  int select(const Sq &F) {
    choices.clear();
    const U *p[36];
    int k = 0;
    for (int a : J)
      for (int c : J)
        p[k++] = family->valid[36 * ca[a] + 6 * cb[F[a][c]] + cc[c]].data();
    auto len = family->len;
    for (int i = 0; i < len; i += 4) {
      __m256i v = _mm256_set1_epi32(-1);
      for (int j = 0; j < 36; j++)
        v = _mm256_and_si256(v,
                             _mm256_loadu_si256((const __m256i *)(p[j] + i)));
      if (_mm256_testz_si256(v, v))
        continue;
      U w[4];
      _mm256_storeu_si256((__m256i *)w, v);
      for (int l : lanes)
        for (U r = w[l]; r; r &= r - 1)
          choices.push_back(64 * (i + l) + first(r));
    }
    return choices.size();
  }
  void expand() {
    masks.resize(choices.size());
    for (int i = 0; i < (int)choices.size(); i++) {
      Board z = {};
      for (auto p : family->points[choices[i]]) {
        int v = back[p];
        z[v >> 6] |= U(1) << (v & 63);
      }
      masks[i] = z;
    }
  }
};
struct Cycle {
  Filter f[6];
  P order, pick;
  vector<int> opts[7][6];
  LL nodes[7] = {}, hit[7] = {}, count = 0, seen = 0, total = 0, index = 0;
  ofstream dst;
  inline __m256i read(const Board &a) {
    return _mm256_loadu_si256((const __m256i *)a.data());
  }
  void dfs(int dep) {
    nodes[dep]++;
    if (dep == 6) {
      count++;
      dst << index << " ";
      for (int d : J)
        for (int j : lanes)
          for (U z = f[d].masks[pick[d]][j]; z; z &= z - 1) {
            int v = j * 64 + first(z);
            dst << v / 36 << v / 6 % 6 << v % 6 << d;
          }
      dst << endl;
      return;
    }
    int k = dep;
    if (dep)
      for (int j = dep + 1; j < 6; j++)
        if (opts[dep][order[j]].size() < opts[dep][order[k]].size())
          k = j;
    swap(order[dep], order[k]);
    int r = order[dep];
    for (int a : opts[dep][r]) {
      pick[r] = a;
      auto z = read(f[r].masks[a]);
      bool ok = true;
      for (int s = dep + 1; s < 6; s++) {
        int d = order[s];
        auto &v = opts[dep + 1][d];
        v.clear();
        if (!dep) {
          int p = 0;
          for (auto &w : f[d].masks) {
            if (_mm256_testz_si256(z, read(w)))
              v.push_back(p);
            p++;
          }
        } else {
          for (int p : opts[dep][d])
            if (_mm256_testz_si256(z, read(f[d].masks[p])))
              v.push_back(p);
        }
        if (v.empty()) {
          ok = false;
          break;
        }
      }
      if (ok)
        dfs(dep + 1);
    }
    swap(order[dep], order[k]);
  }
  LL tryset(const Face3 &t, const Sq &F) {
    seen++;
    order = J;
    int n = 0;
    for (int d : J) {
      f[d].set(t, d);
      if (!f[d].select(F))
        break;
      total += f[d].choices.size();
      n++;
    }
    hit[n]++;
    if (n < 6)
      return 0;
    sort(order.begin(), order.end(), [&](int i, int j) {
      return f[i].choices.size() < f[j].choices.size();
    });
    for (int j : J)
      f[j].expand();
    int d = order[0];
    opts[0][d].resize(f[d].masks.size());
    iota(opts[0][d].begin(), opts[0][d].end(), 0);
    LL old = count;
    dfs(0);
    return count - old;
  }
  void show() {
    cout << "index " << index << " tried " << seen << " cells " << total
         << " hist";
    for (auto n : hit)
      cout << " " << n;
    cout << " nodes";
    for (auto n : nodes)
      cout << " " << n;
    cout << " solutions " << count << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  void control(const string &raw) {
    assert(raw.size() == 720);
    bool used[4][6][6][6] = {};
    for (int i = 0; i < 720; i += 4) {
      int s[4];
      for (int k : lanes)
        s[k] = raw[i + k] - '0';
      for (int d : lanes) {
        auto &b = used[d][s[(d + 1) % 4]][s[(d + 2) % 4]][s[(d + 3) % 4]];
        assert(!b);
        b = true;
      }
    }
    Sq B, A, H, F;
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          if (!used[0][i][j][k])
            B[j][k] = i;
          if (!used[1][i][j][k])
            A[i][j] = k;
          if (!used[2][i][j][k])
            H[k][i] = j;
          if (!used[3][i][j][k])
            F[i][k] = j;
        }
    Face3 t;
    t.load(B, A, H);
    assert(tryset(t, F));
  }
} solver;
int run(int argc, char **argv) {
  assert(argc >= 3);
  prep();
  classes();
  mates();
  prepare();
  solver.dst.open(argv[1]);
  assert(solver.dst);
  if (string(argv[2]) != "solve") {
    for (int i = 2; i < argc; i++) {
      ifstream f(argv[i]);
      assert(f);
      string line;
      int n = 0;
      while (n < 40 && getline(f, line)) {
        istringstream r(line);
        string z, raw;
        while (r >> z)
          raw = z;
        solver.index++;
        solver.control(raw);
        n++;
      }
    }
    solver.show();
    return 0;
  }
  int lo = argc >= 4 ? atoi(argv[3]) : 0,
      hi = argc >= 5 ? atoi(argv[4]) : 100000000;
  Wedges w;
  LL total = 0, nbase = 0, trials = 0, iso = 0, canon = 0;
  for (int k = 0; k < 12; k++)
    for (int p : I) {
      Sq B = swapout(reps[k], p);
      Sq C;
      for (int c : J)
        for (int d : J)
          C[B[c][d]][d] = c;
      vector<Sq> first = generate(B), second = generate(C);
      if (first.empty())
        continue;
      for (auto &a : first)
        w.remap(a);
      for (auto &h : second)
        w.remap(h);
      LL n = 0, m = 0, f = 0, z = 0, z0 = 0;
      for (Sq A : first)
        for (Sq H : second)
          if (w.minimal(B, A, H, p)) {
            n++;
            bool good[720];
            for (int i = 0; i < 720; i++)
              m += good[i] = w.canon(perm[i]);
            auto x = w.extensions(A, true), y = w.extensions(H, false);
            for (auto &v : x)
              for (auto &u : y) {
                f++;
                if (v.k != u.k)
                  continue;
                auto a = inverse(v.iso);
                for (auto &t : aut[v.k]) {
                  Par b = compose(a, compose(t, u.iso));
                  if (b.p != I)
                    continue;
                  z0++;
                  if (!good[look(b.f[0])])
                    continue;
                  z++;
                  LL cur = solver.index++;
                  if (cur < lo || cur >= hi)
                    continue;
                  if (cur % 10000 == 0)
                    solver.show();
                  Sq M, F, D, T;
                  for (int i : J)
                    for (int j : J) {
                      M[i][j] = b.f[0][H[i][j]];
                      F[i][j] = inv[look(b.f[2])][v.a[i][j]];
                      T[F[i][j]][j] = i;
                      D[B[i][j]][i] = j;
                    }
                  Face3 s;
                  s.load(B, A, M);
                  if (s.score(0) > common(D, T))
                    continue;
                  LL val = solver.tryset(s, F);
                  if (val)
                    cout << "solution " << cur << " n " << val << endl;
                }
              }
          }
      cout << "orbit " << k << " aut " << aut[k].size() << " out " << p
           << " bases " << n << " wedges " << m << " test " << f << " isos "
           << z0 << " canonical " << z << " time "
           << double(clock()) / CLOCKS_PER_SEC << endl;
      total += m;
      nbase += n;
      trials += f;
      iso += z0;
      canon += z;
    }
  solver.show();
  cout << "total " << total << " bases " << nbase << " trials " << trials
       << " isos " << iso << " canonical " << canon << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  return 0;
}
} // namespace Near
int main(int argc, char **argv) { return Near::run(argc, argv); }
