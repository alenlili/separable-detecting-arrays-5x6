#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Twin {
using LL = long long;
using U = uint64_t;
using T = array<int, 3>;
const T I{0, 1, 2};
const array<int, 6> J{0, 1, 2, 3, 4, 5};
int count(int x) { return __builtin_popcount(x); }
int signof(int label) { return 1 + ((label >> 7) & 1); }
struct Plane {
  int label[2][6];
  // Bits 0..6 mark the three occupied cells on a line. Bit 7 stores their sign.
  void init(int a, int b, int p, int q, int r, int s) {
    for (int x : J) {
      bool j = (a >> x) & 1, k = (b >> x) & 1;
      int g = j ? b : b ^ 63, h = k ? a : a ^ 63;
      if (p == x)
        g ^= (1 << r) | 64;
      if (q == x)
        g ^= (1 << s) | 64;
      if (r == x)
        h ^= (1 << p) | 64;
      if (s == x)
        h ^= (1 << q) | 64;
      label[0][x] = g | (j ? 128 : 0);
      label[1][x] = h | (k ? 128 : 0);
      assert(count(g) == 3 && count(h) == 3);
    }
  }
  int at(int x, int y) const {
    if (x == 6 && y == 6)
      return 0;
    int h = x == 6 ? label[1][y] : label[0][x];
    return h >> (x == 6 ? 6 : y) & 1 ? signof(h) : 0;
  }
};
vector<Plane> bank;
void build() {
  for (int a = 0; a < 64; a++)
    if (count(a) == 3)
      for (int b = 0; b < 64; b++)
        if (count(b) == 3)
          for (int p : J)
            if (a >> p & 1)
              for (int q : J)
                if (!(a >> q & 1))
                  for (int r : J)
                    if (b >> r & 1)
                      for (int s : J)
                        if (!(b >> s & 1)) {
                          Plane z;
                          z.init(a, b, p, q, r, s);
                          bank.push_back(z);
                          for (int i : J)
                            for (int j : J) {
                              int l = z.label[1][j];
                              assert(z.at(i, j) ==
                                     ((l >> i & 1) ? signof(l) : 0));
                            }
                        }
  assert(bank.size() == 32400);
}
int next(int i) { return (i + 1) % 3; }
int last(int i) { return (i + 2) % 3; }
struct Search {
  T K;
  vector<int> seq;
  T num{};
  int id[3][6];
  vector<int> first;
  vector<map<U, vector<int>>> by;
  LL depth[20] = {}, nfull = 0;
  int good[3][7][7], sides[3][7][7];

  bool quick = false;
  int high = 9;
  int smask;
  T m;
  int minD;
  LL pass0 = 0, pass1 = 0, pass3 = 0;
  bool active(int a, int x) const {
    return x >= K[a] && (x < 6 || ((smask >> a) & 1));
  }
  bool possible(int a) {
    // This test concerns only the completed set of good planes normal to a.
    int b = next(a), c = last(a);
    int mx = 0, mn = 0, upper[2][7] = {}, lower[2][7] = {};
    for (int x = K[b]; x < 7; x++)
      for (int y = K[c]; y < 7; y++) {
        if (x == 6 && y == 6)
          continue;
        bool star = x == 6 || y == 6;
        int cap = 3 - star, n = cap - good[a][x][y], tot = 7 - K[a] - star;
        int L = m[a] - (star && active(a, 6));
        int hi = active(b, x) && active(c, y) ? min(min(n, tot - n), L / 2) : 0;
        int lo = (sides[a][x][y] == 3 && !star);
        if (lo > hi)
          return false;
        if (!hi)
          continue;
        mx += hi;
        mn += lo;
        upper[0][x] += hi;
        upper[1][y] += hi;
        lower[0][x] += lo;
        lower[1][y] += lo;
      }
    if (mx < minD || mn > high)
      return false;
    for (int j = 0; j < 2; j++) {
      int i = j ? c : b, v = 0;
      for (int x = K[i]; x < 7; x++)
        if (active(i, x)) {
          int d = max(2, lower[j][x]);
          if (upper[j][x] < d)
            return false;
          v += d;
        }
      if (v > high)
        return false;
    }
    return true;
  }
  // A previous symbol interchangeable with x under all already fixed planes.
  int prior(int a, int x) {
    for (int y = x - 1; y >= num[a] && (x < K[a]) == (y < K[a]); y--) {
      bool eq = true;
      for (int j = 0; j < 2; j++) {
        int b = j ? next(a) : last(a);
        for (int k = 0; k < num[b]; k++) {
          auto &r = bank[id[b][k]].label[j];
          if (r[x] != r[y])
            eq = false;
        }
      }
      if (eq)
        return y;
    }
    return -1;
  }

  void seed() {
    T done{};
    for (int d : J)
      for (int i : I)
        if (K[i] > d)
          seq.push_back(i);
    by.resize(seq.size());
    set<T> keys;
    for (int i = 0; i < 32400; i++) {
      auto &p = bank[i];
      T x{};
      for (int j = 0; j < 2; j++)
        for (int t = 0; t < K[j + 1]; t++) {
          int u = p.label[j][t];
          if (u & 128)
            x[j]++;
          if (u & 64)
            x[2] |= 1 << (2 * j + (u >> 7));
        }
      int y = x[2];
      T other{K[1] - x[0], K[2] - x[1], ((y & 5) << 1) | ((y & 10) >> 1)};
      if (keys.insert(min(x, other)).second)
        first.push_back(i);
    }
    for (int i = 0; i < (int)seq.size(); i++) {
      int a = seq[i];
      int l = done[next(a)], r = done[last(a)];
      assert(l + r <= 8);
      if (i)
        for (int t = 0; t < 32400; t++) {
          auto &p = bank[t];
          U k = 0;
          for (int j = 0; j < l; j++)
            k = (k << 8) | p.label[0][j];
          for (int j = 0; j < r; j++)
            k = (k << 8) | p.label[1][j];
          by[i][k].push_back(t);
        }
      done[a]++;
    }
  }
  void fill();
  void walk(int k) {
    depth[k]++;
    if (k == int(seq.size())) {
      nfull++;
      if (!quick)
        fill();
      return;
    }
    int a = seq[k], b = next(a), c = last(a);
    int x = num[a];
    const vector<int> *pool = &first;
    if (k) {
      U h = 0;
      for (int j = 0; j < num[b]; j++)
        h = (h << 8) | bank[id[b][j]].label[1][x];
      for (int j = 0; j < num[c]; j++)
        h = (h << 8) | bank[id[c][j]].label[0][x];
      auto it = by[k].find(h);
      if (it == by[k].end())
        return;
      pool = &it->second;
    }
    auto &t = good[a];
    auto &r = sides[a];
    int pre[2][6];
    if (k)
      for (int j = 0; j < 2; j++)
        for (int i : J)
          pre[j][i] = prior(j ? c : b, i);
    for (int ref : *pool) {
      auto &p = bank[ref];
      bool ok = true;
      if (k)
        for (int j = 0; j < 2; j++)
          for (int i : J)
            if (pre[j][i] >= 0 &&
                ((p.label[j][i] >> 6) < (p.label[j][pre[j][i]] >> 6)))
              ok = false;
      for (int i = 0; i < 7 && ok; i++)
        for (int j = 0; j < 7; j++) {
          int d = p.at(i, j);
          if (!d)
            continue;
          int v = t[i][j] + 1, z = r[i][j] | d;
          if (i == 6 || j == 6) {
            if (v > 2 || (v == 2 && z != 3)) {
              ok = false;
              break;
            }
          } else if (v > 3 || (v == 3 && z == 3)) {
            ok = false;
            break;
          }
        }
      if (!ok)
        continue;
      id[a][x] = ref;
      int save[7][7];
      num[a]++;
      for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) {
          int d = p.at(i, j);
          save[i][j] = r[i][j];
          t[i][j] += !!d;
          r[i][j] |= d;
        }
      if (quick || num[a] < K[a] || possible(a))
        walk(k + 1);
      num[a]--;
      for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) {
          t[i][j] -= !!p.at(i, j);
          r[i][j] = save[i][j];
        }
    }
  }

  void solve(T k, int stars, int maxd) {
    K = k;
    smask = stars;
    high = maxd;
    minD = 0;
    for (int a : I) {
      m[a] = 6 - K[a] + (stars >> a & 1);
      if (m[a] < 2 || m[a] * 2 > high)
        return;
      minD = max(minD, 2 * m[a]);
    }
    seed();
    walk(0);
    cout << "good " << k[0] << " " << k[1] << " " << k[2] << " stars " << smask
         << " first " << first.size() << " nodes";
    for (int i = 0; i <= int(seq.size()); i++)
      cout << " " << depth[i];
    cout << " candidates " << nfull << " pass " << pass0 << " " << pass1 << " "
         << pass3 << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
struct Residual {
  // Domain indices 0..4: empty, common +, common -, first only, second only.
  using Dom = array<uint8_t, 216>;
  int plen = 0, n = 0;
  int loc[7][7][7];
  T coord[216];
  struct Line {
    int n, items[6];
    vector<unsigned> *words;
  };
  Line lines[108];
  vector<unsigned> table[7][4][4][2];
  int id(const T &u) const { return loc[u[0]][u[1]][u[2]]; }
  int K[3];
  const Search *q;
  Dom initial;
  void init() {
    for (int len = 1; len <= 5; len++)
      for (int w = 0; w <= 3; w++)
        for (int prior = 0; prior < 4; prior++)
          for (int st = 0; st < 2; st++) {
            int lim = 1;
            for (int j = 0; j < len; j++)
              lim *= 5;
            auto &v = table[len][w][prior][st];
            for (int s = 0; s < lim; s++) {
              int a = 0, b = 0, t = s, z = prior, changed = 0;
              unsigned y = 0;
              for (int j = 0; j < len; j++) {
                int d = t % 5;
                t /= 5;
                y |= 1u << (5 * j + d);
                if (d == 1 || d == 2) {
                  a++;
                  b++;
                  if (st && (z & d)) {
                    z = 4;
                    break;
                  }
                  z |= d;
                }
                if (d == 3)
                  a++, changed++;
                if (d == 4)
                  b++;
              }
              if (a != w || b != w || z >= 4)
                continue;
              if (!changed && (st ? z != 3 : z == 3))
                continue;
              v.push_back(y);
            }
          }
  }
  bool setup(const Search &s) {
    q = &s;
    n = 0;
    plen = 0;
    assert(s.K[0] >= 2 && s.K[1] >= 2 && s.K[2] >= 2);
    for (int a : I)
      K[a] = s.K[a];
    for (int i = K[0]; i < 7; i++)
      for (int j = K[1]; j < 7; j++)
        for (int k = K[2]; k < 7; k++) {
          if ((i == 6) + (j == 6) + (k == 6) > 1)
            continue;
          coord[n] = {i, j, k};
          loc[i][j][k] = n;
          initial[n++] =
              (s.active(0, i) && s.active(1, j) && s.active(2, k)) ? 31 : 7;
        }
    for (int a : I) {
      int b = next(a), c = last(a);
      for (int i = K[b]; i < 7; i++)
        for (int j = K[c]; j < 7; j++) {
          if (i == 6 && j == 6)
            continue;
          int st = i == 6 || j == 6;
          Line &l = lines[plen++];
          l.n = 0;
          T x;
          x[b] = i;
          x[c] = j;
          for (int p = K[a]; p < 7 - st; p++) {
            x[a] = p;
            l.items[l.n++] = id(x);
          }
          l.words = &table[l.n][3 - st - s.good[a][i][j]][s.sides[a][i][j]][st];
          if (l.words->empty())
            return false;
        }
    }
    return true;
  }
  LL nodes = 0;
  bool recurse(Dom x) {
    nodes++;
    bool changed;
    do {
      changed = false;
      for (int j = 0; j < plen; j++) {
        auto &l = lines[j];
        unsigned mask = 0;
        for (int t = 0; t < l.n; t++)
          mask |= unsigned(x[l.items[t]]) << (5 * t);
        unsigned v = 0;
        for (auto y : *l.words)
          if ((y & mask) == y) {
            v |= y;
            if (v == mask)
              break;
          }
        if (!v)
          return false;
        if (v != mask) {
          changed = true;
          for (int t = 0; t < l.n; t++)
            x[l.items[t]] = (v >> (5 * t)) & 31;
        }
      }
      for (int h : {8, 16}) {
        int lo[3][7] = {}, hi[3][7] = {};
        int minc = 0, maxc = 0;
        for (int t = 0; t < n; t++)
          if (x[t] & h) {
            maxc++;
            minc += x[t] == h;
            for (int a : I)
              hi[a][coord[t][a]]++, lo[a][coord[t][a]] += x[t] == h;
          }
        if (minc > q->high || maxc < q->minD)
          return false;
        for (int a : I) {
          int tot = 0;
          for (int j = K[a]; j < 7; j++)
            if (q->active(a, j)) {
              if (hi[a][j] < 2)
                return false;
              tot += max(2, lo[a][j]);
            }
          if (tot > q->high)
            return false;
        }
        for (int t = 0; t < n; t++)
          if ((x[t] & h) && x[t] != h) {
            bool force = maxc == q->minD, ban = minc == q->high;
            for (int a : I) {
              int j = coord[t][a];
              force |= hi[a][j] == 2;
              ban |= lo[a][j] >= q->high - 2 * (q->m[a] - 1);
            }
            if (ban && force)
              return false;
            if (force)
              x[t] = h, changed = true;
            if (ban)
              x[t] ^= h, changed = true;
          }
      }
    } while (changed);
    int best = 6, k = -1;
    for (int j = 0; j < n; j++) {
      int w = count(x[j]);
      assert(w);
      if (w > 1 && w < best)
        best = w, k = j;
    }
    if (k < 0)
      return result(x);
    for (int u = x[k]; u; u &= u - 1) {
      x[k] = u & -u;
      if (recurse(x))
        return true;
    }
    return false;
  }
  bool result(const Dom &x);
} res;

struct Colors {
  int len, ns[343], dif[343][12], to[343][12];
  int val[343], masks[343];
  int history[5000], old[5000], nundo;
  int arr[343];
  int offset[343];
  LL nodes = 0;
  int pos(int a, int b, int c) const { return (a * 7 + b) * 7 + c; }
  int pos(T x) const { return pos(x[0], x[1], x[2]); }
  void edge(int u, int v, int h) {
    int i = ns[u]++;
    assert(i < 12);
    to[u][i] = v;
    dif[u][i] = h;
  }
  bool solve() {
    nodes++;
    int pick = -1, best = -1;
    for (int i = 0; i < len; i++) {
      int u = arr[i];
      if (val[u] >= 0)
        continue;
      int score = ns[u] - count(masks[u]) * 24;
      if (pick < 0 || score > best)
        best = score, pick = u;
    }
    if (pick < 0)
      return true;
    for (int z = masks[pick]; z; z &= z - 1) {
      int h = nundo;
      int q[343];
      int a = 0, b = 1;
      q[0] = pick;
      val[pick] = __builtin_ctz(z);
      bool ok = true;
      while (a < b && ok) {
        int u = q[a++];
        for (int j = 0; j < ns[u]; j++) {
          int v = to[u][j];
          int d = (val[u] + dif[u][j]) % 3;
          if (val[v] >= 0) {
            if (val[v] == d) {
              ok = false;
              break;
            }
            continue;
          }
          if (!(masks[v] >> d & 1))
            continue;
          assert(nundo < 5000);
          old[nundo] = masks[v];
          history[nundo++] = v;
          masks[v] ^= 1 << d;
          if (!masks[v]) {
            ok = false;
            break;
          }
          if (count(masks[v]) == 1) {
            q[b++] = v;
            val[v] = __builtin_ctz(masks[v]);
          }
        }
      }
      if (ok && solve())
        return true;
      for (int i = 0; i < b; i++)
        val[q[i]] = -1;
      while (nundo > h) {
        --nundo;
        masks[history[nundo]] = old[nundo];
      }
    }
    return false;
  }
  bool check(const Search &s) {
    nundo = len = 0;
    for (int i = 0; i < 7; i++)
      for (int j = 0; j < 7; j++)
        for (int k = 0; k < 7; k++) {
          int u = pos(i, j, k);
          int st = (i == 6) + (j == 6) + (k == 6);
          offset[u] = 0;
          if (st > 1)
            continue;
          T pt{i, j, k};
          int v = -1;
          for (int a : I)
            if (pt[a] < s.K[a]) {
              int w = bank[s.id[a][pt[a]]].at(pt[next(a)], pt[last(a)]);
              assert(v < 0 || v == w);
              v = w;
            }
          if (v < 0)
            continue;
          if (!v)
            continue;
          offset[u] = v;
          arr[len++] = u;
          ns[u] = 0;
          val[u] = -1;
          masks[u] = st ? 1 << v : 7;
        }
    for (int a : I)
      for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) {
          T p;
          p[next(a)] = i;
          p[last(a)] = j;
          for (int t = 0; t < 2; t++) {
            int use[3], n = 0;
            for (p[a] = 0; p[a] < 7; p[a]++) {
              int u = pos(p), o = offset[u];
              if (!o)
                continue;
              assert(n < 3);
              for (int h = 0; h < n; h++) {
                int v = use[h];
                int d = t ? (o + 3 - offset[v]) % 3 : 0;
                edge(u, v, d);
                edge(v, u, (3 - d) % 3);
              }
              use[n++] = u;
            }
          }
        }
    return solve();
  }
} cols;
LL all = 0;
bool Residual::result(const Dom &x) {
  all++;
  (void)x;
  return true;
}
void Search::fill() {
  if (!res.setup(*this))
    return;
  pass0++;

  if (!res.recurse(res.initial))
    return;
  if (cols.check(*this))
    pass3++;
  assert(!pass3);
  pass1++;
  if (pass1 < 3) {
    for (int a : I)
      for (int j = 0; j < K[a]; j++)
        cout << id[a][j] << " ";
    cout << endl;
  }
}
void run(T v, int d) {
  for (int m = 0; m < 8; m++) {
    bool ok = true;
    for (int i = 1; i < 3; i++)
      if (v[i - 1] == v[i] && ((m >> (i - 1)) & 3) == 2)
        ok = false;
    if (!ok)
      continue;
    Search s{};
    s.solve(v, m, d);
  }
}
} // namespace Twin
int main() {
  using namespace Twin;
  build();
  res.init();
  Search u{};
  u.K = {1, 0, 0};
  u.id[0][0] = 0;
  assert(cols.check(u));
  cout << "one plane: colorable" << endl;
  Search t{};
  t.quick = true;
  t.solve({4, 3, 3}, 0, 10);
  assert(!t.nfull);
  for (int i = 5; i >= 2; i--)
    for (int j = i; j >= 2; j--)
      for (int k = j; k >= 2; k--) {
        if (i >= 4 && j >= 3 && k >= 3)
          continue;
        run({i, j, k}, 9);
      }
  cout << "color nodes " << cols.nodes << " residual passes " << all
       << " residual nodes " << res.nodes << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  assert(all == 2);
}
