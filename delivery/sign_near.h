#define PLANES_LIBRARY
#include "check_planes7.cpp"
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
namespace Lines {
using namespace Cyclic;
using LL = long long;
using P = Perm;
using V = Three;
using G = std::array<P, 3>;
using L = std::array<P, 7>;
using K = std::array<U, 6>;
using Move = std::array<int, 343>;
int pid[720];
// When only signs 1 and 2 are prescribed, keep position 0 distinguished.
#ifdef TWO_SIGNS
constexpr bool onlyTwo = true;
#else
constexpr bool onlyTwo = false;
#endif
int par(const P &a) {
  int s = 0;
  for (int i : id)
    for (int j : id)
      if (i < j)
        s += a[i] > a[j];
  return s % 2;
}
int parity(const V &v) { return v[0] ^ v[1] ^ v[2]; }
void check(const L &l) {
  assert(!l[0][0]);
  for (int i : id) {
    int a = 0, b = 0;
    for (int j : id) {
      a |= 1 << l[i][j];
      b |= 1 << l[j][i];
    }
    assert(a == 127 && b == 127);
  }
}
V profile(const L &l, int *amount = nullptr) {
  int v[3][7];
  for (int a : id) {
    P p, q;
    for (int b : id) {
      p[b] = l[b][a];
      q[b] = int(find(l[b].begin(), l[b].end(), a) - l[b].begin());
    }
    v[0][a] = par(l[a]);
    v[1][a] = par(p);
    v[2][a] = par(q);
  }
  V z{};
  int sum = 0;
  for (int j : xyz) {
    int n = 0;
    for (int k = 1; k <= 6; k++)
      n += v[j][k];
    z[j] = n >= 3;
    sum += min(n, 6 - n);
  }
  if (amount)
    *amount = sum;
  if (sum > 1)
    z.fill(-1);
  return z;
}
L permuteAxes(const L &l, V p) {
  L u{};
  for (int i : id)
    for (int j : id) {
      V t{i, j, l[i][j]};
      u[t[p[0]]][t[p[1]]] = t[p[2]];
    }
  return u;
}
L act(const L &l, const G &h) {
  L u{};
  for (int i : id)
    for (int j : id)
      u[h[0][i]][h[1][j]] = h[2][l[i][j]];
  return u;
}
L normed(const L &l) {
  L best = l;
  best[0][0] = 9;
  for (auto &a : Cyclic::P) {
    G h{};
    h[0] = a;
    for (int i : id) {
      h[2][l[i][0]] = a[i];
      for (int j : id)
        if (!l[i][j])
          h[1][j] = a[i];
    }
    L z = act(l, h);
    best = min(best, z);
  }
  for (int i : id)
    assert(best[i][0] == i && !best[i][i]);
  return best;
}
struct Source {
  L l;
  vector<P> stab;
  vector<int> av;
  V sign;
  void init(L t) {
    l = t;
    sign = profile(t);
    for (auto &a : Cyclic::P)
      if (act(t, {a, a, a}) == t)
        stab.push_back(a);
    for (int k = 0; k < 720; k++) {
      bool ok = true;
      for (auto &g : stab)
        if (times_[k][which(g)] < k)
          ok = false;
      if (ok)
        av.push_back(k);
    }
    assert(av.size() * stab.size() == 720);
  }
};
struct Type {
  int num, aut, weight;
  vector<Source> forms;
  bool operator<(const Type &t) const {
    if (weight != t.weight)
      return weight < t.weight;
    return aut != t.aut ? aut > t.aut : num < t.num;
  }
};
vector<Type> types;
void init(const string &name) {
  setup();
  for (int i = 0; i < 720; i++)
    pid[i] = par(Cyclic::P[i]);
  ifstream f(name);
  assert(f);
  int g, n = 0;
  string s;
  while (f >> g >> s) {
    assert(s.size() == 90);
    L a{};
    int p = 0;
    for (int k = 0; k < 30; k++) {
      int x = s[p++] - 47, y = s[p++] - 47, z = s[p++] - 47;
      assert(!a[x][y]);
      a[x][y] = z;
    }
    for (int i = 1; i <= 6; i++) {
      int sum = 21, t = 21;
      for (int j = 1; j <= 6; j++)
        sum -= a[i][j], t -= a[j][i];
      a[i][0] = sum;
      a[0][i] = t;
    }
    check(a);
    int amount = 0;
    V v = profile(a, &amount);
    int tag = n++;
    if (!onlyTwo) {
      if (*min_element(v.begin(), v.end()) < 0)
        continue;
      Type t;
      t.weight = amount;
      t.num = tag;
      set<L> used;
      t.aut = 0;
      for (V p : permute) {
        L z = normed(permuteAxes(a, p));
        if (used.insert(z).second) {
          Source r;
          r.init(z);
          t.forms.push_back(r);
        }
      }
      for (auto &r : t.forms)
        assert(r.stab.size() == t.forms[0].stab.size() &&
               parity(r.sign) == parity(v));
      t.aut = 6 * t.forms[0].stab.size() / t.forms.size();
      types.push_back(t);

      continue;
    }
    if (count(v.begin(), v.end(), -1) > 1)
      continue;
    set<L> used;
    for (int axis : xyz) {
      bool ok = true;
      for (int i : xyz)
        if (i != axis && v[i] < 0)
          ok = false;
      if (!ok)
        continue;
      Type t;
      t.num = 3 * tag + axis;
      for (V p : permute)
        if (p[0] == axis) {
          L z = normed(permuteAxes(a, p));
          if (used.insert(z).second) {
            Source r;
            r.init(z);
            t.forms.push_back(r);
          }
        }
      if (t.forms.empty())
        continue;
      for (auto &r : t.forms)
        assert(r.stab.size() == t.forms[0].stab.size() && r.sign[1] >= 0 &&
               r.sign[2] >= 0);
      t.aut = 2 * t.forms[0].stab.size() / t.forms.size();
      types.push_back(t);
    }
  }
  assert(n == 4260 && types.size() == 15 && !onlyTwo);
  sort(types.begin(), types.end());
  assert(types[7].weight == 0 && types[8].weight == 1);
  int k = 0;
  for (auto &t : types)
    cout << "type " << k++ << " index " << t.num << " orientations "
         << t.forms.size() << " aut " << t.aut << " sign " << t.forms[0].sign[0]
         << " " << t.forms[0].sign[1] << " " << t.forms[0].sign[2] << endl;
}
L target;
V aim;
vector<Move> iso;
void setTarget(int k) {
  target = types.at(k).forms[0].l;
  aim = profile(target);
  iso.clear();
  for (V p : permute)
    if (!onlyTwo || !p[0]) {
      L t = permuteAxes(target, p);
      for (auto &a : Cyclic::P) {
        G g{};
        g[0] = a;
        for (int i : id) {
          g[2][t[i][0]] = a[i];
          for (int j : id)
            if (!t[i][j])
              g[1][j] = a[i];
        }
        if (act(t, g) != target)
          continue;
        Move r;
        for (int x : id)
          for (int y : id)
            for (int z : id) {
              V w{x, y, z};
              r[encode(x, y, z)] =
                  encode(g[0][w[p[0]]], g[1][w[p[1]]], g[2][w[p[2]]]);
            }
        iso.push_back(r);
      }
    }
  assert(int(iso.size()) == types[k].aut);
}
K bits(const L &t) {
  K u{};
  for (int i : id)
    for (int j : id)
      if (i || j) {
        int w = encode(i, j, t[i][j]);
        u[w / 64] |= 1ULL << (w % 64);
      }
  return u;
}
template <class F> inline void each(const K &t, F &&fn) {
  for (int j = 0; j < 6; j++)
    for (U v = t[j]; v; v &= v - 1)
      fn(64 * j + __builtin_ctzll(v));
}
inline bool conflict(const K &a, const K &b) {
  return (a[0] & b[0]) | (a[1] & b[1]) | (a[2] & b[2]) | (a[3] & b[3]) |
         (a[4] & b[4]) | (a[5] & b[5]);
}
struct KeyHash {
  size_t operator()(const K &a) const {
    U v = 13;
    for (auto z : a)
      v = (v ^ z) * 0x100000001b3ULL;
    return size_t(v ^ (v >> 32));
  }
};

int runCheck = 0;
void addTable(K b, const L &y);
struct Generator {
  L t;
  G v{};
  int sign, mask[7], seq[7];
  bool dfs(int k, int left) {
    if (k == 7) {
      if (par(v[2]) != sign)
        return false;
      L y = act(t, v);
      K b = bits(y);
      if ((++runCheck & 1023) == 1) {
        assert(!conflict(b, bits(target)));
        V v = profile(y);
        assert(v[1] == aim[1] && v[2] == aim[2] && (onlyTwo || v[0] == aim[0]));
        check(y);
      }
      addTable(b, y);
      return true;
    }
    int i = seq[k];
    bool ok = false;
    for (int a = left & mask[i]; a; a &= a - 1) {
      v[2][i] = __builtin_ctz(a);
      ok |= dfs(k + 1, left ^ (a & -a));
    }
    return ok;
  }
  void two() {
    int h[7]{};
    const auto &a = v[0];
    const auto &b = v[1];
    for (int i = 1; i <= 6; i++)
      if (!target[a[i]][b[i]])
        return;
    for (int i = 1; i <= 6; i++)
      h[i] = 126;
    for (int i : id)
      for (int j : id)
        if (i != j) {
          int k = t[i][j];
          h[k] &= ~(1 << target[a[i]][b[j]]);
        }
    int u = 0;
    for (int i = 1; i <= 6; i++) {
      if (!h[i])
        return;
      mask[i] = h[i];
      u |= h[i];
      seq[i] = i;
    }
    if (u != 126)
      return;
    for (int i = 2; i <= 6; i++)
      for (int j = i; j >= 2 && __builtin_popcount(mask[seq[j]]) <
                                    __builtin_popcount(mask[seq[j - 1]]);
           j--)
        swap(seq[j], seq[j - 1]);
    dfs(1, 126);
  }
  void run(const Source &r) {
    if (!onlyTwo && parity(r.sign) != parity(aim))
      return;

    t = r.l;
    for (int i : r.av) {
      int b = pid[i] ^ r.sign[2] ^ aim[2];
      sign = pid[i] ^ r.sign[1] ^ aim[1];
      v[0] = Cyclic::P[i];
      for (int j = 0; j < 720; j++)
        if (pid[j] == b) {
          v[1] = Cyclic::P[j];
          two();
        }
    }
  }
} gen;

void save(int i, const K &a) {
  auto &q = pool[i];
  int n = 0;
  copy(a.begin(), a.end(), q.m.a);
  each(a, [&](int w) { q.r[n++] = w; });
  assert(n == 48);
}
} // namespace Lines
