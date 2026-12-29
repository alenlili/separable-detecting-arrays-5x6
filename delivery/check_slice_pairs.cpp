#include "tri_slice.h"
#include <cstring>
namespace Stacking {
using LL = long long;
struct Motion {
  W p, g;
  bool operator<(const Motion &m) const {
    return p < m.p || (p == m.p && g < m.g);
  }
  Motion mul(const Motion &m) const {
    Motion a;
    for (int i : I) {
      a.p[i] = m.p[p[i]];
      a.g[i] = comp[g[i]][m.g[p[i]]];
    }
    return a;
  }
  Motion inverse() const {
    Motion u;
    for (int i : I) {
      u.p[p[i]] = i;
      u.g[p[i]] = inv[g[i]];
    }
    return u;
  }
};

using Code = array<unsigned char, 216>;
vector<vector<Motion>> autos;
Code smallest(const Slice &T, vector<Motion> &maps) {
  Code best;
  best.fill(255);
  W p = I;
  maps.clear();
  do {
    Slice B;
    B.reorder(T, p);
    for (int x : J)
      for (int y : J)
        for (int i = 0; i < 720; i++)
          if (!group[i][x]) {
            const R &a = group[i];
            R b{}, c{}, d{};
            b[6] = c[6] = d[6] = 6;
            for (int j : J)
              c[B.m[j][y][1]] = d[B.m[j][y][0]] = a[j];
            for (int j : J)
              b[j] = c[B.m[x][j][1]];
            Code key;
            for (int j : J)
              for (int k : J)
                for (int l : J)
                  key[36 * a[j] + 6 * b[k] + c[l]] = d[B.z[j][k][l]];
            if (key < best)
              best = key, maps.clear();
            if (key == best)
              maps.push_back({p, {i, canon(b), canon(c), canon(d)}});
          }
  } while (next_permutation(p.begin(), p.end()));
  Motion back = maps.front().inverse();
  for (auto &g : maps) {
    g = back.mul(g);
    for (auto &r : T.cells) {
      W a;
      for (int i : I)
        a[i] = group[g.g[i]][r[g.p[i]]];
      assert(T.z[a[0]][a[1]][a[2]] == a[3]);
    }
  }
  return best;
}
struct Bits {
  U a[12];
  void add(int i) { a[i >> 6] |= U(1) << (i & 63); }
  void select(U v);
  bool empty() const {
    U t = 0;
    for (auto s : a)
      t |= s;
    return !t;
  }
};
Bits partial[3][4096];
U pat[720];
inline void Bits::select(U v) {
  const auto &x = partial[0][v & 4095];
  const auto &y = partial[1][(v >> 12) & 4095];
  const auto &z = partial[2][v >> 24];
  for (int i = 0; i < 12; i++)
    a[i] = x.a[i] & y.a[i] & z.a[i];
}
void perms() {
  for (int k = 0; k < 720; k++) {
    for (int x : J)
      pat[k] |= U(1) << (6 * x + group[k][x]);
    for (int h = 0; h < 3; h++) {
      int ban = (pat[k] >> (12 * h)) & 4095;
      for (int z = 4095 ^ ban;; z = (z - 1) & ~ban) {
        partial[h][z].add(k);
        if (!z)
          break;
      }
    }
  }
}
using LS = array<V, 6>;
using Holes = array<LS, 4>;
Holes gaps(const Slice &T) {
  Holes f{};
  for (const W &w : T.cells) {
    int x = w[0], y = w[1], z = w[2], v = w[3];
    if (v == 6)
      f[3][x][y] = z;
    if (z == 6)
      f[2][x][y] = v;
    if (y == 6)
      f[1][x][z] = v;
    if (x == 6)
      f[0][y][z] = v;
  }
  return f;
}
struct Detector {
  U tab[720][6][6];
  void load(const LS &t, const LS &s) {
    for (int i : J)
      for (int j : J) {
        int r = inv[num(s[i])], l = num(t[j]);
        for (int b = 0; b < 720; b++)
          tab[b][i][j] = pat[comp[l][comp[b][r]]];
      }
  }
  U blocked(int a, int b) const {
    auto &r = tab[b];
    auto &p = group[a];
    return r[0][p[0]] | r[1][p[1]] | r[2][p[2]] | r[3][p[3]] | r[4][p[4]] |
           r[5][p[5]];
  }
};
Detector gap[4];
LL cnt[7];
ofstream out;
int marked[720][720];
struct LeftRight {
  Motion a, b;
};
void save(const Slice &T, const Slice &S, W p, int a, int b, int c, int d) {
  Pair z;
  z.a = T.id;
  z.b = S.id;
  z.p = p;
  z.h = {a, b, c, d};
  z.expand();
  Motion h{p, {a, b, c, d}};
  for (auto &x : autos[T.id])
    for (auto &y : autos[S.id]) {
      Motion g = x.mul(h).mul(y);
      if (g < h || (T.id == S.id && g.inverse() < h))
        return;
    }
  cnt[6]++;
  out << z.a << " " << z.b;
  for (int j : p)
    out << " " << j;
  for (int i : z.h)
    out << " " << i;
  out << "\n";
}
void compare(const Slice &T, const Slice &S, W p) {
  vector<LeftRight> stab;
  Motion base{p, {0, 0, 0, 0}};
  bool same = T.id == S.id;
  for (auto &x : autos[T.id])
    for (auto &y : autos[S.id]) {
      auto g = x.mul(base).mul(y);
      if (g.p < p || (same && g.inverse().p < p))
        return;
      if (g.p == p && x.p[0] < 2 && x.p[1] < 2)
        stab.push_back({x, y});
    }
  cnt[0]++;
  assert(!stab.empty());
  if (stab.size() > 1)
    memset(marked, 0, sizeof(marked));
  Slice B;
  B.reorder(S, p);
  auto f = gaps(T), u = gaps(B);
  for (int i : I)
    gap[i].load(f[i], u[i]);
  for (int a = 0; a < 720; a++)
    for (int b = 0; b < 720; b++) {
      if (stab.size() > 1) {
        if (marked[b][a])
          continue;
        int y[2] = {a, b};
        for (auto &h : stab) {
          auto &s = h.a;
          auto &t = h.b;
          int ai = comp[s.g[0]][comp[y[s.p[0]]][t.g[p[s.p[0]]]]];
          int bi = comp[s.g[1]][comp[y[s.p[1]]][t.g[p[s.p[1]]]]];
          assert(ai > a || (ai == a && bi >= b));
          marked[bi][ai] = 1;
        }
      }
      cnt[1]++;
      Bits C;
      C.select(gap[3].blocked(a, b));
      if (C.empty())
        continue;
      U flag = gap[2].blocked(a, b);
      Bits test;
      test.select(flag);
      if (test.empty())
        continue;
      cnt[2]++;
      for (int i = 0; i < 12; i++)
        for (U x = C.a[i]; x; x &= x - 1) {
          int c = i * 64 + __builtin_ctzll(x);
          cnt[3]++;
          Bits D;
          D.select(flag | gap[1].blocked(a, c) | gap[0].blocked(b, c));
          for (int j = 0; j < 12; j++)
            for (U y = D.a[j]; y; y &= y - 1) {
              int d = j * 64 + __builtin_ctzll(y);
              cnt[4]++;
              bool ok = true;
              for (int k = 0; k < 180; k++) {
                const auto &w = B.cells[k];
                if (T.z[group[a][w[0]]][group[b][w[1]]][group[c][w[2]]] ==
                    group[d][w[3]]) {
                  ok = false;
                  break;
                }
              }
              if (ok) {
                cnt[5]++;
                save(T, S, p, a, b, c, d);
              }
            }
        }
    }
}
void run(int argc, char **argv) {
  assert(argc >= 5);
  int skip = atoi(argv[3]);
  assert(skip >= 0);
  init(argv[4]);
  all.clear();
  perms();
  map<Code, int> found;
  ofstream dst(argv[1]);
  assert(dst);
  for (int i = 4; i < argc; i++) {
    ifstream f(argv[i]);
    assert(f);
    string t;
    int id, a, b, m;
    while (f >> id >> a >> b >> m >> t) {
      Slice s;
      int r = all.size();
      s.build(r, a, b, m, t);
      vector<Motion> v;
      auto key = smallest(s, v);
      if (found.emplace(key, r).second) {
        all.push_back(s);
        autos.push_back(v);
        dst << r << " 0 0 " << v.size() << " " << t << "\n";
      }
      cout << "input " << i - 4 << " " << id << " maps " << v.size() << " id "
           << found[key] << endl;
    }
    assert(f.eof());
  }
  dst.close();
  assert(dst);
  out.open(argv[2]);
  assert(out);
  cout << "types " << all.size() << " t " << clock() / 1000. << endl;
  for (auto &s : all)
    for (auto &t : all)
      if (s.id <= t.id && t.id >= skip) {
        W p = I;
        do {
          compare(s, t, p);
        } while (next_permutation(p.begin(), p.end()));
        out.flush();
        cout << "pair " << s.id << " " << t.id << " totals";
        for (auto e : cnt)
          cout << " " << e;
        cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
      }
  out.close();
  assert(out);
}
} // namespace Stacking
int main(int argc, char **argv) { Stacking::run(argc, argv); }
