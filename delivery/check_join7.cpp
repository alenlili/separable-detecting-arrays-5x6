#include "tri_slice.h"
namespace Stacking {
// Given a,b on the first two axes, find every c that avoids the
// (a,b,c) deficit square. Repeat independently for d.
struct Allowed {
  int n[6], ord[6], mask[6];
  R perm, v[720];
  int tot;
  void build(const int src[6][6], const int target[6][6], const R &a,
             const R &b) {
    for (int i = 0; i < 6; i++)
      mask[i] = 63;
    for (int i = 0; i < 6; i++) {
      const int *s = src[i], *d = target[a[i]];
      for (int j = 0; j < 6; j++)
        mask[s[j]] &= ~(1 << d[b[j]]);
    }
    int all = 0;
    tot = 0;
    for (int i = 0; i < 6; i++) {
      if (!mask[i])
        return;
      all |= mask[i];
      ord[i] = i;
      n[i] = __builtin_popcount(mask[i]);
    }
    if (all != 63)
      return;
    for (int i = 1; i < 6; i++)
      for (int j = i; j > 0 && n[ord[j]] < n[ord[j - 1]]; j--)
        swap(ord[j], ord[j - 1]);
    perm[6] = 6;
    go(0, 63);
  }
  void go(int dep, int bits) {
    if (dep == 6) {
      v[tot++] = perm;
      return;
    }
    int a = ord[dep];
    for (int m = mask[a] & bits; m; m &= m - 1) {
      int k = __builtin_ctz(m);
      perm[a] = k;
      go(dep + 1, bits ^ (1 << k));
    }
  }
};

long long cnt[5];
ofstream out;
int seen = 0;
void compare(const Slice &T, const Slice &S, W p) {
  Slice B;
  B.reorder(S, p);
  int s[4][6][6], t[4][6][6];
  auto get = [](const Slice &x, int h[4][6][6]) {
    for (auto &w : x.cells) {
      int a = w[0], b = w[1], c = w[2], d = w[3];
      if (d == 6)
        h[3][a][b] = c;
      if (c == 6)
        h[2][a][b] = d;
      if (b == 6)
        h[1][c][d] = a;
      if (a == 6)
        h[0][c][d] = b;
    }
  };
  get(B, s);
  get(T, t);
  Allowed g, h;
  for (auto &a : group)
    for (auto &b : group) {
      g.build(s[3], t[3], a, b);
      if (!g.tot)
        continue;
      h.build(s[2], t[2], a, b);
      if (!h.tot)
        continue;
      cnt[0]++;
      cnt[1] += g.tot * h.tot;
      for (int u = 0; u < g.tot; u++)
        for (int v = 0; v < h.tot; v++) {
          auto &c = g.v[u], &d = h.v[v];
          for (int i : J)
            for (int j : J)
              if (a[s[1][i][j]] == t[1][c[i]][d[j]])
                goto fail;
          cnt[2]++;
          for (int i : J)
            for (int j : J)
              if (b[s[0][i][j]] == t[0][c[i]][d[j]])
                goto fail;
          cnt[3]++;
          for (int i = 0; i < 180; i++) {
            auto &w = B.cells[i];
            if (T.z[a[w[0]]][b[w[1]]][c[w[2]]] == d[w[3]])
              goto fail;
          }
          cnt[4]++;
          {
            Pair z;
            z.a = T.id;
            z.b = S.id;
            z.p = p;
            z.h = {canon(a), canon(b), canon(c), canon(d)};
            z.expand();
            out << z.a << " " << z.b;
            for (int x : p)
              out << " " << x;
            for (int x : z.h)
              out << " " << x;
            out << "\n";
          }
        fail:;
        }
    }
}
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
vector<Motion> auts[100];

// Fix the first two relabelings. For equality, the other two are
// determined by a single row of each deficit square.
bool iso(const Slice &T, const Slice &S, vector<Motion> &out) {
  W p = I;
  do {
    Slice B;
    B.reorder(S, p);
    for (auto &a : group)
      for (auto &b : group) {
        R c, d;
        c[6] = d[6] = 6;
        for (int j : J) {
          c[B.m[0][j][1]] = T.m[a[0]][b[j]][1];
          d[B.m[0][j][0]] = T.m[a[0]][b[j]][0];
        }
        bool ok = true;
        for (auto &w : B.cells)
          if (T.z[a[w[0]]][b[w[1]]][c[w[2]]] != d[w[3]]) {
            ok = false;
            break;
          }
        if (ok)
          out.push_back({p, {canon(a), canon(b), canon(c), canon(d)}});
      }
  } while (next_permutation(p.begin(), p.end()));
  return !out.empty();
}
struct Ref {
  int a, b;
  Motion m;
  bool operator<(const Ref &r) const {
    if (a != r.a)
      return a < r.a;
    if (b != r.b)
      return b < r.b;
    return m < r.m;
  }
};
void reduce(string name, string out) {
  set<Ref> seen;
  int n = 0;
  Pair z;
  ifstream f(name);
  assert(f);
  ofstream result(out);
  assert(result);
  while (z.read(f)) {
    n++;
    Motion m{z.p, z.h}, best = m;
    for (auto &s : auts[z.a])
      for (auto &t : auts[z.b]) {
        auto v = s.mul(m).mul(t);
        best = min(best, v);
        if (z.a == z.b)
          best = min(best, v.inverse());
      }
    z.p = best.p;
    z.h = best.g;
    z.expand();
    seen.insert({z.a, z.b, best});
  }
  for (auto &p : seen) {
    result << p.a << " " << p.b;
    for (auto r : p.m.p)
      result << " " << r;
    for (auto v : p.m.g) {
      result << " " << v;
    }
    result << "\n";
  }
  cout << "read " << n << " reduced " << seen.size() << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  if (all.size() == 2)
    assert(n == 1674 && seen.size() == 54);
  else
    assert(n == 2148 && seen.size() == 510);
}

void run(int argc, char **argv) {
  assert(argc == 4);
  init(argv[1]);
  if (all.size() == 4) {
    // The fourth class is already handled on an unnormalized representative
    // in the two-record case. The other nine unordered pairs remain.
    for (auto &t : all) {
      iso(t, t, auts[t.id]);
      cout << "aut " << t.id << " " << auts[t.id].size() << endl;
      assert(auts[t.id].size() == (t.id == 3 ? 9u : 3u));
    }
    out.open(argv[2]);
    assert(out);
    for (auto &t : all)
      for (auto &s : all)
        if (t.id <= s.id && t.id != 3) {
          W p = I;
          do {
            compare(t, s, p);
            seen++;
          } while (next_permutation(p.begin(), p.end()));
          cout << "pair " << t.id << " " << s.id << " orders " << seen
               << " counts ";
          for (auto n : cnt)
            cout << n << " ";
          cout << clock() / double(CLOCKS_PER_SEC) << endl;
        }
    out.close();
    assert(out);
    reduce(argv[2], argv[3]);
    return;
  }
  assert(all.size() == 2);
  iso(all[0], all[0], auts[0]);
  cout << "verified automorphisms " << auts[0].size() << endl;
  vector<Motion> a;
  iso(all[0], all[1], a);
  cout << "isomorphisms " << a.size() << endl;
  assert(!a.empty());
  for (int i : a[0].p)
    cout << i << " ";
  for (int i : a[0].g)
    cout << i << " ";
  cout << endl;
  out.open(argv[2]);
  assert(out);
  W p = I;
  do {
    compare(all[0], all[0], p);
    seen++;
    if (seen % 6 == 0) {
      cout << "orders " << seen << " counts ";
      for (auto n : cnt)
        cout << n << " ";
      cout << clock() / double(CLOCKS_PER_SEC) << endl;
    }
  } while (next_permutation(p.begin(), p.end()));
  out.close();
  assert(out);
  reduce(argv[2], argv[3]);
}
} // namespace Stacking
int main(int argc, char **argv) { Stacking::run(argc, argv); }
