#pragma once
// Enumerate Latin square pairs with a common input grid. Edge weights have zero
// sum at every F and G value.
#define CENSUS6_LIBRARY
#include "census6.cpp"
#include <cstring>
using Census::inv;
using Census::J;
using Census::look;
using Census::masks;
using Census::P;
using Census::perm;
using Grid = Census::Sq;
using LL = long long;
using U = uint64_t;
int bt(U w) { return __builtin_ctzll(w); }
int pc(U w) { return __builtin_popcountll(w); }
namespace Six {
Grid g;
int col[6];
set<Grid> reps, seen;
int count = 0;
void handle() {
  count++;
  Grid f = g;
  sort(f.begin(), f.end());
  if (seen.count(f))
    return;
  P q = J;
  do {
    for (int inv = 0; inv < 2; inv++) {
      Grid h;
      for (int i : J)
        for (int j : J) {
          int a = q[j], b = q[f[i][j]];
          if (inv)
            swap(a, b);
          h[i][a] = b;
        }
      sort(h.begin(), h.end());
      seen.insert(h);
    }
  } while (next_permutation(q.begin(), q.begin() + 5));
  reps.insert(f);
}
void dfs(int n) {
  if (n == 6) {
    handle();
    return;
  }
  P q = J;
  swap(q[n], q[0]);
  sort(q.begin() + 1, q.end());
  do {
    int i = 0;
    while (i < 6 && !(col[i] >> q[i] & 1))
      i++;
    if (i != 6)
      continue;
    for (int j : J)
      col[j] |= 1 << q[j];
    g[n] = q;
    dfs(n + 1);
    for (int j : J)
      col[j] ^= 1 << q[j];
  } while (next_permutation(q.begin() + 1, q.end()));
}
void init() {
  g[0] = J;
  for (int i : J)
    col[i] = 1 << i;
  dfs(1);
  assert(count == 9408);
  cout << "grids " << count << " reps " << reps.size() << " seen "
       << seen.size() << endl;
}
} // namespace Six
namespace Unmarked {
set<Grid> seen, reps;
map<Grid, int> kind;
void init() {
  for (auto &f : Six::seen)
    if (!seen.count(f)) {
      for (int k : J) {
        P inv{};
        for (int i : J)
          inv[f[k][i]] = i;
        P q = J;
        do {
          for (int tr = 0; tr < 2; tr++) {
            Grid h;
            for (int i : J)
              for (int j : J) {
                int a = q[j], b = q[inv[f[i][j]]];
                if (tr)
                  swap(a, b);
                h[i][a] = b;
              }
            sort(h.begin(), h.end());
            seen.insert(h);
            kind[h] = reps.size();
          }
        } while (next_permutation(q.begin(), q.end()));
      }
      reps.insert(f);
    }
  cout << "unmarked " << reps.size() << " seen " << seen.size() << endl;
}
} // namespace Unmarked

struct Reorder {
  int target[720];
  void load(P l, P r, int inv) {
    for (int i = 0; i < 720; i++) {
      P t;
      for (int x : J) {
        int a = l[x], b = r[perm[i][x]];
        if (inv)
          swap(a, b);
        t[a] = b;
      }
      target[i] = look(t);
    }
  }
  P turn(P g) const {
    P a;
    for (int i : g) {
      int k = target[i];
      a[k / 120] = k;
    }
    return a;
  }
};
vector<Reorder> aut;
void make_auto(P f) {
  aut.clear();
  for (int k : J) {
    P q = J;
    do {
      P b;
      for (int j : J)
        b[perm[f[k]][j]] = q[j];
      for (int s = 0; s < 2; s++) {
        P z{};
        for (int i : f) {
          P t;
          for (int x : J) {
            int a = q[x], v = b[perm[i][x]];
            if (s)
              swap(a, v);
            t[a] = v;
          }
          int h = look(t);
          z[h / 120] = h;
        }
        if (z == f) {
          Reorder h;
          h.load(q, b, s);
          aut.push_back(h);
          assert(h.turn(f) == f);
        }
      }
    } while (next_permutation(q.begin(), q.end()));
  }
  assert(!aut.empty());
}
vector<P> reps;
vector<vector<P>> lists;
void start() {
  Census::prep();
  Six::init();
  Unmarked::init();
  assert(Unmarked::kind.size() == 9408);
  for (auto &g : Unmarked::reps)
    reps.push_back(Census::pack(g));
  assert(reps.size() == 17);
  lists.resize(17);
  int n = 0;
  for (auto &entry : Unmarked::kind) {
    P q = J;
    do {
      P r{};
      for (auto &a : entry.first) {
        P t;
        for (int i : J)
          t[i] = q[a[i]];
        r[t[0]] = look(t);
      }
      lists[entry.second].push_back(r);
      n++;
    } while (next_permutation(q.begin() + 1, q.end()));
  }
  assert(n == 1128960);
}
LL countFG;
U M[2][6];
int c0, c1;
struct Hash {
  LL val;
  int first, t;
};
constexpr int cap = 2048;
Hash ht[cap];
int id0[720], nx[720];
LL w[36], pw[720];
U parity[36], key2[720], pt[cap];
int dsu[12];
int rootset(int u) { return dsu[u] < 0 ? u : dsu[u] = rootset(dsu[u]); }
int f[36], g[36];
int member[720][6];
LL weights[36];
void chooseWeights() {
  U t = 11234573;
  for (LL &r : weights) {
    t ^= t << 13;
    t ^= t >> 7;
    t ^= t << 17;
    r = t & ((U(1) << 40) - 1);
  }
  for (int i = 0; i < 720; i++)
    for (int x : J)
      member[i][x] = 6 * x + perm[i][x];
}
void pots(P a, P b) {
  int d[12] = {}, r[12] = {};
  LL s[12] = {};
  U ysum[12] = {};
  for (int i = 0; i < 12; i++)
    dsu[i] = -1;
  for (int z : J) {
    M[0][z] = masks[a[z]];
    M[1][z] = masks[b[z]];
    for (int t : member[a[z]])
      f[t] = z;
    for (int t : member[b[z]])
      g[t] = z + 6;
  }
  for (int e = 0; e < 36; e++) {
    int x = f[e], y = g[e], u = rootset(x), v = rootset(y);
    if (u != v) {
      dsu[u] = v;
      d[x]++;
      d[y]++;
      r[x] ^= e;
      r[y] ^= e;
    } else {
      w[e] = weights[e];
      s[x] += w[e];
      s[y] += w[e];
      parity[e] = U(1) << e;
      ysum[x] ^= parity[e];
      ysum[y] ^= parity[e];
    }
  }
  int q[12], sz = 0;
  for (int i = 0; i < 12; i++)
    if (d[i] == 1)
      q[sz++] = i;
  for (int z = 0; z < sz; z++) {
    int i = q[z];
    if (!d[i])
      continue;
    int p = r[i];
    int j = f[p] ^ g[p] ^ i;
    w[p] = -s[i];
    s[j] += w[p];
    parity[p] = ysum[i];
    ysum[j] ^= parity[p];
    d[i] = 0;
    r[j] ^= p;
    if (--d[j] == 1)
      q[sz++] = j;
  }
  for (int i = 0; i < 720; i++) {
    LL t = 0;
    for (int e : member[i])
      t += w[e];
    pw[i] = t;
    key2[i] = 0;
    for (int e : member[i])
      key2[i] ^= parity[e];
  }
  for (int i : J) {
    assert(!pw[a[i]] && !pw[b[i]]);
    assert(!key2[a[i]] && !key2[b[i]]);
  }
}

template <class Test, class Report>
void enumerate_pairs(Test test, Report report) {
  for (c0 = 0; c0 < 17; c0++) {
    P f = reps[c0];
    make_auto(f);
    for (c1 = c0; c1 < 17; c1++) {
      for (P g : lists[c1]) {
        bool ok = true;
        for (auto &s : aut)
          if (s.turn(g) < g) {
            ok = false;
            break;
          }
        if (ok)
          test(f, g);
      }
      if (c0 == c1 || c1 == 16)
        report();
    }
  }
  assert(countFG == 703818);
}
