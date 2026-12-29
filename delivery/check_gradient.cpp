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
LL countFG, trial, hit, packs, components[7];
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
int dsu[12];
int rootset(int u) { return dsu[u] < 0 ? u : dsu[u] = rootset(dsu[u]); }
int f[36], g[36];
int member[720][6];
LL weights[36];
// Only an implication is tested. Equal projected vectors must have the
// same integral score. Extra equalities would only enlarge the search.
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
// Assign weights to non-tree edges, then solve for tree edges from the
// leaves. Each of the 12 vertex sums must vanish.
void pots(P a, P b) {
  int d[12] = {}, r[12] = {};
  LL s[12] = {};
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
    d[i] = 0;
    r[j] ^= p;
    if (--d[j] == 1)
      q[sz++] = j;
  }
  int k = 0;
  for (int i = 0; i < 12; i++)
    k += dsu[i] < 0;
  components[k]++;
  for (int i = 0; i < 720; i++) {
    LL t = 0;
    for (int e : member[i])
      t += w[e];
    pw[i] = t;
  }
  for (int i : J)
    assert(!pw[a[i]] && !pw[b[i]]);
}

// A single addition follows each <=5 check.
// Each nibble tested is in [0,10].
struct Sum {
  U x[3]{};
  void increment(int e) { x[e / 12] += U(1) << (4 * (e % 12)); }

  Sum operator+(const Sum &b) const {
    Sum r{};
    for (int i = 0; i < 3; i++)
      r.x[i] = x[i] + b.x[i];
    return r;
  }
  bool allowed() const {
    U b = 0;
    for (U a : x)
      b |= a + 0x222222222222ULL;
    return !(b & 0x888888888888ULL);
  }
};
struct Choice {
  int pos;
  Sum s;
};
vector<Choice> bags[6];
struct Opt {
  int p, avoid[2];
  Sum s;
};
Opt opts[120];
U avoid[6];
// Bit s means that label subset s can be assigned so far.
U nextstep(U m, int ok) {
  U q = 0;
  for (int z = ok; z; z &= z - 1) {
    int b = bt(z);
    q |= (m & avoid[b]) << (1 << b);
  }
  return q;
}
int cell;
void weightsums(int d, int l, int n, U x, U y, Sum r) {
  if (d == 6) {
    bags[cell / 6].push_back({cell, r});
    return;
  }
  for (int p = l; p < n; p++) {
    U a = nextstep(x, opts[p].avoid[0]);
    if (!a)
      continue;
    U b = nextstep(y, opts[p].avoid[1]);
    if (!b)
      continue;
    Sum u = r + opts[p].s;
    if (d == 5 && !u.allowed())
      continue;

    weightsums(d + 1, p, n, a, b, u);
  }
}
bool add(int bucket, int e) {
  int al = 0, ar = 0, n = 0;
  U share = (U(1) << 36) - 1;
  for (int p = ht[bucket].first; p != -1; p = nx[p])
    if (masks[p] >> e & 1) {
      U b = masks[p] ^ (U(1) << e);
      int l = 0, r = 0;
      for (int z : J) {
        if (!(b & M[0][z]))
          l |= 1 << z;
        if (!(b & M[1][z]))
          r |= 1 << z;
      }
      share &= b;
      al |= l;
      ar |= r;
      opts[n++] = {p, {l, r}, {}};
    }
  if (n < 2 || share || al != 63 || ar != 63)
    return false;
  if (n == 2) {
    int b = 0;
    for (int i = 0; i < n; i++)
      b += min(pc(opts[i].avoid[0]), pc(opts[i].avoid[1]));
    if (b < 6)
      return false;
  }
  for (int j = 0; j < n; j++)
    for (int t : member[opts[j].p])
      if (t != e)
        opts[j].s.increment(t);
  cell = e;
  const auto b = bags[e / 6].size();
  weightsums(0, 0, n, 1, 1, Sum{});
  return bags[e / 6].size() != b;
}
int cells[6];
bool rec(int d, int col, Sum s) {
  if (d == 6)
    return true;
  for (auto &b : bags[cells[d]])
    if (!(col >> (b.pos % 6) & 1)) {
      Sum u = s + b.s;
      if (!u.allowed())
        continue;

      if (rec(d + 1, col | (1 << (b.pos % 6)), u))
        return true;
    }
  return false;
}
void study(P a, P b) {
  countFG++;
  pots(a, b);
  for (int i : J)
    bags[i].clear();
  int t = countFG, k = 0;
  for (int i = 0; i < 720; i++) {
    int y = (U(pw[i]) * 0x9E3779B97F4A7C15ULL) >> (64 - 11);
    while (ht[y].t == t && ht[y].val != pw[i])
      y = (y + 1) & (cap - 1);
    if (ht[y].t != t) {
      ht[y] = {pw[i], i, t};
      nx[i] = -1;
    } else {
      if (nx[ht[y].first] < 0)
        id0[k++] = y;
      nx[i] = ht[y].first;
      ht[y].first = i;
    }
  }
  int row = 0, col = 0;
  for (int i = 0; i < k; i++) {
    int y = id0[i];
    U seen = 0, twice = 0;
    for (int z = ht[y].first; z != -1; z = nx[z])
      twice |= seen & masks[z], seen |= masks[z];
    for (; twice; twice &= twice - 1) {
      int e = bt(twice);
      if (!add(y, e))
        continue;
      row |= 1 << (e / 6);
      col |= 1 << (e % 6);
      packs++;
    }
  }
  if (row != 63 || col != 63)
    return;
  trial++;
  for (int i : J)
    cells[i] = i;
  sort(cells, cells + 6,
       [](int a, int b) { return bags[a].size() < bags[b].size(); });
  if (rec(0, 0, Sum{}))
    hit++;
}
void print() {
  cout << "F " << c0 << " G " << c1 << " cases " << countFG << " packs "
       << packs << " avail " << trial << " hits " << hit << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
int main() {
  start();
  chooseWeights();
  for (int i : J)
    for (int j = 0; j < 64; j++)
      if (!(j >> i & 1))
        avoid[i] |= U(1) << j;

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
        if (!ok)
          continue;
        study(f, g);
      }
      if (c0 == c1 || c1 == 16)
        print();
    }
  }
  cout << "components";
  for (int i = 1; i <= 6; i++)
    cout << " " << components[i];
  cout << endl;
  assert(countFG == 703818 && packs == 6204278 && trial == 110462 && hit == 0);
}
