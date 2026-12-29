// Exclude four groups of matching vectors that are constant under the weight
// test.
#include "rank_pairs.h"
LL hit, trial, packs;
struct Sum {
  U x[3]{};
  void increment(int e) { x[e / 12] += U(1) << (4 * (e % 12)); }
  void decrement(int e) { x[e / 12] -= U(1) << (4 * (e % 12)); }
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
  int at(int e) const { return x[e / 12] >> (4 * (e % 12)) & 15; }
};
struct Choice {
  int pos, bucket;
  Sum s;
  array<int, 6> items;
};
vector<Choice> bags[6];
struct Opt {
  int p, avoid[2];
  Sum s;
};
Opt opts[120];
U avoid[6];
U nextstep(U m, int ok) {
  U q = 0;
  for (int z = ok; z; z &= z - 1) {
    int b = bt(z);
    q |= (m & avoid[b]) << (1 << b);
  }
  return q;
}
int cell, rankid;
array<int, 6> seq;
void weightsums(int d, int l, int n, U x, U y, Sum r) {
  if (d == 6) {
    bags[cell / 6].push_back({cell, rankid, r, seq});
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
    seq[d] = opts[p].p;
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
  rankid = bucket;
  int b = bags[e / 6].size();
  weightsums(0, 0, n, 1, 1, Sum{});
  return bags[e / 6].size() != b;
}
int cells[6];
Choice picked[6];

int done;

constexpr int goal = 4;
struct Half {
  U used[6], z[6][6];
  int done;
  LL nodes;
  bool assign(int k, int ix, int taken) {
    nodes++;
    if (k == goal)
      return true;
    if (ix == 6)
      return assign(k + 1, 0, 0);
    int prev = -1;
    for (int w = taken ^ 63; w; w &= w - 1) {
      int j = bt(w), p = picked[k].items[j];
      if (p == prev)
        continue;
      prev = p;
      U o = z[k][j];
      if (o & used[ix])
        continue;
      used[ix] |= o;
      bool yes = assign(k, ix + 1, taken | (1 << j));
      used[ix] ^= o;
      if (yes)
        return true;
    }
    return false;
  }
  bool solve(int d) {
    for (int i : J)
      used[i] = M[d][i];
    for (int k = 0; k < goal; k++)
      for (int i : J)
        z[k][i] = masks[picked[k].items[i]] ^ (U(1) << picked[k].pos);
    return assign(0, 0, 0);
  }
} halfcheck;

constexpr U allMask = (U(1) << 36) - 1;
using Set6 = array<U, 6>;
struct Option {
  Set6 free;
  Set6 item[4];
};
struct Profiles {
  vector<Option> v;
  Option chosen;
  U z[4][6];
  int order[4], cost[4];
  void visit(int k, int a, int used) {
    if (k == 4) {
      v.push_back(chosen);
      return;
    }
    if (a == 6)
      return visit(k + 1, 0, 0);
    int t = order[k];
    U last = 0;
    for (int x = 63 ^ used; x; x &= x - 1) {
      int b = bt(x);
      U r = z[t][b];
      if (r == last || (chosen.free[a] & r) != r)
        continue;
      last = r;
      chosen.free[a] ^= r;
      chosen.item[t][a] = r;
      visit(k, a + 1, used | (1 << b));
      chosen.free[a] ^= r;
    }
  }
  void go(int d) {
    v.clear();
    for (int i : J)
      chosen.free[i] = allMask ^ M[d][i];
    for (int i = 0; i < 4; i++) {
      cost[i] = 0;
      order[i] = i;
      U prev = 0;
      for (int j : J) {
        U m = z[i][j] = masks[picked[i].items[j]] ^ (U(1) << picked[i].pos);
        if (m != prev)
          for (int k : J)
            cost[i] += !(m & M[d][k]);
        prev = m;
      }
    }
    sort(order, order + 4, [this](int u, int v) { return cost[u] < cost[v]; });
    visit(0, 0, 0);
  }
};
Profiles prof[2];
LL ncomp, nmatch, maxp, nodes2;
bool viable(const Set6 &a, const Set6 &b) {
  int cnt[6] = {};
  U avail[6] = {};
  for (U w : a) {
    int n = 0;
    U z = 0;
    for (int i : J)
      if (pc(w & b[i]) >= 5) {
        n++;
        z |= b[i];
        cnt[i]++;
        avail[i] |= w;
      }
    if (n < 2 || (w & z) != w)
      return false;
  }
  for (int i : J)
    if (cnt[i] < 2 || (b[i] & avail[i]) != b[i])
      return false;
  return true;
}
struct Hits {
  U left[6];
  int row[4][6], taken[4];
  bool finish(int a) {
    nodes2++;
    if (a == 6)
      return true;
    int c = 0;
    for (int j : J)
      if (pc(left[j] & space[a]) >= 5)
        c |= 1 << j;
    if (pc(c) < 2)
      return false;
    return insert(a, 0, c, 0);
  }
  U space[6];
  bool insert(int a, int k, int c, int used) {
    if (k == 4) {
      int h = used ^ 63;
      int b = bt(h), e = bt(h & (h - 1));
      if ((space[a] & (left[b] | left[e])) != space[a])
        return false;
      U mask = left[b] & space[a];
      return divide(a, b, e, mask, 0, 0, 0, 0);
    }
    for (int t = row[k][a] & ~(used | taken[k]); t; t &= t - 1) {
      int b = t & -t;
      if (pc(c & ~(used | b)) < 2)
        continue;
      taken[k] |= b;
      bool ok = insert(a, k + 1, c, used | b);
      taken[k] ^= b;
      if (ok)
        return true;
    }
    return false;
  }
  bool divide(int a, int b, int e, U mask, int i, int om, int cols, U n) {
    if (i == 6) {
      if (!om)
        return false;
      U z = space[a] ^ n;
      if ((left[e] & z) != z)
        return false;
      int c = 0;
      for (int p : J) {
        int v = (z >> (6 * p)) & 63;
        if ((v & (v - 1)) || (v & c))
          return false;
        c |= v;
      }
      left[b] ^= n;
      left[e] ^= z;
      bool s = finish(a + 1);
      left[b] ^= n;
      left[e] ^= z;
      return s;
    }
    if (!om && divide(a, b, e, mask, i + 1, 1, cols, n))
      return true;
    for (int s = ((mask >> (6 * i)) & 63) & ~cols; s; s &= s - 1) {
      int y = s & -s;
      if (divide(a, b, e, mask, i + 1, om, cols | y, n | (U(y) << (6 * i))))
        return true;
    }
    return false;
  }
  bool solve(const Option &a, const Option &b) {
    for (int i : J)
      space[i] = a.free[i], left[i] = b.free[i];
    for (int k = 0; k < 4; k++) {
      taken[k] = 0;
      for (int i : J) {
        int m = 0;
        for (int j : J)
          if (a.item[k][i] == b.item[k][j])
            m |= 1 << j;
        assert(m);
        row[k][i] = m;
      }
    }
    return finish(0);
  }
} exact;
bool filter() {
  for (int i = 0; i < 2; i++)
    prof[i].go(i);
  maxp = max(maxp, (LL)(prof[0].v.size() + prof[1].v.size()));
  for (auto &a : prof[0].v)
    for (auto &b : prof[1].v) {
      ncomp++;
      if (viable(a.free, b.free)) {
        nmatch++;
        if (exact.solve(a, b))
          return true;
      }
    }
  return false;
}
LL finalStep[5];
bool leaf() {
  finalStep[0]++;
  if (!halfcheck.solve(0))
    return false;
  finalStep[1]++;
  if (!halfcheck.solve(1))
    return false;
  finalStep[2]++;
  if (goal == 4 && !filter())
    return false;

  if (!done) {
    hit++;
    done = 1;
  }
  return true;
}
bool rec(int d, int index, int col, Sum s) {
  if (d == goal)
    return leaf();
  if (d + 6 - index < goal)
    return false;
  if (rec(d, index + 1, col, s))
    return true;
  for (auto &b : bags[cells[index]])
    if (!(col >> (b.pos % 6) & 1)) {
      Sum u = s + b.s;
      if (!u.allowed())
        continue;
      picked[d] = b;
      if (rec(d + 1, index + 1, col | (1 << (b.pos % 6)), u))
        return true;
    }
  return false;
}
void study(P a, P b) {
  countFG++;
  done = 0;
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
  if (pc(row) < goal || pc(col) < goal)
    return;
  trial++;
  for (int i : J)
    cells[i] = i;
  sort(cells, cells + 6,
       [](int a, int b) { return bags[a].size() < bags[b].size(); });
  rec(0, 0, 0, Sum{});
}
void print() {
  cout << "F " << c0 << " G " << c1 << " cases " << countFG << " packs "
       << packs << " avail " << trial << " test " << finalStep[0] << " "
       << finalStep[1] << " " << halfcheck.nodes << " " << finalStep[2] << " "
       << nodes2 << " profiles " << ncomp << " " << nmatch << " " << maxp
       << " hits " << hit << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}

// Replay a real U with the weight restriction removed. Every four out of
// six groups must pass independent label placement and exact completion.
void control() {
  int input[36] = {162,  1826, 766,  3461, 2733, 3859, 2690, 166, 3859,
                   1869, 3461, 0,    3859, 2733, 167,  766,  0,   1826,
                   1869, 3461, 0,    2545, 164,  766,  766,  0,   2733,
                   164,  4219, 3461, 3461, 3859, 1826, 0,    766, 441};
  U v[36] = {};
  for (int i = 0; i < 36; i++) {
    int k = input[i], a = k % 6, b = perm[k / 6][a];
    M[0][a] |= U(1) << i;
    M[1][b] |= U(1) << i;
    for (int r : J)
      if (r != a)
        v[6 * r + perm[k / 6][r]] |= U(1) << i;
  }
  int passed = 0;
  for (int omit = 0; omit < 64; omit++)
    if (pc(omit) == 2) {
      int h = 0;
      for (int x : J)
        if (!(omit >> x & 1)) {
          Choice &a = picked[h++];
          a.pos = 7 * x;
          int s = 0;
          for (U n : v)
            if (!(n & (U(63) << (6 * x)))) {
              U m = n | (U(1) << a.pos);
              int u = find(masks, masks + 720, m) - masks;
              assert(u < 720 && s < 6);
              a.items[s++] = u;
            }
          assert(s == 6);
          sort(a.items.begin(), a.items.end());
        }
      assert(halfcheck.solve(0) && halfcheck.solve(1) && filter());
      passed++;
    }
  cout << "positive controls " << passed << endl;
  ncomp = nmatch = maxp = nodes2 = halfcheck.nodes = 0;
}
int main() {
  start();
  chooseWeights();
  control();
  for (int i : J)
    for (int j = 0; j < 64; j++)
      if (!(j >> i & 1))
        avoid[i] |= U(1) << j;
  enumerate_pairs(study, print);
  assert(!hit);
}
