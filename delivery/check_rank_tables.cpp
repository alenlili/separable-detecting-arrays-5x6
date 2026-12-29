// Enumerate all candidate boards with six distinct paired omissions.
#include "rank_pairs.h"
constexpr int bins = 1 << 17;
struct Block {
  U key, support;
  int first, last;
};
Block scores[bins];
int pos[bins], ct;
struct List {
  int e, i, j, prev;
};
vector<List> chains;
void recordKey(U z, int e, int i, int j) {
  int k = (z * 0xd6e8feb86659fd93ULL) >> (64 - 17);
  while (scores[k].first == int(countFG) && scores[k].key != z)
    k = (k + 1) & (bins - 1);
  if (scores[k].first != int(countFG)) {
    assert(ct < bins - 1);
    pos[ct++] = k;
    scores[k] = {z, 0, int(countFG), -1};
  }
  auto &v = scores[k];
  v.support |= U(1) << e;
  chains.push_back({e, i, j, v.last});
  v.last = chains.size() - 1;
}
int cnt[36];
struct PairKey {
  LL key;
  U mod2, common;
  int need, capacity, head, n;
};
PairKey cand[36][120];
int follow[36][720], want[36][720], hpos[36][cap];
struct Support {
  U a[12];
  void reset() {
    for (int i : J)
      a[i] = M[0][i], a[i + 6] = M[1][i];
  }
  void include(int e, int v) {
    for (int p = cand[e][v].head; p != -1; p = follow[e][p]) {
      U z = masks[p] ^ (U(1) << e);
      for (int t = 4095 ^ want[e][p]; t; t &= t - 1)
        a[bt(t)] |= z;
    }
  }
  bool full() const {
    for (auto b : a)
      if (b != (U(1) << 36) - 1)
        return false;
    return true;
  }
  bool possible(const Support &b) const {
    for (int i = 0; i < 12; i++)
      if ((a[i] | b.a[i]) != (U(1) << 36) - 1)
        return false;
    return true;
  }
  void join(const Support &b) {
    for (int i = 0; i < 12; i++)
      a[i] |= b.a[i];
  }
};
Support base[36], ext[36], route[7];
LL counts[10];
bool pm(int row, int used, U available) {
  if (row == 6)
    return true;
  for (int x = available & 63 & ~used; x; x &= x - 1)
    if (pm(row + 1, used | (x & -x), available >> 6))
      return true;
  return false;
}
LL allzero, cpass, maxkey, totkey, covers, nhits;
ofstream out;
U strip(LL x) {
  assert(x);
  U r = x < 0 ? -x : x;
  r >>= bt(r);
  while (r % 3 == 0)
    r /= 3;
  while (r % 5 == 0)
    r /= 5;
  while (r % 7 == 0)
    r /= 7;
  return r;
}
bool testM(int row, int used, U cover, U strong, int ctr) {
  if (ctr + 6 - row < 3)
    return false;
  if (row == 6)
    return true;
  for (int z = cover & 63 & ~used; z; z &= z - 1) {
    int b = z & -z;
    if (testM(row + 1, used | b, cover >> 6, strong >> 6, ctr + !!(b & strong)))
      return true;
  }
  return false;
}

int h(LL x) {
  int k = (x * 0xd6e8feb86659fd93ULL) >> (64 - 11);
  while (ht[k].t == countFG && ht[k].val != x)
    k = (k + 1) & (cap - 1);
  return k;
}

#include "rank_labels.h"
struct Placement {
  int x, p, a, b;
};
struct Matrix {
  static constexpr int R = 6 * 120 * 25, K = 108 + 12 * 36, B = K + 1 + R * 13;
  int up[B], down[B], col[B], cnt[K + 1], size;
  bool active[K + 1];
  Placement place[R], sel[36];
  vector<int> cols;
  P pick;
  U direction;
  LL nodes = 0, tests = 0, total = 0;
  void setup() {
    cols.clear();
    for (int i = 1; i <= K; i++) {
      int edge = i - 109;
      if (edge >= 0 && (M[edge / 216][edge / 36 % 6] >> (edge % 36) & 1))
        continue;
      cols.push_back(i);
      up[i] = down[i] = i;
      cnt[i] = 0;
      active[i] = true;
    }
    assert(cols.size() == 468);
    size = K + 1;
  }
  void one(int c) {
    int k = size++;
    assert(k < B);
    c++;
    assert(c <= K && c > 0);
    col[k] = c;
    cnt[c]++;
    down[k] = c;
    up[k] = up[c];
    down[up[k]] = k;
    up[c] = k;
  }
  void add(int e, int perm) {
    int l = 4095 ^ want[e][perm];
    for (int a = l & 63; a; a &= a - 1)
      for (int b = l >> 6; b; b &= b - 1) {
        int i = bt(a), j = bt(b), x = e / 6;
        int p0 = (size - K - 1) / 13;
        place[p0] = {x, perm, i, j};
        one(6 * i + j);
        one(36 + 6 * x + i);
        one(72 + 6 * x + j);
        for (int v : member[perm])
          if (v != e) {
            one(108 + i * 36 + v);
            one(324 + j * 36 + v);
          }
      }
  }
  int index(int k) { return (k - K - 1) / 13; }
  int begin(int k) { return K + 1 + 13 * k; }
  void remove(int c) {
    assert(active[c]);
    active[c] = false;
    for (int h = down[c]; h != c; h = down[h]) {
      int i = begin(index(h));
      for (int j = i; j < i + 13; j++)
        if (j != h) {
          down[up[j]] = down[j];
          up[down[j]] = up[j];
          cnt[col[j]]--;
        }
    }
  }
  void insert(int c) {
    for (int h = up[c]; h != c; h = up[h]) {
      int i = begin(index(h));
      for (int j = i + 12; j >= i; j--)
        if (j != h) {
          down[up[j]] = up[down[j]] = j;
          cnt[col[j]]++;
        }
    }
    active[c] = true;
  }
  void dfs(int d) {
    nodes++;
    if (d == 36) {
      total++;
      LowTables::accept(sel, pick);
      return;
    }
    int take = -1, small = R + 1;
    for (int h : cols)
      if (active[h] && cnt[h] < small) {
        take = h;
        small = cnt[h];
        if (!small)
          return;
      }
    assert(take >= 1);
    remove(take);
    for (int z = down[take]; z != take; z = down[z]) {
      int id = index(z);
      auto a = place[id];
      bool ok = true;
      for (int j = 0; j < d; j++)
        if (sel[j].x == a.x) {
          LL v = pw[sel[j].p] - pw[a.p];
          if (v && strip(v) != direction) {
            ok = false;
            break;
          }
        }
      if (!ok)
        continue;
      sel[d] = a;
      int k = begin(id);
      for (int i = k; i < k + 13; i++)
        if (i != z)
          remove(col[i]);
      dfs(d + 1);
      for (int i = k + 12; i >= k; i--)
        if (i != z)
          insert(col[i]);
    }
    insert(take);
  }
  bool search(int head, U key) {
    bool use[6][120] = {};
    direction = key;
    for (int u = head; u >= 0; u = chains[u].prev) {
      auto b = chains[u];
      if (pick[b.e / 6] == b.e) {
        use[b.e / 6][b.i] = true;
        use[b.e / 6][b.j] = true;
      }
    }
    tests++;
    setup();
    for (int i : J) {
      int e = pick[i];
      for (int j = 0; j < ::cnt[e]; j++) {
        PairKey &b = cand[e][j];
        if (!use[i][j] && (b.common || b.need || b.capacity < 6))
          continue;
        for (int p = b.head; p != -1; p = follow[e][p])
          add(e, p);
      }
    }
    dfs(0);
    return true;
  }
} dlx;
int head;
U key;

bool avail(int u, int used, const Support &s, U cover, U strong, int remain) {
  if (u == 6)
    return s.full() && remain <= 0 && dlx.search(head, key);
  if (6 - u < remain || !s.possible(route[u]))
    return false;
  bool result = false;
  for (int b = cover & 63 & ~used; b; b &= b - 1) {
    Support t = s;
    int e = 6 * u + bt(b);
    t.join(ext[e]);
    dlx.pick[u] = e;
    if (avail(u + 1, used | (b & -b), t, cover >> 6, strong >> 6,
              remain - !!(strong & (b & -b))))
      result = true;
  }
  return result;
}
void study(P a, P b) {
  countFG++;
  pots(a, b);
  for (int i = 0; i < 36; i++)
    cnt[i] = 0;
  chains.clear();
  ct = 0;
  int keyNo = 0;
  for (int p = 0; p < 720; p++) {
    int k = h(pw[p]);
    if (ht[k].t != countFG) {
      ht[k] = {pw[p], -1, int(countFG)};
      pt[k] = key2[p];
      id0[keyNo++] = k;
    }
    if (pt[k] != key2[p])
      pt[k] = ~U(0);
    nx[p] = ht[k].first;
    ht[k].first = p;
  }
  int mask[36];
  for (int e = 0; e < 36; e++)
    mask[e] = (1 << f[e]) | (1 << g[e]);
  U has[cap];
  for (int u = 0; u < keyNo; u++) {
    int k = id0[u];
    U placed = 0;
    for (int p = ht[k].first; p != -1; p = nx[p]) {
      const int *b = member[p];
      int pre = 0, suf[7] = {};
      for (int i = 5; i >= 0; i--)
        suf[i] = suf[i + 1] | mask[b[i]];
      for (int i = 0; i < 6; i++) {
        int e = b[i], need = pre | suf[i + 1];
        pre |= mask[e];
        U cells = masks[p] ^ (U(1) << e);
        if (!(placed >> e & 1)) {
          placed |= U(1) << e;
          hpos[e][k] = cnt[e];
          cand[e][cnt[e]++] = {pw[p], pt[k], ~U(0), 4095, 0, -1, 0};
        }
        auto &r = cand[e][cnt[e] - 1];
        r.common &= cells;
        r.need &= need;
        r.capacity += min(6 - pc(need & 63), 6 - pc(need >> 6));
        follow[e][p] = r.head;
        r.head = p;
        r.n++;
        want[e][p] = need;
      }
    }
    has[k] = placed;
  }
  U constant = 0;
  Support total;
  total.reset();
  for (int e = 0; e < 36; e++) {
    base[e] = Support{};
    auto v = cand[e];
    int n = cnt[e];
    U m = U(1) << e;
    for (int i = 0; i < n; i++)
      if (!v[i].need && !v[i].common && v[i].capacity >= 6) {
        constant |= m;
        base[e].include(e, i);
      }
    total.join(base[e]);
  }
  if (pm(0, 0, constant))
    allzero++;
  if (total.full())
    counts[3]++;
  for (int e = 0; e < 36; e++) {
    auto v = cand[e];
    int n = cnt[e];
    U m = U(1) << e;
    for (int i = 0; i < n; i++) {
      const auto &o = v[i];
      int need = o.need;
      for (int j = 0; j < i; j++) {
        bool can = !(v[j].need & need) && !(v[j].common & o.common) &&
                   o.capacity + v[j].capacity >= 6;
        if (o.mod2 != v[j].mod2 && o.mod2 != ~U(0) && v[j].mod2 != ~U(0)) {
          if (can) {
            recordKey(strip(o.key - v[j].key), e, i, j);
            cpass++;
          }
          continue;
        }
        counts[0]++;
        LL diff = o.key - v[j].key;
        int cand3[90], n3 = 0, miss = need & v[j].need,
                       bound = o.capacity + v[j].capacity;
        U common = o.common & v[j].common;
        for (int den = 2; den <= 10; den += 2)
          if (diff % den == 0) {
            for (int p = den - 10; p <= 10; p++)
              if (p && p != den) {
                int z = h(v[j].key + (diff / den) * p);
                if (ht[z].t != countFG || !(has[z] & m))
                  continue;
                int l = hpos[e][z];
                miss &= v[l].need;
                common &= v[l].common;
                bound += v[l].capacity;
                assert(n3 < 90);
                cand3[n3++] = l;
              }
          }
        if (common || miss || bound < 6)
          continue;
        U u = strip(diff);
        recordKey(u, e, i, j);
        cpass++;
        for (int k = 0; k < n3; k++)
          recordKey(u, e, i, cand3[k]);
        counts[1]++;
        counts[2] += n3;
      }
    }
  }
  maxkey = max<LL>(maxkey, ct);
  totkey += ct;
  int n = 0;
  for (int t = 0; t < ct; t++) {
    auto &c = scores[pos[t]];
    U v = c.support | constant;
    if (pc(c.support) < 3 || pc(v) < 6)
      continue;
    if (!testM(0, 0, v, c.support, 0))
      continue;
    covers++;
    Support z = total;
    for (int u = c.last; u >= 0; u = chains[u].prev) {
      auto b = chains[u];
      z.include(b.e, b.i);
      z.include(b.e, b.j);
    }
    if (!z.full())
      continue;
    counts[4]++;
    for (U x = v; x; x &= x - 1)
      ext[bt(x)] = base[bt(x)];
    for (int u = c.last; u >= 0; u = chains[u].prev) {
      auto b = chains[u];
      ext[b.e].include(b.e, b.i);
      ext[b.e].include(b.e, b.j);
    }
    for (int r = 5; r >= 0; r--) {
      route[r] = route[r + 1];
      for (int u = (v >> (6 * r)) & 63; u; u &= u - 1)
        route[r].join(ext[6 * r + bt(u)]);
    }
    Support s;
    s.reset();
    head = c.last;
    key = c.key;
    if (!avail(0, 0, s, v, c.support, 3))
      continue;
    counts[5]++;
    n++;
  }
  if (n)
    nhits++;
}
void print() {
  cout << "F " << c0 << " G " << c1 << " cases " << countFG << " zero "
       << allzero << " pairs " << cpass << " combined " << totkey << " max "
       << maxkey << " hit " << nhits << " ways " << covers << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  cout << "tables " << LowTables::totalBoards << " found " << dlx.total
       << " cover " << dlx.tests << " nodes " << dlx.nodes << " layer";
  for (auto x : counts)
    cout << " " << x;
  cout << endl;
  out.flush();
}

int main(int argc, char **argv) {
  assert(argc == 2);
  start();
  chooseWeights();
  LowTables::prepare();
  out.open(argv[1]);
  assert(out);
  enumerate_pairs(study, print);
  LowTables::dump(out);
  out.close();
  assert(out);
}
