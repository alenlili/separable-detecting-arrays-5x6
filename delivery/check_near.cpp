#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U = uint64_t;
using B = uint8_t;
using Perm = array<B, 6>;

using L = array<Perm, 6>;

using LL = long long;
constexpr Perm id = {0, 1, 2, 3, 4, 5};
using V = vector<int>;
namespace Templ {
struct Slate {
  B r;
  Perm C;
  B neg[6], pos[12];
};
vector<Slate> tab[7];
int n = 0, ncnt[6], xo[6], zo[6];
int xx[6][7], zz[6][7];
U negatives;
int tr(int x, int y, int z) { return x * 36 + y * 6 + z; }
Slate t;
LL visit, opts, count[7][7][7];
map<Perm, int> bins[7];
int upper;
void positive(int y, int i, int taken, int k, U already) {
  if (y == 6) {
    assert(k == 6 + n);
    opts++;
    if ((already & negatives) != negatives)
      return;
    already ^= negatives;
    int d = 0, c = 0;
    while (already) {
      int j = __builtin_ctzll(already);
      already &= already - 1;
      t.C[j / 6] = j % 6;
      d += j / 6 != j % 6;
    }
    auto z = t.C;
    sort(z.begin(), z.end());
    assert(z == id);
    if (n >= 2)
      for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++) {
          int a = t.neg[i], b = t.neg[j];
          c += (a % 6 == b % 6 || a / 6 % 6 == b / 6 % 6 || a / 36 == b / 36);
        }
    t.r = n;
    tab[n].push_back(t);
    count[n][d][min(c, 6)]++;
    bins[n][t.C]++;
    return;
  }
  int x = xx[y][i], f = (1 << (1 + ncnt[y])) - 1;
  if (i)
    f &= ~(1 << i);
  for (f &= ~taken; f; f &= f - 1) {
    int j = __builtin_ctz(f), z = zz[y][j];
    U b = 1ULL << (6 * x + z);
    if (b & already)
      continue;
    t.pos[k] = tr(x, y, z);
    if (i == ncnt[y])
      positive(y + 1, 0, 0, k + 1, already | b);
    else
      positive(y, i + 1, taken | 1 << j, k + 1, already | b);
  }
}
void choose(int st) {
  visit++;
  positive(0, 0, 0, 0, 0);
  if (n == upper)
    return;
  for (int w = st; w < 216; w++) {
    int x = w / 36, y = w / 6 % 6, z = w % 6;
    if (x == y || y == z)
      continue;
    U b = 1ULL << (6 * x + z);
    int a = 1 << x, c = 1 << z;
    if ((b & negatives) || (xo[y] & a) || (zo[y] & c))
      continue;
    t.neg[n++] = w;
    ncnt[y]++;
    xx[y][ncnt[y]] = x;
    zz[y][ncnt[y]] = z;
    negatives ^= b;
    xo[y] ^= a;
    zo[y] ^= c;
    choose(w + 1);
    negatives ^= b;
    xo[y] ^= a;
    zo[y] ^= c;
    n--;
    ncnt[y]--;
  }
}
void setup(int r) {
  upper = r;
  for (int y : id)
    xx[y][0] = zz[y][0] = y;
  choose(0);
  cout << "nodes " << visit << " raw " << opts << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  for (int j = 0; j <= r; j++) {
    int worst = 0;
    for (auto &v : bins[j])
      worst = max(worst, v.second);
    cout << "r " << j << " tab " << tab[j].size() << " C " << bins[j].size()
         << " worst " << worst << endl;
    for (int d = 0; d <= 6; d++) {
      bool any = false;
      for (auto a : count[j][d])
        if (a)
          any = true;
      if (!any)
        continue;
      cout << "d " << d;
      for (auto a : count[j][d])
        cout << " " << a;
      cout << endl;
    }
  }
}
} // namespace Templ

namespace Cube {

int line[1296][4], linelist[864][6];
void setup() {
  for (int w = 0; w < 1296; w++)
    for (int j = 0, h = 1; j < 4; j++, h *= 6) {
      int x = 216 * j + w % h + w / (6 * h) * h;
      line[w][j] = x;
      linelist[x][w / h % 6] = w;
    }
}
int blocked[864], path[216];
LL nodes, hits;
} // namespace Cube
#include <fstream>
#include <string>
namespace Reference {
bool cube[1296], slice[1296], W[1296];
int digit[1296][4];
int *negative, *positive;
LL witnesses[6];
void read(istream &in, const string &name, int size, bool *store) {
  string tag, s;
  assert(in >> tag >> s);
  assert(tag == name && int(s.size()) == 4 * size);
  int triple[864] = {}, freq[4][4][36] = {};
  for (int i = 0; i < size; i++) {
    int w = 0;
    for (int j = 0; j < 4; j++) {
      int x = s[4 * i + j] - '0';
      assert(x >= 0 && x < 6);
      w = 6 * w + x;
    }
    assert(!store[w]);
    store[w] = true;
    for (int t : Cube::line[w])
      assert(++triple[t] == 1);
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < j; k++)
        ++freq[j][k][6 * digit[w][j] + digit[w][k]];
  }
  for (int j = 0; j < 4; j++)
    for (int k = 0; k < j; k++)
      for (int n : freq[j][k])
        assert(n == size / 36);
}
void load(const char *name) {
  for (int i = 0; i < 1296; i++)
    for (int j = 3, n = i; j >= 0; j--, n /= 6)
      digit[i][j] = n % 6;
  ifstream in(name);
  assert(in);
  read(in, "cube", 216, cube);
  read(in, "slice", 180, slice);
  for (int i = 0; i < 1296; i++) {
    bool diag = i % 259 == 0 && i > 0;
    assert((slice[i] && !cube[i]) == diag);
    W[i] = cube[i] && !slice[i];
  }
}
bool isomorphic() {
  // Number the five negative words as diagonal words 1111 through 5555.
  array<int, 4> perm = {0, 1, 2, 3};
  array<int, 5> ord = {0, 1, 2, 3, 4};
  int used[4] = {};
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 4; j++)
      used[j] |= 1 << digit[negative[i]][j];
  for (int x : used)
    assert(__builtin_popcount(x) == 5);
  do {
    int label[4][6] = {};
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 4; j++)
        label[j][digit[negative[ord[i]]][j]] = i + 1;
    do {
      auto image = [&](int v) {
        int u = 0;
        for (int j : perm)
          u = u * 6 + label[j][digit[v][j]];
        return u;
      };
      bool ok = true;
      for (int i = 0; i < 41; i++)
        if (!W[image(positive[i])]) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      for (int i : Cube::path)
        if (!cube[image(i)]) {
          ok = false;
          break;
        }
      if (ok)
        return true;
    } while (next_permutation(perm.begin(), perm.end()));
  } while (next_permutation(ord.begin(), ord.end()));
  return false;
}
int sizeE;
void accept() {
  witnesses[sizeE]++;
  assert(sizeE == 5);
  assert(isomorphic());
}
} // namespace Reference

namespace Cube {
void mark(int w, int v) {
  for (int h : line[w]) {
    assert(blocked[h] != v);
    blocked[h] = v;
  }
}
void dfs(int k) {
  nodes++;
  if (k == 216) {
    hits++;
    Reference::accept();
    return;
  }
  int n = 7, b[6];
  for (int h = 0; h < 864; h++)
    if (!blocked[h]) {
      int p[6], m = 0;
      for (int w : linelist[h]) {
        auto &u = line[w];
        if (!(blocked[u[0]] | blocked[u[1]] | blocked[u[2]] | blocked[u[3]]))
          p[m++] = w;
      }
      if (!m)
        return;
      if (m < n) {
        copy(p, p + m, b);
        n = m;
        if (n == 1)
          break;
      }
    }
  for (int j = 0; j < n; j++) {
    int w = path[k] = b[j];
    mark(w, 1);
    dfs(k + 1);
    mark(w, 0);
  }
}
void go(int *rows, int k) {
  for (int i = 0; i < k; i++) {
    path[i] = rows[i];
    mark(rows[i], 1);
  }
  dfs(k);
  for (int i = 0; i < k; i++)
    mark(rows[i], 0);
}
} // namespace Cube

namespace Profile {

using Square = array<Perm, 6>;
Square B;
int col[6];
set<Square> previous;
vector<Square> mainClasses;
long long reduced;
void saveLatin() {
  reduced++;
  if (previous.count(B))
    return;
  mainClasses.push_back(B);
  for (int r : id)
    for (int c : id) {
      Perm sig = id;
      do {
        if (sig[B[r][c]] != 0)
          continue;
        Square M;
        for (int i : id)
          for (int j : id)
            M[sig[B[i][c]]][sig[B[r][j]]] = sig[B[i][j]];
        previous.insert(M);
      } while (next_permutation(sig.begin(), sig.end()));
    }
}
void latin(int i, int j, int open) {
  if (i == 6) {
    saveLatin();
    return;
  }
  if (j == 6) {
    latin(i + 1, 1, 63 ^ (1 << ((i + 1) % 6)));
    return;
  }
  for (int v = open & ~col[j]; v; v &= v - 1) {
    int b = v & -v;
    B[i][j] = __builtin_ctz(v);
    col[j] ^= b;
    latin(i, j + 1, open ^ b);
    col[j] ^= b;
  }
}
void classes() {
  for (int j : id) {
    B[0][j] = B[j][0] = j;
    col[j] = 1 << j;
  }
  latin(1, 1, 61);
  assert(reduced == 9408 && previous.size() == 9408 &&
         mainClasses.size() == 22);
}
int support(Perm p) {
  int r = 0;
  for (int i : id)
    r |= 1 << p[i];
  return r;
}
bool isLatin(const Square &L) {
  for (int i : id) {
    Perm a;
    for (int j : id)
      a[j] = L[j][i];
    if (support(L[i]) != 63 || support(a) != 63)
      return false;
  }
  return true;
}

int encode(const Perm &p) {
  int x = 0;
  for (int i : p)
    x = 6 * x + i;
  return x;
}
Perm grp[720];
int gid[46656], cheap[720], dist[720];
using Templ::Slate;
vector<Slate> pool[720][5];
V perms[5], by[5][64];
constexpr int maxr = 3, limit = 5;
void prepare() {
  Templ::setup(maxr);
  Cube::setup();
  classes();
  int idx = 0;
  Perm p = id;
  do {
    grp[idx] = p;
    gid[encode(p)] = idx;
    for (int i : id)
      dist[idx] += p[i] != i;
    cheap[idx] = 10;
    idx++;
  } while (next_permutation(p.begin(), p.end()));
  for (int r = 0; r <= maxr; r++)
    for (auto &t : Templ::tab[r]) {
      int h = gid[encode(t.C)];
      pool[h][r].push_back(t);
      cheap[h] = min(cheap[h], r);
    }
  for (int i = 0; i < 720; i++)
    if (cheap[i] <= maxr) {
      int u = cheap[i];
      perms[u].push_back(i);
      int support = 0;
      for (int x : id)
        if (grp[i][x] != x)
          support |= 1 << x;
      for (int a = support;; a = (a - 1) & support) {
        by[u][a].push_back(i);
        if (!a)
          break;
      }
    }
  for (int i = 0; i <= maxr; i++)
    cout << "min " << i << " count " << perms[i].size() << endl;
}
LL profiles[13], rchosen[13], joins[7], partials[13], partialSize[7], completed;
LL pairs, allowed, rows[7], calls[7], potential;
L A, C, T, invT;
int G[6], order[6], sizes[6], cap[6], bad[6], places, allCost;
int W[48], E[8];
int image[6][216], stamp[6][216];
void lift(int q, int w) {
  if (stamp[q][w] == pairs)
    return;
  stamp[q][w] = int(pairs);
  image[q][w] = w / 36 * 36 + A[q][w / 6 % 6] * 6 + T[q][w % 6];
}

inline int proj(int q, int v) {
  lift(q, v);
  return image[q][v];
}
struct BitSet {
  U u[4] = {};
  bool contains(int v) const { return u[v / 64] >> (v % 64) & 1; }
  void set(int v) { u[v / 64] |= 1ULL << (v % 64); }
  BitSet operator|(const BitSet &b) const {
    BitSet a;
    for (int i = 0; i < 4; i++)
      a.u[i] = u[i] | b.u[i];
    return a;
  }
  bool covers(const BitSet &b) const {
    return !((~u[0] & b.u[0]) | (~u[1] & b.u[1]) | (~u[2] & b.u[2]) |
             (~u[3] & b.u[3]));
  }
};
BitSet later[7];
const Slate *chos[6];
int d, totalr;
void found() {
  partials[d]++;
  partialSize[totalr]++;
  int ne = 0, nw = 0;
  for (int q : id) {
    auto &p = *chos[q];
    for (int j = 0; j < p.r; j++)
      E[ne++] = 216 * q + proj(q, p.neg[j]);
    for (int j = 0; j < 6 + p.r; j++)
      W[nw++] = 216 * q + proj(q, p.pos[j]);
  }
  assert(nw == 36 + totalr && ne == totalr);
  // Sanity checks directly on the signed words.
  int edge[4][4][36] = {}, line[864] = {};
  for (int k = 0; k < nw + ne; k++) {
    int word = k < nw ? W[k] : E[k - nw], sgn = k < nw ? 1 : -1, den = 1;
    for (int i = 0; i < 4; i++) {
      for (int j = 0, m = 1; j < i; j++, m *= 6)
        edge[i][j][6 * (word / den % 6) + word / m % 6] += sgn;
      int u = Cube::line[word][i];
      assert(line[u] == (sgn == 1 ? 0 : 1));
      line[u] += sgn;
      den *= 6;
    }
  }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < i; j++)
      for (int z : edge[i][j])
        assert(z == 1);
  Reference::sizeE = ne;
  Reference::negative = E;
  Reference::positive = W;
  LL before = Cube::hits;
  Cube::go(W, nw);
  if (Cube::hits > before)
    completed++;
}
void join(int j, const BitSet &pos, const BitSet &neg) {
  joins[j]++;
  if (j == 6) {
    assert(pos.covers(neg));
    found();
    return;
  }
  int q = order[j];
  for (auto &t : pool[G[q]][sizes[q]]) {
    BitSet u = pos, v = neg;
    bool ok = true;
    for (int i = 0; i < t.r; i++) {
      int w = proj(q, t.neg[i]);
      if (v.contains(w)) {
        ok = false;
        break;
      }
      v.set(w);
    }
    if (!ok)
      continue;
    for (int i = 0; i < 6 + t.r; i++) {
      int w = proj(q, t.pos[i]);
      if (pos.contains(w)) {
        ok = false;
        break;
      }
      u.set(w);
    }
    if (!ok || !(u | later[j + 1]).covers(v))
      continue;
    chos[q] = &t;
    join(j + 1, u, v);
  }
}
void check(int sum) {
  totalr = sum;
  rchosen[d]++;

  int k = 0;
  for (int q : id) {
    int w = k++;
    while (w && pool[G[order[w - 1]]][sizes[order[w - 1]]].size() >
                    pool[G[q]][sizes[q]].size()) {
      order[w] = order[w - 1];
      w--;
    }
    order[w] = q;
  }
  later[6] = BitSet();
  for (int j = 5; j >= 0; j--) {
    int q = order[j];
    later[j] = later[j + 1];
    for (auto &t : pool[G[q]][sizes[q]])
      for (int k = 0; k < t.r + 6; k++)
        later[j].set(proj(q, t.pos[k]));
  }
  join(0, BitSet(), BitSet());
}
void select(int q, int sum) {
  if (sum == limit || q == 6) {
    check(sum);
    return;
  }
  int prev = sizes[q], h = G[q];
  select(q + 1, sum);
  for (int j = prev + 1; j <= maxr && j + sum - prev <= limit; j++)
    if (!pool[h][j].empty()) {
      sizes[q] = j;
      select(q + 1, sum + j - prev);
    }
  sizes[q] = prev;
}
void last(int q, int extra) {
  potential++;
  int used = 0;
  Perm g = {};
  for (int x : id) {
    int a = cap[x];
    assert(__builtin_popcount(a) == 1);
    if (used & a)
      return;
    used |= a;
    int z = __builtin_ctz(a);
    C[q][x] = z;
    g[x] = invT[q][z];
  }
  int h = gid[encode(g)];
  if (cheap[h] != extra)
    return;
  assert(isLatin(C));
  G[q] = h;
  d = 0;
  for (int i : id) {
    d += dist[G[i]];
    sizes[i] = cheap[G[i]];
  }
  assert(d <= 2 * allCost);
  profiles[d]++;
  select(0, allCost);
}
int cost[6];
void fill(int j) {
  calls[j]++;
  int q = bad[j], u = cost[j];
  if (j == places - 1) {
    last(q, u);
    return;
  }
  int blocked = 0;
  for (int x : id)
    if (!((cap[x] >> T[q][x]) & 1))
      blocked |= 1 << x;
  for (int h : by[u][blocked]) {
    Perm p = grp[h];
    bool ok = true;
    for (int x : id) {
      int v = T[q][p[x]];
      if (!(cap[x] >> v & 1)) {
        ok = false;
        break;
      }
      C[q][x] = v;
    }
    if (!ok)
      continue;
    G[q] = h;
    for (int x : id)
      cap[x] ^= 1 << C[q][x];
    fill(j + 1);
    for (int x : id)
      cap[x] ^= 1 << C[q][x];
  }
  G[q] = 0;
  C[q] = T[q];
}
void choose(int i, int sum) {
  if (i == places) {
    allCost = sum;
    int best = 0;
    for (int j = 1; j < i; j++)
      if (cost[j] > cost[best])
        best = j;
    swap(cost[i - 1], cost[best]);
    swap(bad[i - 1], bad[best]);
    fill(0);
    swap(cost[i - 1], cost[best]);
    swap(bad[i - 1], bad[best]);
    return;
  }
  for (int w = 1; w <= maxr && sum + w + places - i - 1 <= limit; w++) {
    cost[i] = w;
    choose(i + 1, sum + w);
  }
}
void process() {
  pairs++;
  int delta = 36;
  for (int j : id) {
    int seen = 0;
    for (int q : id) {
      int v = T[q][j] = B[q][A[q][j]];
      invT[q][v] = j;
      seen |= 1 << v;
    }
    delta -= __builtin_popcount(seen);
  }
  if (delta > 2 * limit)
    return;
  allowed++;
  assert(delta > 0);
  C = T;
  for (int er = 1; er < 64; er++) {
    int m = __builtin_popcount(er);
    if (m > limit || m * 6 < delta)
      continue;
    for (int x : id)
      cap[x] = 63;
    bool ok = true;
    for (int a = 63 ^ er; a && ok; a &= a - 1) {
      int q = __builtin_ctz(a);
      for (int j : id) {
        int v = 1 << T[q][j];
        if (!(cap[j] & v)) {
          ok = false;
          break;
        }
        cap[j] ^= v;
      }
    }
    if (!ok)
      continue;
    rows[m]++;
    places = 0;
    for (int q : id) {
      G[q] = 0;
      if (er >> q & 1)
        bad[places++] = q;
    }
    C = T;
    choose(0, 0);
  }
}
void stats() {
  cout << "pairs " << pairs << " allowed " << allowed << " force " << potential
       << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
  cout << "rows";
  for (LL a : rows)
    cout << " " << a;
  cout << endl;
  cout << "calls";
  for (LL a : calls)
    cout << " " << a;
  cout << endl;
  cout << "prof";
  for (LL a : profiles)
    cout << " " << a;
  cout << endl;
  cout << "cost";
  for (LL a : rchosen)
    cout << " " << a;
  cout << endl;
  cout << "join";
  for (LL a : joins)
    cout << " " << a;
  cout << endl;
  cout << "sign";
  for (LL a : partials)
    cout << " " << a;
  cout << endl;
  cout << "size";
  for (LL a : partialSize)
    cout << " " << a;
  cout << " cube " << Cube::nodes << " found " << Cube::hits << endl;
}
void run() {
  for (int i = 0; i < 22; i++) {
    B = mainClasses[i];
    for (auto &a : previous) {
      Perm p = id;
      do {
        for (int q : id)
          A[q] = a[p[q]];
        process();
      } while (next_permutation(p.begin() + 1, p.end()));
    }
    cout << "block " << i << " ";
    stats();
  }
}
} // namespace Profile
int main(int argc, char **argv) {
  using namespace Profile;
  assert(argc == 2);
  prepare();
  Reference::load(argv[1]);
  run();
  cout << "extendible " << completed << " full";
  for (auto t : Reference::witnesses)
    cout << " " << t;
  cout << endl;
  assert(pairs == 24837120 && allowed == 2415415);
  assert(partialSize[1] == 784 && partialSize[2] == 0 &&
         partialSize[3] == 30868);
  assert(partialSize[4] == 95976 && partialSize[5] == 264800);
  assert(completed == 36 && Reference::witnesses[5] == 144);
  cout << "Every slice at distance at most five has the indicated type."
       << endl;
}
