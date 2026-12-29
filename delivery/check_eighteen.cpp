#ifdef NDEBUG
#error Enable assertions
#endif
#define CENSUS6_LIBRARY
#include "census6.cpp"
using namespace Census;
namespace Plex {
// A 3-plex of a Latin square contains three cells per row, column and symbol.
U counts[12];
vector<U> plist[12];
void fillit(int h, int i = 0, U y = 0, U z = 0, U w = 0) {
  if (i == 6) {
    assert(y == 0333333 && z == 0333333);
    plist[h].push_back(w);
    counts[h]++;
    return;
  }
  auto &s = reps[h];
  constexpr U one = 0111111, all = 0444444;
  for (int m = 0; m < 64; m++)
    if (__builtin_popcount(m) == 3) {
      U a = y, b = z;
      for (int j : J)
        if (m >> j & 1) {
          a += U(1) << (3 * j);
          b += U(1) << (3 * s[i][j]);
        }
      if ((a | b) & all)
        continue;
      if (i >= 3 && ((((a + (6 - i) * one) & all) != all) ||
                     (((b + (6 - i) * one) & all) != all)))
        continue;
      fillit(h, i + 1, a, b, w | (U(m) << (6 * i)));
    }
}
using W = array<int, 4>;

constexpr int N = 1792, B = 28;
int mask[20], rid[64], permute[720][20];
using Y = unsigned char;
struct Match {
  int allowed;
  int size;
  int index;
};
struct Adj {
  int valid;
  Match match[20][20];
  vector<unsigned short> states;
};
struct Type {
  int n, words;
  Y in[N][18];
  U members[18][20][B];
  Adj adj[18][6];
  void build(int t) {
    n = counts[t];
    words = (n + 63) / 64;
    assert(n <= N);
    if (!n)
      return;
    for (int k = 0; k < n; k++) {
      int x[18] = {};
      for (int i : J)
        for (int j : J)
          if (plist[t][k] >> (6 * i + j) & 1) {
            T p{i, j, reps[t][i][j]};
            for (int d : I)
              x[d * 6 + p[d]] |= 1 << p[(d + 1) % 3];
          }
      for (int l = 0; l < 18; l++) {
        assert(__builtin_popcount(x[l]) == 3);
        int a = rid[x[l]];
        in[k][l] = a;
        members[l][a][k / 64] |= U(1) << (k % 64);
      }
    }
    int best = 400, worst = 0, mx = 0;
    LL total = 0;
    for (int l = 0; l < 18; l++)
      for (int j : J)
        if (j != l % 6) {
          Adj &a = adj[l][j];
          int h = l / 6 * 6 + j;
          vector<int> use[20][20];
          for (int k = 0; k < n; k++)
            use[in[k][l]][in[k][h]].push_back(k);
          a.valid = 0;
          for (int u = 0; u < 20; u++) {
            int ok = 0;
            for (int v = 0; v < 20; v++)
              if (!use[u][v].empty())
                ok |= 1 << v;

            for (int v = 0; v < 20; v++) {
              auto &r = use[u][v];
              auto &m = a.match[u][v];
              m.allowed = ok;
              m.size = r.size();
              m.index = a.states.size();
              for (int k : r)
                a.states.push_back(k);
              a.valid += !r.empty();
              mx = max(mx, m.size);
            }
          }
          best = min(best, a.valid);
          worst = max(worst, a.valid);
          total += a.valid;
        }
    cout << t << " states " << n << " fraction " << best << " " << worst << " "
         << total / 90. << " max " << mx << endl;
  }
} typ[12];
void init() {
  prep();
  classes();
  int n = 0;
  for (int i = 0; i < 64; i++)
    if (__builtin_popcount(i) == 3) {
      mask[n] = i;
      rid[i] = n++;
    }
  for (int i = 0; i < 720; i++)
    for (int j = 0; j < 20; j++) {
      int z = 0;
      for (int h : J)
        if (mask[j] >> h & 1)
          z |= 1 << perm[i][h];
      permute[i][j] = rid[z];
    }
  for (int i = 0; i < 12; i++) {
    fillit(i);
    typ[i].build(i);
  }
}

struct Link {
  P rel;
  int port, code; // rel sends our local bit index to the peer's index
};
struct Surface {
  Type *a;
  Par trans;
  int slot[4];
  Link link[24];
  int index[216];
  int location(int c) { return trans.f[slot[c]][0]; }
  void set(int c, int val, const Sq &s) {
    Par g;
    auto &h = norm(s, g);
    a = &typ[h.orbit];
    trans = compose(h.rev, g);
    assert(trans.act(s) == reps[h.orbit]);
    for (int j : I)
      slot[(c + 1 + trans.p[j]) % 4] = j;
    for (int d = 0; d < 4; d++)
      if (d != c)
        for (int b : J) {
          Link &x = link[6 * d + b];
          x.port = 6 * slot[d] + trans.f[slot[d]][b];
          x.rel.fill(-1);
        }
  }
  T coord(int c, W u) const {
    T r;
    for (int i = 0; i < 4; i++)
      if (i != c)
        r[slot[i]] = trans.f[slot[i]][u[i]];
    return r;
  }
} site[24];
W point[216];
using R = array<int, 18>;
int primary, secondary;
R others;
bool alternative = false;
bool build(const char *buf) {
  int checkCube[4][216] = {};
  Sq sq[24];
  for (int i = 0; i < 216; i++) {
    W p{i / 36, i / 6 % 6, i % 6, buf[i] - '0'};
    assert(unsigned(p[3]) < 6);
    point[i] = p;
    for (int j = 0; j < 4; j++) {
      int key = 0;
      for (int k = 0; k < 4; k++)
        if (k != j)
          key = key * 6 + p[k];
      assert(++checkCube[j][key] == 1);
    }
    for (int d = 0; d < 4; d++)
      sq[6 * d + p[d]][p[(d + 1) % 4]][p[(d + 2) % 4]] = p[(d + 3) % 4];
  }
  for (int i = 0; i < 24; i++) {
    site[i].set(i / 6, i % 6, sq[i]);
    if (!site[i].a->n)
      return false;
  }
  for (int i = 0; i < 216; i++) {
    W p = point[i];
    T q[4];
    W id;
    for (int d = 0; d < 4; d++) {
      id[d] = 6 * d + p[d];
      auto &a = site[id[d]];
      q[d] = a.coord(d, p);
      a.index[i] = q[d][0] * 6 + q[d][1];
    }
    for (int d = 0; d < 4; d++)
      for (int e = 0; e < 4; e++)
        if (e != d) {
          auto &x = site[id[d]], &y = site[id[e]];
          Link &l = x.link[id[e]];
          int a = q[d][(x.slot[e] + 1) % 3], b = q[e][(y.slot[d] + 1) % 3];
          assert(l.rel[a] == -1);
          l.rel[a] = b;
        }
  }
  for (int i = 0; i < 24; i++)
    for (int j = 0; j < 24; j++)
      if (i / 6 != j / 6) {
        Link &l = site[i].link[j];
        for (int x : l.rel)
          assert(unsigned(x) < 6);
        l.code = look(l.rel);
      }
  // Every pair of parallel surfaces is a valid root. This score only affects
  // order.
  int deny = -1;
  for (int trial = 0; trial <= (int)alternative; trial++) {
    double best = 1.e60;
    for (int i = 0; i < 24; i++)
      for (int j = i + 1; j < (i / 6 + 1) * 6; j++) {
        if (i / 6 == deny)
          continue;
        double cost = double(site[i].a->n) * site[j].a->n;
        for (int r = 0; r < 24; r++)
          if (r / 6 != i / 6) {
            auto &v = site[r];
            int l = v.link[i].port, h = v.link[j].port;
            assert(l / 6 == h / 6 && l != h);
            cost *= v.a->adj[l][h % 6].valid / 400.;
          }
        if (cost < best) {
          best = cost;
          primary = i;
          secondary = j;
        }
      }
    deny = primary / 6;
  }
  if (site[primary].a->n > site[secondary].a->n)
    swap(primary, secondary);
  int q = 0;
  for (int i = 0; i < 24; i++)
    if (i / 6 != primary / 6)
      others[q++] = i;
  assert(q == 18);
  return true;
}
LL tested, solids, pairs, tries, solved, steps[19];
LL perCube;
ofstream out;
int cubeid;
struct Color {
  unsigned char allow[90], amount[18][3];
};
struct Packing {
  T faces[90];
  int n[108], line[108][3], root, degree[90], nb[90][6], size;
  LL visits = 0;
  void point(int x, int y, int z) {
    int i = size++;
    faces[i] = T{x, 6 + y, 12 + z};
    for (int k : {6 * x + y, 36 + 6 * x + z, 72 + 6 * y + z}) {
      assert(n[k] < 3);
      line[k][n[k]++] = i;
    }
  }
  // A vertex gets one of three colors. Each of its three faces admits at most
  // five points of that color.
  bool commit(Color &c, int i, int flag) {
    if (!(c.allow[i] & flag))
      return false;
    if (c.allow[i] == flag)
      return true;
    c.allow[i] = flag;
    int q[90], sz = 1;
    q[0] = i;
    for (int r = 0; r < sz; r++) {
      int a = q[r], f = c.allow[a], b = __builtin_ctz(f);
      for (int plane : faces[a])
        if (++c.amount[plane][b] > 5)
          return false;
      for (int j = 0; j < degree[a]; j++) {
        int v = nb[a][j];
        if (!(c.allow[v] & f))
          continue;
        int h = c.allow[v] ^ f;
        if (!h)
          return false;
        c.allow[v] = h;
        if (!(h & (h - 1)))
          q[sz++] = v;
      }
    }
    return true;
  }
  bool dfs(const Color &c) {
    visits++;
    int a = -1;
    for (int i = 0; i < 90; i++) {
      int w = c.allow[i];
      if (w & (w - 1)) {
        a = i;
        if (w < 7)
          break;
      }
    }
    if (a < 0) {
      for (auto &v : c.amount)
        for (unsigned char h : v)
          assert(h == 5);
      return true;
    }
    for (int u = c.allow[a]; u; u &= u - 1) {
      Color d = c;
      if (commit(d, a, u & -u) && dfs(d))
        return true;
    }
    return false;
  }
  bool test(int direction, int value, int side, const char bits[217]) {
    fill_n(n, 108, 0);
    fill_n(degree, 90, 0);
    size = 0;
    for (int i = 0; i < 216; i++)
      if (bits[i] == '0' + side && Plex::point[i][direction] != value) {
        const auto &w = Plex::point[i];
        assert(size < 90);
        point(w[(direction + 1) % 4], w[(direction + 2) % 4],
              w[(direction + 3) % 4]);
      }
    assert(size == 90);
    for (int k = 0; k < 108; k++) {
      assert(n[k] >= 2);
      for (int j = 0; j < n[k]; j++) {
        int a = line[k][j];
        for (int r = 0; r < n[k]; r++)
          if (j != r)
            nb[a][degree[a]++] = line[k][r];
      }
    }
    Color c{};
    fill_n(c.allow, 90, 7);
    root = 0;
    while (root < 108 && n[root] != 3)
      root++;
    assert(root < 108);
    assert(n[root] == 3);
    for (int h : I)
      if (!commit(c, line[root][h], 1 << h))
        return false;
    return dfs(c);
  }
} check;
LL checks, passes;
map<int, int> byClass;
set<pair<int, string>> distinct;

void save(const array<int, 24> &chosen) {
  int freq[24][24] = {};
  char bits[217];
  int n = 0;
  for (int i = 0; i < 216; i++) {
    W p = point[i];
    int prev = -1;
    for (int h = 0; h < 4; h++) {
      int j = 6 * h + p[h];
      if (chosen[j] < 0)
        continue;
      auto &v = site[j];
      int type = v.a - typ;
      int flag = plist[type][chosen[j]] >> v.index[i] & 1;
      if (prev >= 0)
        assert(prev == flag);
      prev = flag;
    }
    assert(prev >= 0);
    bits[i] = '0' + prev;
    if (prev) {
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < a; b++)
          freq[6 * a + p[a]][6 * b + p[b]]++;
      n++;
    }
  }
  for (int i = 0; i < 24; i++)
    for (int j = 0; j < i / 6 * 6; j++)
      assert(freq[i][j] == 3);
  assert(n == 108);
  bits[216] = 0;
  solved++;
  perCube++;
  if (bits[0] == '1')
    for (int i = 0; i < 216; i++)
      bits[i] ^= 1;
  assert(distinct.emplace(cubeid, string(bits)).second);
  byClass[cubeid]++;
  for (int d = 0; d < 4; d++)
    for (int x : J)
      for (int side = 0; side < 2; side++) {
        checks++;
        if (check.test(d, x, side, bits))
          passes++;
      }
}
// For each perpendicular surface, precompute feasible pairs of intersection
// lines.
struct Group {
  Surface *s;
  Adj *adj;
  int pl, sl, pr, sr;
  U permitted[20][B];
  int id;
  void init(int u, int v, int r) {
    id = r;
    s = &site[r];
    int x = s->link[u].port, y = s->link[v].port;
    auto &p = site[u].link[r], &q = site[v].link[r];
    pl = p.port;
    sl = q.port;
    pr = p.code;
    sr = q.code;
    adj = &s->a->adj[x][y % 6];
    auto &b = *site[v].a;
    for (int a = 0; a < 20; a++) {
      U *w = permitted[a];
      fill_n(w, b.words, 0);
      int mask = adj->match[permute[pr][a]][0].allowed;
      for (int k = 0; k < 20; k++)
        if (mask >> permute[sr][k] & 1) {
          auto &row = b.members[sl][k];
          for (int m = 0; m < b.words; m++)
            w[m] |= row[m];
        }
    }
  }
  int first[N], second[N];
  void prepare() {
    auto &x = *site[primary].a, &y = *site[secondary].a;
    for (int k = 0; k < x.n; k++)
      first[k] = x.in[k][pl];
    for (int k = 0; k < y.n; k++)
      second[k] = permute[sr][y.in[k][sl]];
  }
} group[18];
using Domain = array<unsigned, 18>;
const unsigned short *choices[18];
array<int, 24> chosen;
unsigned neighbors[18];
// Glue the eighteen remaining perpendicular surfaces by equality on every
// common line.
void dfs(int depth, unsigned rem, const Domain &domain, int r) {
  steps[depth]++;
  if (!rem) {
    save(chosen);
    return;
  }
  int u = group[r].id;
  auto &f = site[u];
  rem ^= 1u << r;
  unsigned test = rem & neighbors[r];
  for (int m = domain[r]; m; m &= m - 1) {
    int a = choices[r][__builtin_ctz(m)];
    const auto &z = f.a->in[a];
    int next = -1, mn = 50;
    bool ok = true;
    Domain q = domain;
    for (int t = test; t; t &= t - 1) {
      int k = __builtin_ctz(t), v = group[k].id;
      Link &p = f.link[v];
      int y = permute[p.code][z[p.port]];
      auto &g = site[v];
      int h = g.link[u].port;
      unsigned allow = 0;
      for (int m = domain[k]; m; m &= m - 1) {
        int j = __builtin_ctz(m);
        if (g.a->in[choices[k][j]][h] == y)
          allow |= 1u << j;
      }
      if (!allow) {
        ok = false;
        break;
      }
      q[k] = allow;
      int s = __builtin_popcount(allow);
      if (s < mn)
        next = k, mn = s;
    }
    if (!ok)
      continue;
    for (int t = rem ^ test; t; t &= t - 1) {
      int j = __builtin_ctz(t);
      int s = __builtin_popcount(q[j]);
      if (s < mn)
        next = j, mn = s;
    }
    chosen[u] = a;
    dfs(depth + 1, rem, q, next);
  }
}
void match(int a, int b) {
  pairs++;
  chosen[primary] = a;
  chosen[secondary] = b;
  Domain q;
  int mn = 999, r = -1;
  for (int i = 0; i < 18; i++) {
    auto &g = group[i];
    auto &h = g.adj->match[permute[g.pr][g.first[a]]][g.second[b]];
    assert(h.size && h.size < 32);
    choices[i] = g.adj->states.data() + h.index;
    q[i] = (1u << h.size) - 1;
    if (h.size < mn)
      mn = h.size, r = i;
  }
  dfs(0, (1 << 18) - 1, q, r);
}
void test() {
  chosen.fill(-1);
  for (int i = 0; i < 18; i++) {
    auto &g = group[i];
    g.init(primary, secondary, others[i]);
    g.prepare();
    neighbors[i] = ((1 << 18) - 1) ^ (63 << (6 * (i / 6)));
  }
  int order[18];
  for (int i = 0; i < 18; i++)
    order[i] = i;
  sort(order, order + 18,
       [](int i, int j) { return group[i].adj->valid < group[j].adj->valid; });
  auto &x = *site[primary].a, &y = *site[secondary].a;
  for (int a = 0; a < x.n; a++) {
    // Fix the side of one point to identify complementary halves.
    if (plist[site[primary].a - typ][a] & 1)
      continue;
    tries++;
    U valid[B];
    int words = y.words;
    auto &f = group[order[0]];
    copy(f.permitted[f.first[a]], f.permitted[f.first[a]] + words, valid);
    int t = 1;
    for (; t < 18; t++) {
      auto &g = group[order[t]];
      auto &w = g.permitted[g.first[a]];
      U yes = 0;
      for (int i = 0; i < words; i++)
        yes |= valid[i] &= w[i];
      if (!yes)
        break;
    }
    if (t == 18)
      for (int i = 0; i < words; i++)
        for (U z = valid[i]; z; z &= z - 1)
          match(a, i * 64 + __builtin_ctzll(z));
  }
}
LL withSol, maxSol;
void report() {
  cout << "prefix " << tested << " viable " << solids << " first " << tries
       << " pairs " << pairs << " hits " << solved << " cubes " << withSol
       << " max " << maxSol << " nodes";
  for (auto v : steps)
    cout << " " << v;
  cout << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
void run(string path, string dest, int method) {
  init();
  ifstream f(path, ios::binary);
  assert(f);
  out.open(dest);
  assert(out);
  alternative = method != 0;
  char buf[216];
  tested = 0;
  while (f.read(buf, 216)) {
    cubeid = tested++;
    if (build(buf)) {
      solids++;
      perCube = 0;
      test();
      if (perCube) {
        withSol++;
        maxSol = max(maxSol, perCube);
      }
    }
    if (!(tested % 20000))
      report();
  }
  assert(f.eof() && f.gcount() == 0);
  for (const auto &x : distinct)
    out << x.first << " " << x.second << "\n";
  out.close();
  assert(out);
  report();
  for (const auto &x : byClass)
    cout << "class " << x.first << " splits " << x.second << endl;
  cout << "tests " << checks << " accepted " << passes << " nodes "
       << check.visits << endl;
  assert(tested == 264248 && solids == 95629 && solved == 44 && withSol == 5 &&
         distinct.size() == 44 && checks == 2112 && passes == 0);
}
} // namespace Plex
int main(int argc, char **argv) {
  assert(argc == 4);
  Plex::run(argv[1], argv[2], atoi(argv[3]));
}
