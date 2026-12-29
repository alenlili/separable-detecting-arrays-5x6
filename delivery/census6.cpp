// Compile with assertions enabled. See the accompanying proof for the
// checkpoints.
#ifdef NDEBUG
#error Enable assertions for this exhaustive verification.
#endif
#ifdef NDEBUG
#error Keep checks
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
namespace Census {
using U = uint64_t;
using LL = long long;
using P = array<int, 6>;
using Sq = array<P, 6>;
using T = array<int, 3>;
constexpr T I{0, 1, 2};
constexpr P J{0, 1, 2, 3, 4, 5};
int pid[6][6][6][6][6][6];
P perm[720], inv[720];
int look(P p) { return pid[p[0]][p[1]][p[2]][p[3]][p[4]][p[5]]; }
U masks[720];
bool apart[720][720];
void prep() {
  P p = J;
  int n = 0;
  do {
    pid[p[0]][p[1]][p[2]][p[3]][p[4]][p[5]] = n;
    for (int x : J) {
      inv[n][p[x]] = x;
      masks[n] |= 1ULL << (6 * x + p[x]);
    }
    perm[n++] = p;
  } while (next_permutation(p.begin(), p.end()));
  assert(n == 720);
  for (int a = 0; a < n; a++)
    for (int b = 0; b < n; b++)
      apart[a][b] = !(masks[a] & masks[b]);
}
struct Par {
  T p;
  P f[3];
  Sq act(Sq v) const {
    Sq w;
    for (int i : J)
      for (int j : J) {
        T t{i, j, v[i][j]};
        w[f[0][t[p[0]]]][f[1][t[p[1]]]] = f[2][t[p[2]]];
      }
    return w;
  }
};
vector<Sq> reps;
vector<vector<Par>> aut;
map<P, int> indexClass;
U code(P p) {
  U v = 0;
  for (int i = 1; i < 6; i++)
    v = v * 128 + p[i] % 120;
  return v;
}
struct Record {
  int orbit;
  Par rev;
};
unordered_map<U, Record> classesByCode;
Par inverse(const Par &x) {
  Par z;
  for (int i : I) {
    int t = x.p[i];
    z.p[t] = i;
    z.f[t] = inv[look(x.f[i])];
  }
  return z;
}
Par compose(const Par &x, const Par &y) {
  Par z;
  for (int i : I) {
    int t = x.p[i];
    z.p[i] = y.p[t];
    for (int j : J)
      z.f[i][j] = x.f[i][y.f[t][j]];
  }
  return z;
}
P pack(const Sq &v) {
  P a;
  for (int i : J)
    a[i] = look(v[i]);
  return a;
}
Sq unpack(P a) {
  Sq v;
  for (int i : J)
    v[i] = perm[a[i]];
  return v;
}
void registerClass(Sq a) {
  int m = reps.size();
  reps.push_back(a);
  aut.emplace_back();
  Par x;
  x.p = I;
  do {
    x.f[0] = x.f[1] = x.f[2] = J;
    Sq w = x.act(a);
    for (int i : J)
      for (int j : J)
        for (auto &pi : perm) {
          if (pi[w[i][j]])
            continue;
          x.f[2] = pi;
          for (int t : J)
            x.f[0][t] = pi[w[t][j]], x.f[1][t] = pi[w[i][t]];
          Sq z = x.act(a);
          P k = pack(z);
          if (z == a)
            aut[m].push_back(x);
          if (!indexClass.emplace(k, m).second)
            assert(indexClass.at(k) == m);
          else {
            Par r = inverse(x);
            assert(r.act(z) == a);
            assert(classesByCode.emplace(code(k), Record{m, r}).second);
          }
        }
  } while (next_permutation(x.p.begin(), x.p.end()));
}
int reduced;
void reduce(int i, U busy, Sq &a) {
  if (i == 6) {
    reduced++;
    if (!indexClass.count(pack(a)))
      registerClass(a);
    return;
  }
  for (int j = i * 120; j < (i + 1) * 120; j++)
    if (!(busy & masks[j])) {
      a[i] = perm[j];
      reduce(i + 1, busy | masks[j], a);
    }
}
void classes() {
  Sq a{};
  a[0] = J;
  reduce(1, masks[0], a);
  assert(reduced == 9408 && indexClass.size() == 9408 && reps.size() == 12);
}
const Record &norm(const Sq &v, Par &h) {
  h.p = I;
  h.f[1] = J;
  P &back = h.f[2];
  for (int i : J)
    back[v[0][i]] = i;
  Sq k;
  for (int i : J) {
    h.f[0][i] = back[v[i][0]];
    auto &r = k[h.f[0][i]];
    for (int j : J)
      r[j] = back[v[i][j]];
  }
  auto it = classesByCode.find(code(pack(k)));
  assert(it != classesByCode.end());
  return it->second;
}
int orbit(const Sq &v) {
  P back;
  for (int i : J)
    back[v[0][i]] = i;
  Sq k;
  for (int i : J) {
    auto &r = k[back[v[i][0]]];
    for (int j : J)
      r[j] = back[v[i][j]];
  }
  return indexClass.at(pack(k));
}
struct Small {
  U lo = 0, hi = 0;
  Small operator&(Small v) const { return {lo & v.lo, hi & v.hi}; }
  int count() const {
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
  }
  void add(int i) {
    if (i < 64)
      lo |= 1ULL << i;
    else
      hi |= 1ULL << (i - 64);
  }
  explicit operator bool() const { return lo || hi; }
};
struct Pool {
  int n = 0;
  int words[128];
  Small yes[720];
  Small byhead[6], all;
  void build(int a, int b) {
    assert(apart[a][b]);
    n = 0;
    for (auto &v : yes)
      v = {};
    for (auto &v : byhead)
      v = {};
    all = {};
    for (int k = 0; k < 720; k++)
      if (apart[a][k] && apart[b][k]) {
        assert(n < 128);
        words[n] = k;
        all.add(n);
        byhead[perm[k][0]].add(n);
        for (int j = 0; j < 720; j++)
          if (apart[k][j])
            yes[j].add(n);
        n++;
      }
  }
};
Pool paired[6][720];
struct All {
  int q[6][6][6];
  void load(const Sq &v) {
    for (int i : J)
      for (int j : J) {
        int k = v[i][j];
        q[0][i][j] = q[1][j][i] = k;
        q[2][i][k] = q[3][k][i] = j;
        q[4][j][k] = q[5][k][j] = i;
      }
  }
  int type(T p) { return 2 * (2 - p[2]) + (p[0] > p[1]); }
};
struct Move {
  int type;
  P x, y, z;
  void init(Par a) {
    type = All{}.type(a.p);
    x = inv[look(a.f[0])];
    y = inv[look(a.f[1])];
    z = a.f[2];
  }
  bool less(const All &w, const Sq &v) const {
    auto &f = w.q[type];
    for (int i : J) {
      auto &r = f[x[i]];
      for (int j : J) {
        int u = z[r[y[j]]];
        if (u != v[i][j])
          return u < v[i][j];
      }
    }
    return false;
  }
};

int priority[12];
ofstream result;
using Stack = array<Sq, 6>;
struct Check {
  Stack v[4];
  LL found = 0;
  int kind;
  vector<Move> moves;
  void start(int k) {
    kind = k;
    for (auto &a : aut[k]) {
      Move w;
      w.init(a);
      moves.push_back(w);
    }
  }
  bool test_one(const Stack &u, int s, const Par &to) {
    // The selected face goes to the fixed A. The other five are ordered by
    // entry (0,0).
    Sq standardized[6];

    All t[6];
    for (int i : J) {
      standardized[i] = to.act(u[i]);
      t[i].load(standardized[i]);
    }
    assert(standardized[s] == v[0][0]);
    for (auto &m : moves) {
      int ord[6];
      for (int i : J) {
        int f = m.z[t[i].q[m.type][m.x[0]][m.y[0]]];
        ord[f] = i;
      }
      assert(ord[0] == s);
      for (int q = 1; q < 6; q++) {
        auto &x = t[ord[q]].q[m.type];
        auto &y = v[0][q];
        bool done = false;
        for (int i : J) {
          auto &r = x[m.x[i]];
          for (int j : J) {
            int k = m.z[r[m.y[j]]];
            if (k < y[i][j])
              return false;
            if (k > y[i][j]) {
              done = true;
              break;
            }
          }
          if (done)
            break;
        }
        if (done)
          break;
      }
    }
    return true;
  }
  bool canonical() {
    auto &w = v[0];
    Par trans[4][6];
    int cand[24], sz = 0;
    for (int i : J)
      for (int j : J)
        for (int k : J) {
          int z = w[i][j][k];
          v[1][j][i][k] = v[2][k][i][j] = z;
          v[3][z][i][j] = k;
        }
    for (int i = 0; i < 4; i++)
      for (int j : J) {
        auto &a = v[i][j];
        Par y;
        auto &entry = norm(a, y);
        if (priority[entry.orbit] < priority[kind])
          return false;
        if (entry.orbit != kind)
          continue;
        trans[i][j] = compose(entry.rev, y);
        cand[sz++] = 6 * i + j;
      }
    for (int k = 0; k < sz; k++) {
      int i = cand[k] / 6, j = cand[k] % 6;
      if (!test_one(v[i], j, trans[i][j]))
        return false;
    }
    found++;
    return true;
  }
  void write() {
    char buffer[216];
    int i = 0;
    for (auto &a : v[0])
      for (auto &r : a)
        for (int t : r)
          buffer[i++] = char('0' + t);
    result.write(buffer, 216);
    assert(result);
  }
};
struct Vec {
  array<unsigned char, 6> a;
};
struct Job {
  Sq A, B;
  P a, b;
  vector<Move> moves;
  Check filter;
  int id, limit;
  LL raw = 0, norm = 0, tests = 0, candidates = 0;
  LL tri = 0, duo = 0, pairs = 0, full = 0, kept = 0;
  LL f6 = 0;
  Pool *p[6];
  vector<Vec> completions[6];

  Vec cur;
  void choose(int kind, int cap) {
    id = kind;
    filter.start(id);
    A = reps[id];
    a = pack(A);
    limit = cap;
    for (auto &m : aut[id]) {
      Move z;
      z.init(m);
      moves.push_back(z);
    }
    if (cap)
      for (int i : J)
        for (int j = 0; j < 720; j++)
          if (apart[a[i]][j])
            paired[i][j].build(a[i], j);
  }
  void report() {
    cout << "class " << id << " aut " << moves.size() << " B " << raw
         << " norm " << norm << " tested " << tests << " C " << candidates
         << " D " << duo << " CD " << pairs << " full " << full << " kept "
         << kept << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  template <int d> void generate(array<Small, 6> free, vector<Vec> &v) {
    if (d == 5) {
      auto m = free[5];
      assert(m.count() == 1);
      cur.a[5] = m.lo ? __builtin_ctzll(m.lo) : 64 + __builtin_ctzll(m.hi);
      if (priority[id] >= 8) {
        Sq t;
        Par h;
        for (int i : J)
          t[i] = perm[p[i]->words[cur.a[i]]];
        if (priority[Census::norm(t, h).orbit] < priority[id])
          return;
      }
      v.push_back(cur);
      return;
    }
    for (int z = 0; z < 2; z++)
      for (U bits = z ? free[d].hi : free[d].lo; bits; bits &= bits - 1) {
        int t = cur.a[d] = 64 * z + __builtin_ctzll(bits);
        int q = p[d]->words[t];
        array<Small, 6> r;
        bool ok = true;
        for (int k = d + 1; k < 6; k++) {
          r[k] = free[k] & p[k]->yes[q];
          if (!r[k]) {
            ok = false;
            break;
          }
        }
        if (ok)
          generate<d + 1>(r, v);
      }
  }
  static const int W = 24;
  U compatible[6][128][W];
  int extension[6];
  void save(const Vec &c, const Vec &d) {
    full++;
    Stack &s = filter.v[0];
    s[0] = A;
    s[1] = B;
    for (int i : J) {
      s[2][i] = perm[p[i]->words[c.a[i]]];
      s[3][i] = perm[p[i]->words[d.a[i]]];
      s[4][i] = perm[extension[i]];
      for (int j : J)
        s[5][i][j] =
            15 - A[i][j] - B[i][j] - s[2][i][j] - s[3][i][j] - s[4][i][j];
    }
    if (filter.canonical()) {
      kept++;
      filter.write();
    }
  }
  template <int depth> void tryE(const Vec &c, const Vec &d, U used) {
    if (depth == 6) {
      save(c, d);
      return;
    }
    auto &q = *p[depth];
    Small w = q.yes[q.words[c.a[depth]]] & q.yes[q.words[d.a[depth]]];
    if (depth == 0)
      w = w & q.byhead[4];
    for (int z = 0; z < 2; z++)
      for (U bits = z ? w.hi : w.lo; bits; bits &= bits - 1) {
        int r = q.words[64 * z + __builtin_ctzll(bits)];
        if (used & masks[r])
          continue;
        extension[depth] = r;
        tryE<depth + 1>(c, d, used | masks[r]);
      }
  }
  void crossed() {
    auto &C = completions[2], &D = completions[3];
    for (int off = 0; off < (int)D.size(); off += 64 * W) {
      int end = min(off + 64 * W, int(D.size()));
      int w = (end - off + 63) / 64;
      for (int j : J) {
        U by[128][W]{};
        auto &r = *p[j];
        for (int i = off; i < end; i++)
          by[D[i].a[j]][(i - off) / 64] |= 1ULL << (i % 64);
        for (int t = 0; t < r.n; t++) {
          auto &out = compatible[j][t];
          fill(out, out + w, 0);
          Small m = r.yes[r.words[t]];
          for (int u = 0; u < 2; u++)
            for (U b = u ? m.hi : m.lo; b; b &= b - 1) {
              auto &q = by[64 * u + __builtin_ctzll(b)];
              for (int k = 0; k < w; k++)
                out[k] |= q[k];
            }
        }
      }
      for (auto &c : C) {
        auto &r = c.a;
        auto &A = compatible[0][r[0]], &B = compatible[1][r[1]],
             &C1 = compatible[2][r[2]];
        auto &D1 = compatible[3][r[3]], &E = compatible[4][r[4]],
             &F = compatible[5][r[5]];
        for (int i = 0; i < w; i++) {
          U m = A[i] & B[i] & C1[i] & D1[i] & E[i] & F[i];
          for (; m; m &= m - 1) {
            int di = off + i * 64 + __builtin_ctzll(m);
            pairs++;
            tryE<0>(c, D[di], 0);
          }
        }
      }
    }
  }
  void whole() {
    raw++;
    B = unpack(b);
    All bg;
    bg.load(B);
    for (auto &m : moves)
      if (m.less(bg, B))
        return;
    norm++;
    Par q;
    if (priority[Census::norm(B, q).orbit] < priority[id])
      return;
    if (!limit || tests >= limit)
      return;
    tests++;
    if (tests % 10000 == 0)
      report();
    for (int i : J)
      p[i] = &paired[i][b[i]];
    for (int r : {2, 3}) {
      completions[r].clear();
      array<Small, 6> m;
      for (int i : J)
        m[i] = p[i]->all;
      m[0] = p[0]->byhead[r];
      generate<0>(m, completions[r]);
    }
    candidates += completions[2].size();
    duo += completions[3].size();
    crossed();
  }
  void start(int row = 0, U mask = 0) {
    if (limit > 0 && tests >= limit)
      return;
    if (row == 6) {
      whole();
      return;
    }
    int hi = row ? 720 : 240;
    for (int j = row ? 0 : 120; j < hi; j++)
      if (apart[a[row]][j] && !(mask & masks[j])) {
        b[row] = j;
        start(row + 1, mask | masks[j]);
      }
  }
};
template <> void Job::generate<6>(array<Small, 6>, vector<Vec> &) {
  assert(false);
}
template <> void Job::tryE<7>(const Vec &, const Vec &, U) { assert(false); }
} // namespace Census
#ifndef CENSUS6_LIBRARY
int main(int argc, char **argv) {
  using namespace Census;
  prep();
  classes();
  int l = argc > 1 ? atoi(argv[1]) : 0;
  int h = argc > 2 ? atoi(argv[2]) : 12;
  constexpr int order[12] = {4, 11, 0, 7, 1, 2, 5, 6, 8, 10, 9, 3};
  for (int i = 0; i < 12; i++)
    priority[order[i]] = i;
  int cap = 2000000;
  assert(argc == 4 && 0 <= l && l < h && h <= 12);
  result.open(argv[3], ios::binary);
  assert(result);
  for (int i = l; i < h; i++) {
    Job w;
    w.choose(i, cap);
    w.start();
    w.report();
    assert(w.tests < cap);
  }
  result.close();
  assert(result);
}
#endif
