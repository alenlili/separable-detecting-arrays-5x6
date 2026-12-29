#define PLANES_LIBRARY
#include "check_planes7.cpp"
#include <map>
#include <set>
namespace Six {
bool nc = false;
using U = uint64_t;
using J = array<int, 3>;
using Triple = unsigned char;
using Table = array<Triple, 30>;
constexpr J axes{0, 1, 2};
int pack(int a, int b, int c) { return 36 * a + 6 * b + c; }
int product(int a, int b) {
  if (!nc)
    return (a + b) % 6;
  return ((a + 6 + (a >= 3 ? -b : b)) % 3) + 3 * ((a / 3) ^ (b / 3));
}
int inverse(int a) {
  if (!nc)
    return (6 - a) % 6;
  return a >= 3 ? a : (3 - a) % 3;
}
int prod3(int a, int b, int c) { return product(product(a, b), c); }
J digits(int i) { return {i / 36, i / 6 % 6, i % 6}; }
struct Bad {
  int t, s;
  U p, q, r;
} bad[180];
int good[36], N;
U row[6];
int reportCost;
using Change = array<Triple, 216>;
Change op[432];
int maps = 0;
void init() {
  for (int i = 0; i < 216; i++) {
    J x = digits(i);
    int a = x[0], b = x[1], c = x[2], s = prod3(a, b, c);
    if (!s) {
      good[i / 6] = i;
      row[a] |= 1ULL << (i / 6);
    } else
      bad[N++] = {i, nc ? s / 3 : s, 1ULL << (6 * a + b),
                  1ULL << (6 * a + product(inverse(a), inverse(c))),
                  1ULL << (6 * product(inverse(c), inverse(b)) + b)};
  }
  assert(N == 180);
  // In the abelian case all three axes can be permuted. In S3 use
  // the telescoping multipliers and simultaneous inversion/reversal.
  if (!nc) {
    J p = axes;
    do {
      for (int a = 0; a < 6; a++)
        for (int b = 0; b < 6; b++)
          for (int e : {1, -1}) {
            Change &f = op[maps++];
            for (int j = 0; j < 216; j++) {
              J v = digits(j);
              f[j] = pack((6 + a + e * v[p[0]]) % 6, (6 + b + e * v[p[1]]) % 6,
                          (18 - a - b + e * v[p[2]]) % 6);
            }
          }
    } while (next_permutation(p.begin(), p.end()));

  } else
    for (int a = 0; a < 6; a++)
      for (int b = 0; b < 6; b++)
        for (int c = 0; c < 6; c++)
          for (int e = 0; e < 2; e++) {
            Change &f = op[maps++];
            for (int j = 0; j < 216; j++) {
              J v = digits(j);
              if (e)
                v = {inverse(v[2]), inverse(v[1]), inverse(v[0])};
              f[j] =
                  pack(prod3(a, v[0], inverse(b)), prod3(b, v[1], inverse(c)),
                       prod3(c, v[2], inverse(a)));
            }
          }
  assert(maps == 432);
}
long long tests, pass, sol;
int pick[10];
int residual[3][6];
void add(int k, int delta) {
  J b = digits(k);
  for (int j : axes)
    residual[j][b[j]] += delta;
}
set<Table> all, reps;
// Once the omissions in the complete square are fixed, the other
// cells of the complete square and the selected errors form the table.
void record(U M) {
  Table w;
  int a = reportCost;
  for (int i = 0; i < a; i++)
    w[i] = pick[i];
  for (int j = 0; j < 36; j++)
    if (!(M >> j & 1)) {
      assert(a < 30);
      w[a++] = good[j];
    }
  assert(a == 30);
  for (auto &v : residual)
    for (int z : v)
      assert(z == 0);
  sol++;
  sort(w.begin(), w.end());
  if (all.count(w))
    return;
  Table r = w;
  for (const Change &f : op) {
    Table y;
    int j = 0;
    for (auto t : w)
      y[j++] = f[t];
    sort(y.begin(), y.end());
    all.insert(y);
    r = min(r, y);
  }
  reps.insert(r);
}
void finish(U M, int k, int prev) {
  if (!k) {
    record(M);
    return;
  }
  int a = 0;
  while (a < 6 && !residual[0][a])
    a++;
  assert(a < 6);
  for (U p = row[a] & ~M & (~U(0) << prev); p; p &= p - 1) {
    int t = __builtin_ctzll(p), u = good[t];
    if (!(residual[1][t % 6] && residual[2][u % 6]))
      continue;
    add(u, -1);
    finish(M | (1ULL << t), k - 1, t + 1);
    add(u, 1);
  }
}
void valid(U M) {
  tests++;
  int rest = 6 + reportCost - __builtin_popcountll(M);
  if (rest < 0)
    return;
  pass++;
  for (auto &r : residual)
    fill(r, r + 6, 1);
  for (int i = 0; i < reportCost; i++)
    add(pick[i], 1);
  for (U p = M; p; p &= p - 1)
    add(good[__builtin_ctzll(p)], -1);
  for (auto &r : residual)
    for (int t : r)
      if (t < 0)
        return;
  finish(M, rest, 0);
}
// Chosen errors cannot reuse a coordinate pair. The three masks
// encode the ordinary cells of the sum-zero square forced out for
// each kind of pair, maintained separately to detect collisions.
void choose(int k, int start, U x, U y, U z, int delta) {
  if (__builtin_popcountll(x | y | z) > 6 + reportCost)
    return;
  if (k == reportCost) {
    if (nc ? delta % 2 == 1 : delta % 6 == 3)
      valid(x | y | z);
    return;
  }
  for (int i = start; i <= N - (reportCost - k); i++) {
    auto &b = bad[i];
    if ((x & b.p) | (y & b.q) | (z & b.r))
      continue;
    if (k + 1 == reportCost &&
        (nc ? (delta + b.s) % 2 != 1 : (delta + b.s) % 6 != 3))
      continue;
    pick[k] = b.t;
    choose(k + 1, i + 1, x | b.p, y | b.q, z | b.r, delta + b.s);
  }
}
void save(const string &name, const set<Table> &v) {
  ofstream out(name);
  assert(out);
  for (auto &w : v) {
    bool have[3][36] = {};
    int freq[3][6] = {};
    int cost = 0;
    for (auto c : w) {
      auto p = digits(c);
      cost += prod3(p[0], p[1], p[2]) != 0;
      for (int i : axes) {
        int t = 6 * p[i] + p[(i + 1) % 3];
        assert(!have[i][t]);
        have[i][t] = true;
        freq[i][p[i]]++;
        out << p[i];
      }
    }
    assert(cost == reportCost);
    for (auto &x : freq)
      for (int j : x)
        assert(j == 5);
    out << "\n";
  }
  out.close();
  assert(out);
}
void run(string prefix, int d) {
  init();
  for (reportCost = 0; reportCost <= d; reportCost++) {
    all.clear();
    reps.clear();
    tests = pass = sol = 0;
    if (!reportCost)
      choose(0, 0, 0, 0, 0, 0);
    // Translate the first two entries of a selected error to 0;
    // representatives of nonidentity products are 1,2,3 for Z6 or 1,3 for S3.
    else
      for (int i = 0; i < 3; i++) {
        if (nc && i == 1)
          continue;
        auto &b = bad[i];
        assert(b.t == i + 1);
        pick[0] = b.t;
        choose(1, 0, b.p, b.q, b.r, b.s);
      }
    string s = prefix + to_string(reportCost);
    save(s + ".dat", all);
    save(s + ".bases", reps);
    cout << reportCost << " tests " << tests << " union " << pass << " found "
         << sol << " orbits " << reps.size() << " all " << all.size()
         << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
}
} // namespace Six

namespace Bounds {
using namespace Cyclic;
struct Candidate {
  Row r;
  Mask m{};
  int cost, slot;
  void init(int t, int d, string line) {
    cost = d;
    slot = t;
    int n = 0;
    bool seen[3][49] = {};
    auto insert = [&](int a, int b, int c) {
      int z = encode(a, b, c);
      assert(n < 48 && !m.test(z));
      r[n++] = z;
      m.set(z);
      for (int i : xyz) {
        int k = covers[z][i] - 48 * i;
        assert(k && k <= 48 && !seen[i][k]);
        seen[i][k] = true;
      }
    };
    assert(line.size() == 90);
    int e = 0;
    for (int i = 0; i < 90; i += 3) {
      int a = Six::product(Six::inverse(t), line[i] - '0'),
          b = line[i + 1] - '0', c = line[i + 2] - '0';
      e += Six::product(Six::prod3(a, b, c), t) != 0;
      insert(a + 1, b + 1, c + 1);
    }
    assert(e == cost);
    for (int j = 1; j <= 6; j++)
      for (int k = 1; k <= 6; k++) {
        if (!seen[0][7 * j + k])
          insert(j, k, 0);
        if (!seen[1][7 * j + k])
          insert(j, 0, k);
        if (!seen[2][7 * j + k])
          insert(0, j, k);
      }
    assert(n == 48);
  }
};
vector<Candidate> options[6], bases;

string prefix;
void read(int c, bool base) {
  string name = prefix + to_string(c) + (base ? ".bases" : ".dat");
  ifstream f(name);
  assert(f);
  string l;
  while (f >> l) {
    if (base) {
      Candidate a;
      a.init(0, c, l);
      bases.push_back(a);
    } else
      for (int i = 1; i < 6; i++) {
        Candidate a;
        a.init(i, c, l);
        options[i].push_back(a);
      }
  }
}

using Ptr = const Candidate *;
int slots[6], nfirst, minimum = 181;
void inspect() {
  int cnt[6][6] = {};
  for (int i = 0; i < 6; i++)
    for (int w : s[i]) {
      int x = w / 49, y = w / 7 % 7, z = w % 7;
      if (!x || !y || !z)
        continue;
      int t = Six::inverse(Six::prod3(x - 1, y - 1, z - 1));
      cnt[i][t]++;
    }
  int best = 181;
  do {
    int cost = 180;
    for (int i = 0; i < 6; i++)
      cost -= cnt[i][slots[i]];
    best = min(best, cost);
    if (cost < minimum) {
      minimum = cost;
      ofstream f(prefix + "witness.csv");
      assert(f);
      for (int i = 0; i < 6; i++)
        for (int w : s[i]) {
          int x = w / 49, y = w / 7 % 7, z = w % 7;
          if (x && y && z)
            f << x - 1 << "," << y - 1 << "," << z - 1 << "," << slots[i]
              << "\n";
        }
    }
  } while (next_permutation(slots + nfirst, slots + 6));
  assert(best >= 30);
  cout << "completion cost " << best << endl;
}

map<int, long long> kinds;
void test(initializer_list<Ptr> v) {
  vector<int> nums;
  int n = 0, kind = 0;
  for (auto q : v) {
    pool[n].m = q->m;
    pool[n].r = q->r;
    slots[n] = q->slot;
    nums.push_back(n++);
    kind = 10 * kind + q->cost;
  }
  kinds[kind]++;
  int k = n;
  nfirst = n;
  for (int i = 0; i < 6; i++)
    if (find(slots, slots + n, i) == slots + n)
      slots[k++] = i;
  assert(k == 6);
  Cyclic::on_solution = Bounds::inspect;
  // All remaining planes are entirely arbitrary at this step.
  bool feasible = Cyclic::test(nums);
  if (feasible) {
    assert(Six::nc && kind != 111);
    cout << "candidate " << kind << endl;
  }
}
void run(const string &name) {
  prefix = name;
  setup();
  pool.resize(4);
  for (int j = 1; j <= 4; j++)
    read(j, true);
  for (int j = 1; j <= 6; j++)
    read(j, false);
  cout << "bases " << bases.size() << " options " << options[1].size() << endl;
  for (const auto &a : bases) {
    vector<Ptr> eligible[7];
    for (int j = 1; j <= 5; j++)
      for (auto &q : options[j]) {
        if (q.cost >= a.cost && !a.m.hits(q.m))
          eligible[q.cost].push_back(&q);
      }
    // a,b,c,d are the four smallest error counts, in order.
    // If a+b+c>8 then d cannot be 7 or more.
    for (int y = a.cost; y <= 5; y++)
      if (a.cost + 5 * y <= 29)
        for (auto b : eligible[y]) {
          vector<Ptr> left[7];
          for (int z = y; z <= 6; z++)
            if (a.cost + 2 * y + 3 * z <= 29)
              for (auto c : eligible[z])
                if (c->slot != b->slot && (z > y || c->slot > b->slot) &&
                    !c->m.hits(b->m))
                  left[z].push_back(c);
          for (int z = y; z <= 6; z++)
            if (a.cost + y + 4 * z <= 29)
              for (auto c : left[z]) {
                int u = a.cost + y + z;
                if (u <= 8) {
                  test({&a, b, c});
                  continue;
                }
                for (int t = z; t <= 6; t++)
                  if (u + 3 * t <= 29) {
                    // The list for a possible fourth plane is filtered only by
                    // the weaker bound a+2b+3d <= 29, since c >= b.
                    for (auto d : left[t]) {
                      if (d->slot == b->slot || d->slot == c->slot)
                        continue;
                      if (t == z && d->slot < c->slot)
                        continue;
                      if (!d->m.hits(b->m) && !d->m.hits(c->m))
                        test({&a, b, c, d});
                    }
                  }
              }
        }
  }
  for (auto q : kinds)
    cout << "pattern " << q.first << " count " << q.second << endl;
  stats(bases.size());
  if (Six::nc) {
    assert(calls[6] == 21 && minimum == 30);
    cout << "minimum " << minimum << endl;
  } else
    assert(!calls[6]);
}
} // namespace Bounds
int main(int argc, char **argv) {
  assert(argc == 2 || (argc == 3 && string(argv[2]) == "S3"));
  Six::nc = (argc == 3);
  Six::run(argv[1], 6);
  Bounds::run(argv[1]);
}
