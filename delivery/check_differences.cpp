#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
namespace NonAb {
using U = uint64_t;
using P = array<int, 3>;
using LL = long long;
int id(int a, int b) {
  assert(a != b);
  return 5 * a + b - (b > a);
}
// Equality block i contains L_i(x,y)=x^{-1}y in bits 0..29 and
// R_(i+1)(x,y)=xy^{-1} in bits 30..59, with subscripts modulo 3.
int pos(int i, int x, int y, bool right) {
  return ((i + (right ? 2 : 0)) % 3) * 60 + 30 * right + id(x, y);
}
struct Dual {
  short x, y;
} nextRule[180][60];
struct UF {
  unsigned char p[180];
  U members[180];
  unsigned short domains[180];
  int find(int a) {
    while (p[a] != a)
      a = p[a] = p[p[a]];
    return a;
  }
  bool merge(int a, int b) {
    a = find(a);
    b = find(b);
    if (a == b)
      return true;
    if (domains[a] & domains[b])
      return false;
    assert(a / 60 == b / 60);
    int off = 60 * (a / 60);
    auto r = members[a], s = members[b];
    p[b] = a;
    domains[a] |= domains[b];
    members[a] |= s;
    // New equalities of the same kind force opposite-kind equalities
    // within the same coordinate. Both directions are needed.
    for (U u = r; u; u &= u - 1) {
      int i = __builtin_ctzll(u);
      U both = s & (i < 30 ? 0x3fffffffULL : (0x3fffffffULL << 30));
      for (; both; both &= both - 1) {
        auto v = nextRule[off + i][__builtin_ctzll(both)];
        if (v.x < 0 || !merge(v.x, v.y))
          return false;
      }
    }
    return true;
  }
  int count() {
    int n = 0;
    for (int i = 0; i < 180; i++)
      n += p[i] == i;
    return n;
  }
};
UF start;
void init() {
  for (int i = 0; i < 3; i++)
    for (int z = 0; z < 2; z++)
      for (int x = 0; x < 6; x++)
        for (int y = 0; y < 6; y++)
          if (x != y) {
            int k = pos(i, x, y, z);
            start.p[k] = k;
            start.members[k] = 1ULL << (k % 60);
            start.domains[k] = 1 << (k % 60 / 5);
            for (int a = 0; a < 6; a++)
              for (int b = 0; b < 6; b++)
                if (a != b) {
                  auto &r = nextRule[k][pos(i, a, b, z) % 60];
                  if (x == a || y == b) {
                    r.x = -1;
                    continue;
                  }
                  r.x = pos(i, a, x, !z);
                  r.y = pos(i, b, y, !z);
                }
          }
}
struct Rule {
  int a, b, c, d;
  unsigned w;
};
Rule r[180];
int ns;
P edge[30];
void build(string s) {
  ns = 0;
  int n = 0;
  assert(s.size() == 49);
  for (int x = 1; x <= 6; x++)
    for (int y = 1; y <= 6; y++)
      if (s[x * 7 + y] != '0')
        edge[n++] = {x - 1, y - 1, s[x * 7 + y] - '1'};
  assert(n == 30);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (int k = 0; k < 3; k++)
        if (edge[i][k] == edge[j][k]) {
          int a = (k + 1) % 3, b = (k + 2) % 3;
          int x = edge[i][a], y = edge[j][a], u = edge[i][b], v = edge[j][b];
          r[ns++] = {pos(a, x, y, 0), pos(b, u, v, 1), pos(a, y, x, 0),
                     pos(b, v, u, 1), (1u << i) | (1u << j)};
        }
  assert(ns == 180);
}
map<int, LL> ct;
// A class can multiply the difference set on the right if its
// starting vertices meet every class's set of ending vertices.
// Connectivity of these edges then proves closure under products.
int safe(UF &f, int i, int z) {
  int roots[30], src[30] = {}, dst[30] = {}, n = 0;
  for (int a = 0; a < 6; a++)
    for (int b = 0; b < 6; b++)
      if (a != b) {
        int r = f.find(pos(i, a, b, z)), j = 0;
        for (; j < n && roots[j] != r; j++)
          ;
        if (j == n)
          roots[n++] = r;
        src[j] |= 1 << a;
        dst[j] |= 1 << b;
      }
  if (n > 8)
    return 100;
  int u[6] = {};
  for (int a = 0; a < 6; a++)
    for (int b = 0; b < 6; b++)
      if (a != b) {
        int r = f.find(pos(i, a, b, z)), j = 0;
        for (; j < n && roots[j] != r; j++)
          ;
        bool ok = true;
        for (int q = 0; q < n; q++)
          if (!(dst[q] & src[j]))
            ok = false;
        if (ok) {
          u[a] |= 1 << b;
          u[b] |= 1 << a;
        }
      }
  int open = 1;
  for (int j = 0; j < 6; j++)
    for (int h = 0; h < 6; h++)
      if (open >> h & 1)
        open |= u[h];
  return open == 63 ? n : 100;
}

struct Step {
  unsigned bit;
  vector<Rule> list;
} plan[30];
UF states[5];
long long visited, hit[5], mergeCount, fail;
ofstream out;
int current;
void reorder() {
  // Process highly intersecting triples early. A contradiction before
  // the last triple also excludes every completion of this prefix.
  unsigned used = 0;
  for (int j = 0; j < 30; j++) {
    int best = -1, at = -1;
    for (int i = 0; i < 30; i++)
      if (!(used >> i & 1)) {
        int v[3] = {};
        for (int k = 0; k < 30; k++)
          if (used >> k & 1)
            for (int h = 0; h < 3; h++)
              v[h] += edge[i][h] == edge[k][h];
        int score = 0;
        for (int a : v)
          score += a + 4 * (a > 0);
        if (score > best)
          best = score, at = i;
      }
    assert(at >= 0);
    auto &q = plan[j];
    q.bit = 1u << at;
    q.list.clear();
    for (auto &w : r)
      if ((w.w & q.bit) && (w.w & used))
        q.list.push_back(w);
    used |= q.bit;
  }
  int sz = 0;
  for (auto &q : plan)
    sz += q.list.size();
  assert(sz == 180);
}
// State m corresponds to m skipped triples. The skip branch receives
// its own copy, the keep branch continues in the current state.
void visit(int j, unsigned bad, int m) {
  auto &f = states[m];
  while (j < 30) {
    visited++;
    auto &q = plan[j];
    if (m < 4) {
      states[m + 1] = f;
      visit(j + 1, bad | q.bit, m + 1);
    }
    for (auto &w : q.list)
      if (!(w.w & bad)) {
        mergeCount++;
        if (!f.merge(w.a, w.b) || !f.merge(w.c, w.d))
          return;
      }
    j++;
  }
  hit[m]++;
  int a = 100;
  for (int i = 0; i < 3; i++)
    for (int z = 0; z < 2; z++)
      a = min(a, safe(f, i, z));
  int t = f.count();
  out << current << " " << bad << " " << t << "\n";
  if (a == 100 && fail++ < 5)
    cout << "exception " << current << " " << bad << " " << t << endl;
  ct[m * 1000 + a]++;
}
void run(int argc, char **argv) {
  init();
  assert(argc == 3);
  ifstream in(argv[1]);
  out.open(argv[2]);
  assert(in && out);
  string s;
  while (in >> s) {
    build(s);
    reorder();
    states[0] = start;
    visit(0, 0, 0);
    current++;
    if (current % 500 == 0)
      cout << "planes " << current << " survivors " << hit[4] << " visits "
           << visited << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  out.close();
  assert(out && in.eof() && current == 4260 && fail == 0);
  cout << "visits " << visited << " rules " << mergeCount << " failed " << fail
       << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
  for (int m = 0; m <= 4; m++) {
    cout << m << " " << hit[m];
    for (int e = 5; e <= 8; e++)
      cout << " " << ct[1000 * m + e];
    cout << endl;
  }
}
} // namespace NonAb
int main(int argc, char **argv) { NonAb::run(argc, argv); }
