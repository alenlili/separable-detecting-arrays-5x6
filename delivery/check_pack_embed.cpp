// For each balanced packing, can all five deletions be embedded in Latin cubes
// of order 6?
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using LL = long long;
using U = uint64_t;
using P = array<int, 6>;
using A = array<int, 5>;
using V = vector<int>;
using Cube = array<unsigned char, 216>;
const P id = {0, 1, 2, 3, 4, 5};
const A ord = {0, 1, 2, 3, 4};
int low(int a) { return __builtin_ctz(a); }
int pop(int a) { return __builtin_popcount(a); }
int n;
A pts[31];
struct Square {
  U a[4] = {};
  void add(int x) { a[x >> 6] |= 1ULL << (x & 63); }
  void del(int x) { a[x >> 6] ^= 1ULL << (x & 63); }
  bool has(int x) const { return (a[x >> 6] >> (x & 63)) & 1; }
  bool hits(const Square &q) const {
    return (a[0] & q.a[0]) | (a[1] & q.a[1]) | (a[2] & q.a[2]) |
           (a[3] & q.a[3]);
  }
  Square operator|(const Square &q) const {
    Square v;
    for (int j = 0; j < 4; j++)
      v.a[j] = a[j] | q.a[j];
    return v;
  }
};
int s[31][4];
int allowed[36], cells[36];
P rows, cols;
vector<Square> L[6];
LL lsnode, totalsq, maxsq, dead, chosen[7], cubes, good[6];
Square cur;
void latin(int t, vector<Square> &v) {
  lsnode++;
  if (!t) {
    v.push_back(cur);
    return;
  }
  int x = -1, a = 0, k = 7;
  for (int h = 0; h < t; h++) {
    int w = cells[h], b = allowed[w] & ~(rows[w / 6] | cols[w % 6]);
    int f = pop(b);
    if (f < k) {
      if (!f)
        return;
      x = h;
      a = b;
      k = f;
      if (k == 1)
        break;
    }
  }
  int w = cells[x];
  swap(cells[x], cells[t - 1]);
  for (int z = a; z; z &= z - 1) {
    int bit = z & -z, p = w * 6 + low(z);
    rows[w / 6] ^= bit;
    cols[w % 6] ^= bit;
    cur.add(p);
    latin(t - 1, v);
    rows[w / 6] ^= bit;
    cols[w % 6] ^= bit;
    cur.del(p);
  }
  swap(cells[x], cells[t - 1]);
}
void squares(int i) {
  rows = cols = P{};
  cur = Square{};
  L[i].clear();
  fill(allowed, allowed + 36, 63);
  for (int r = 0; r < n; r++) {
    auto q = s[r];
    int x = q[1], y = q[2], z = q[3];
    int w = 6 * x + y, bit = 1 << z;
    if (q[0] == i) {
      assert(!(rows[x] & bit) && !(cols[y] & bit) && allowed[w] == 63);
      rows[x] |= bit;
      cols[y] |= bit;
      cur.add(6 * w + z);
      allowed[w] = 0;
    } else {
      assert(allowed[w] == 63);
      allowed[w] ^= bit;
    }
  }
  int m = 0;
  for (int j = 0; j < 36; j++)
    if (allowed[j])
      cells[m++] = j;
  latin(m, L[i]);
  totalsq += L[i].size();
  maxsq = max(maxsq, (LL)L[i].size());
}
P order, sel;
V opts[7][6];
int om;
vector<Cube> output[5];
bool firstonly;
LL expanded;
void save() {
  cubes++;
  if (firstonly)
    return;
  Cube t;
  t.fill(6);
  for (int i : id) {
    auto &v = L[i][sel[i]];
    for (int w = 0; w < 216; w++)
      if (v.has(w)) {
        int y = i * 36 + w / 6;
        assert(t[y] == 6);
        t[y] = w % 6;
      }
  }
  for (int r = 0; r < n; r++) {
    auto q = s[r];
    assert(t[36 * q[0] + 6 * q[1] + q[2]] == q[3]);
  }
  for (int j = 0; j < 3; j++) {
    int seen[36] = {};
    for (int r = 0; r < 216; r++) {
      int w = j == 0 ? r % 36 : j == 1 ? 6 * (r / 36) + r % 6 : r / 6;
      assert(t[r] < 6);
      seen[w] |= 1 << t[r];
    }
    for (int z : seen)
      assert(z == 63);
  }
  output[om].push_back(t);
}
bool combine(int h) {
  chosen[h]++;
  if (h == 6) {
    save();
    return true;
  }
  int mi = h;
  for (int j = h + 1; j < 6; j++)
    if (opts[h][order[j]].size() < opts[h][order[mi]].size())
      mi = j;
  swap(order[mi], order[h]);
  int i = order[h];
  bool ok = false;
  for (int a : opts[h][i]) {
    sel[i] = a;
    int j = h + 1;
    for (; j < 6; j++) {
      int k = order[j];
      auto &q = opts[h + 1][k];
      q.clear();
      for (int b : opts[h][k])
        if (!L[i][a].hits(L[k][b]))
          q.push_back(b);
      if (q.empty())
        break;
    }
    if (j == 6 && combine(h + 1)) {
      ok = true;
      if (firstonly)
        break;
    }
  }
  swap(order[mi], order[h]);
  return ok;
}
bool possible(int p) {
  expanded++;
  om = p;
  output[p].clear();
  for (int i = 0; i < n; i++)
    for (int j = 0; j < 4; j++)
      s[i][j] = pts[i][j + (j >= p)];
  for (int i : id) {
    squares(i);
    if (L[i].empty()) {
      dead++;
      return false;
    }
    auto &v = opts[0][i];
    v.clear();
    for (int j = 0; j < int(L[i].size()); j++)
      v.push_back(j);
  }
  order = id;
  return combine(0);
}
void validate(const string &t) {
  assert(n == 30 || n == 31);
  assert(int(t.size()) == 5 * n);
  for (int r = 0; r < n; r++) {
    for (int j : ord) {
      int x = t[5 * r + j] - '0';
      assert(0 <= x && x < 6);
      pts[r][j] = x;
    }
  }
  for (int j : ord) {
    P a{};
    for (int r = 0; r < n; r++)
      a[pts[r][j]]++;
    for (int x : id)
      assert(a[x] == 5 + (n == 31 && x == 0));
    for (int k = 0; k < j; k++) {
      bool used[36] = {};
      for (int r = 0; r < n; r++) {
        int h = 6 * pts[r][j] + pts[r][k];
        assert(!used[h]);
        used[h] = true;
      }
    }
  }
}
void stats() {
  cout << "pass";
  for (LL x : good)
    cout << " " << x;
  cout << " proj " << expanded << " layers " << totalsq << " max " << maxsq
       << " dead " << dead << " search " << lsnode << " joint";
  for (LL x : chosen)
    cout << " " << x;
  cout << " cubes " << cubes << " time " << clock() / double(CLOCKS_PER_SEC)
       << endl;
}
int main(int argc, char **argv) {
  assert(argc >= 3);
  ifstream in(argv[1]);
  assert(in);
  ofstream out(argv[2]);
  assert(out);
  firstonly = argc == 3;
  string t, sig;
  LL count = 0;
  while (in >> n >> sig >> t) {
    validate(t);
    count++;
    good[0]++;
    int k = 0;
    for (; k < 5; k++) {
      if (!possible(4 - k))
        break;
      good[k + 1]++;
    }
    if (k == 5) {
      out << n << " " << sig << " " << t;
      if (!firstonly)
        for (int i : ord) {
          out << " " << output[i].size();
          for (auto &s : output[i]) {
            out << " ";
            for (int a : s)
              out << a;
          }
        }
      out << endl;
    }
    if (!(count % 500))
      stats();
  }
  assert(in.eof());
  stats();
}
