#ifdef NDEBUG
#error Keep assertions on
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
namespace Cyclic {
using U = uint64_t;
using Three = array<int, 3>;
using Perm = array<unsigned char, 7>;
using Row = array<unsigned short, 48>;
struct Mask {
  U a[6];
  void set(int w) { a[w / 64] |= 1ULL << (w % 64); }
  bool test(int w) const { return a[w / 64] >> (w % 64) & 1; }
  bool hits(const Mask &b) const {
    return (a[0] & b.a[0]) || (a[1] & b.a[1]) || (a[2] & b.a[2]) ||
           (a[3] & b.a[3]) || (a[4] & b.a[4]) || (a[5] & b.a[5]);
  }
  Mask operator|(const Mask &b) const {
    Mask r;
    for (int i = 0; i < 6; i++)
      r.a[i] = a[i] | b.a[i];
    return r;
  }
};
const Perm id = {0, 1, 2, 3, 4, 5, 6};
const Three xyz = {0, 1, 2};
Perm P[720];
int times_[720][720], inv[720], dilation[7];
int negative(int a, int b) { return (14 - a - b) % 7; }
int encode(int a, int b, int c) { return 49 * a + 7 * b + c; }
int which(const Perm &a) {
  auto it = lower_bound(P, P + 720, a);
  assert(it < P + 720 && *it == a);
  return int(it - P);
}
vector<Three> permute;
vector<int> allowed;
int covers[343][3];
// Zero is the outside symbol. Each of 144 pair demands excludes (0,0).
void setup() {
  Perm x = id;
  int i = 0;
  do {
    P[i++] = x;
  } while (next_permutation(x.begin() + 1, x.end()));
  assert(i == 720);
  for (int j = 0; j < 720; j++)
    for (int k = 0; k < 720; k++) {
      for (int a : id)
        x[a] = P[j][P[k][a]];
      int h = times_[j][k] = which(x);
      if (!h)
        inv[j] = k;
    }
  for (int s = 1; s <= 6; s++) {
    for (int a : id)
      x[a] = s * a % 7;
    dilation[s] = which(x);
  }
  Three u = xyz;
  do {
    permute.push_back(u);
  } while (next_permutation(u.begin(), u.end()));
  for (int a : id)
    for (int b : id)
      for (int c : id)
        if ((!a) + (!b) + (!c) <= 1) {
          int t = encode(a, b, c);
          allowed.push_back(t);
          covers[t][0] = 7 * a + b;
          covers[t][1] = 48 + 7 * a + c;
          covers[t][2] = 96 + 7 * b + c;
        }
  assert(allowed.size() == 324);
}
using Key = array<int, 3>;
Key norm(Key k) {
  int d = dilation[P[inv[k[0]]][1]];
  for (int &v : k)
    v = times_[v][d];
  assert(k[0] < 120);
  return k;
}
Key image(const Key &k, int s, const Three &p) {
  Key w;
  for (int i : xyz)
    w[i] = times_[dilation[s]][k[p[i]]];
  return norm(w);
}
Key minimal(const Key &k) {
  Key r = k;
  for (auto p : permute)
    for (int s = 1; s <= 6; s++)
      r = min(r, image(k, s, p));
  return r;
}
struct Square {
  Key k, first;
  Mask m{};
  Row r;
  void load(const Key &v) {
    k = v;
    first = minimal(v);
    int n = 0;
    for (int i : id)
      for (int j : id)
        if (i || j) {
          int w = encode(P[k[0]][i], P[k[1]][j], P[k[2]][negative(i, j)]);
          r[n++] = w;
          m.set(w);
        }
    assert(n == 48);
  }
};
vector<Square> pool;
int avail[7];
Perm gam;
void add(const Key &k) {
  Square a;
  a.load(k);
  if (pool.size())
    assert(!a.m.hits(pool.front().m));
  pool.push_back(a);
}
void gen(int i, int j, int c, int used) {
  if (c == 7) {
    add({i, j, which(gam)});
    return;
  }
  for (int u = avail[c] & ~used; u; u &= u - 1) {
    gam[c] = __builtin_ctz(u);
    gen(i, j, c + 1, used | (u & -u));
  }
}
void generate() {
  add({0, 0, 0});
  // Use common precomposition by a dilation so that the first permutation
  // fixes 1.
  for (int i = 0; i < 120; i++)
    for (int j = 0; j < 720; j++) {
      auto &a = P[i], &b = P[j];
      bool ok = true;
      for (int x = 1; x <= 6; x++)
        if (!negative(a[x], b[7 - x])) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      for (int z = 1; z <= 6; z++) {
        int w = 126;
        for (int x : id)
          w &= ~(1 << negative(a[x], b[negative(x, z)]));
        avail[z] = w;
        if (!w)
          ok = false;
      }
      if (ok)
        gen(i, j, 1, 1);
    }
  for (int i = 1; i < int(pool.size()); i++)
    assert(pool[i - 1].k < pool[i].k);
  cout << "disjoint cyclic squares " << pool.size() - 1 << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
struct DLX {
  static const int MAX = 1500;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[200], stack[64], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m < 200);
    for (int i = 0; i <= m; i++) {
      up[i] = down[i] = i;
      size[i] = 0;
      left[i] = i - 1;
      right[i] = i + 1;
    }
    left[0] = m;
    right[m] = 0;
  }
  void add(int w, const int *c, int n) {
    int first = top + 1;
    for (int j = 0; j < n; j++) {
      int t = ++top, a = c[j];
      assert(t < MAX && a > 0);
      col[t] = a;
      code[t] = w;
      size[a]++;
      up[t] = up[a];
      down[t] = a;
      down[up[a]] = t;
      up[a] = t;
      left[t] = t - 1;
      right[t] = t + 1;
    }
    right[top] = first;
    left[first] = top;
  }
  void cover(int c) {
    right[left[c]] = right[c];
    left[right[c]] = left[c];
    for (int r = down[c]; r != c; r = down[r])
      for (int t = right[r]; t != r; t = right[t]) {
        down[up[t]] = down[t];
        up[down[t]] = up[t];
        size[col[t]]--;
      }
  }
  void restore(int c) {
    for (int r = up[c]; r != c; r = up[r])
      for (int t = left[r]; t != r; t = left[t]) {
        down[up[t]] = up[down[t]] = t;
        size[col[t]]++;
      }
    right[left[c]] = left[right[c]] = c;
  }
  template <class End> bool dfs(int n, End &emit) {
    ++nodes;
    int c = right[0];
    if (!c)
      return emit(stack, n);
    for (int t = right[c]; t; t = right[t])
      if (size[t] < size[c]) {
        c = t;
        if (size[c] <= 1)
          break;
      }
    if (!size[c])
      return false;
    cover(c);
    for (int r = down[c]; r != c; r = down[r]) {
      stack[n] = code[r];
      for (int j = right[r]; j != r; j = right[j])
        cover(col[j]);
      if (dfs(n + 1, emit))
        return true;
      for (int j = left[r]; j != r; j = left[j])
        restore(col[j]);
    }
    restore(c);
    return false;
  }

} solver[6];
long long calls[7], checks[7];
Mask busy[7];
Row s[6];
int force[6];
int start = 0;
ofstream out;
// Some clients also measure the cost of the arbitrary completion.
void (*on_solution)() = nullptr;
bool fill(int d) {
  calls[d]++;
  if (d == 6) {
    if (on_solution)
      on_solution();
    string slice;
    int line = 0;
    int checks[4][4][6][6] = {};
    bool ordinary[6][6][6] = {};
    for (int i = 0; i < 6; i++)
      for (auto t : s[i]) {
        int a = t / 49, b = t / 7 % 7, c = t % 7;
        if (a && b && c) {
          assert(!ordinary[a - 1][b - 1][c - 1]);
          ordinary[a - 1][b - 1][c - 1] = true;
          line++;
          int w[] = {i, a - 1, b - 1, c - 1};
          for (int j = 0; j < 4; j++) {
            slice += char('0' + w[j]);
            for (int k = 0; k < j; k++)
              checks[j][k][w[j]][w[k]]++;
          }
        }
      }
    assert(line == 180);
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < j; k++)
        for (int x = 0; x < 6; x++)
          for (int y = 0; y < 6; y++)
            assert(checks[j][k][x][y] == 5);
    if (out.is_open())
      out << calls[6] - 1 << " 0 0 1 " << slice << "\n";
    cout << "completed starting from " << start << endl;
    return false;
  }
  auto &L = solver[d];
  L.init(144);
  for (int w : allowed)
    if (!busy[d].test(w)) {
      if (w / 7 == 1 && w % 7 != force[d])
        continue;
      L.add(w, covers[w], 3);
    }
  auto got = [&](int *a, int n) {
    assert(n == 48);
    checks[d]++;
    busy[d + 1] = busy[d];
    for (int j = 0; j < 48; j++) {
      s[d][j] = a[j];
      busy[d + 1].set(a[j]);
    }
    return fill(d + 1);
  };
  return L.dfs(0, got);
}
void stats(int i) {
  cout << "checked " << i << " calls ";
  for (int j = 2; j <= 6; j++)
    cout << calls[j] << " ";
  cout << "squares ";
  for (int j = 2; j < 6; j++)
    cout << checks[j] << " ";
  cout << "nodes ";
  for (int j = 2; j < 6; j++)
    cout << solver[j].nodes << " ";
  cout << "time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
bool test(const vector<int> &P) {
  Mask b{};
  int n = 0;
  for (int h : P) {
    assert(!b.hits(pool[h].m));
    b = b | pool[h].m;
    s[n++] = pool[h].r;
  }
  // Order remaining squares by their different outputs at (0,1).
  int k = n;
  for (int z = 1; z <= 6; z++)
    if (!b.test(7 + z))
      force[k++] = z;
  assert(k == 6);
  busy[n] = b;
  start = n;
  auto old = calls[6];
  fill(n);
  return calls[6] > old;
}

long long pair_count = 0, third = 0, fourth = 0, complete = 0, tries5 = 0,
          got5 = 0;
// Sort the three additional cyclic squares. Under simultaneous scaling and
// permutation of the axes we may require the smallest key to be minimal.
void attempt(int limit) {
  assert(limit == 3 || limit == 4);
  long long triples_filled = 0;
  for (int i = 1; i < int(pool.size()); i++)
    if (pool[i].k == pool[i].first) {
      pair_count++;
      vector<int> y;
      for (int j = i + 1; j < int(pool.size()); j++)
        if (pool[j].first >= pool[i].k && !pool[i].m.hits(pool[j].m))
          y.push_back(j);
      third += y.size();
      if (limit == 3) {
        for (int j : y)
          if (test({0, i, j}))
            triples_filled++;
        continue;
      }
      for (int j = 0; j < int(y.size()); j++)
        for (int k = j + 1; k < int(y.size()); k++) {
          int b = y[j], c = y[k];
          if (pool[b].m.hits(pool[c].m))
            continue;
          fourth++;
          if (test({0, i, b, c}))
            complete++;
          for (int q = k + 1; q < int(y.size()); q++) {
            int d = y[q];
            if (pool[d].m.hits(pool[b].m) || pool[d].m.hits(pool[c].m))
              continue;
            tries5++;
            if (test({0, i, b, c, d}))
              got5++;
          }
        }
    }
  cout << "pairs " << pair_count << " thirds " << third << " fourth " << fourth
       << " complete " << complete << " fives " << tries5 << " filled " << got5
       << endl;
  if (limit == 3) {
    cout << "triple prefixes with completions " << triples_filled << endl;
    assert(triples_filled == 21 && calls[6] == 22);
  } else
    assert(complete == 2 && !got5 && calls[6] == 2);
  stats(0);
}
} // namespace Cyclic
#ifndef PLANES_LIBRARY
int main(int argc, char **argv) {
  if (argc > 1) {
    Cyclic::out.open(argv[1]);
    assert(Cyclic::out);
  }
  Cyclic::setup();
  Cyclic::generate();
  Cyclic::attempt(argc > 2 ? atoi(argv[2]) : 4);
  if (Cyclic::out.is_open()) {
    Cyclic::out.close();
    assert(Cyclic::out);
  }
}
#endif
