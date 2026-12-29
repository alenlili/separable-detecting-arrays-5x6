#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U = uint32_t;
int independent[65536], n4[16];
int tally[17], low[17], hit[17], total, exceptions_[17];
uint16_t project[5][32];
U neighbors[32];

int closed[17];
void deficits(U w, int n) {
  int d = 16 - n;
  U ball = 0, other = 0;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) {
      int count[8] = {}, u[8] = {}, a = 0;
      for (U x = w; x; x &= x - 1) {
        int t = __builtin_ctz(x), v = 0;
        for (int k = 0; k < 5; k++)
          if (i != k && j != k)
            v = (v << 1) | ((t >> k) & 1);
        count[v]++;
      }
      for (int x = 0; x < 8; x++) {
        assert(count[x] == 1 || count[x] == 2);
        if (count[x] == 1)
          u[a++] = x;
      }
      assert(a == d);
      if (d == 6 || d == 5) {
        a = 0;
        for (int x = 0; x < 8; x++)
          if (count[x] == 2)
            u[a++] = x;
        for (int x = 1; x < a; x++)
          for (int y = 0; y < x; y++)
            assert(__builtin_popcount(u[x] ^ u[y]) == (d == 5 ? 2 : 3));
      } else if (d == 4) {
        int centers = 0;
        for (int x = 0; x < 8; x++) {
          bool yes = true;
          for (int y = 0; y < 4; y++)
            if (__builtin_popcount(x ^ u[y]) > 1)
              yes = false;
          centers += yes;
        }
        assert(centers == 1);
      } else if (d == 2) {
        int dist = __builtin_popcount(u[0] ^ u[1]);
        assert(dist >= 2);
        ball += dist == 3;
        if (dist == 3)
          other |= 1u << (5 * i + j);
      } else
        assert(d == 1 || d == 0);
    }
  if (d == 2) {
    assert(ball == 4);
    bool ok = false;
    for (int i = 0; i < 5; i++) {
      U mask = 0;
      for (int j = 0; j < 5; j++)
        if (i != j)
          mask |= 1u << (5 * max(i, j) + min(i, j));
      if (mask == other)
        ok = true;
    }
    assert(ok);
  }
}
void heavy(U w, int n) {
  int cnt = 0;
  for (int x = 0; x < 32; x++) {
    U ball = 1u << x, edge = 0, parity = 0;
    for (int v = 0; v < 32; v++) {
      int d = __builtin_popcount(v ^ x);
      if (d == 3)
        ball |= 1u << v;
      if (d == 1 || d == 4)
        edge |= 1u << v;
      if (d == 0 || d == 2 || d == 4)
        parity |= 1u << v;
    }
    if (n == 10 && w == edge)
      cnt++;
    if (n == 11 && w == ball)
      cnt++;
    if (n == 12 && w == (ball | (1u << (31 - x))))
      cnt++;
    if (n >= 14 && !(w & ~parity)) {
      U rem = parity ^ w;
      if (n != 14 || __builtin_popcount(__builtin_ctz(rem) ^
                                        __builtin_ctz(rem & (rem - 1))) == 4)
        cnt++;
    }
  }
  assert(cnt);
  deficits(w, n);
  closed[n]++;
}
void consider(U w) {
  int n = __builtin_popcount(w), b = 0;
  assert(n <= 16);
  tally[n]++;
  total++;
  for (int i = 0; i < 5; i++) {
    int t = 0;
    for (U x = w; x; x &= x - 1)
      t |= project[i][__builtin_ctz(x)];
    assert(__builtin_popcount(t) == n);
    b += 16 - n - independent[65535 ^ t];
  }
  assert(3 * n + b >= 30);
  if (!b)
    heavy(w, n);
  if (b < low[n]) {
    low[n] = b;
    hit[n] = 0;
  }
  if (b == low[n])
    hit[n]++;
  if (3 * n + b < 32) {
    assert((n == 9 && b == 4) || (n == 10 && b == 0));
    bool found = false;
    for (int a = 0; a < 16; a++)
      if ((w & ~(neighbors[a] | neighbors[31 - a])) == 0)
        found = true;
    assert(found);
    exceptions_[n]++;
  }
}
void generate(U w, U left) {
  consider(w);
  for (; left;) {
    int i = __builtin_ctz(left);
    U b = 1u << i;
    left ^= b;
    generate(w | b, left & ~neighbors[i]);
  }
}
// All normalised ternary systems E_i.  For i<4 the last variable coefficient is
// +1. Changing signs of columns 1..4 makes the first row all +1 off the
// diagonal. Multiplying any equation by -1 leaves the zero set unchanged. It
// suffices to test all 8^4 remaining choices of signs and all right sides.
void ternary() {
  int t[243][5], mx0 = 0, mx1 = 0;
  for (int x = 0; x < 243; x++) {
    int h = x;
    for (int i = 0; i < 5; i++) {
      t[x][i] = h % 3;
      h /= 3;
    }
  }
  for (int mask = 0; mask < 4096; mask++) {
    int coef[5][5] = {}, h = mask;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++)
        if (i != j) {
          int v = 1;
          if (i != 0 && j != (i == 4 ? 3 : 4)) {
            v = 1 - 2 * (h & 1);
            h >>= 1;
          }
          coef[i][j] = v;
        }
    assert(!h);
    int hist[243] = {};
    for (int x = 0; x < 243; x++) {
      int u = 0;
      for (int i = 4; i >= 0; i--) {
        int c = 12;
        for (int j = 0; j < 5; j++)
          c += coef[i][j] * t[x][j];
        u = u * 3 + c % 3;
      }
      hist[u]++;
    }
    for (int j = 0; j < 243; j++) {
      int n0 = 0, n1 = 0;
      for (int x = 0; x < 243; x++)
        if (hist[x]) {
          int d = 0;
          for (int i = 0; i < 5; i++)
            d += t[x][i] == t[j][i];
          if (d == 0)
            n0 += hist[x];
          if (d == 1)
            n1 += hist[x];
        }
      mx0 = max(mx0, n0);
      mx1 = max(mx1, n1);
    }
  }
  assert(mx0 < 54 && mx1 < 135);
  cout << "max N0 " << mx0 << " max N1 " << mx1 << endl;
}
int main() {
  fill(low, low + 17, 100);
  for (int x = 0; x < 32; x++)
    for (int i = 0; i < 5; i++) {
      int y = x ^ (1 << i);
      neighbors[x] |= 1u << y;
      if (x < 16 && y < 16)
        n4[x] |= 1 << y;
      int v = (x & ((1 << i) - 1)) | ((x >> (i + 1)) << i);
      project[i][x] = 1 << v;
    }
  for (int x = 1; x < 65536; x++) {
    int i = __builtin_ctz(x);
    int t = x & (x - 1);
    independent[x] = max(independent[t], 1 + independent[t & ~n4[i]]);
  }
  generate(0, ~0u);
  for (int n = 0; n <= 16; n++)
    cout << n << " " << tally[n] << " " << low[n] << " " << 3 * n + low[n]
         << " " << hit[n] << " " << exceptions_[n] << " " << closed[n] << "\n";
  cout << "independent sets " << total << endl;
  ternary();
}
