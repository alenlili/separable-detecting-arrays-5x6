// Last step of the distance-two obstruction. Check a single missing
// projection by exact cover, independently of the generation of B and C.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
struct DLX {
  static const int MAX = 6200;
  int up[MAX], down[MAX], left[MAX], right[MAX], col[MAX], code[MAX];
  int size[865], stack[217], top;
  long long nodes = 0;
  void init(int m) {
    top = m;
    assert(m <= 864);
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

} dlx;
using W = array<int, 4>;
W digits(int x) {
  W r;
  for (int j = 3; j >= 0; j--)
    r[j] = x % 6, x /= 6;
  return r;
}
int projection(const string &s, int p) {
  int v = 0;
  for (int j = 1; j < 5; j++) {
    int a = s[5 * p + j] - '0';
    assert(0 <= a && a < 6);
    v = 6 * v + a;
  }
  return v;
}
void requirements(W w, int *e) {
  for (int i = 0; i < 4; i++) {
    int h = 0;
    for (int j = 0; j < 4; j++)
      if (j != i)
        h = h * 6 + w[j];
    e[i] = 1 + 216 * i + h;
  }
}
int test(const string &c, const string &b) {
  assert(c.size() == 10 && (b.size() == 160 || b.size() == 165));
  int flag[1296] = {};
  for (int i = 0; i < 2; i++)
    flag[projection(c, i)] = -1;
  for (int i = 0; i * 5 < int(b.size()); i++) {
    int u = projection(b, i);
    if (!flag[u])
      flag[u] = 1;
  }
  int occupied[865] = {}, total = 0;
  // A forced word must be used. Keep its four columns, and
  // leave it as the only choice in each of them.
  for (int x = 0; x < 1296; x++)
    if (flag[x] > 0) {
      int h[4];
      requirements(digits(x), h);
      total++;
      for (int v : h)
        assert(!occupied[v]++);
    }
  dlx.init(864);
  for (int x = 0; x < 1296; x++)
    if (flag[x] >= 0) {
      int h[4];
      requirements(digits(x), h);
      if (flag[x] > 0 || !(occupied[h[0]] || occupied[h[1]] || occupied[h[2]] ||
                           occupied[h[3]]))
        dlx.add(x, h, 4);
    }
  auto yes = [](int *, int n) {
    assert(n == 216);
    return true;
  };
  dlx.nodes = 0;
  bool possible = dlx.dfs(0, yes);
  assert(!possible);
  return total;
}
int main(int argc, char **argv) {
  assert(argc == 3);
  long long sum = 0;
  int cnt[3] = {};
  for (int i = 1; i <= 2; i++) {
    ifstream f(argv[i]);
    assert(f);
    string c, b;
    int t;
    while (f >> t >> c >> b) {
      assert(t >= 0 && t < 3 && i == 1);
      int n = test(c, b);
      cnt[t]++;
      sum += dlx.nodes;
      cout << "case " << t << " C " << c << " prescribed " << n << " nodes "
           << dlx.nodes << endl;
    }
    assert(f.eof());
  }
  assert(cnt[0] == 6 && cnt[1] == 1 && cnt[2] == 1);
  cout << "verified 8 rejections; total nodes " << sum << endl;
}
