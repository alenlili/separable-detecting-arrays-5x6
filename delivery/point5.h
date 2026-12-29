#ifndef POINTED5_H
#define POINTED5_H
#ifdef NDEBUG
#error Enable assertions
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
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
namespace Pointed {
using A = array<int, 4>;
using B = array<int, 5>;
constexpr B ord = {0, 1, 2, 3, 4};
constexpr A ax = {0, 1, 2, 3};
struct Move {
  A p;
  B f[4];
  A apply(A w) const {
    A u;
    for (int j : ax)
      u[j] = f[j][w[p[j]]];
    return u;
  }
};
int key(A v) { return 25 * v[0] + 5 * v[1] + v[2]; }
vector<A> points(string s) {
  assert(s.size() == 125);
  vector<A> r;
  for (int i = 0; i < 125; i++) {
    int t = s[i] - '0';
    assert(t >= 0 && t < 5);
    r.push_back({i / 25, i / 5 % 5, i % 5, t});
  }
  return r;
}
// The coordinates are (layer, x, y, output). At the chosen
// (k,a,b), move the output to zero. Along each of the three axes
// the new input label is then determined by the new output label.
struct Form {
  A p;
  int z[5][5][5];
  void setup(const vector<A> &v, A h) {
    p = h;
    bool mark[125] = {};
    for (auto &x : v) {
      int a = x[h[0]], b = x[h[1]], c = x[h[2]], d = x[h[3]];
      z[a][b][c] = d;
      assert(!mark[25 * a + 5 * b + c]);
      mark[25 * a + 5 * b + c] = true;
    }
  }
  void reduce(string &out, Move &m, int k, int a, int b, B f) const {
    assert(f[z[k][a][b]] == 0);
    m.p = p;
    for (int i : ord) {
      m.f[0][i] = f[z[i][a][b]];
      m.f[1][i] = f[z[k][i][b]];
      m.f[2][i] = f[z[k][a][i]];
    }
    m.f[3] = f;
    out.resize(125);
    for (int i : ord)
      for (int j : ord) {
        int w = 25 * m.f[0][i] + 5 * m.f[1][j];
        for (int t : ord)
          out[w + m.f[2][t]] = char('0' + f[z[i][j][t]]);
      }
  }
};
template <class F> void each(const vector<A> &v, int i, int k, F &&emit) {
  A p = {i, 0, 0, 0};
  int h = 1;
  for (int j : ax)
    if (j != i)
      p[h++] = j;
  Form l;
  Move m;
  string s;
  do {
    l.setup(v, p);
    for (int a : ord)
      for (int b : ord) {
        B f = ord;
        int t = l.z[k][a][b];
        do {
          if (f[t])
            continue;
          l.reduce(s, m, k, a, b, f);
          emit(s, m);
        } while (next_permutation(f.begin(), f.end()));
      }
  } while (next_permutation(p.begin() + 1, p.end()));
}
string canonical(const vector<A> &v, int i, int k,
                 vector<Move> *moves = nullptr) {
  string best(125, '9');
  each(v, i, k, [&](const string &s, Move &m) {
    if (s < best) {
      best = s;
      if (moves)
        moves->clear();
    }
    if (moves && s == best)
      moves->push_back(m);
  });
  return best;
}
string readtable(istream &f, int n, int &aut) {
  string u, s;
  for (int i = 0; i < n / 5; i++) {
    f >> u;
    assert(f && u.size() == 5);
    s += u;
  }
  int a, b;
  f >> a >> b;
  assert(f);
  aut = a * b;
  return s;
}
} // namespace Pointed
#endif
