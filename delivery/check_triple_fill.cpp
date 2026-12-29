#include "cyclic_cut.h"
#include "tri_slice.h"
#include <sstream>
using namespace Stacking;
using LL = long long;
using B = unsigned char;
LL ntr = 0, nh = 0, visits = 0, colnodes = 0, biggest = 0;
string output;
bool raw;
struct Triple {
  Slice u[3];
  const Slice *a;
  Pair b, c;
  bool read(istream &in) {
    if (raw) {
      int h[3];
      if (!(in >> h[0] >> h[1] >> h[2]))
        return false;
      for (int j = 0; j < 3; j++) {
        string s;
        in >> s;
        assert(in);
        u[j].build(h[j], 0, 0, 0, s);
        for (int k = 0; k < j; k++)
          for (auto &x : u[j].cells)
            assert(u[k].z[x[0]][x[1]][x[2]] != x[3]);
      }
      return true;
    }

    int i;
    if (!(in >> i >> b.b >> c.b))
      return false;
    a = &all.at(i);
    b.a = c.a = i;
    for (Pair *x : {&b, &c}) {
      for (int &v : x->p)
        in >> v;
      for (int &v : x->h)
        in >> v;
      assert(in);
      x->expand();
    }
    return true;
  }
  const Slice *at(int k) const {
    return raw ? &u[k] : (k == 0 ? a : k == 1 ? &b.v : &c.v);
  }
} cur;
int id(W p) {
  int w = 0;
  for (int x : p)
    w = w * 7 + x;
  return w;
}
W input(int w) { return {w / 343, w / 49 % 7, w / 7 % 7, w % 7}; }
W ordinary(int w) { return {w / 216, w / 36 % 6, w / 6 % 6, w % 6}; }
struct Color {
  int chosen[2401], where[2401], cells[972];
  int neighbors[972][8], extra[3];
  B mask[973][972];
  int used[972];
  void result() {
    ofstream out(output);
    assert(out);
    for (int i = 0; i < 972; i++)
      chosen[cells[i]] = used[i] + 3;
    int n = 0;
    for (int i = 0; i < 2401; i++) {
      auto x = input(i);
      if (count(x.begin(), x.end(), 6) || chosen[i] == 6)
        continue;
      n++;
      assert(chosen[i] >= 0 && chosen[i] < 6);
      out << chosen[i];
      for (int j : x)
        out << "," << j;
      out << "\n";
    }
    assert(n == 1080);
  }
  bool step(int d, int first, int one) {
    colnodes++;
    if (d == 972) {
      result();
      return true;
    }
    auto &a = mask[d];
    int v = one;
    if (v < 0) {
      for (int i = first; i < 972; i++)
        if (a[i]) {
          if (!(a[i] & (a[i] - 1))) {
            v = i;
            break;
          }
          if (v < 0 || (a[v] == 7 && a[i] < 7))
            v = i;
        }
    }
    assert(v >= 0 && a[v]);
    for (unsigned f = a[v]; f; f &= f - 1) {
      int b = f & -f;
      used[v] = __builtin_ctz(b);
      auto &u = mask[d + 1];
      memcpy(u, a, 972);
      u[v] = 0;
      bool ok = true;
      int k = -1;
      for (int j : neighbors[v])
        if (u[j] & b) {
          u[j] ^= b;
          if (!u[j]) {
            ok = false;
            break;
          }
          if (!(u[j] & (u[j] - 1)))
            k = j;
        }
      if (!ok)
        continue;
      int z = first;
      while (z < 972 && !u[z])
        z++;
      if (step(d + 1, z, k))
        return true;
    }
    return false;
  }
  bool solve(int *path) {
    fill(chosen, chosen + 2401, -1);
    for (int i = 0; i < 3; i++)
      for (auto &x : cur.at(i)->cells) {
        int w = id(x);
        assert(chosen[w] < 0);
        chosen[w] = i;
      }
    for (int i = 0; i < 216; i++) {
      int w = id(ordinary(path[i]));
      assert(chosen[w] < 0);
      chosen[w] = 6;
    }
    fill(where, where + 2401, -1);
    int n = 0;
    for (int w = 0; w < 2401; w++)
      if (chosen[w] < 0) {
        auto x = input(w);
        if (count(x.begin(), x.end(), 6) > 1)
          continue;
        assert(n < 972);
        cells[n] = w;
        where[w] = n++;
      }
    assert(n == 972);
    memset(mask[0], 7, 972);
    for (int i = 0; i < n; i++) {
      for (int j : I) {
        int z = 0;
        W x = input(cells[i]);
        for (x[j] = 0; x[j] < 7; x[j]++) {
          int t = where[id(x)];
          if (t < 0 || t == i)
            continue;
          assert(z < 2);
          neighbors[i][2 * j + z++] = t;
        }
        assert(z == 2);
      }
    }
    mask[0][0] = 1;
    mask[0][neighbors[0][0]] = 2;
    mask[0][neighbors[0][1]] = 4;
    return step(0, 0, 0);
  }
} color;

struct Complete {
  Local::State st[217];
  int path[216];
  LL nodes;
  int forced[5000];
  void fill() {
    nodes = 0;
    auto &v = st[0].a;
    memset(v, 63, sizeof v);
    for (int i = 0; i < 3; i++) {
      auto &s = *cur.at(i);
      for (int j = 0; j < 180; j++) {
        int w = 0;
        for (int x : s.cells[j])
          w = w * 6 + x;
        auto &t = Local::row[w];
        for (int k : I) {
          auto &b = v[t.v[k]];
          assert(b & t.bit[k]);
          b ^= t.bit[k];
        }
      }
    }
    for (auto c : v)
      assert(__builtin_popcount(c) >= 3);
  }
  bool visit(int depth = 0, int high = 0, int start = 0, int shortcut = -1) {
    nodes++;
    if (depth == 216) {
      ++nh;
      return color.solve(path);
    }
    const auto &a = st[depth].a;
    while (high && !a[forced[high - 1]])
      high--;
    int k = high ? forced[--high] : shortcut;
    if (k < 0) {
      int best = 7;
      for (int j = start; j < 864; j++)
        if (a[j]) {
          int m = __builtin_popcount(a[j]);
          if (m < best) {
            best = m;
            k = j;
            if (m <= 2)
              break;
          }
        }
      assert(k >= 0);
    }
    assert(a[k]);
    for (unsigned val = a[k]; val; val &= val - 1) {
      // Competing rows differ from the chosen row in one of four
      // coordinates. Remove the other three incidences of each.
      int w = Local::by[k][__builtin_ctz(val)];
      const auto &q = Local::row[w];
      auto &b = st[depth + 1].a;
      memcpy(b, a, sizeof(b));
      int nx = high, pair = -1;
      bool ok = true;
      for (int i : Local::I) {
        int v = q.v[i];
        b[v] = 0;
        for (unsigned r = a[v] ^ q.bit[i]; r; r &= r - 1) {
          auto &p = Local::row[Local::by[v][__builtin_ctz(r)]];
          for (int s : Local::I)
            if (s != i) {
              int h = p.v[s];
              unsigned m = b[h] ^ p.bit[s];
              if (!m) {
                ok = false;
                break;
              }
              b[h] = m;
              if (!(m & (m - 1)))
                forced[nx++] = h;
              else if (__builtin_popcount(m) == 2)
                pair = h;
            }
          if (!ok)
            break;
        }
        if (!ok)
          break;
      }
      if (!ok)
        continue;
      path[depth] = w;
      int low = start;
      while (low < 864 && !b[low])
        low++;
      if (visit(depth + 1, nx, low, pair))
        return true;
    }
    return false;
  }

} complete;
void stats() {
  cout << "tested " << ntr << " cubes " << nh << " visits " << visits << " max "
       << biggest << " color " << colnodes << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
int main(int argc, char **argv) {
  assert(argc >= 4);
  raw = string(argv[1]) == "-";
  if (!raw)
    init(argv[1]);
  Local::init();
  output = argv[3];
  ifstream f(argv[2]);
  assert(f);
  LL beg = argc >= 5 ? atoll(argv[4]) : 0,
     stop = argc >= 6 ? atoll(argv[5]) : 1000000000;
  LL line = 0;
  while (line < stop && cur.read(f)) {
    if (line++ < beg)
      continue;
    for (auto &x : cur.at(1)->cells)
      assert(cur.at(2)->z[x[0]][x[1]][x[2]] != x[3]);
    complete.fill();
    bool yes = complete.visit();
    visits += complete.nodes;
    biggest = max(biggest, complete.nodes);
    ntr++;
    if (yes) {
      cout << "answer at " << line - 1 << endl;
      stats();
      return 0;
    }
    if (ntr < 5 || !(ntr % 1000))
      stats();
  }
  assert(line == stop || f.eof());
  stats();
}
