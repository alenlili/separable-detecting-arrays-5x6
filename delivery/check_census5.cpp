#include "point5.h"
using namespace Pointed;
namespace Catalog {
using U = uint64_t;
using LL = long long;
using Col = array<U, 2>;
using Ids = array<int, 5>;
struct Square {
  int a[25];
  Col mask{};
  void set(int p, int s) {
    a[p] = s;
    int v = 5 * p + s;
    mask[v >> 6] |= U(1) << (v & 63);
  }
  bool hits(const Square &b) const {
    return (mask[0] & b.mask[0]) | (mask[1] & b.mask[1]);
  }
  bool reduced() const {
    for (int x : ord)
      if (a[x] != x || a[5 * x] != x)
        return false;
    return true;
  }
};
vector<Square> ls;
int tab[25], used[5];
void row(int d) {
  if (d == 5) {
    Square s;
    for (int p = 0; p < 25; p++)
      s.set(p, tab[p]);
    ls.push_back(s);
    return;
  }
  B r = ord;
  do {
    bool ok = true;
    for (int i : ord)
      if (used[i] >> r[i] & 1)
        ok = false;
    if (ok) {
      for (int i : ord) {
        tab[5 * d + i] = r[i];
        used[i] ^= 1 << r[i];
      }
      row(d + 1);
      for (int i : ord)
        used[i] ^= 1 << r[i];
    }
  } while (next_permutation(r.begin(), r.end()));
}
struct Cube {
  Col mask[5];
  string s;
  bool hits(const Cube &w) const {
    for (int j : ord)
      if ((mask[j][0] & w.mask[j][0]) | (mask[j][1] & w.mask[j][1]))
        return true;
    return false;
  }
};
struct Matrix {
  vector<U> v;
  int stride;
  void init(int a, int b) {
    stride = (b + 63) / 64;
    v.assign(a * stride, 0);
  }
  void set(int i, int j) { v[stride * i + (j >> 6)] |= U(1) << (j & 63); }
  U *operator[](int i) { return &v[stride * i]; }
  template <class T> void build(vector<T> &A, vector<T> &B) {
    init(A.size(), B.size());
    for (int i = 0; i < int(A.size()); i++)
      for (int j = 0; j < int(B.size()); j++)
        if (!A[i].hits(B[j]))
          set(i, j);
  }
};

void emit(ostream &f, const string &s, int same, int count) {
  assert(same > 0 && count % same == 0);
  for (int i = 0; i < int(s.size()); i += 5)
    f << s.substr(i, 5) << " ";
  f << " " << same << " " << count / same << "\n";
}
vector<string> first;
vector<int> firstweight;
unordered_map<string, vector<Move>> toFirst;
set<string> extensions;
Move inverse(const Move &m) {
  Move q;
  for (int i : ax) {
    q.p[m.p[i]] = i;
    for (int j : ord)
      q.f[m.p[i]][m.f[i][j]] = j;
  }
  return q;
}
Move composite(const Move &u, const Move &v) {
  Move q;
  for (int i : ax) {
    q.p[i] = v.p[u.p[i]];
    for (int j : ord)
      q.f[i][j] = u.f[i][v.f[u.p[i]][j]];
  }
  return q;
}
// All reduced ternary quasigroups of order five, before taking orbits.
void ternary(ostream &out) {
  set<string> reduced;
  for (auto &r : ls)
    if (r.reduced()) {
      vector<Square> options[5];
      for (auto &s : ls)
        if (!s.hits(r))
          options[s.a[0]].push_back(s);
      for (auto &a : options[1])
        for (auto &b : options[2])
          if (!a.hits(b))
            for (auto &c : options[3])
              if (!b.hits(c) && !a.hits(c)) {
                string s(125, '0');
                for (int j = 0; j < 25; j++) {
                  s[j] += r.a[j];
                  s[j + 25] += a.a[j];
                  s[j + 50] += b.a[j];
                  s[j + 75] += c.a[j];
                  s[j + 100] += 10 - r.a[j] - a.a[j] - b.a[j] - c.a[j];
                }
                assert(reduced.insert(s).second);
              }
    }
  assert(reduced.size() == 40246);
  for (auto &s : reduced)
    if (!toFirst.count(s)) {
      auto v = points(s);
      int count = 0, same = 0;
      size_t st = toFirst.size();
      for (int i : ax)
        for (int k : ord)
          each(v, i, k, [&](const string &t, Move &m) {
            assert(t >= s && reduced.count(t));
            toFirst[t].push_back(inverse(m));
            if (t == s) {
              count++;
              same += m.p == ax;
            }
          });
      int num = toFirst.size() - st;
      assert(num * count == 72000);
      emit(out, s, same, count);
      first.push_back(s);
      firstweight.push_back(num);
    }
  assert(first.size() == 15 && toFirst.size() == reduced.size());
  cout << "reduced order-5 cubes " << reduced.size() << " classes "
       << first.size() << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
// A neighbor of a ternary quasigroup consists of five mutually
// disjoint squares. In position i the square must avoid layer i of
// the given quasigroup. Matrix entries are disjointness indicators.
struct Avoid {
  vector<Square> layer[5];
  vector<Cube> candidates[5];
  Matrix ok[5][5];
  Ids path;
  LL steps[5] = {};
  void dfs(int d) {
    auto &m = ok[0][d];
    for (int j = 0; j < m.stride; j++) {
      U k = m[path[0]][j];
      for (int i = 1; i < d; i++)
        k &= ok[i][d][path[i]][j];
      for (; k; k &= k - 1) {
        path[d] = 64 * j + __builtin_ctzll(k);
        steps[d]++;
        if (d < 4)
          dfs(d + 1);
        else {
          Cube v;
          v.s.resize(125);
          for (int i : ord) {
            auto &u = layer[i][path[i]];
            v.mask[i] = u.mask;
            for (int j = 0; j < 25; j++)
              v.s[25 * i + j] = char('0' + u.a[j]);
          }
          candidates[layer[0][path[0]].a[0]].push_back(v);
        }
      }
    }
  }
  void generate(string s) {
    for (int i : ord) {
      Square t;
      for (int j = 0; j < 25; j++)
        t.set(j, s[25 * i + j] - '0');
      for (auto &r : ls)
        if (!t.hits(r))
          layer[i].push_back(r);
    }
    for (int i : ord)
      for (int j : ord)
        if (i < j)
          ok[i][j].build(layer[i], layer[j]);
    for (int i = 0; i < int(layer[0].size()); i++)
      path[0] = i, dfs(1);
  }
  // Choose new layers marked 1,2,3 at input 000. Layer 4 is the
  // pointwise complement of these layers and the initial layer.
  LL complete(const string &s) {
    for (int i = 1; i <= 3; i++)
      for (int j = i + 1; j <= 3; j++)
        ok[i][j].build(candidates[i], candidates[j]);
    LL n = 0;
    for (int a = 0; a < int(candidates[1].size()); a++) {
      auto &m = ok[1][2], &p = ok[1][3], &q = ok[2][3];
      for (int i = 0; i < m.stride; i++)
        for (U w = m[a][i]; w; w &= w - 1) {
          int b = i * 64 + __builtin_ctzll(w);
          for (int j = 0; j < p.stride; j++)
            for (U g = p[a][j] & q[b][j]; g; g &= g - 1) {
              int c = 64 * j + __builtin_ctzll(g);
              string v = s + candidates[1][a].s + candidates[2][b].s +
                         candidates[3][c].s;
              for (int k = 0; k < 125; k++) {
                int e = 10;
                for (int h = 0; h < 4; h++)
                  e -= v[125 * h + k] - '0';
                assert(e >= 0 && e < 5);
                v += char('0' + e);
              }
              assert(extensions.insert(v).second);
              n++;
            }
        }
    }
    return n;
  }
};

// Every normalized extension of a given four-dimensional cube is obtained
// by choosing one of the 25 slices, normalizing the slice, and assigning
// the other layer numbers from the value on the common input (0,0,0).
void quaternary(ostream &out) {
  set<string> used;
  int classes = 0;
  LL reduced = 0;
  for (auto &s : extensions)
    if (!used.count(s)) {
      int count = 0, same = 0;
      for (int i : ord) {
        vector<A> v[5];
        for (int t = 0; t < 625; t++) {
          B w = {t / 125, t / 25 % 5, t / 5 % 5, t % 5, s[t] - '0'};
          A q;
          int k = 0;
          for (int j : ord)
            if (j != i)
              q[k++] = w[j];
          v[w[i]].push_back(q);
        }
        for (int k : ord) {
          Form l;
          l.setup(v[k], ax);
          Move raw;
          string z;
          B f = ord;
          swap(f[0], f[l.z[0][0][0]]);
          l.reduce(z, raw, 0, 0, 0, f);
          for (auto &h : toFirst.at(z)) {
            Move m = composite(h, raw);
            string a(625, '?');
            for (int b : ord) {
              string r(125, '?');
              for (auto t : v[b]) {
                A x = m.apply(t);
                r[key(x)] = char('0' + x[3]);
              }
              int t = r[0] - '0';
              assert(t >= 0 && t < 5);
              a.replace(125 * t, 125, r);
            }
            assert(a >= s && extensions.count(a));
            used.insert(a);
            if (a == s) {
              count++;
              same += i == 0 && m.p == ax;
            }
          }
        }
      }
      assert(count > 0 && 1800000 % count == 0);
      reduced += 1800000 / count;
      emit(out, s, same, count);
      classes++;
    }
  cout << "order-5 four-cubes " << reduced << " classes " << classes << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  assert(classes == 86 && used.size() == extensions.size() &&
         reduced == 31503556);
}
void run(int argc, char **argv) {
  assert(argc == 3);
  ofstream a(argv[1]), b(argv[2]);
  assert(a && b);
  row(0);
  assert(ls.size() == 161280);
  ternary(a);
  a.close();
  assert(a);
  LL total = 0;
  for (int i = 0; i < 15; i++) {
    auto &s = first[i];
    assert(s[0] == '0');
    Avoid A;
    A.generate(s);
    LL n = A.complete(s);
    total += n * firstweight[i];
    cout << "id " << i << " multiplicity " << firstweight[i] << " disjoint "
         << A.steps[4] << " extensions " << n << " total " << total << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
  }
  cout << "normalized extensions " << extensions.size() << endl;
  assert(total == 31503556);
  quaternary(b);
  b.close();
  assert(b);
}
} // namespace Catalog
int main(int argc, char **argv) { Catalog::run(argc, argv); }
