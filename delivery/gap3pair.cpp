#include "diagholes.h"
#include "tri_slice.h"
using namespace Cycles;
using Stacking::comp;
using Stacking::group;
using Stacking::inv;
using Stacking::num;
using Stacking::Pair;
using Stacking::Slice;
namespace {
using B = unsigned char;
struct M {
  W p = I, h{};
  M after(const M &b) const {
    M x;
    for (int i : I)
      x.p[i] = b.p[p[i]], x.h[i] = comp[h[i]][b.h[p[i]]];
    return x;
  }
  M reverse() const {
    M x;
    for (int i : I)
      x.p[p[i]] = i, x.h[p[i]] = inv[h[i]];
    return x;
  }
  bool operator<(const M &b) const { return p != b.p ? p < b.p : h < b.h; }
};
struct Source {
  Slice u;
  W a;
  int tag, raw;
  string s;
  vector<M> aut;
  void build(int id, int h, int k, const string &str) {
    tag = h;
    raw = k;
    s = str;
    u.build(id, 0, 0, 0, s);
    for (int i : I) {
      Sq x;
      x.fill(6);
      for (int j = 0; j < 36; j++) {
        auto &w = u.cells[180 + 36 * i + j];
        assert(w[i] == 6);
        int b = w[slots[i][0]], d = 3 - b % 3, c = w[slots[i][1]],
            z = shift(w[slots[i][2]], d);
        B &v = x[6 * (b / 3) + shift(c, d)];
        assert(v == 6 || v == z);
        v = z;
      }
      a[i] = which.at(key(x));
    }
    assert(a[0] == 0 || a[0] == 27);
  }
};
struct Base {
  B v[3];
};
using T = uint16_t;
T trans[648][18][18];
uint32_t diff[648][648], equalmask[648][648];
vector<Base> allow[2][648], samebase[2][648];
int perms[2][18];
void init() {
  for (int j = 0; j < 18; j++)
    for (int e = 0; e < 2; e++) {
      L q{};
      for (int i : F)
        q[i] = cg[j][cg[18 * e][i]];
      perms[e][j] = num(q);
    }
  for (int i = 0; i < 648; i++) {
    for (int b = 0; b < 18; b++)
      for (int c = 0; c < 18; c++) {
        Order g;
        g.f[2] = cg[b];
        g.f[3] = cg[c];
        trans[i][b][c] = g.act(0, i);
      }
  }
  for (int i = 0; i < 648; i++) {
    auto &x = squares[i];
    for (int a = 0; a < 18; a++) {
      Order g;
      g.f[1] = cg[a];
      int r = g.act(0, i);
      equalmask[r][i] |= 1u << a;
      for (int j = 0; j < 648; j++) {
        bool ok = true;
        for (int k = 0; k < 12; k++)
          if (squares[r][k] == squares[j][k]) {
            ok = false;
            break;
          }
        if (ok)
          diff[j][i] |= 1u << a;
      }
    }
  }
  for (int b = 0; b < 648; b++)
    for (int i : {0, 1}) {
      int a = i ? 27 : 0;
      for (B x = 0; x < 18; x++)
        for (B y = 0; y < 18; y++)
          for (B z = 0; z < 18; z++) {
            int k = trans[b][y][z];
            if (equalmask[a][k] >> x & 1)
              samebase[i][b].push_back(Base{x, y, z});
            if (diff[a][k] >> x & 1)
              allow[i][b].push_back(Base{x, y, z});
          }
    }
}
LL outer = 0, gaps = 0, survive = 0, printed = 0;
ofstream fout;
vector<Source> lib;
bool minimal(const M &t, const Source &a, const Source &b) {
  for (const M &g : a.aut) {
    M x = g.after(t);
    for (const M &h : b.aut) {
      M y = x.after(h);
      if (y < t || (&a == &b && y.reverse() < t))
        return false;
    }
  }
  return true;
}
template <bool match> bool run(Source &b, int lim) {
  W p = I;
  do {
    Slice y;
    y.reorder(b.u, p);
    for (int e = 0; e < 2; e++) {
      Order g;
      g.p = p;
      W z;
      for (int i : I)
        g.f[i] = cg[18 * e];
      for (int i : I)
        z[i] = g.act(i, b.a[p[i]]);
      for (int ia = 0; ia < lim; ia++) {
        auto &a = lib[ia];
        auto &u = a.u;
        int t = a.a[0] != 0;
        auto &list = match ? samebase[t][z[0]] : allow[t][z[0]];
        auto &ok = match ? equalmask : diff;
        uint32_t x[3][18][18];
        if (list.empty())
          continue;
        for (int k : {1, 2, 3})
          for (B s = 0; s < 18; s++)
            for (B d = 0; d < 18; d++)
              x[k - 1][s][d] = ok[a.a[k]][trans[z[k]][s][d]];
        if (!match)
          outer += list.size();
        for (auto &w : list) {
          B f1 = w.v[0], f2 = w.v[1], f3 = w.v[2];
          unsigned m = x[0][f2][f3] & x[1][f1][f3] & x[2][f1][f2];
          for (; m; m &= m - 1) {
            int f0 = __builtin_ctz(m);
            if (!match)
              gaps++;
            W h{perms[e][f0], perms[e][f1], perms[e][f2], perms[e][f3]};
            auto &g0 = group[h[0]];
            auto &g1 = group[h[1]];
            auto &g2 = group[h[2]];
            auto &g3 = group[h[3]];
            int j = 0;
            for (; j < 180; j++) {
              auto &r = y.cells[j];
              if ((u.z[g0[r[0]]][g1[r[1]]][g2[r[2]]] == g3[r[3]]) != match)
                break;
            }
            if (j != 180)
              continue;
            for (int j = 180; j < 324; j++) {
              auto &r = y.cells[j];
              assert((u.z[g0[r[0]]][g1[r[1]]][g2[r[2]]] == g3[r[3]]) == match);
            }
            M h0{p, h};
            if (match) {
              if (&a != &b) {
                cout << "again " << b.raw << " " << ia << "\n";
                return true;
              }
              b.aut.push_back(h0);
              continue;
            }
            survive++;
            if (!minimal(h0, a, b))
              continue;
            printed++;
            fout << ia << " " << b.u.id;
            for (int k : p)
              fout << " " << k;
            for (int k : h)
              fout << " " << k;
            fout << "\n";
          }
        }
      }
    }
  } while (next_permutation(p.begin(), p.end()));
  return false;
}
} // namespace
int main(int argc, char **argv) {
  assert(argc >= 4);
  pairs();
  {
    ofstream empty(argv[2]);
    assert(empty);
  }
  Stacking::init(argv[2]);
  init();
  ofstream dest(argv[2]);
  assert(dest);
  fout.open(argv[3]);
  assert(fout);
  ifstream f(argv[1]);
  assert(f);
  int id, r;
  string s;
  int count = 0;
  while (f >> id >> r >> s) {
    assert(count++ == id);
    int n = lib.size();
    lib.emplace_back();
    auto &b = lib.back();
    b.build(n, r, id, s);
    if (run<true>(b, n + 1)) {
      lib.pop_back();
      continue;
    }
    assert(!b.aut.empty());
    dest << n << " " << r << " " << id << " " << b.aut.size() << " " << s
         << "\n";
    cout << "entry " << n << " " << r << " " << id << " aut " << b.aut.size()
         << " holes";
    for (int k : b.a)
      cout << " " << k;
    cout << endl;
  }
  assert(f.eof());
  dest.close();
  cout << "raw " << count << " unique " << lib.size() << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  for (int i = 0; i < int(lib.size()); i++) {
    run<false>(lib[i], i + 1);
    fout.flush();
    if (!(i % 10) || i + 1 == int(lib.size()))
      cout << "done " << i + 1 << " masks " << outer << " valid " << gaps
           << " pairs " << survive << " unique " << printed << " time "
           << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  return 0;
}
