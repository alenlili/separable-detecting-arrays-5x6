#include "diagholes.h"
#include <cstdlib>
#include <map>
using namespace Cycles;
namespace {
using B = unsigned char;
V tri[343];
int moveby(int x, int j) { return x == 6 ? 6 : shift(x, j); }
V turn(V x, int e) {
  for (int &b : x)
    b = moveby(b, e);
  return x;
}
int num(V x) { return 49 * x[0] + 7 * x[1] + x[2]; }
int nrm(V x) { return min({num(x), num(turn(x, 1)), num(turn(x, 2))}); }
int whichorb[343];
struct Orb {
  V words, match;
};
vector<Orb> space;
struct Set {
  U a = 0, b = 0;
  void include(int k) {
    if (k < 64)
      a |= 1ULL << k;
    else
      b |= 1ULL << (k - 64);
  }
  bool test(int k) const { return (k < 64 ? a >> k : b >> (k - 64)) & 1; }
  bool hits(Set y) const { return (a & y.a) || (b & y.b); }
  Set operator|(Set y) const { return {a | y.a, b | y.b}; }
  bool operator<(const Set &v) const { return a != v.a ? a < v.a : b < v.b; }
};
struct Layer {
  Set mask;
  array<B, 16> list;
};
Layer temp;
vector<Layer> all, lib;
vector<int> options[48];
U cover[108];
void gen(U v, int d) {
  if (!v) {
    assert(d == 16);
    all.push_back(temp);
    return;
  }
  int j = __builtin_ctzll(v);
  for (int k : options[j]) {
    if (cover[k] & ~v)
      continue;
    temp.list[d] = k;
    Set m = temp.mask;
    temp.mask.include(k);
    gen(v ^ cover[k], d + 1);
    temp.mask = m;
  }
}
int req(int x, int y) { return x * 7 + y; }
void start() {
  int joint[49];
  int n = 0;
  for (int i = 0; i < 48; i++) {
    int x = i / 7, y = i % 7;
    int k = min(
        {i, req(moveby(x, 1), moveby(y, 1)), req(moveby(x, 2), moveby(y, 2))});
    joint[i] = i == k ? n++ : joint[k];
  }
  assert(n == 16);
  for (int t = 0; t < 343; t++) {
    V x{t / 49, t / 7 % 7, t % 7};
    tri[t] = x;
    if (count(x.begin(), x.end(), 6) > 1 || t != nrm(x))
      continue;
    Orb s{};
    int k = space.size();
    for (int i : J) {
      whichorb[s.words[i] = num(turn(x, i))] = k;
      int j = 16 * i + joint[req(x[(i + 1) % 3], x[(i + 2) % 3])];
      s.match[i] = j;
      cover[k] |= 1ULL << j;
      options[j].push_back(k);
    }
    space.push_back(s);
  }
  assert(space.size() == 108);
  gen((1ULL << 48) - 1, 0);
  cout << "orbits " << space.size() << " invariant " << all.size() << endl;
  assert(all.size() == 42768);
}
using Act = array<B, 108>;
vector<Act> stab;
Set excluded;
vector<V> chain;
using Id = unsigned short;
vector<vector<Id>> action;
void prepare(int h) {
  excluded = {};
  for (int x : F)
    for (int y : F)
      excluded.include(whichorb[num({x, y, get(squares[h], x, y)})]);
  lib.clear();
  stab.clear();
  action.clear();
  map<Set, int> index;
  for (auto &m : all)
    if (!m.mask.hits(excluded)) {
      assert(!index.count(m.mask));
      index[m.mask] = lib.size();
      lib.push_back(m);
    }
  assert(lib.size() < 65535);
  Order a;
  do {
    for (int e : {0, 18})
      for (int i = e; i < e + 18; i++)
        for (int j = e; j < e + 18; j++)
          for (int k = e; k < e + 18; k++) {
            if (cg[i][0] % 3)
              continue;
            a.f[1] = cg[i];
            a.f[2] = cg[j];
            a.f[3] = cg[k];
            if (a.act(0, h) != h)
              continue;
            Act u{};
            for (int r = 0; r < 108; r++) {
              V x = tri[space[r].words[0]], y;
              for (int d : J) {
                int l = d + 1, z = x[a.p[l] - 1];
                y[d] = z == 6 ? 6 : a.f[l][z];
              }
              u[r] = whichorb[num(y)];
            }
            stab.push_back(u);
          }
  } while (next_permutation(a.p.begin() + 1, a.p.end()));
  assert(stab.size() * 3 * weight[h ? 1 : 0] == 12 * 18 * 18 * 18);
  action.resize(lib.size());
  for (int i = 0; i < int(lib.size()); i++)
    for (auto &g : stab) {
      Set m;
      for (B v : lib[i].list)
        m.include(g[v]);
      action[i].push_back(index.at(m));
    }
  cout << "square " << h << " T " << lib.size() << " action " << stab.size()
       << endl;
}
LL nodes = 0, checks = 0, raw = 0, canon = 0, types[3] = {};
ofstream out;
int chosen[3], root;
int words[144], role[343];
B adj[144][6], ct[144], by[144][3];
struct Engine {
  B st[145][144];
  int path[144];
  void mark() {
    int mode = -1;
    for (int i = 0; i < 144; i++) {
      int j = role[num(turn(tri[words[i]], 1))];
      int e = (path[j] + 3 - path[i]) % 3;
      if (mode < 0)
        mode = e;
      if (mode != e) {
        mode = 3;
        break;
      }
    }
    int kind = mode == 3 ? 0 : (mode == 0 ? 1 : 2);
    LL n = types[0] + types[1] + types[2];
    types[kind]++;
    string s;
    auto add = [&](int d, int w) {
      V q = tri[w];
      if (count(q.begin(), q.end(), 6))
        return;
      s += '0' + d;
      for (int a : q)
        s += '0' + a;
    };
    for (int i : J)
      for (int k : lib[chosen[i]].list)
        for (int w : space[k].words)
          add(i, w);
    for (int i = 0; i < 144; i++)
      add(3 + (mode == 2 ? 2 : 1) * path[i] % 3, words[i]);
    assert(s.size() == 720);
    out << n << " " << kind << " " << root << " " << canon << " " << s << "\n";
  }
  void step(int d, int first, int single) {
    nodes++;
    if (d == 144) {
      mark();
      return;
    }
    const auto &a = st[d];
    int v = single;
    if (v < 0) {
      for (int i = first; i < 144; i++)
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
    for (unsigned c = a[v]; c; c &= c - 1) {
      int bit = c & -c;
      auto &b = st[d + 1];
      memcpy(b, a, 144);
      b[v] = 0;
      int next = -1;
      bool ok = true;
      for (int j : adj[v])
        if (b[j] & bit) {
          b[j] ^= bit;
          if (!b[j]) {
            ok = false;
            break;
          }
          if (!(b[j] & (b[j] - 1)))
            next = j;
        }
      if (!ok)
        continue;
      path[v] = __builtin_ctz(bit);
      int z = first;
      while (z < 144 && !b[z])
        z++;
      step(d + 1, z, next);
    }
  }
  void solve(Set used) {
    int n = 0;
    memset(ct, 0, sizeof ct);
    for (int r = 0; r < 108; r++)
      if (!used.test(r))
        for (int w : space[r].words) {
          words[n] = w;
          role[w] = n;
          for (int i : J) {
            auto &x = tri[w];
            int k = i * 48 + req(x[(i + 1) % 3], x[(i + 2) % 3]);
            assert(ct[k] < 3);
            by[k][ct[k]++] = n;
          }
          n++;
        }
    assert(n == 144);
    for (int i = 0; i < 144; i++) {
      assert(ct[i] == 3);
      int w = words[i], p = 0;
      for (int j : J) {
        auto &x = tri[w];
        int k = j * 48 + req(x[(j + 1) % 3], x[(j + 2) % 3]);
        for (int a : by[k])
          if (a != i)
            adj[i][p++] = a;
      }
      assert(p == 6);
    }
    memset(st[0], 7, 144);
    for (int i : J)
      st[0][by[0][i]] = 1 << i;
    step(0, 0, by[0][0]);
  }
} solver;
bool first(int a, int b, int c) {
  V x{a, b, c};
  for (int i = 0; i < int(stab.size()); i++) {
    V y{action[a][i], action[b][i], action[c][i]};
    if (y[0] > a && y[1] > a && y[2] > a)
      continue;
    sort(y.begin(), y.end());
    if (y < x)
      return false;
  }
  return true;
}
void enumerate(int h) {
  root = h;
  prepare(h);
  int n = lib.size();
  LL sum = 0;
  vector<int> minid;
  for (auto &v : action)
    minid.push_back(*min_element(v.begin(), v.end()));
  int nr = 0;
  for (int a = 0; a < n; a++)
    if (minid[a] == a) {
      nr++;
      vector<int> cand;
      for (int b = a + 1; b < n; b++)
        if (minid[b] >= a && !lib[a].mask.hits(lib[b].mask))
          cand.push_back(b);
      for (int i = 0; i < int(cand.size()); i++)
        for (int j = i + 1; j < int(cand.size()); j++) {
          int b = cand[i], c = cand[j];
          checks++;
          if (lib[b].mask.hits(lib[c].mask))
            continue;
          raw++;
          if (!first(a, b, c))
            continue;
          canon++;
          int d = 0;
          for (int k = 0; k < int(stab.size()); k++) {
            V x{action[a][k], action[b][k], action[c][k]};
            sort(x.begin(), x.end());
            d += x == V{a, b, c};
          }
          assert(d && stab.size() % d == 0);
          sum += stab.size() / d;
          chosen[0] = a;
          chosen[1] = b;
          chosen[2] = c;
          solver.solve(excluded | lib[a].mask | lib[b].mask | lib[c].mask);
        }
      if (!(nr % 50))
        cout << "first " << nr << " checks " << checks << " triples " << raw
             << " canon " << canon << " nodes " << nodes << " hits " << types[0]
             << " " << types[1] << " " << types[2] << " time "
             << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  cout << "finished " << h << " first " << nr << " sum " << sum << " checks "
       << checks << " triples " << raw << " canon " << canon << " nodes "
       << nodes << " hits " << types[0] << " " << types[1] << " " << types[2]
       << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace
int main(int argc, char **argv) {
  assert(argc == 2);
  out.open(argv[1]);
  assert(out);
  pairs();
  start();
  enumerate(0);
  enumerate(27);
  return 0;
}
