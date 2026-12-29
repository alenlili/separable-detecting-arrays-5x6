#define main layer_old
#include "check_tri_layer.cpp"
#undef main
// Canonicalize the complete list of paired 180-word slices by trit
// permutations, column permutations, and independent swaps inside each pair.
namespace Normal {
using Cell = array<int, 4>;
using Slice = array<int, 180>;
using Z = uint64_t;
using Four::pw;
using Four::trit;
Cell decode4(int w) { return {w / 216, w / 36 % 6, w / 6 % 6, w % 6}; }
int del(Cell w, int i) {
  int t = 0;
  for (int j : axes)
    if (j != i)
      t = 6 * t + w[j];
  return t;
}
int tid(Cell w, int i) {
  int z = 0;
  for (int j : axes)
    if (j != i)
      z += (w[j] % 3) * pw[j];
  return Four::line[z][i];
}
int parity(Cell w, int i) {
  int s = 0;
  for (int j : axes)
    if (i != j)
      s ^= w[j] / 3;
  return s;
}
struct Chart : Four::Profile {
  int loc[108], active[36];
  Z piv[36] = {};
  int back[36] = {};
  void prepare(int k, int v) {
    setup(k, v);
    int c = 0;
    for (int l = 0; l < 108; l++)
      if (tau[l])
        active[c] = l, loc[l] = c++;
      else
        loc[l] = -1;
    assert(c == 36);
    int count = 0;
    for (int i : axes)
      for (int j : tri) {
        Z mask = 0;
        int y = 1 << (3 * i + j);
        for (int a = 0; a < 36; a++) {
          int l = active[a];
          if (l / 27 != i && trit[Four::cell[l][0]][i] == j)
            mask |= Z(1) << a;
        }
        while (mask) {
          int b = 63 - __builtin_clzll(mask);
          if (!piv[b]) {
            piv[b] = mask;
            back[b] = y;
            count++;
            break;
          }
          mask ^= piv[b];
          y ^= back[b];
        }
      }
    assert(count == 12);
  }
  void minimize(Z &m, int &y) const {
    y = 0;
    for (int i = 35; i >= 0; i--)
      if ((m >> i & 1) && piv[i])
        m ^= piv[i], y ^= back[i];
  }
  Z signs(const Slice &sl) const {
    bool seen[4][216] = {};
    for (int idx : sl)
      for (int i : axes) {
        int x = del(decode4(idx), i);
        assert(!seen[i][x]);
        seen[i][x] = true;
      }
    int tag[36];
    fill_n(tag, 36, -1);
    int n[36] = {};
    Z sig = 0;
    for (int i : axes)
      for (int w = 0; w < 216; w++)
        if (!seen[i][w]) {
          Cell r{};
          int k = 0;
          auto t = decode(w);
          for (int j : axes)
            if (j != i)
              r[j] = t[k++];
          int a = loc[tid(r, i)];
          assert(a >= 0);
          int b = parity(r, i);
          if (tag[a] >= 0)
            assert(tag[a] == b);
          tag[a] = b;
          sig |= Z(b) << a;
          n[a]++;
        }
    for (int k : n)
      assert(k == 4);
    return sig;
  }
};
struct Motion {
  Cell p;
  Trio perm[4];
  int lineMap[36];
  Cell map0(Cell w) const {
    Cell v;
    for (int i : axes)
      v[i] = perm[i][w[p[i]] % 3] + 3 * (w[p[i]] / 3);
    return v;
  }
  bool setup(const Chart &c, const Chart &d) {
    for (int i = 0; i < 36; i++) {
      int l = c.active[i];
      int axis = 0;
      while (p[axis] != l / 27)
        axis++;
      auto v = map0(trit[Four::cell[l][0]]);
      int a = d.loc[tid(v, axis)];
      if (a < 0)
        return false;
      lineMap[i] = a;
    }
    return true;
  }
  Slice apply(const Slice &sl, int y) const {
    Slice ans;
    for (int i = 0; i < 180; i++) {
      auto w = map0(decode4(sl[i]));
      for (int j : axes)
        if (y >> (3 * j + w[j] % 3) & 1)
          w[j] = (w[j] + 3) % 6;
      ans[i] = number(w);
    }
    sort(ans.begin(), ans.end());
    return ans;
  }
  Z image(Z m) const {
    Z a = 0;
    for (; m; m &= m - 1)
      a |= Z(1) << lineMap[low(m)];
    return a;
  }
};
vector<Motion> motions(const Chart &c, const Chart &d) {
  vector<Motion> v;
  Trio vals[6];
  Trio y = tri;
  int n = 0;
  do {
    vals[n++] = y;
  } while (next_permutation(y.begin(), y.end()));
  Motion m;
  m.p = axes;
  do {
    for (int i = 0; i < 1296; i++) {
      auto z = decode4(i);
      for (int j : axes)
        m.perm[j] = vals[z[j]];
      if (m.setup(c, d))
        v.push_back(m);
    }
  } while (next_permutation(m.p.begin(), m.p.end()));
  return v;
}
Slice parse(const string &s) {
  assert(s.size() == 720);
  Slice v;
  for (int i = 0; i < 180; i++) {
    int x = 0;
    for (int j : axes) {
      int a = s[4 * i + j] - '0';
      assert(a >= 0 && a < 6);
      x = 6 * x + a;
    }
    assert(i == 0 || x > v[i - 1]);
    v[i] = x;
  }
  return v;
}
string write(const Slice &v) {
  string s;
  for (int i : v)
    for (int a : decode4(i))
      s += char('0' + a);
  return s;
}
using Key = pair<int, int>;
using DB = map<Key, vector<Slice>>;
void run(string name, string out) {
  Four::init();
  ifstream f(name);
  ofstream g(out);
  assert(f && g);
  DB db;
  int x, h, l, c0, c1, c2;
  string s;
  while (f >> x >> h >> l >> c0 >> c1 >> c2 >> s)
    db[{x, h}].push_back(parse(s));
  assert(f.eof());
  map<Key, map<Slice, int>> reps;
  int n = 0, orig = 0;
  for (auto &p : db) {
    Key k = p.first;
    Chart a;
    a.prepare(k.first, k.second);
    for (auto &q : db) {
      Key z = q.first;
      Chart b;
      b.prepare(z.first, z.second);
      auto mv = motions(a, b);
      if (mv.empty())
        continue;
      int before = reps[z].size();
      for (auto &sl : p.second) {
        Z m = a.signs(sl), best = ~Z(0);
        Slice bestv{};
        orig++;
        for (auto &u : mv) {
          Z w = u.image(m);
          int y;
          b.minimize(w, y);
          if (w > best)
            continue;
          Slice r = u.apply(sl, y);
          if (w < best || r < bestv)
            best = w, bestv = r;
        }
        assert(b.signs(bestv) == best);
        reps[z][bestv]++;
      }
      cout << k.first << " " << k.second << " to " << z.first << " " << z.second
           << " motions " << mv.size() << " rows " << p.second.size()
           << " reps " << reps[z].size() - before << endl;
      break;
    }
  }
  for (auto &p : reps)
    for (auto &q : p.second) {
      g << n++ << " " << p.first.first << " " << p.first.second << " "
        << q.second << " " << write(q.first) << "\n";
    }
  cout << "original " << orig << " normal " << n << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Normal
#ifndef TRI_LIBRARY
int main(int argc, char **argv) {
  assert(argc == 3);
  Normal::run(argv[1], argv[2]);
  return 0;
}
#endif
