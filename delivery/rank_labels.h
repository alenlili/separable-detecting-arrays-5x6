#pragma once
// Include after census6.cpp. The selected gap class is the output of a Latin
// square on A,B.
namespace LowTables {
using namespace Census;
using Short = unsigned short;
using Board = array<Short, 36>;
using Vec = array<int, 36>;
U bits[4320];
int omitted[4320][2];
int dict[16384];
inline int slot(U v) {
  int s = (v * 0x9E3779B97F4A7C15ULL) >> (64 - 14);
  while (dict[s] >= 0 && bits[dict[s]] != v)
    s = (s + 1) & 16383;
  return s;
}
int id(U v) {
  int i = dict[slot(v)];
  assert(i >= 0);
  return i;
}
struct Action {
  Par h;
  int index[2][36];
  Short move[4320];
  void prepare(Par p) {
    h = p;
    assert(h.p[2] == 2);
    for (int a : J)
      for (int b : J) {
        int u = h.f[2][a], v = h.f[2][b];
        index[0][6 * u + v] = 6 * a + b;
        index[1][6 * v + u] = 6 * a + b;
      }
    for (int i = 0; i < 4320; i++) {
      U y = 0;
      for (U x = bits[i]; x; x &= x - 1) {
        int k = __builtin_ctzll(x), a = k / 6, b = k % 6;
        if (h.p[0])
          swap(a, b);
        y |= U(1) << (6 * h.f[0][a] + h.f[1][b]);
      }
      move[i] = id(y);
    }
  }
  Board act(const Board &v, int tr = 0) const {
    Board x;
    for (int i = 0; i < 36; i++)
      x[i] = move[v[index[tr][i]]];
    return x;
  }
  void minimize(Board &x, const Board &v, int tr) const {
    int i = 0;
    for (; i < 36; i++) {
      Short z = move[v[index[tr][i]]];
      if (z > x[i])
        return;
      if (z < x[i])
        break;
    }
    for (; i < 36; i++)
      x[i] = move[v[index[tr][i]]];
  }
};
struct Type {
  Sq L;
  vector<Action> group;
  U pile[6];
  set<Board> found;
};
Type types[17];
int label[12][3];
Par change[12][3];
int numTypes;
void prepare() {
  fill(dict, dict + 16384, -1);
  for (int p = 0; p < 720; p++)
    for (int a : J) {
      int i = 6 * p + a;
      omitted[i][0] = a;
      omitted[i][1] = perm[p][a];
      bits[i] = masks[p] ^ (U(1) << (6 * a + perm[p][a]));
      int h = slot(bits[i]);
      assert(dict[h] < 0);
      dict[h] = i;
    }
  classes();
  for (int i = 0; i < 12; i++) {
    for (int a : I) {
      int least = a;
      for (auto &h : Census::aut[i])
        least = min(least, h.p[a]);
      Par h;
      h.p = I;
      swap(h.p[2], h.p[least]);
      for (auto &j : h.f)
        j = J;
      if (least == a) {
        int k = numTypes++;
        assert(k < 17);
        label[i][a] = k;
        auto &d = types[k];
        d.L = h.act(Census::reps[i]);
        for (int x : J)
          for (int y : J)
            d.pile[d.L[x][y]] |= U(1) << (6 * x + y);
        for (auto &g : Census::aut[i])
          if (g.p[a] == a) {
            Par b = compose(h, compose(g, inverse(h)));
            assert(b.act(d.L) == d.L);
            d.group.emplace_back();
            d.group.back().prepare(b);
          }
        assert(!d.group.empty());
      }
      label[i][a] = label[i][least];
      bool ok = false;
      for (auto &g : Census::aut[i])
        if (g.p[least] == a) {
          change[i][a] = compose(h, g);
          ok = true;
          break;
        }
      assert(ok);
    }
  }
  assert(numTypes == 17);
}
LL totalBoards;
template <typename Placement> void accept(const Placement *sel, const P &pick) {
  Sq square;
  P match;
  for (int i : J)
    match[pick[i] % 6] = i;
  for (int i = 0; i < 36; i++) {
    auto &u = sel[i];
    square[u.a][u.b] = u.x;
  }
  Par h;
  auto &r = norm(square, h);
  auto a = compose(r.rev, h);
  int k = find(a.p.begin(), a.p.end(), 2) - a.p.begin();
  auto b = compose(change[r.orbit][k], a);
  int z = label[r.orbit][k];
  auto &d = types[z];
  assert(b.p[2] == 2 && b.act(square) == d.L);
  U m[36] = {};
  for (int i = 0; i < 36; i++) {
    auto &u = sel[i];
    int v[2] = {u.a, u.b};
    int r1 = b.f[0][v[b.p[0]]], r2 = b.f[1][v[b.p[1]]];
    U flag = U(1) << (6 * r1 + r2);
    for (int j : J)
      if (j != u.x) {
        int x = b.f[2][j], y = b.f[2][match[perm[u.p][j]]];
        m[6 * x + y] |= flag;
      }
  }
  Board v;
  for (int i = 0; i < 36; i++)
    v[i] = id(m[i]);
  Board best = v;
  for (auto &t : d.group) {
    t.minimize(best, v, 0);
    t.minimize(best, v, 1);
  }
  totalBoards += d.found.insert(best).second;
}
void dump(ostream &out) {
  for (int i = 0; i < 17; i++) {
    cout << "type " << i << " aut " << types[i].group.size() << " tables "
         << types[i].found.size() << endl;
    for (auto &b : types[i].found) {
      out << i;
      for (int x : b)
        out << " " << x;
      out << "\n";
    }
  }
  cout << "total tables " << totalBoards << endl;
}
} // namespace LowTables
