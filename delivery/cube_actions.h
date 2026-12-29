#define CENSUS6_LIBRARY
#include "census6.cpp"
// Recover all coordinate and letter symmetries of a normalized cube.
namespace Auto {
using namespace Census;
using Q = array<int, 4>;
struct Perm {
  Q p;
  P t[4];
  // Types 0,1,2 have the same free cycle type on all four fixed
  // positions. Types 3 and 4 are conjugate to permutations of slots.
  int classify() {
    int n = 0, b = 0;
    for (int i = 0; i < 4; i++) {
      n += p[i] == i;
      b += p[p[i]] == i;
    }
    if (n == 4) {
      bool all2 = true, all3 = true, all6 = true;
      for (int i = 0; i < 4; i++)
        for (int j : J) {
          int z = t[i][j], y = t[i][z], u = t[i][y];
          all2 &= z != j && y == j;
          all3 &= z != j && u == j;
          all6 &= u != j && y != j && t[i][t[i][t[i][u]]] == j;
        }
      if (all2)
        return 0;
      if (all3)
        return 1;
      if (all6)
        return 2;
    } else if (n == 0) {
      int k = (b == 4) ? 2 : 4;
      for (int i = 0; i < 4; i++)
        for (int j : J) {
          int a = i, y = j;
          for (int q = 0; q < k; q++) {
            y = inv[look(t[a])][y];
            a = p[a];
          }
          if (y != j)
            return 9;
        }
      return k == 2 ? 3 : 4;
    } else if (n == 1) {
      int moving = 0;
      for (int i = 0; i < 4; i++)
        for (int j : J) {
          int a = i, y = j;
          for (int q = 0; q < 3; q++) {
            y = inv[look(t[a])][y];
            a = p[a];
          }
          if (y != j)
            return 9;
          if (p[i] == i && t[i][j] != j)
            moving++;
        }
      if (moving == 0)
        return 5;
      if (moving == 3)
        return 6;
      if (moving == 6)
        return 7;
    } else if (n == 2) {
      for (int i = 0; i < 4; i++)
        for (int j : J)
          if (t[i][t[p[i]][j]] != j || (p[i] == i && t[i][j] != j))
            return 9;
      return 8;
    }
    return 9;
  }
};
LL total, nt, na;
int ns[10];
LL match[10];
constexpr LL factorial = 720;
constexpr LL center[9] = {24LL * 48 * 48 * 48 * 48,
                          24LL * 18 * 18 * 18 * 18,
                          24LL * 6 * 6 * 6 * 6,
                          8LL * 720 * 720,
                          4LL * 720,
                          3LL * 720 * 720,
                          3LL * 720 * 18,
                          3LL * 720 * 18,
                          4LL * 720 * 720 * 720};
LL stat[10];
struct Tester {
  vector<Perm> autos;
  Stack v[4];
  All t[6];
  vector<Move> moves[12];
  int counts[10], sz;
  void init() {
    for (int j = 0; j < 12; j++) {
      for (auto &f : aut[j]) {
        Move m;
        m.init(f);
        moves[j].push_back(m);
      }
    }
  }
  void check(const Stack &u, int face, int sel, int kind, Par q) {
    T map;
    int k = 0;
    for (int a = 0; a < 4; a++)
      if (a != face)
        map[k++] = a;
    for (int i : J)
      t[i].load(q.act(u[i]));
    for (int tt = 0; tt < int(aut[kind].size()); tt++) {
      nt++;
      auto &m = moves[kind][tt];
      P ord;
      for (int i : J)
        ord[i] = m.z[t[i].q[m.type][m.x[0]][m.y[0]]];
      assert(ord[sel] == 0);
      bool ok = true;
      for (int a : J)
        if (a != sel) {
          auto &w = t[a].q[m.type];
          auto &r = v[0][ord[a]];
          for (int b : J) {
            auto &y = w[m.x[b]];
            for (int c : J)
              if (m.z[y[m.y[c]]] != r[b][c]) {
                ok = false;
                break;
              }
            if (!ok)
              break;
          }
          if (!ok)
            break;
        }
      if (!ok)
        continue;
      auto z = compose(aut[kind][tt], q);
      Perm l;
      l.p[0] = face;
      l.t[0] = ord;
      for (int i : I) {
        l.p[i + 1] = map[z.p[i]];
        l.t[i + 1] = z.f[i];
      }
      int tag = l.classify();
      autos.push_back(l);
      counts[tag]++;
      sz++;
    }
  }
  void one(string &key) {
    autos.clear();
    for (int a : J)
      for (int b : J)
        for (int c : J) {
          int d = key[36 * a + 6 * b + c] - 48;
          v[0][a][b][c] = v[1][b][a][c] = v[2][c][a][b] = d;
          v[3][d][a][b] = c;
        }
    int kind = indexClass.at(pack(v[0][0]));
    assert(v[0][0] == reps[kind]);
    fill(counts, counts + 10, 0);
    sz = 0;
    for (int a = 0; a < 4; a++)
      for (int b : J) {
        Par x;
        auto &w = norm(v[a][b], x);
        if (w.orbit != kind)
          continue;
        check(v[a], a, b, kind, compose(w.rev, x));
      }
    na += sz;
    assert(sz);
    for (int j = 0; j < 9; j++)
      if (counts[j]) {
        ns[j]++;
        match[j] += counts[j];
        assert(counts[j] * center[j] % sz == 0);
        stat[j] += counts[j] * center[j] / sz;
      }
    total++;
  }
};
void show() {
  cout << "input " << total << " trials " << nt << " aut " << na << " t "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  for (int j = 0; j < 9; j++)
    cout << j << " main " << ns[j] << " matches " << match[j] << " labelled "
         << stat[j] << endl;
}
} // namespace Auto
