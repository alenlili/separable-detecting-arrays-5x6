#define main twice_main
#include "check_repeated.cpp"
#undef main
namespace Split {
A p = {1, 2, 0, 4, 5, 3}, q = {2, 0, 1, 5, 3, 4};
struct Disjoint {
  int v[36];
  int root(int a) { return v[a] == a ? a : v[a] = root(v[a]); }
  void join(int i, int j) {
    i = root(i);
    j = root(j);
    if (i != j)
      v[max(i, j)] = min(i, j);
  }
  int check(const T &a, const T &b) {
    iota(v, v + 36, 0);
    int r[6][6], s[6][6];
    for (int x : J)
      for (int y : J)
        r[x][a[x * 6 + y]] = s[y][a[x * 6 + y]] = 6 * x + y;
    for (int x : J)
      for (int y : J) {
        int i = x * 6 + y;
        join(i, r[x][b[i]]);
        join(i, s[y][b[i]]);
      }
    int u[36] = {};
    for (int x : J) {
      u[root(x * 7)] |= 1 << (x / 3);
      u[root(x * 6 + p[x])] |= 1 << (x / 3);
    }
    int k = 0;
    for (int i = 0; i < 36; i++) {
      if (u[i] == 3)
        return 0;
      if (root(i) == i)
        k++;
    }
    return k;
  }
};

// Try to complete T_xy by adjoining its forced transversal.
// K_xy is the diagonal if x=0, and the first shifted diagonal if x=1,
// restricted to block (x xor y). The other block contributes its
// third diagonal to the transversal. In the two Latin squares the
// only permitted ordinary points of T_xy are K_(1-x,1-y).
void test(const T &a, const T &b) {
  for (int x : {0, 1})
    for (int y : {0, 1}) {
      A r, s;
      int z = x ^ y;
      bool allowed[6][6][6];
      for (int i : J)
        for (int j : J)
          for (int k : J)
            allowed[i][j][k] = (a[6 * i + j] != k && b[6 * i + j] != k);
      for (int i : J) {
        if (i / 3 == z) {
          r[i] = x ? p[i] : i;
          s[i] = x ? q[i] : i;
          allowed[i][x ? i : p[i]][x ? i : q[i]] = true;
        } else {
          r[i] = q[i];
          s[i] = p[i];
        }
      }
      int cnt = 0;
      for (auto &u : all) {
        int i = 0;
        for (; i < 36; i++)
          if (i % 7 && !allowed[i / 6][r[i % 6]][s[u[i]]])
            break;
        cnt += i == 36;
      }
      cout << " " << cnt;
      assert(!cnt);
    }
  cout << endl;
}
int run(int argc, char **argv) {
  assert(argc == 2);
  gen(0);
  assert(all.size() == 10752);
  ofstream f(argv[1]);
  assert(f);
  vector<T> w;
  for (auto &x : all) {
    T b;
    for (int i : J)
      for (int j : J)
        b[6 * i + p[j]] = q[x[6 * i + j]];
    w.push_back(b);
  }
  LL tested = 0, t = 0, cleared = 0;
  map<int, int> bd;
  for (auto &a : all)
    for (auto &b : w) {
      tested++;
      int i = 0;
      while (i < 36 && a[i] != b[i])
        i++;
      if (i != 36)
        continue;
      t++;
      Disjoint g;
      int s = g.check(a, b);
      bd[s]++;
      if (s) {
        cleared++;
        test(a, b);
        f << s << " ";
        for (int x : a)
          f << x;
        f << " ";
        for (int x : b)
          f << x;
        f << "\n";
      }
    }
  f.close();
  assert(f);
  cout << tested << " disjoint " << t << " viable " << cleared << endl;
  for (auto h : bd)
    cout << h.first << " " << h.second << endl;
  return 0;
}
} // namespace Split
int main(int argc, char **argv) { return Split::run(argc, argv); }
