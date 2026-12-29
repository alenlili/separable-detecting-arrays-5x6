#include "near_triangle.h"
namespace Near {
int run(int argc, char **argv) {
  assert(argc == 3);
  ofstream decoded(argv[2]);
  assert(decoded);
  ofstream fout(argv[1]);
  assert(fout);
  map<Key, int> seen;
  prep();
  classes();
  mates();
  LL tot = 0, tri = 0;
  for (int k = 0; k < 12; k++)
    for (int p : I) {
      Sq B = swapout(reps[k], p); // B(C,D)
      Sq C;
      for (int c : J)
        for (int d : J)
          C[B[c][d]][d] = c;
      vector<Sq> first = generate(B), second = generate(C);
      int hist[91] = {}, counts[12][12] = {};
      for (Sq A : first) { // A(C,D)
        Sq u;
        for (int c : J)
          for (int d : J)
            u[A[c][d]][d] = c;
        for (Sq H : second) { // H(B,D) = A
          Sq v;
          for (int b : J)
            for (int d : J)
              v[H[b][d]][d] = b;
          for (auto &r : perm) {
            int z[36] = {}, cost = 0;
            for (int a : J)
              for (int d : J)
                cost += z[6 * u[r[a]][d] + v[a][d]]++;
            hist[cost]++;
            tot++;
            if (cost == 2) {
              tri++;
              counts[orbit(A)][orbit(H)]++;
              Sq W;
              for (int b : J)
                for (int d : J)
                  W[b][d] = r[H[b][d]];
              Face3 x;
              x.load(B, A, W);
              for (int i : I)
                assert(x.score(i) == 2);
              seen[x.canon()]++;
            }
          }
        }
      }
      if (!first.empty()) {
        cout << k << " " << p << " size " << first.size() << " "
             << second.size() << " low";
        for (int j = 0; j <= 10; j++)
          if (hist[j])
            cout << " " << j << ":" << hist[j];
        for (int i = 0; i < 12; i++)
          for (int j = 0; j < 12; j++)
            if (counts[i][j])
              cout << " (" << i << "," << j << ")=" << counts[i][j];
        cout << endl;
      }
    }
  map<int, int> ids;
  for (auto &w : seen) {
    Face3 x;
    x.load(w.first);
    for (int i : I)
      assert(x.score(i) == 2);
    assert(x.canon() == w.first);
    ids[w.first[0]]++;
    for (int y : I) {
      int t = (y + 2) % 3, s = (y == 0 ? 1 : 0);
      if (y == 1)
        t = 2;
      for (auto &p : x.edge[t][s])
        for (int a : p)
          decoded << a;
      decoded << (y == 2 ? '\n' : ' ');
    }
    for (auto j : w.first)
      fout << j << " ";
    fout << w.second << "\n";
  }
  for (auto &x : ids)
    cout << "orbit " << x.first << " " << x.second << endl;
  cout << "size " << seen.size() << " tot " << tot << " tri " << tri << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
  return 0;
}
} // namespace Near
int main(int argc, char **argv) { return Near::run(argc, argv); }
