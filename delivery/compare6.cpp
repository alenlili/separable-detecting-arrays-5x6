// Compare a public catalogue and a freshly generated one, with no assumption
// about the order or the labeling of the public representatives.
#define CENSUS6_LIBRARY
#include "census6.cpp"
#undef CENSUS6_LIBRARY
#include <unordered_set>
namespace Compare {
using namespace Census;
using Word = array<int, 4>;
unordered_set<string> local;
void check(const string &key) {
  assert(key.size() == 216);
  bool seen[4][216] = {};
  for (int t = 0; t < 216; t++) {
    Word x{t / 36, t / 6 % 6, t % 6, key[t] - 48};
    assert(0 <= x[3] && x[3] < 6);
    for (int h = 0; h < 4; h++) {
      int k = 0;
      for (int j = 0; j < 4; j++)
        if (j != h)
          k = 6 * k + x[j];
      assert(!seen[h][k]);
      seen[h][k] = true;
    }
  }
}
long long tried = 0;
string canonical(const string &key) {
  Stack v[4];
  for (int n = 0; n < 216; n++) {
    int i = n / 36, j = n / 6 % 6, k = n % 6, z = key[n] - 48;
    v[0][i][j][k] = v[1][j][i][k] = v[2][k][i][j] = z;
    v[3][z][i][j] = k;
  }
  int opt = 12, kind = -1;
  vector<pair<int, Par>> moves;
  for (int q = 0; q < 4; q++)
    for (int i : J) {
      Par x;
      auto &r = norm(v[q][i], x);
      if (priority[r.orbit] > opt)
        continue;
      if (priority[r.orbit] < opt) {
        opt = priority[r.orbit];
        kind = r.orbit;
        moves.clear();
      }
      moves.emplace_back(6 * q + i, compose(r.rev, x));
    }
  assert(!moves.empty());
  string best(216, '9'), val = best;
  for (const auto &h : moves) {
    int q = h.first / 6, i = h.first % 6;
    for (const auto &s : aut[kind]) {
      tried++;
      auto u = compose(s, h.second);
      int inv[6];
      // Standardize the selected face and order the other faces by (0,0).
      for (int a : J) {
        int t = -1;
        for (int b : J)
          for (int c : J) {
            Word w{b, c, v[q][a][b][c], 0};
            if (!u.f[0][w[u.p[0]]] && !u.f[1][w[u.p[1]]])
              t = u.f[2][w[u.p[2]]];
          }
        assert(t >= 0);
        inv[t] = a;
      }
      assert(inv[0] == i);
      bool drop = false;
      for (int l : J) {
        for (int b : J)
          for (int c : J) {
            Word w{b, c, v[q][inv[l]][b][c], 0};
            int m = l * 36 + 6 * u.f[0][w[u.p[0]]] + u.f[1][w[u.p[1]]];
            val[m] = char(48 + u.f[2][w[u.p[2]]]);
          }
        if (val.compare(0, (l + 1) * 36, best, 0, (l + 1) * 36) > 0) {
          drop = true;
          break;
        }
      }
      if (!drop && val < best)
        best = val;
    }
  }
  assert(best[0] == '0');
  return best;
}
void run(int argc, char **argv) {
  assert(argc >= 3);
  prep();
  classes();
  int order[12] = {4, 11, 0, 7, 1, 2, 5, 6, 8, 10, 9, 3};
  for (int j = 0; j < 12; j++)
    priority[order[j]] = j;
  string v(216, '0');
  local.reserve(280000);
  for (int i = 2; i < argc; i++) {
    ifstream src(argv[i], ios::binary);
    assert(src);
    while (src.read(&v[0], 216)) {
      check(v);
      assert(local.insert(v).second);
    }
    assert(src.eof() && !src.gcount());
  }
  assert(local.size() == 264248);
  ifstream pub(argv[1], ios::binary);
  assert(pub);
  int n = 0;
  while (pub.read(&v[0], 216)) {
    check(v);
    string key = canonical(v);
    assert(local.erase(key) == 1);
    n++;
    if (n % 10000 == 0)
      cout << "matched " << n << " tried " << tried << " t "
           << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  assert(pub.eof() && !pub.gcount() && n == 264248 && local.empty());
  cout << "matched " << n << " tried " << tried << " unmatched " << local.size()
       << " t " << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Compare
int main(int argc, char **argv) { Compare::run(argc, argv); }
