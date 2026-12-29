#define CENSUS6_LIBRARY
#include "census6.cpp"
using namespace Census;
namespace TestStar {

using Stack6 = array<Sq, 6>;
struct Set {
  int n = 0;
  U m[120];
  void add(U w) {
    assert(n < 120);
    m[n++] = w;
  }
};
LL tempt, valid, nd, raw, nn;
using Mask = array<U, 6>;
Mask selected[5];

int v0, v1, v2;
LL hits[6];
bool carry(int d, const Mask &m);
struct Table {
  Set choices[6][6][6];
  U rows[6];
  Set active[6];
  P order;
  void init(const Sq &a, const Sq &b) {
    ++nn;
    for (int y : J) {
      rows[y] = masks[look(a[y])];
      U avoid = rows[y] | masks[look(b[y])];
      for (int i : J)
        for (int j : J)
          choices[y][i][j].n = 0;
      P inverse = inv[look(a[y])];
      // Add the missing pair back to get a permutation on z,w, then undo the
      // addition.
      for (int p = 0; p < 720; p++) {
        U x = masks[p], r = x & avoid;
        if (r && (r & (r - 1)))
          continue;
        for (U s = r ? r : x; s; s &= s - 1) {
          int t = __builtin_ctzll(s), z = t / 6, w = t % 6;
          choices[y][inverse[w]][a[y][z]].add(x ^ (U(1) << t));
        }
      }
    }
  }
  // The current row choices must avoid the marked y face and the earlier
  // layers.
  int depth;
  bool checkrows(int d, U used, const Mask &before) {
    ++nd;
    if (d == 6) {
      hits[depth]++;
      return depth == 4 || carry(depth + 1, selected[depth]);
    }
    int y = order[d];
    Set &v = active[y];
    for (int i = 0; i < v.n; i++)
      if (!(v.m[i] & used)) {
        selected[depth][y] = before[y] | v.m[i];
        if (checkrows(d + 1, used | v.m[i], before))
          return true;
      }
    return false;
  }
  bool seek(int d, const Mask &before) {
    ++tempt;
    depth = d;
    U ban = rows[v0];
    for (int y : J) {
      auto &src = choices[y][v1][v2];
      auto &dst = active[y];
      dst.n = 0;
      U avoid = ban | before[y];
      for (int s = 0; s < src.n; s++)
        if (!(src.m[s] & avoid))
          dst.add(src.m[s]);
      if (!dst.n)
        return false;
      int z = y;
      while (z && active[order[z - 1]].n > dst.n)
        order[z] = order[z - 1], z--;
      order[z] = y;
    }
    if (!checkrows(0, 0, before))
      return false;
    ++valid;
    return true;
  }
} tab[5];
bool made[5];
Stack6 cube;
int mark;
bool carry(int d, const Mask &m) {
  if (!made[d]) {
    tab[d].init(cube[(mark + d + 1) % 6], cube[mark]);
    made[d] = true;
  }
  return tab[d].seek(d, m);
}
using List = vector<array<int, 3>>;
List all;
LL ok[7], cases, any;
ofstream out;
void examine(const Stack6 &b, int id) {
  ++cases;
  int good = 0;
  cube = b;
  for (int x : J) {
    mark = x;
    fill(made, made + 5, false);
    bool found = false;
    for (auto p : all) {
      v0 = p[0];
      v1 = p[1];
      v2 = p[2];
      if (!carry(0, Mask{}))
        continue;
      ++raw;
      found = true;
      out << id << " " << x << " " << v0 << " " << v1 << " " << v2;
      for (auto &v : selected)
        for (auto z : v)
          out << " " << z;
      out << "\n";
    }
    good += found;
  }
  ++ok[good];
  any += good > 0;
}
void report() {
  cout << "cubes " << cases << " table " << nn << " visits " << tempt
       << " valid " << valid << " nodes " << nd << " count";
  for (int i = 0; i < 5; i++)
    cout << " " << hits[i];
  cout << " freq";
  for (auto n : ok)
    cout << " " << n;
  cout << " stored " << raw << " any " << any << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  out.flush();
}
int run(int argc, char **argv) {
  assert(argc == 5);
  prep();
  for (int a : J)
    for (int b : J)
      for (int c : J)
        all.push_back({a, b, c});
  out.open(argv[2]);
  assert(out);
  int lo = atoi(argv[3]), hi = atoi(argv[4]), id = 0;
  assert(0 <= lo && lo < hi && hi <= 264248);
  for (int n = 0; n < 12 && id < hi; n++) {
    ifstream f(string(argv[1]) + "/c" + to_string(n) + ".bin", ios::binary);
    assert(f);
    char r[216];
    while (id < hi && f.read(r, 216)) {
      if (id >= lo) {
        Stack6 a;
        int k = 0;
        for (auto &s : a)
          for (auto &p : s)
            for (int &x : p) {
              x = r[k++] - '0';
              assert(x >= 0 && x < 6);
            }
        examine(a, id);
        if (!(cases % 1000))
          report();
      }
      id++;
    }
  }
  assert(id == hi);
  report();
  out.close();
  assert(out);
  return 0;
}
} // namespace TestStar
int main(int argc, char **argv) { return TestStar::run(argc, argv); }
