// Positive control for the slice enumerator using a known 180-word U.
// Compile next to check_pack_local.cpp.
#define main unused_local_search_main
#include "check_pack_local.cpp"
#undef main

void testperm(const string &u, A p, int offset) {
  bool triples[4][216] = {};
  Cube want;
  for (int r = 0; r < 180; r++) {
    A x;
    for (int j : axes)
      x[j] = (u[4 * r + p[j]] - '0' + j + offset) % 6;
    want.add(x);
    for (int j : axes) {
      int q = 0;
      for (int i : axes)
        if (i != j)
          q = q * 6 + x[i];
      assert(!triples[j][q]);
      triples[j][q] = true;
    }
  }
  for (int j : axes) {
    L f;
    f.fill(6);
    for (int i = 0; i < 216; i++)
      if (!triples[j][i])
        put(f, i / 36, i / 6 % 6, i % 6);
    check(f);
    menu[j].assign(1, f);
  }
  // For each layer the required 30 points must occur in the list.
  for (int q : id) {
    Convert m;
    m.set(readRow(menu[3][0], q), readRow(menu[2][0], q),
          readRow(menu[1][0], q));
    m.list(menu[0][0], rows[q]);
    int x = 0;
    for (const Board &b : rows[q]) {
      bool ok = true;
      for (int i : axes)
        ok &= b.a[i] == want.d[q].a[i];
      if (ok)
        x++;
    }
    assert(x == 1);
    options[0][q].resize(rows[q].size());
    for (int i = 0; i < int(rows[q].size()); i++)
      options[0][q][i] = i;
  }
  order = id;
  LL at = hit;
  dfs(0);
  assert(hit > at);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  string h, t, u;
  ifstream in(argv[1]);
  assert(in);
  while (in >> h >> t)
    if (h == "slice")
      u = t;
  assert(u.size() == 720);
  make();
  int n = 0;
  A p = axes;
  do {
    testperm(u, p, n % 6);
    n++;
  } while (next_permutation(p.begin(), p.end()));
  assert(n == 24);
  cout << "Positive control: recovered 6 layers in each of " << n
       << " orientations, " << hit << " completed slices in total." << endl;
}
