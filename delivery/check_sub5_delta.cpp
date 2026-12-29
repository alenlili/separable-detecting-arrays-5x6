#define FIVE_LIBRARY
#include "check_five.cpp"
// Full finite rows lie on the additive cube except for the prescribed
// words on the second, weighted cube. A common transversal is forced.
using Quad = array<int, 4>;
vector<Quad> bad;
int slot(int a, int b, int c) { return encode(a + 1, b + 1, c + 1); }
int sum(Quad z) { return (z[0] + z[1] + z[2] + z[3]) % 5; }
int sigma(Quad z) { return (z[0] + 2 * z[1] + 3 * z[2] + 4 * z[3]) % 5; }
void make(int t) {
  auto &r = rows[t];
  auto &f = solver[0];
  f.init(144);
  r = string(25, '9');
  bool busy[150] = {}, ban[343] = {};
  auto force_cell = [&](int w) {
    for (int k : xyz) {
      auto a = covers[w][k];
      assert(!busy[a]);
      busy[a] = true;
    }
    f.add(w, covers[w], 3);
  };
  int mark = 0, obl = 0;
  for (int a = 0; a < 5; a++)
    for (int b = 0; b < 5; b++)
      for (int c = 0; c < 5; c++) {
        Quad p{t, a, b, c};
        int w = slot(a, b, c);
        if (sum(p) == 0) {
          r[a * 5 + b] = '0' + c;
          if (sigma(p) == 0)
            force_cell(w), obl++;
        }
      }
  assert(obl == 5);
  for (Quad p : bad) {
    int w = slot(p[1], p[2], p[3]);
    if (t == p[0]) {
      force_cell(w);
      mark++;
      r[p[1] * 5 + p[2]] = '0' + p[3];
    } else
      ban[w] = true;
  }
  for (int w : allowed)
    if (!ban[w] && !busy[covers[w][0]] && !busy[covers[w][1]] &&
        !busy[covers[w][2]]) {
      if (!finite3(w) || (t + w / 49 + w / 7 % 7 + w % 7 - 3) % 5 == 0)
        f.add(w, covers[w], 3);
    }
  auto cb = [&](int *z, int n) {
    assert(n == 48);
    Item e{};
    int b = 0;
    for (int k = 0; k < 48; k++) {
      int w = z[k];
      assert(!ban[w]);
      if (!finite3(w))
        e.put(sid[w]);
      else {
        assert(r[5 * (w / 49 - 1) + w / 7 % 7 - 1] == '0' + w % 7 - 1);
        b += bool((t + w / 49 + w / 7 % 7 + w % 7 - 3) % 5);
      }
    }
    assert(b == mark);
    P5[t].push_back(e);
    return false;
  };
  f.dfs(0, cb);
  cout << t << " fixed " << mark << " size " << P5[t].size() << " nodes "
       << f.nodes << " sec " << clock() / double(CLOCKS_PER_SEC) << endl;
}
int main(int argc, char **argv) {
  assert(argc >= 3 && argc <= 5);
  string s = argv[1];
  assert(s.size() % 4 == 0);
  for (int i = 0; i < (int)s.size(); i += 4) {
    Quad p;
    for (int j = 0; j < 4; j++) {
      p[j] = s[i + j] - 48;
      assert(p[j] >= 0 && p[j] < 5);
    }
    assert(sigma(p) == 0 && sum(p) != 0);
    bad.push_back(p);
  }
  gen5();
  pool.resize(5);
  bool empty = false;
  for (int j = 0; j < 5; j++) {
    make(j);
    empty |= P5[j].empty();
    if (j) {
      all[j].data.swap(P5[j]);
      all[j].build();
    }
  }
  int x = argc > 3 ? atoi(argv[3]) : 0;
  int y = argc > 4 ? atoi(argv[4]) : 1000000;
  y = min(y, (int)P5[0].size());
  assert(x >= 0 && x <= y);
  out.open(argv[2]);
  assert(out);
  if (empty) {
    cout << "pattern " << s << " interval " << x << " " << y
         << " edges 0 cd 0 quints 0 got 0 ";
    stats(y);
    return 0;
  }
  for (int i = x; i < y; i++) {
    runanchor(P5[0][i]);
    if (i == x || !((i + 1) % 500) || i + 1 == y) {
      out.flush();
      cout << "pattern " << s << " interval " << x << " " << i + 1 << " edges "
           << edgecnt << " cd " << quadcnt << " quints " << quintcnt << " got "
           << calls[6] << " ";
      stats(i + 1);
    }
  }
}
