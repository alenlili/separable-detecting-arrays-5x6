#define main pair_main_local
#include "check_slice_pairs.cpp"
#undef main
namespace Stacking {
using Nodes = set<W>;
Nodes apply_motion(const Slice &t, const Motion &g) {
  Nodes s;
  for (auto &y : t.cells) {
    W w;
    for (int i : I)
      w[i] = group[g.g[i]][y[g.p[i]]];
    s.insert(w);
  }
  assert(s.size() == 324);
  return s;
}
bool clashes(const Nodes &a, const Nodes &b) {
  for (auto &x : a)
    if (b.count(x))
      return true;
  return false;
}
long long levels[7];
void descend(int dep, vector<int> &open, vector<Nodes> &s) {
  levels[dep]++;
  if (dep == 6)
    return;
  for (int j = 0; j < int(open.size()); j++) {
    vector<int> v;
    for (int h = 0; h < j; h++)
      if (!clashes(s[open[j]], s[open[h]]))
        v.push_back(open[h]);
    descend(dep + 1, v, s);
  }
}
void collectpairs(int argc, char **argv) {
  assert(argc == 5 && string(argv[3]) == "0");
  run(argc, argv);
  for (auto &t : all) {
    Nodes base(t.cells, t.cells + 324);
    for (auto &a : autos[t.id])
      assert(apply_motion(t, a) == base);
    ifstream f(argv[2]);
    assert(f);
    int i, j;
    set<Nodes> result;
    while (f >> i >> j) {
      Motion g;
      for (int &k : g.p)
        assert(f >> k);
      for (int &k : g.g)
        assert(f >> k);
      for (int a = 0; a < 2; a++) {
        if (i == t.id)
          for (auto &m : autos[i]) {
            Nodes y = apply_motion(all[j], m.mul(g));
            assert(!clashes(base, y));
            result.insert(y);
          }
        g = g.inverse();
        swap(i, j);
      }
    }
    assert(f.eof());
    fill_n(levels, 7, 0LL);
    vector<int> open;
    vector<Nodes> s(result.begin(), result.end());
    for (int i = 0; i < int(s.size()); i++)
      open.push_back(i);
    descend(1, open, s);
    assert(levels[3] == 0);
    cout << "base " << t.id << " levels";
    for (auto l : levels)
      cout << " " << l;
    cout << endl;
  }
}
} // namespace Stacking
int main(int argc, char **argv) { Stacking::collectpairs(argc, argv); }
