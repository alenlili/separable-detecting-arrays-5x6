#include "point5.h"
using namespace Pointed;
unordered_map<string, int> index5;
map<string, int> types;
vector<string> reps;
vector<int> order5, parent5, nums;
// The reduction of any pointed cube is in the 40,246-entry index.
int gettype(const vector<A> &v, int i, int k) {
  A p = {i, 0, 0, 0};
  int h = 1;
  for (int j : ax)
    if (j != i)
      p[h++] = j;
  Form l;
  l.setup(v, p);
  Move m;
  string s;
  B f = ord;
  swap(f[0], f[l.z[k][0][0]]);
  l.reduce(s, m, k, 0, 0, f);
  return index5.at(s);
}
int main(int argc, char **argv) {
  assert(argc == 5);
  ifstream f(argv[1]), g(argv[2]);
  ofstream out(argv[3]), constraints(argv[4]);
  assert(f && g && out && constraints);
  for (int n = 0; n < 15; n++) {
    int aut;
    auto v = points(readtable(f, 125, aut));
    for (int i : ax)
      for (int k : ord) {
        vector<Move> gr;
        string key = canonical(v, i, k, &gr);
        if (!types.count(key)) {
          int id = reps.size();
          types[key] = id;
          reps.push_back(key);
          order5.push_back(gr.size());
          parent5.push_back(n);
          nums.push_back(0);
          each(v, i, k, [&](const string &s, const Move &m) {
            auto r = index5.emplace(s, id);
            assert(r.second || r.first->second == id);
          });
        }
        int id = types[key];
        assert(parent5[id] == n && order5[id] == int(gr.size()));
        ++nums[id];
      }
    for (int i = 0; i < int(nums.size()); i++)
      if (parent5[i] == n)
        assert(nums[i] * order5[i] == aut);
  }
  assert(index5.size() == 40246 && reps.size() == 34);
  cout << "pointed types " << reps.size() << " index " << index5.size()
       << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
  for (int i = 0; i < int(reps.size()); i++)
    out << i << " " << parent5[i] << " " << order5[i] << " " << nums[i] << " "
        << reps[i] << "\n";
  out.close();
  assert(out);
  for (int n = 0; n < 86; n++) {
    int aut;
    string src = readtable(g, 625, aut);
    vector<B> w;
    for (int i = 0; i < 625; i++)
      w.push_back({i / 125, i / 25 % 5, i / 5 % 5, i % 5, src[i] - '0'});
    for (int i : ord)
      for (int x : ord) {
        vector<A> v;
        for (auto t : w)
          if (t[i] == x) {
            int h = 0;
            A q;
            for (int j : ord)
              if (j != i)
                q[h++] = t[j];
            v.push_back(q);
          }
        assert(v.size() == 125);
        constraints << n << " " << i << " " << x;
        for (int j : ord)
          if (j != i)
            for (int y : ord)
              constraints << " " << gettype(v, j - (j > i), y);
        constraints << "\n";
      }
  }
  constraints.close();
  assert(constraints);
  cout << "done time " << clock() / double(CLOCKS_PER_SEC) << endl;
}
