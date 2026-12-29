#include "sign_near.h"
namespace Lines {
vector<K> all;
vector<int> reps;
void addTable(K b, const L &) { all.push_back(b); }
void orbit() {
  unordered_map<K, int, KeyHash> tab;
  tab.reserve(all.size() * 11 / 10);
  int n = 0;
  for (auto &a : all)
    assert(tab.emplace(a, n++).second);
  vector<unsigned char> seen(n);
  vector<K> z;
  for (int k = 0; k < n; k++)
    if (!seen[k]) {
      reps.push_back(z.size());
      for (auto &r : iso) {
        K v{};
        each(all[k], [&](int w) {
          int t = r[w];
          v[t / 64] |= 1ULL << (t % 64);
        });
        int x = tab.at(v);
        if (!seen[x]) {
          seen[x] = 1;
          z.push_back(v);
        }
      }
    }
  assert(z.size() == all.size());
  all.swap(z);
}
#ifdef ONE_CLEAN
void neighbors(int k) {
  setTarget(k);
  for (int j = 8; j < int(types.size()); j++) {
    int before = all.size();
    for (auto &r : types[j].forms)
      gen.run(r);
    cout << "generated " << j << " added " << all.size() - before << " count "
         << all.size() << " elapsed " << clock() / double(CLOCKS_PER_SEC)
         << endl;
  }
  orbit();
  cout << "anchor " << k << " neighbors " << all.size() << " second "
       << reps.size() << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}

#else
int clean = 0;
void neighbors(int k) {
  setTarget(k);
  for (int j = k; j < 8; j++) {
    int before = all.size();
    for (auto &r : types[j].forms)
      gen.run(r);
    cout << "generated " << j << " added " << all.size() - before << " count "
         << all.size() << " elapsed " << clock() / double(CLOCKS_PER_SEC)
         << endl;
  }
  orbit();
  clean = all.size();
  for (int j = 8; j < 15; j++)
    for (auto &r : types[j].forms)
      gen.run(r);
  cout << "zero " << clean << " singleton " << int(all.size()) - clean << endl;
  cout << "anchor " << k << " neighbors " << all.size() << " second "
       << reps.size() << " time " << clock() / double(CLOCKS_PER_SEC) << endl;
}

#endif
struct Veto {
  enum { Width = 192 };
  static U bans[343][Width];
  static int wid;
  static void build(int lo, int end) {
    wid = (end - lo + 63) / 64;
    assert(wid > 0 && wid <= Width);
    for (int k = 0; k < 343; k++)
      fill(bans[k], bans[k] + wid, 0);
    for (int i = lo; i < end; i++) {
      int j = i - lo;
      each(all[i], [&](int w) { bans[w][j / 64] |= 1ULL << (j % 64); });
    }
  }
  static void filter(int lo, int end, int ix, vector<int> &out) {
    const U *rows[48];
    int n = 0;
    each(all[ix], [&](int w) { rows[n++] = bans[w]; });
    assert(n == 48);
    U mask[Width] = {};
    int beg = max(0, (ix - lo) / 64);
    for (int i = 0; i < 48; i += 8) {
      auto r = rows + i;
      for (int j = beg; j < wid; j++)
        mask[j] |= r[0][j] | r[1][j] | r[2][j] | r[3][j] | r[4][j] | r[5][j] |
                   r[6][j] | r[7][j];
    }
    for (int j = beg; j < wid; j++)
      for (U m = ~mask[j]; m; m &= m - 1) {
        int k = lo + 64 * j + __builtin_ctzll(m);
        if (k > ix && k < end)
          out.push_back(k);
      }
  }
} veto;
U Veto::bans[343][Veto::Width];
int Veto::wid;
LL triples = 0, tests = 0, quads = 0, complete4 = 0;
void scan(int y, const vector<int> &v) {
  save(1, all[y]);
  int len = int(v.size());
#ifdef ONE_CLEAN
  int cut = len;
#else
  int cut = lower_bound(v.begin(), v.end(), clean) - v.begin();
#endif
  triples += cut;
  for (int i = 0; i < cut; i++) {
    int a = v[i];
    assert(!conflict(all[y], all[a]));
#ifdef ONE_CLEAN
    int start = i + 1;
#else
    int start = cut;
#endif
    for (int j = start; j < len; j++) {
      int b = v[j];
      tests++;
      if (conflict(all[a], all[b]))
        continue;
      quads++;
      save(2, all[a]);
      save(3, all[b]);
      if (test({0, 1, 2, 3}))
        complete4++;
    }
  }
}
void run(int k, int from, int stop) {
  assert(k >= 0 && k < 8);
  neighbors(k);
  pool.resize(4);
  save(0, bits(target));
  int total = all.size();
  stop = min(stop, (int)reps.size());
  auto show = [&](int now) {
    cout << "checkpoint " << k << " " << now << " of " << stop << " triples "
         << triples << " tests " << tests << " quads " << quads << " live "
         << complete4 << " solutions " << calls[6] << " time "
         << clock() / double(CLOCKS_PER_SEC) << endl;
    out.flush();
  };
  for (int l = from; l < stop;) {
    int u = min(stop, l + 2048);
    vector<vector<int>> next(u - l);
    const int stride = 64 * Veto::Width;
    for (int b = (reps[l] / 64) * 64; b < total; b += stride) {
      int e = min(b + stride, total);
      veto.build(b, e);
      for (int i = l; i < u && reps[i] < e; i++)
        veto.filter(b, e, reps[i], next[i - l]);
    }
    for (int i = l; i < u; i++)
      scan(reps[i], next[i - l]);
    l = u;
    show(l);
  }
  stats(k);
}
} // namespace Lines
int main(int argc, char **argv) {
  assert(argc >= 4);
  Lines::init(argv[1]);
  Cyclic::out.open(argv[3]);
  assert(Cyclic::out);
  Lines::run(atoi(argv[2]), argc >= 5 ? atoi(argv[4]) : 0,
             argc >= 6 ? atoi(argv[5]) : 20000000);
  Cyclic::out.close();
  assert(Cyclic::out);
}
