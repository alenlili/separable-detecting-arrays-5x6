#define PLANES_LIBRARY
#include "check_planes7.cpp"
using namespace Cyclic;
using LL = long long;
using Small = array<unsigned char, 8>;
bool finite(int x) { return x >= 1 && x <= 4; }
bool core(int w) {
  return finite(w / 49) && finite(w / 7 % 7) && finite(w % 7);
}

int lift(int x) { return encode(1 + x / 16, 1 + x / 4 % 4, 1 + x % 4); }
template <class F> LL extend(const Small &s, F &emit) {
  auto &f = solver[0];
  f.init(144);
  bool seen[145] = {};
  LL num = 0;
  for (int x : s) {
    int w = lift(x);
    f.add(w, covers[w], 3);
    for (int i : xyz)
      seen[covers[w][i]] = true;
  }
  for (int w : allowed)
    if (!core(w) && !seen[covers[w][0]] && !seen[covers[w][1]] &&
        !seen[covers[w][2]])
      f.add(w, covers[w], 3);
  auto call = [&](int *a, int n) {
    assert(n == 48);
    num++;
    emit(a);
    return false;
  };
  f.dfs(0, call);
  return num;
}
using Piece = array<unsigned char, 49>;
using R40 = array<unsigned short, 40>;
int mp[4][343];
vector<Piece> raw;
vector<int> starts;
vector<R40> list4;
int liftbit(int a, int b) { return finite(a) ? 1 + ((a - 1) ^ b) : a; }
int flipbase(int a, int b, int s) {
  return finite(a) ? liftbit(a, b) : a && s ? 11 - a : a;
}
void get4() {
  for (int d = 0; d < 4; d++)
    for (int w : allowed)
      mp[d][w] = encode(liftbit(w / 49, (d & 1) * 2), liftbit(w / 7 % 7, d & 2),
                        w % 7);
  Small base{0, 5, 17, 20, 42, 47, 59, 62};
  auto push = [&](int *r) {
    Piece a{};
    int m = 0;
    for (int i = 0; i < 48; i++) {
      int w = r[i];
      a[w / 7] = w % 7;
      m += core(w);
    }
    assert(m == 8);
    raw.push_back(a);
  };
  extend(base, push);
  sort(raw.begin(), raw.end());
  assert(raw.size() == 819200 &&
         adjacent_find(raw.begin(), raw.end()) == raw.end());
  cout << "raw " << raw.size() << " time " << clock() / 1000. << endl;
  vector<unsigned char> marked(raw.size());
  int stabilizer = 0;
  for (int i = 0; i < int(raw.size()); i++)
    if (!marked[i]) {
      starts.push_back(list4.size());
      int n = 0;
      for (auto p : permute)
        for (int a = 0; a < 4; a++)
          for (int b = 0; b < 2; b++)
            for (int e = 0; e < 8; e++) {
              int g[3] = {a, (a & 2) ^ b, a ^ b ^ (a & 2)};
              g[2] |= a & 2;
              Piece to{};
              for (int m = 1; m < 49; m++) {
                Three t{m / 7, m % 7, raw[i][m]};
                int v = 0;
                for (int j : xyz)
                  v = 7 * v + flipbase(t[p[j]], g[j], (e >> j) & 1);
                to[v / 7] = v % 7;
              }
              int idx = lower_bound(raw.begin(), raw.end(), to) - raw.begin();
              assert(idx >= i && idx < int(raw.size()) && raw[idx] == to);
              if (idx == i)
                n++;
              if (!marked[idx]) {
                R40 r{};
                int k = 0;
                for (int m = 1; m < 49; m++)
                  if (!core(7 * m + to[m]))
                    r[k++] = 7 * m + to[m];
                assert(k == 40);
                list4.push_back(r);
                marked[idx] = 1;
              }
            }
      assert(n > 0 && n * (int(list4.size()) - starts.back()) == 384);
      if (n > 1)
        stabilizer++;
    }
  assert(list4.size() == raw.size());
  starts.push_back(list4.size());
  vector<Piece>().swap(raw);
  cout << "orbits " << starts.size() - 1 << " nontrivial " << stabilizer
       << " time " << clock() / 1000. << endl;
  pool.resize(4);
  for (int d = 0; d < 4; d++)
    for (int k = 0; k < 8; k++) {
      int w = mp[d][lift(base[k])];
      pool[d].r[k] = w;
    }
}
struct Pack {
  vector<U> v;
  vector<int> idx;
  int L;
  void make(const vector<int> &ids) {
    idx = ids;
    L = (ids.size() + 63) / 64;
    v.assign(L * 343, ~U(0));
    for (int i = 0; i < (int)ids.size(); i++)
      for (int w : list4[ids[i]])
        v[w * L + (i >> 6)] ^= U(1) << (i & 63);
  }
  void find(const R40 &r, int d, int first, vector<int> &out) {
    out.clear();
    int n = (int)idx.size();
    if (n <= first)
      return;
    const U *q[40];
    int k = 0;
    for (int w : r)
      q[k++] = v.data() + mp[d][w] * L;
    for (int i = first >> 6; i < L; i += 8) {
      U tmp[8];
      int len = min(L - i, 8);
      for (int j = 0; j < len; j++)
        tmp[j] = q[0][i + j];
      for (int a = 1; a < 40; a++) {
        for (int j = 0; j < len; j++)
          tmp[j] &= q[a][i + j];
      }
      for (int j = 0; j < len; j++) {
        int z = (i + j) << 6;
        for (U b = tmp[j]; b; b &= b - 1) {
          int u = z + __builtin_ctzll(b);
          if (u >= first && u < n)
            out.push_back(idx[u]);
        }
      }
    }
  }
} all, C4, D4;
void selectsq(int d, int u) {
  auto &f = pool[d];
  f.m = Mask{};
  int k = 8;
  for (int t : list4[u])
    f.r[k++] = mp[d][t];
  for (int w : f.r)
    f.m.set(w);
}
LL twins[4], triads[2], cross;
vector<int> b1, c1, d1, c2, d2;
void find4(int a) {
  selectsq(0, a);
  auto &r = list4[a];
  all.find(r, 1, a, b1);
  all.find(r, 2, a, c1);
  all.find(r, 3, a, d1);
  twins[1] += b1.size();
  twins[2] += c1.size();
  twins[3] += d1.size();
  C4.make(c1);
  D4.make(d1);
  for (int b : b1) {
    selectsq(1, b);
    assert(!pool[0].m.hits(pool[1].m));
    C4.find(list4[b], 3, 0, c2);
    if (c2.empty())
      continue;
    D4.find(list4[b], 2, 0, d2);
    if (d2.empty())
      continue;
    triads[0] += c2.size();
    triads[1] += d2.size();
    cross += (LL)c2.size() * d2.size();
    vector<Mask> dc(d2.size());
    int j = 0;
    for (int d : d2) {
      selectsq(3, d);
      dc[j++] = pool[3].m;
    }
    for (int c : c2) {
      selectsq(2, c);
      for (int k = 0; k < j; k++)
        if (!pool[2].m.hits(dc[k])) {
          selectsq(3, d2[k]);
          test({0, 1, 2, 3});
        }
    }
  }
}
int main(int argc, char **argv) {
  setup();
  get4();
  int x = argc > 1 ? atoi(argv[1]) : 0,
      y = min(int(starts.size()) - 1, argc > 2 ? atoi(argv[2]) : 1000000);
  if (argc > 3) {
    out.open(argv[3]);
    assert(out);
  }
  vector<int> ids(list4.size());
  for (int i = 0; i < (int)ids.size(); i++)
    ids[i] = i;
  all.make(ids);
  for (int i = x; i < y; i++) {
    find4(starts[i]);
    if (i < x + 4 || i % 10 == 9 || i + 1 == y) {
      cout << "classes " << i + 1 << " pairs " << twins[1] << " " << twins[2]
           << " " << twins[3] << " triples " << triads[0] << " " << triads[1]
           << " cross " << cross << " ";
      stats(i + 1);
      if (out)
        out.flush();
    }
  }
}
