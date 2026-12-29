#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
namespace Split {
using LL = long long;
using U = uint64_t;
using Mask = array<int, 16>;
using Vec = array<int, 9>;
using Ax = array<int, 4>;
const Ax I = {0, 1, 2, 3}, e = {1, 3, 4, 7};
const Vec V = {0, 1, 2, 3, 4, 5, 6, 7, 8};
int wt(int x) { return __builtin_popcount(x); }
int first(U x) { return __builtin_ctzll(x); }
int row(int x) { return x % 3; }
int col(int x) { return x / 3; }
int plus3(int x, int y) {
  return (row(x) + row(y)) % 3 + 3 * ((col(x) + col(y)) % 3);
}
int times3(int x, int t) { return row(x) * t % 3 + 3 * (col(x) * t % 3); }
int det(int x, int y) { return (row(x) * col(y) - row(y) * col(x) + 6) % 3; }
int counts[4][512][3];
int fline[4][9];
int ref[512];
void init() {
  for (int i : I)
    for (int z : V)
      fline[i][z] = det(e[i], z);
  for (int m = 0; m < 512; m++)
    for (int z : V)
      if (m >> z & 1) {
        ref[m] |= 1 << times3(z, 2);
        for (int i : I)
          counts[i][m][fline[i][z]]++;
      }
}
bool good(int u, int v, int i) {
  for (int k = 0; k < 3; k++) {
    int w = counts[i][u][k] + counts[i][v][k];
    if (w < 2 || w > 3)
      return false;
  }
  return true;
}
} // namespace Split

#include <unordered_map>
namespace Split {
using Index = unsigned int;
struct EdgeChoices {
  int n = 0;
  int option[3];
};
EdgeChoices mates[3][64000];
int encode(const int *w, const int *l) {
  return (16 * w[0] + 4 * w[1] + w[2]) * 1000 + 100 * l[0] + 10 * l[1] + l[2];
}
void initmatch() {
  for (int j = 0; j < 64000; j++) {
    int a = j / 1000, b = j % 1000;
    int x[3] = {a / 16, a / 4 % 4, a % 4},
        y[3] = {b / 100, b / 10 % 10, b % 10};
    for (int m = 0; m < 7; m++) {
      int w[3], h[3];
      bool ok = true;
      for (int u = 0; u < 3; u++) {
        w[u] = 3 - x[u] - ((m >> u) & 1);
        h[u] = 9 - y[u];
        if (w[u] < 0 || (!w[u] && h[u]))
          ok = false;
      }
      if (ok) {
        auto &z = mates[wt(m)][j];
        assert(z.n < 3);
        z.option[z.n++] = encode(w, h);
      }
    }
  }
}
struct Item {
  U code;
  int m, h;
  Vec z;
  Ax sig;
  int trmin;
};
U pack(const Vec &v) {
  U x = 0;
  for (int i : V)
    x = x * 11 + v[i] + 1;
  return x;
}
Vec unpack(U u) {
  Vec v;
  for (int i = 8; i >= 0; i--)
    v[i] = u % 11 - 1, u /= 11;
  return v;
}
struct World {
  int n, h;
  vector<Item> items;
  unordered_map<U, int> id;
  vector<int> link[4];
  unordered_map<int, int> head[4];
  int m, q[4][3], w[4][3];
  Vec s, d;
  int ord[9];
  inline int indexOf(const Vec &v) { return id.at(pack(v)); }
  void push() {
    Item a;
    a.m = m;
    a.h = h;
    a.z = d;
    a.code = pack(d);
    a.trmin = 15;
    for (int i : I) {
      a.sig[i] = encode(counts[i][m], w[i]);
      for (int j : {1, 2}) {
        Vec v;
        for (int z : V)
          v[plus3(z, times3(e[i], j))] = d[z];
        if (pack(v) < a.code)
          a.trmin &= ~(1 << i);
      }
    }
    items.push_back(a);
  }
  void walk(int k, int rest, int x, int y) {
    // x,y are the two greatest counts assigned so far.
    if (k == n) {
      if (!rest)
        push();
      return;
    }
    int z = ord[k];
    int hi = min(rest, min(9 - x, 12 - x - y)), lo = 0;
    for (int i : I) {
      int r = fline[i][z];
      hi = min(hi, 9 - w[i][r]);
      if (q[i][r] == 1 && counts[i][m][r] == 3)
        lo = max(lo, 9 - w[i][r]);
    }
    for (int a = lo; a <= hi; a++) {
      int u = max(x, a), v = max(y, min(x, a));
      if (rest - a > (n - k - 1) * min(9 - u, 12 - u - v))
        continue;
      for (int i : I) {
        int r = fline[i][z];
        q[i][r]--;
        w[i][r] += a;
      }
      d[z] = a;
      walk(k + 1, rest - a, u, v);
      for (int i : I) {
        int r = fline[i][z];
        q[i][r]++;
        w[i][r] -= a;
      }
    }
  }
  void generate(int p, int r) {
    n = p;
    h = r;
    if (n <= 0 || n > 9 || h < 1 || h >= 27)
      return;
    if (n >= 3 && h > 4 * n)
      return;
    for (m = 0; m < 512; m++)
      if (wt(m) == n) {
        if ([&]() {
              for (int i : I) {
                int c = 0;
                for (int k = 0; k < 3; k++)
                  c += (counts[i][m][k] == 3);
                if (h < 9 * c)
                  return true;
              }
              return false;
            }())
          continue;
        d.fill(-1);
        s.fill(0);
        int a = 0;
        for (int i : I)
          for (int j = 0; j < 3; j++) {
            q[i][j] = counts[i][m][j];
            w[i][j] = 0;
          }
        for (int z : V)
          if (m >> z & 1) {
            ord[a++] = z;
            for (int i : I)
              s[z] += counts[i][m][fline[i][z]] == 3;
          }
        sort(ord, ord + n, [&](int i, int j) { return s[i] > s[j]; });
        walk(0, h, 0, 0);
      }
    for (int i = 0; i < int(items.size()); i++) {
      auto &a = items[i];
      id[a.code] = i;
      for (int j : I) {
        int &k = head[j][a.sig[j]];
        link[j].push_back(k);
        k = i + 1;
      }
    }
  }
};
World tables[10][28];
bool built[10][28];
World *get(int n, int h) {
  World &w = tables[n][h];
  if (!built[n][h]) {
    w.generate(n, h);
    built[n][h] = true;
  }
  return &w;
}
struct Plan {
  int k, r, t, h;
  Mask size, need;
  void create(int id, int r0, int t0, int h0) {
    k = id;
    r = r0;
    t = t0;
    h = h0;
    for (int b = 0; b < 16; b++) {
      int a = (wt(b) & 1) ? -1 : 1;
      size[b] = 4 + a * (t + r - 2 * wt(b & ((1 << r) - 1))) / 2;
      need[b] = a > 0 ? h : 27 - h;
      assert(size[b] >= 0 && size[b] <= 9);
    }
  }
};
vector<Plan> makeplans() {
  vector<Plan> p;
  int hi[10] = {0, 9, 9, 12, 16, 20, 24, 27, 27, 27};
  for (int r = 0; r <= 4; r++)
    for (int t = (r == 4 ? -4 : r % 2); t <= (r == 4 ? 6 : 8 - r); t += 2) {
      for (int h = 1; h < 27; h++) {
        if ((!t && r < 4) && h > 13)
          continue;
        Plan q;
        q.create(p.size(), r, t, h);
        bool ok = true;
        for (int b = 0; b < 16; b++)
          if (hi[q.size[b]] < q.need[b])
            ok = false;
        if (ok)
          p.push_back(q);
      }
    }
  return p;
}

bool valid[64][64];
void relations() {
  for (int u = 0; u < 64; u++)
    for (int v = 0; v < 64; v++) {
      bool ok = true;
      for (int b = 0; b < 6; b += 2) {
        int w = (u >> b & 3) + (v >> b & 3);
        if (w < 2 || w > 3)
          ok = false;
      }
      valid[u][v] = ok;
    }
}
struct Shape {
  Vec map;
  Ax dir;
  int image(int b) const {
    int y = 0;
    for (int i : I)
      if (b >> i & 1)
        y |= 1 << dir[i];
    return y;
  }
};
vector<Shape> aut;
void symmetry() {
  for (int i : V)
    for (int j : V)
      if (det(i, j)) {
        Shape a;
        for (int z : V)
          a.map[z] = plus3(times3(i, row(z)), times3(j, col(z)));
        for (int h : I)
          for (int k : I)
            if (!det(a.map[e[h]], e[k]))
              a.dir[h] = k;
        aut.push_back(a);
      }
}
int ab(int sig) { return (sig % 1000) / 10; }
struct PairIndex {
  vector<int> next;
  vector<int> head;
  void init(const World &w, int i, int j) {
    head.assign(10000, 0);
    next.clear();
    for (auto &q : w.items) {
      int p = ab(q.sig[i]) * 100 + ab(q.sig[j]);
      next.push_back(head[p]);
      head[p] = next.size();
    }
  }
};
map<pair<World *, int>, PairIndex> cache;
PairIndex *fetch(World *w, int i, int j) {
  assert(i != j);
  auto &v = cache[{w, 4 * i + j}];
  if (v.head.empty())
    v.init(*w, i, j);
  return &v;
}
struct Cut {
  int m;
  Ax dir, par;
  World *w;
  PairIndex *p;
};
struct Fill {
  Plan plan;
  const Item *val[16];
  World *world[16];
  int root;
  Ax order;
  Cut cut[16]{};
  vector<int> starts;
  vector<U> canon;
  bool same[16]{};
  int src[16]{};
  LL nodes[17]{}, found = 0, distinct = 0;

  ostream *dst = nullptr;
  set<Mask> seen;
  void normalize() {
    auto &w = *world[0];
    canon.resize(w.items.size());
    vector<Vec> maps[16];
    for (auto &a : aut)
      for (int b = 0; b < 16; b++) {
        bool ok = true;
        for (int x = 0; x < 16; x++) {
          int y = root ^ a.image(x ^ b);
          if (world[x] != tables[plan.size[y]] + plan.need[y]) {
            ok = false;
            break;
          }
        }
        if (!ok)
          continue;
        for (int j : V) {
          Vec v;
          for (int z : V)
            v[z] = plus3(a.map[z], j);
          maps[b].push_back(v);
        }
      }
    for (int b = 0; b < 16; b++)
      same[b] = !maps[b].empty();
    assert(same[0]);
    // For a new vertex use all shape-preserving maps to the root.
    // The first test uses the stabilizer of the root alone.
    for (int i = 0; i < int(w.items.size()); i++) {
      U best = w.items[i].code;
      for (auto &v : maps[0]) {
        Vec x;
        for (int z : V)
          x[v[z]] = w.items[i].z[z];
        best = min(best, pack(x));
      }
      canon[i] = best;
      if (best == w.items[i].code)
        starts.push_back(i);
    }
    // Only use the lexicographic bound on other vertices when the maps
    // of their nine symbols agree with the root's own stabilizer.
    sort(maps[0].begin(), maps[0].end());
    for (int b = 1; b < 16; b++)
      if (same[b]) {
        sort(maps[b].begin(), maps[b].end());
        if (maps[0] != maps[b])
          same[b] = false;
      }
  }
  bool setup(Plan q) {
    plan = q;
    root = 0;
    long double best = 1e100;
    Ax perms = I;
    World *w[16];
    for (int x = 0; x < 16; x++) {
      w[x] = get(q.size[x], q.need[x]);
      if (w[x]->items.empty())
        return false;
    }
    do {
      for (int x = 0; x < 16; x++) {
        long double s = 1, t = 1;
        for (int i = 0; i < 16; i++) {
          int b = x;
          for (int j : I)
            if (i >> j & 1)
              b ^= 1 << perms[j];
          int d = wt(i);
          if (d >= 3)
            continue;
          s *= w[b]->items.size();
          if (d == 1)
            s /= 250;
          if (d == 2)
            s /= 70000;
          t += s;
        }
        if (t < best) {
          best = t;
          root = x;
          order = perms;
        }
      }
    } while (next_permutation(perms.begin(), perms.end()));
    for (int b = 0; b < 16; b++)
      world[b] = w[root ^ b];
    normalize();
    for (int i = 0; i < 16; i++) {
      int b = 0;
      for (int j : I)
        if (i >> j & 1)
          b ^= 1 << order[j];
      src[i] = b;
      Cut &c = cut[i];
      c.m = 0;
      c.w = world[b];
      for (int j : I)
        if (b >> j & 1) {
          c.dir[c.m] = j;
          c.par[c.m] = b ^ (1 << j);
          c.m++;
        }
      if (c.m >= 2)
        c.p = fetch(c.w, c.dir[0], c.dir[1]);
    }
    return true;
  }
  void emit() {
    found++;
    Mask y;
    for (int a = 0; a < 16; a++)
      y[root ^ a] = val[a]->m;
    if (seen.size() > 200000)
      seen.clear();
    if (!seen.insert(y).second)
      return;
    distinct++;
    *dst << plan.k;
    for (int x : y)
      *dst << " " << x;
    *dst << "\n";
  }
  void walk(int k) {
    nodes[k]++;

    if (k == 16) {
      emit();
      return;
    }
    auto &c = cut[k];
    int b = src[k];
    World &w = *c.w;
    Ax z;
    for (int l = 0; l < c.m; l++)
      z[l] = val[c.par[l]]->sig[c.dir[l]];
    if (c.m == 1) {
      int i = c.dir[0];
      int u = c.par[0];
      int d = 9 - world[b]->n - world[u]->n;
      assert(d >= 0 && d <= 2);
      auto &r = mates[d][z[0]];
      for (int a = 0; a < r.n; a++) {
        auto it = w.head[i].find(r.option[a]);
        if (it == w.head[i].end())
          continue;
        for (int h = it->second; h; h = w.link[i][h - 1]) {
          auto &v = w.items[h - 1];
          if (!(v.trmin >> i & 1))
            continue;
          if (same[b] && canon[h - 1] < val[0]->code)
            continue;
          val[b] = &v;
          walk(k + 1);
        }
      }
    } else {
      int key = 9999 - (100 * ab(z[0]) + ab(z[1]));
      for (int j = c.p->head[key]; j; j = c.p->next[j - 1]) {
        auto &v = w.items[j - 1];
        int l = 0;
        for (; l < c.m; l++) {
          int a = v.sig[c.dir[l]], u = z[l];
          if (a % 1000 + u % 1000 != 999 || !valid[a / 1000][u / 1000])
            break;
        }
        if (l != c.m || (same[b] && canon[j - 1] < val[0]->code))
          continue;
        val[b] = &v;
        walk(k + 1);
      }
    }
  }

  void start() {
    int cnt = 0;
    for (int i : starts) {
      cnt++;
      val[0] = &world[0]->items[i];
      walk(1);
    }
    dst->flush();
    cout << "id " << plan.k << " r " << plan.r << " t " << plan.t << " h "
         << plan.h << " root " << root << " order ";
    for (int i : order)
      cout << i;
    cout << " start " << cnt << "/" << starts.size() << " nodes";
    for (int i = 1; i <= 16; i++)
      cout << " " << nodes[i];
    cout << " weighted " << found << " masks " << distinct << " time "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
};
void run(string name) {
  init();
  initmatch();
  relations();
  symmetry();
  ofstream f(name);
  assert(f);
  auto list = makeplans();
  cout << "plans " << list.size() << endl;
  LL all = 0, diff = 0;
  for (auto &q : list) {
    cout << "plan " << q.k << " " << q.r << " " << q.t << " " << q.h
         << " counts";
    for (int i : q.size)
      cout << " " << i;
    cout << " items";
    for (int i = 0; i < 16; i++)
      cout << " " << get(q.size[i], q.need[i])->items.size();
    cout << endl;
    Fill g;
    g.dst = &f;
    if (!g.setup(q)) {
      cout << "empty " << q.k << endl;
      continue;
    }
    g.start();
    all += g.found;
    diff += g.distinct;
  }
  cout << "total " << all << " masks " << diff << " time "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
} // namespace Split
#ifndef SDA_UNION_LIBRARY
int main(int argc, char **argv) {
  assert(argc == 2);
  Split::run(argv[1]);
}
#endif
