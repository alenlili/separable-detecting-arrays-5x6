#include <tuple>
#define PLANES_LIBRARY
#include "check_planes7.cpp"
#include <map>
#include <set>
namespace SmallGroups {
using namespace Cyclic;
using Shape = array<int, 3>;

struct Candidate {
  Mask m{};
  Row r;
  int cost, target;
};
using Code = array<unsigned char, 8>;
set<Code> profiles[8];
int key[7][7][7];
int op[9][9], neg[9], base;
bool profileMode = false;
long long sols[8], num[8];
bool removedCell[36];
vector<Candidate> layers;
Shape plane[36];
int N, target, errors;
int residual[3][7], freepair[3][7], value[7][7][7];
int chosen[7];
// Add the retained correct triples and the selected errors, then append
// the three groups of missing pairs to make a square through 000.
void emit() {
  sols[errors]++;
  if (profileMode) {
    Code c{};
    for (int i = 0; i < errors; i++) {
      int w = chosen[i];
      c[i] = key[w / 49][w / 7 % 7][w % 7];
    }
    sort(c.begin(), c.begin() + errors);
    profiles[errors].insert(c);
    return;
  }
  Candidate c;
  c.cost = errors;
  c.target = target;
  int count = 0;
  bool demand[145] = {};
  auto put = [&](int a, int b, int d) {
    int w = encode(a, b, d);
    assert(count < 48 && !c.m.test(w));
    c.m.set(w);
    c.r[count++] = w;
    for (int u : covers[w]) {
      assert(u && !demand[u]);
      demand[u] = true;
    }
  };
  for (int j = 0; j < errors; j++) {
    int w = chosen[j];
    put(w / 49, w / 7 % 7, w % 7);
  }
  for (int j = 0; j < N; j++) {
    auto v = plane[j];
    if (!removedCell[j])
      put(v[0], v[1], v[2]);
  }
  assert(count == 30);
  for (int x = 1; x <= 6; x++)
    for (int y = 1; y <= 6; y++) {
      if (!demand[7 * x + y])
        put(x, y, 0);
      if (!demand[48 + 7 * x + y])
        put(x, 0, y);
      if (!demand[96 + 7 * x + y])
        put(0, x, y);
    }
  assert(count == 48);
  layers.push_back(c);
}
// Fill rows in order of x, and for repeated x, in increasing order of y.
// Every remaining occurrence of x, y, z has to be supplied exactly once.
void fillErrors(int n, int x, int start) {
  if (n == errors) {
    emit();
    return;
  }
  while (x <= 6 && !residual[0][x]) {
    x++;
    start = 1;
  }
  assert(x <= 6);
  int open = freepair[0][x] & (~0u << start);
  if (__builtin_popcount(open) < residual[0][x])
    return;
  for (int p = open; p; p &= p - 1) {
    int y = __builtin_ctz(p);
    if (!residual[1][y])
      continue;
    for (int q = freepair[1][x] & freepair[2][y]; q; q &= q - 1) {
      int z = __builtin_ctz(q);
      if (!residual[2][z] || value[x][y][z] == target)
        continue;
      chosen[n] = encode(x, y, z);
      residual[0][x]--;
      residual[1][y]--;
      residual[2][z]--;
      freepair[0][x] ^= 1 << y;
      freepair[1][x] ^= 1 << z;
      freepair[2][y] ^= 1 << z;
      fillErrors(n + 1, x, y + 1);
      freepair[0][x] ^= 1 << y;
      freepair[1][x] ^= 1 << z;
      freepair[2][y] ^= 1 << z;
      residual[0][x]++;
      residual[1][y]++;
      residual[2][z]++;
    }
  }
}
void toggle(Shape v, int d) {
  for (int j : xyz)
    residual[j][v[j]] += d;
  freepair[0][v[0]] ^= 1 << v[1];
  freepair[1][v[0]] ^= 1 << v[2];
  freepair[2][v[1]] ^= 1 << v[2];
}
void remove(int pos, int m) {
  if (!m) {
    num[errors]++;
    for (int j : xyz)
      for (int x = 1; x <= 6; x++)
        if (residual[j][x] < 0)
          return;
    fillErrors(0, 1, 1);
    return;
  }
  for (int i = pos; i <= N - m; i++) {
    removedCell[i] = true;
    toggle(plane[i], 1);
    remove(i + 1, m - 1);
    toggle(plane[i], -1);
    removedCell[i] = false;
  }
}
// N triples solve the equation. Retain precisely 30-errors out of these.
void make(Shape delta, int t, int lim) {
  int labels[3][7];
  for (int j : xyz) {
    int k = 0;
    if (base == 9 || base == 3) {
      for (int i = 0; i < 9; i++)
        if (!(delta[j] >> i & 1))
          labels[j][++k] = i;
    } else {
      for (int i = 1; i < (base == 7 ? 7 : 8); i++)
        if (i != delta[j])
          labels[j][++k] = i;
    }
    assert(k == 6);
    for (int i = 1; i <= 6; i++) {
      residual[j][i] = 5;
      freepair[j][i] = 126;
    }
  }
  N = 0;
  target = t;
  for (int x = 1; x <= 6; x++)
    for (int y = 1; y <= 6; y++)
      for (int z = 1; z <= 6; z++) {
        int a = value[x][y][z] =
            op[op[labels[0][x]][labels[1][y]]][labels[2][z]];
        if (a == target) {
          plane[N] = {x, y, z};
          toggle(plane[N++], -1);
        }
      }
  assert(N <= (base == 7 ? 31 : (base == 9 || base == 3 ? 27 : 28)));
  for (errors = max(0, 30 - N); errors <= lim; errors++)
    remove(0, N + errors - 30);
}
void test(initializer_list<const Candidate *> v) {
  vector<int> nums;
  int h = 0;
  for (auto q : v) {
    pool[h].r = q->r;
    pool[h].m = q->m;
    nums.push_back(h++);
  }
  bool ok = Cyclic::test(nums);
  assert(!ok);
}
int triples, quads;
// The missing pairs for any two planes must be disjoint too.
// Test the cheapest three planes if their costs sum to at most 11,
// otherwise include a fourth plane of cost at most 5.
void extend() {
  sort(layers.begin(), layers.end(),
       [](const Candidate &a, const Candidate &b) { return a.cost < b.cost; });
  int n = layers.size();
  for (int i = 0; i < n; i++) {
    auto &a = layers[i];
    if (a.cost >= 5)
      break;
    assert(a.cost >= 3);
    vector<int> list;
    for (int j = i + 1; j < n; j++) {
      auto &b = layers[j];
      if (a.target != b.target && !a.m.hits(b.m))
        list.push_back(j);
    }
    for (int j = 0; j < int(list.size()); j++)
      for (int k = j + 1; k < int(list.size()); k++) {
        auto &b = layers[list[j]], &c = layers[list[k]];
        if (b.target == c.target || b.m.hits(c.m))
          continue;
        int v = a.cost + b.cost + c.cost;
        if (v <= 11) {
          triples++;
          test({&a, &b, &c});
          continue;
        }
        for (int h = k + 1; h < int(list.size()); h++) {
          auto &d = layers[list[h]];
          if (v + 3 * d.cost > 29 || d.target == b.target ||
              d.target == c.target || d.m.hits(b.m) || d.m.hits(c.m))
            continue;
          quads++;
          test({&a, &b, &c, &d});
        }
      }
  }
}
// Addition on the low bits modulo b, and XOR on the other bits.
// With b=7 this is replaced by ordinary addition modulo 7.
void init(int b) {
  base = b;
  for (int x = 0; x < 8; x++)
    for (int y = 0; y < 8; y++) {
      if (b == 7)
        op[x][y] = (x + y) % 7;
      else if (b == 10 || b == 11) {
        // r^i s^j, s r s^-1 = r^-1, and s^2 is 1 (D8) or r^2 (Q8).
        int sx = x & 3, sy = y & 3;
        op[x][y] =
            ((sx + (x & 4 ? -sy : sy) + 4 + ((x & y & 4) && b == 11 ? 2 : 0)) &
             3) |
            ((x ^ y) & 4);
      } else
        op[x][y] = ((x + y) & (b - 1)) | ((x ^ y) & ~(b - 1));
      if (!op[x][y])
        neg[x] = y;
    }
  layers.clear();
  for (int i = 0; i < 8; i++)
    sols[i] = num[i] = 0;
  triples = quads = 0;
}
void run(int b) {
  init(b);
  vector<int> symbols;
  for (int x = 1; x <= 7; x++)
    if (x <= neg[x])
      symbols.push_back(x);
  int shapes = 0;
  for (int x : symbols)
    for (int y : symbols)
      if (b >= 10 || y >= x)
        for (int z : symbols)
          if (b >= 10 || z >= y) {
            shapes++;
            layers.clear();
            for (int t = 0; t < 8; t++)
              make({x, y, z}, t, 5);
            extend();
          }
  assert(!calls[6] && triples == (b == 11 ? 168 : 0) &&
         quads == (b == 4 ? 2 : 0));
  cout << "base " << b << " shapes " << shapes << " triples " << triples
       << " quads " << quads << endl;
  for (int i = 0; i <= 5; i++)
    cout << i << " " << num[i] << " " << sols[i] << endl;
  stats(shapes);
}
void seven(const char *file) {
  init(7);
  int q = 0;
  for (int x = 1; x <= 6; x++)
    for (int y = x; y <= 6; y++)
      for (int z = y; z <= 6; z++) {
        Shape v{x, y, z};
        do {
          key[v[0]][v[1]][v[2]] = q;
        } while (next_permutation(v.begin(), v.end()));
        q++;
      }
  profileMode = true;
  make({0, 0, 0}, 1, 7);
  profileMode = false;
  ofstream f(file);
  assert(f);
  for (int i = 0; i <= 7; i++) {
    cout << i << " " << num[i] << " " << sols[i] << " " << profiles[i].size()
         << endl;
    for (auto &v : profiles[i]) {
      f << i;
      for (int j = 0; j < i; j++)
        f << ' ' << int(v[j]);
      f << "\n";
    }
  }
  f.close();
  assert(f);
}
void nine(int b) {
  base = b;
  triples = quads = 0;
  for (int i = 0; i < 8; i++)
    sols[i] = num[i] = 0;
  for (int x = 0; x < 9; x++)
    for (int y = 0; y < 9; y++) {
      op[x][y] = b == 9 ? (x + y) % 9
                        : ((x / 3 + y / 3) % 3) * 3 + (x % 3 + y % 3) % 3;
    }
  vector<int> subsets;
  for (int d = 1; d < 512; d++)
    if (__builtin_popcount(d) == 3) {
      int best = d;
      for (int j = 0; j < 9; j++) {
        int t = 0;
        for (int x = 0; x < 9; x++)
          if (d >> x & 1)
            t |= 1 << op[x][j];
        best = min(t, best);
      }
      if (best == d)
        subsets.push_back(d);
    }
  int shapes = 0;
  for (int x : subsets)
    for (int y : subsets)
      if (y >= x)
        for (int z : subsets)
          if (z >= y) {
            shapes++;
            layers.clear();
            for (int t = 0; t < 9; t++)
              make({x, y, z}, t, 5);
            extend();
          }
  assert(!triples && !quads && !calls[6]);
  cout << "base " << b << " subsets " << subsets.size() << " shapes " << shapes
       << " triples " << triples << " quads " << quads << endl;
  for (int k = 0; k <= 5; k++)
    cout << k << " " << sols[k] << endl;
  stats(shapes);
}
// Normalize the smallest-cost plane's target to 0 or 1 by scaling.
void orderedSeven() {
  init(7);
  for (int i = 0; i < 7; i++) {
    make({0, 0, 0}, i, 6);
  }
  sort(layers.begin(), layers.end(),
       [](const Candidate &a, const Candidate &b) {
         return tie(a.cost, a.target) < tie(b.cost, b.target);
       });
  int n = layers.size();
  for (int i = 0; i < n; i++) {
    auto &a = layers[i];
    if (a.cost >= 5)
      break;
    if (a.target > 1)
      continue;
    vector<int> idx;
    for (int j = 0; j < n; j++) {
      auto &b = layers[j];
      if (b.cost >= a.cost && a.target != b.target && !a.m.hits(b.m))
        idx.push_back(j);
    }
    for (int j = 0; j < int(idx.size()); j++) {
      auto &b = layers[idx[j]];
      if (a.cost + 5 * b.cost > 29)
        break;
      vector<int> q;
      for (int k = j + 1; k < int(idx.size()); k++) {
        auto &c = layers[idx[k]];
        if (a.cost + 2 * b.cost + 3 * c.cost > 29)
          break;
        if (b.target == c.target || b.m.hits(c.m))
          continue;
        q.push_back(idx[k]);
      }
      for (int k = 0; k < int(q.size()); k++) {
        auto &c = layers[q[k]];
        if (a.cost + b.cost + 4 * c.cost > 29)
          break;
        int u = a.cost + b.cost + c.cost;
        if (u <= 8) {
          triples++;
          test({&a, &b, &c});
          continue;
        }
        for (int h = k + 1; h < int(q.size()); h++) {
          auto &d = layers[q[h]];
          if (u + 3 * d.cost > 29)
            break;
          if (d.target == c.target || c.m.hits(d.m))
            continue;
          quads++;
          test({&a, &b, &c, &d});
        }
      }
    }
  }
  assert(triples == 18 && quads == 270 && !calls[6]);
  cout << "tested " << triples << " " << quads << endl;
  stats(n);
}
} // namespace SmallGroups
int main(int argc, char **argv) {
  assert(argc == 2);
  Cyclic::setup();
  Cyclic::pool.resize(4);
  SmallGroups::seven(argv[1]);
  for (int b : {8, 4, 2, 10, 11})
    SmallGroups::run(b);
  for (int b : {9, 3})
    SmallGroups::nine(b);
  SmallGroups::orderedSeven();
}
