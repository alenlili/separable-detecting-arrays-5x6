#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Row = array<int, 5>;
using Slice = array<Row, 180>;
using Face = array<int, 30>;
Slice src[18];
int plane[5][4] = {
    {0, 1, 2, 3}, {0, 4, 1, 5}, {0, 4, 2, 6}, {0, 4, 3, 7}, {0, 0, 0, 0}};
const int fifth[3][4] = {{0, 1, 6, 7}, {0, 2, 5, 7}, {0, 3, 5, 6}};
vector<Row> words;
int encode(const Row &a) {
  int s = 0;
  for (int d : a)
    s = s * 6 + d;
  return s;
}
Face cut(const Slice &s, int j, int val) {
  Face out;
  int n = 0;
  for (const auto &a : s)
    if (a[j] == val) {
      assert(n < 30);
      out[n++] = encode(a);
    }
  assert(n == 30);
  sort(out.begin(), out.end());
  return out;
}
struct Map {
  int pos[4], to[4][6], j, val;
  Slice apply(const Slice &s) const {
    Slice r;
    for (int k = 0; k < 180; k++) {
      r[k][j] = val;
      for (int i = 0; i < 4; i++)
        r[k][pos[i]] = to[i][s[k][i]];
    }
    return r;
  }
};
vector<Map> mappings(int j, int val) {
  vector<Map> out;
  for (int a = 1; a <= 7; a++)
    for (int b = 1; b <= 7; b++)
      if (b != a)
        for (int c = 1; c <= 7; c++)
          if (c != a && c != b && c != (a ^ b)) {
            int L[] = {0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ a ^ b};
            Map m{};
            m.j = j;
            m.val = val;
            int found = 0;
            for (int i = 0; i < 4; i++)
              for (int k = 0; k < 5; k++)
                if (k != j) {
                  bool ok = true;
                  int tmp[4];
                  for (int d = 0; d < 4; d++) {
                    int f =
                        find(plane[k], plane[k] + 4, L[plane[i][d]]) - plane[k];
                    if (f == 4) {
                      ok = false;
                      break;
                    }
                    tmp[d] = f;
                  }
                  if (ok) {
                    found++;
                    m.pos[i] = k;
                    copy(tmp, tmp + 4, m.to[i]);
                  }
                }
            if (found != 4)
              continue;
            for (auto r : words)
              if (r[j] == val)
                for (int e = 0; e < 16; e++) {
                  auto g = m;
                  for (int i = 0; i < 4; i++) {
                    int k = m.pos[i];
                    for (int d = 0; d < 4; d++)
                      g.to[i][d] ^= r[k];
                    for (int d = 4; d < 6; d++)
                      g.to[i][d] = d ^ ((e >> i) & 1);
                  }
                  out.push_back(g);
                }
          }
  assert(out.size() == 3072);
  return out;
}
vector<Slice> pool[18][4][4];
long long pairCount, chains[4];
int axes[3];
const Slice *used[3];
void cross(int i, int h, const Row &r) {
  chains[i]++;
  if (i == 3)
    return;
  int j = axes[i];
  for (auto &s : pool[h][j][r[j]]) {
    bool ok = true;
    for (int p = 0; p < i; p++)
      if (cut(*used[p], j, r[j]) != cut(s, axes[p], r[axes[p]])) {
        ok = false;
        break;
      }
    if (ok) {
      used[i] = &s;
      cross(i + 1, h, r);
    }
  }
}
void run(int c) {
  copy(fifth[c - 1], fifth[c - 1] + 4, plane[4]);
  words.clear();
  for (int i = 0; i < 1024; i++) {
    Row r;
    int y = 0;
    for (int j = 0; j < 5; j++)
      y ^= plane[j][r[j] = (i >> (2 * j)) & 3];
    if (!y)
      words.push_back(r);
  }
  assert(words.size() == 128);
  int axis = 0;
  pairCount = 0;
  fill(chains, chains + 4, 0);
  for (int j = 0; j < 4; j++)
    if (j != c) {
      axes[axis++] = j;
      for (int val = 0; val < 4; val++) {
        Face target[18];
        for (int h = 0; h < 18; h++) {
          target[h] = cut(src[h], j, val);
          pool[h][j][val].clear();
        }
        for (auto &g : mappings(j, val))
          for (auto &s : src) {
            Slice image = g.apply(s);
            Face test = cut(image, 4, 0);
            for (int h = 0; h < 18; h++)
              if (test == target[h]) {
                pool[h][j][val].push_back(image);
                pairCount++;
              }
          }
      }
    }
  for (int h = 0; h < 18; h++)
    for (auto r : words)
      if (r[4] == 0)
        cross(0, h, r);
  cout << "central " << c << " pairs " << pairCount << " chains";
  for (auto x : chains)
    cout << " " << x;
  cout << endl;
  assert(!chains[2] && !chains[3]);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  ifstream f(argv[1]);
  assert(f);
  for (auto &s : src) {
    int a, b, c, d;
    string t;
    f >> a >> b >> c >> d >> t;
    assert(t.size() == 720);
    int n = 0;
    for (auto &r : s) {
      for (int j = 0; j < 4; j++) {
        r[j] = t[n++] - '0';
        assert(r[j] >= 0 && r[j] < 6);
      }
      r[4] = 0;
    }
  }
  string x;
  assert(!(f >> x));
  for (int i = 1; i <= 3; i++)
    run(i);
}
