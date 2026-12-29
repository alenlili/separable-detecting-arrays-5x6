// Local classification of regular intersections of 30-point tables with a
// resolution of the 216 triples into six Latin squares. No data files.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

namespace Local {
using Mask = uint32_t;
using Word = uint64_t;
using Point = array<int, 3>;
using Six = array<int, 6>;
using Square = array<Six, 6>;
using Tag = pair<Square, Word>;
using Order = array<int, 30>;
constexpr Six I = {0, 1, 2, 3, 4, 5};
constexpr Point axes = {0, 1, 2};
constexpr Mask ALL = (1u << 30) - 1;
constexpr Word FULL = (Word(1) << 36) - 1;
int lo(Mask m) { return __builtin_ctz(m); }
int ct(Mask m) { return __builtin_popcount(m); }
Word bit(int i, int j) { return Word(1) << (6 * i + j); }
vector<Six> perms;
Word masks[720];
set<Tag> tags[2];
void prepare() {
  Six s = I;
  do {
    for (int i : I)
      masks[perms.size()] |= bit(i, s[i]);
    perms.push_back(s);
  } while (next_permutation(s.begin(), s.end()));
  assert(perms.size() == 720);
}

// Place the source square on the target in every possible way. After
// permuting the three coordinates, a row permutation and the image of
// column 0 force both remaining relabelings.
set<Word> images(const Tag &source, const Square &target) {
  set<Word> v;
  Point p = axes;
  do {
    Square s;
    Word mark = 0;
    for (int i : I)
      for (int j : I) {
        Point a = {i, j, source.first[i][j]};
        int r = a[p[0]], c = a[p[1]];
        s[r][c] = a[p[2]];
        if (source.second & bit(i, j))
          mark |= bit(r, c);
      }
    for (auto &row : perms)
      for (int first : I) {
        Six col, sym, inverse;
        for (int i : I) {
          sym[s[i][0]] = target[row[i]][first];
          inverse[target[row[0]][i]] = i;
        }
        for (int j : I)
          col[j] = inverse[sym[s[0][j]]];
        bool ok = true;
        for (int i : I)
          for (int j : I)
            if (target[row[i]][col[j]] != sym[s[i][j]])
              ok = false;
        if (ok) {
          Word a = 0;
          for (int i : I)
            for (int j : I)
              if (mark & bit(i, j))
                a |= bit(row[i], col[j]);
          v.insert(a);
        }
      }
  } while (next_permutation(p.begin(), p.end()));
  return v;
}
void overlap(int k) {
  assert(!tags[k].empty());
  for (auto &a : tags[k]) {
    set<Word> all;
    for (auto &b : tags[k]) {
      auto z = images(b, a.first);
      all.insert(z.begin(), z.end());
    }
    assert(all.count(a.second));
    int least = 36;
    for (auto m : all)
      for (auto n : all)
        least = min(least, __builtin_popcountll(m & n));
    cout << "kind " << (k ? 221 : 32) << " images " << all.size()
         << " min intersection " << least << '\n';
    assert(least == (k ? 2 : 6));
    assert(all.size() == (k ? 27u : 32u));
  }
}
enum Mode { A32, A311, A221, A2111, A11111 };
const int name[] = {32, 311, 221, 2111, 11111};
struct Data {
  int attempts = 0, complete[6] = {};
  set<int> tables;
  set<array<Mask, 7>> successful;
} data[5];
struct Pieces {
  Point point[30];
  vector<Mask> one, two;
  vector<int> rows[6][32];
  int X[6], Y[6];
  Mask input[6];
  Word used[6];
  int chosen[6][6];
  int last, table, changes;
  Mode kind;
  int transversals = 0;
  void trans(int i, int y, int z, Mask t) {
    if (i == 6) {
      one.push_back(t);
      return;
    }
    for (int h = 5 * i; h < 5 * i + 5; h++) {
      int a = 1 << point[h][1], b = 1 << point[h][2];
      if (!(a & y) && !(b & z))
        trans(i + 1, y | a, z | b, t | (Mask(1) << h));
    }
  }
  void duplex(int i, Mask v, Mask t) {
    if (i == 6) {
      assert(ct(t) == 12);
      if (v == ALL || t < (v ^ t))
        two.push_back(t);
      return;
    }
    Mask cut = v & (31u << (5 * i));
    for (Mask y = cut; y; y &= y - 1) {
      int ind = lo(y), a = point[ind][1], b = point[ind][2];
      if (X[a] == 2 || Y[b] == 2)
        continue;
      X[a]++;
      Y[b]++;
      for (Mask z = y & (y - 1); z; z &= z - 1) {
        int u = lo(z), c = point[u][1], d = point[u][2];
        if (X[c] == 2 || Y[d] == 2)
          continue;
        X[c]++;
        Y[d]++;
        duplex(i + 1, v, t | (1u << ind) | (1u << u));
        X[c]--;
        Y[d]--;
      }
      X[a]--;
      Y[b]--;
    }
  }

  void record(int k, int d) {
    Square square;
    for (int i : I)
      square[i] = perms[chosen[d][i]];
    Word selected = 0;
    for (Mask a = input[d]; a; a &= a - 1) {
      auto &q = point[lo(a)];
      assert(square[q[0]][q[1]] == q[2]);
      selected |= bit(q[0], q[1]);
    }
    assert(__builtin_popcountll(selected) == (k ? 12 : 18));
    tags[k].insert({square, selected});
  }
  // For 3+2 only the first layer is required. In all other cases the
  // last unassigned layer is determined by five disjoint squares.
  void extend(int d, int i, Word across) {
    if (i == 6) {
      assert(across == FULL);
      data[kind].complete[d + 1]++;
      if (d + 1 < last) {
        extend(d + 1, 0, 0);
        return;
      }
      array<Mask, 7> key{};
      key[0] = table;
      copy_n(input, 6, key.begin() + 1);
      data[kind].successful.insert(key);
      if (data[kind].tables.insert(table).second)
        cout << "type " << name[kind] << " table " << table << " moved "
             << changes << '\n';
      if (kind == A32) {
        assert(changes == 0);
        record(0, 0);
      } else {
        assert(kind == A221 && changes == 2);
        record(1, 0);
        record(1, 1);
      }
      return;
    }
    int p = (input[d] >> (i * 5)) & 31;
    Word miss = across | used[i];
    if (!i && !input[d]) {
      // The unused layers are interchangeable.
      int z = __builtin_ctzll(FULL ^ used[0]);
      assert(z < 6);
      miss |= 63u ^ (1u << z);
    }
    for (int m : rows[i][p]) {
      Word w = masks[m];
      if (w & miss)
        continue;
      used[i] |= w;
      chosen[d][i] = m;
      extend(d, i + 1, across | w);
      used[i] ^= w;
    }
  }
  void attempt(Mode k, initializer_list<Mask> parts) {
    kind = k;
    last = (k == A32 ? 1 : 5);
    data[k].attempts++;
    fill_n(input, 6, 0);
    copy(parts.begin(), parts.end(), input);
    Mask all = 0;
    for (auto s : parts) {
      assert(!(s & all));
      all |= s;
    }
    assert(all == ALL);
    fill_n(used, 6, 0);
    extend(0, 0, 0);
  }
  void run(int index, int distance) {
    table = index;
    changes = distance;
    one.clear();
    trans(0, 0, 0, 0);
    transversals += one.size();
    for (int i : I) {
      for (auto &v : rows[i])
        v.clear();
      for (int j = 0; j < 720; j++) {
        int s = 0;
        for (int t = 0; t < 5; t++) {
          auto &p = point[i * 5 + t];
          if (perms[j][p[1]] == p[2])
            s |= 1 << t;
        }
        rows[i][s].push_back(j);
      }
    }
    two.clear();
    duplex(0, ALL, 0);
    for (auto t : two)
      attempt(A32, {ALL ^ t, t});
    for (int i = 0; i < int(one.size()); i++) {
      auto a = one[i];
      two.clear();
      duplex(0, ALL ^ a, 0);
      for (auto t : two)
        attempt(A221, {t, ALL ^ a ^ t, a});
      for (int j = 0; j < i; j++)
        if (!(a & one[j])) {
          auto b = one[j];
          attempt(A311, {ALL ^ a ^ b, a, b});
          for (int k = 0; k < j; k++)
            if (!((a | b) & one[k])) {
              auto c = one[k];
              attempt(A2111, {ALL ^ a ^ b ^ c, a, b, c});
              for (int h = 0; h < k; h++)
                if (!((a | b | c) & one[h]))
                  for (int l = 0; l < h; l++)
                    if ((a | b | c | one[h] | one[l]) == ALL)
                      attempt(A11111, {a, b, c, one[h], one[l]});
            }
        }
    }
  }
} searcher;

struct Action {
  Point p;
  Six f[3];
};
struct Enumerate {
  int cells[6][6];
  Six r, c, miss[3][3];
  vector<Action> group;
  Order seq;
  int raw = 0, classes = 0, moved;
  void setup(Six s) {
    group.clear();
    moved = 0;
    for (int t : I)
      moved += t != s[t];
    for (int i : axes)
      for (int j : axes)
        miss[i][j] = I;
    miss[1][2] = s;
    for (int i : I)
      miss[2][1][s[i]] = i;
    Point p = axes;
    do {
      for (auto &u : perms) {
        Action h;
        h.p = p;
        for (int t : axes)
          for (int i : I)
            h.f[t][i] = u[miss[p[t]][p[0]][i]];
        bool good = true;
        for (int i : I)
          good &= s[h.f[1][i]] == h.f[2][miss[p[1]][p[2]][i]];
        if (good)
          group.push_back(h);
      }
    } while (next_permutation(p.begin(), p.end()));
    assert(!group.empty());
  }
  bool canonical() {
    for (auto &a : group) {
      Order w;
      for (auto &q : searcher.point) {
        int x = a.f[0][q[a.p[0]]], y = a.f[1][q[a.p[1]]], z = a.f[2][q[a.p[2]]];
        assert(x != y);
        w[cells[x][y]] = z;
      }
      if (w < seq)
        return false;
    }
    return true;
  }
  void fill(int i) {
    if (i == 30) {
      raw++;
      if (canonical())
        searcher.run(classes++, moved);
      return;
    }
    auto &q = searcher.point[i];
    int x = q[0], y = q[1];
    for (Mask a = 63 & ~(r[x] | c[y]); a; a &= a - 1) {
      int z = lo(a);
      q[2] = seq[i] = z;
      r[x] ^= 1 << z;
      c[y] ^= 1 << z;
      fill(i + 1);
      r[x] ^= 1 << z;
      c[y] ^= 1 << z;
    }
  }
  void run() {
    int n = 0;
    for (int x : I)
      for (int y : I)
        if (x != y) {
          searcher.point[n] = {x, y, 0};
          cells[x][y] = n++;
        }
    set<Six> seen;
    for (auto s : perms)
      if (!seen.count(s)) {
        for (auto &u : perms) {
          Six t;
          for (int i : I)
            t[u[i]] = u[s[i]];
          seen.insert(t);
        }
        setup(s);
        for (int i : I) {
          r[i] = 1 << i;
          c[i] = 1 << s[i];
        }
        fill(0);
      }
    assert(seen.size() == 720 && raw == 240096 && classes == 4260);
    cout << "tables " << raw << ' ' << classes << " transversals "
         << searcher.transversals << '\n';
  }
} tables;
} // namespace Local
int main() {
  using namespace Local;
  prepare();
  tables.run();
  assert(searcher.transversals == 12921);
  const int expected[][6] = {{0, 2},
                             {},
                             {0, 63, 7, 8, 90, 82},
                             {0, 13, 38, 12, 1, 0},
                             {0, 2868, 3527, 24, 0, 0}};
  int partitions[] = {146583, 7387, 28778, 1721, 69};
  for (auto k : {A32, A311, A221, A2111, A11111}) {
    auto &h = data[k];
    cout << name[k] << " partitions " << h.attempts << " extensions";
    for (int j = 1; j <= (k == A32 ? 1 : 5); j++)
      cout << " " << h.complete[j];
    cout << " tables " << h.tables.size() << '\n';
    assert(h.attempts == partitions[k]);
    for (int d = 1; d <= 5; d++)
      assert(h.complete[d] == expected[k][d]);
    assert(h.successful.size() == (k == A32 ? 2u : k == A221 ? 1u : 0u));
  }
  assert(tags[0].size() == 2 && tags[1].size() == 2);
  overlap(0);
  overlap(1);
  cout << "verified" << endl;
}
