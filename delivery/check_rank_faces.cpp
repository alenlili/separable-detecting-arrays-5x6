#define CENSUS6_LIBRARY
#include "census6.cpp"
#include "rank_labels.h"
#include <cstring>
#include <numeric>
using namespace Census;
using namespace LowTables;
namespace LineX {
using Line = array<Short, 6>;
using Ind = array<int, 6>;

Short trans[1440][4320], second[720][4320];
int flip[4320];
void init() {
  prep();
  prepare();
  for (int m = 0; m < 4320; m++) {
    P p = perm[m / 6], r;
    for (int j : J)
      r[p[j]] = j;
    int x = m % 6, y = p[x];
    flip[m] = 6 * look(r) + y;
    for (int t = 0; t < 720; t++) {
      P q = perm[t], a, b;
      for (int j : J) {
        a[q[j]] = q[p[j]];
        b[j] = q[p[j]];
      }
      trans[t][m] = 6 * look(a) + q[x];
      second[t][m] = 6 * look(b) + x;
    }
  }
  for (int t = 0; t < 720; t++)
    for (int m = 0; m < 4320; m++)
      trans[720 + t][m] = trans[t][flip[m]];
}
struct Translate {
  int key;
  vector<Ind> to;
  vector<int> maps;
  int y;
};
map<Line, Translate> raw;
map<Line, int> names;
vector<Line> lv;
int gap(const Line &z) {
  U m = 0;
  for (int i : z) {
    assert(!(m & bits[i]));
    m |= bits[i];
  }
  m ^= (U(1) << 36) - 1;
  P p;
  for (int i : J) {
    int w = 63 & (m >> (6 * i));
    assert(__builtin_popcount(w) == 1);
    p[__builtin_ctz(w)] = i;
  }
  return look(p);
}
// Normalize the missing matching, then conjugate and optionally swap the two
// axes.
Translate &norm(const Line &z) {
  assert(is_sorted(z.begin(), z.end()));
  auto it = raw.emplace(z, Translate{});
  auto &r = it.first->second;
  if (it.second) {
    r.y = gap(z);
    Line a, w, b;
    for (int j : J)
      a[j] = second[r.y][z[j]];
    b.fill(65535);
    for (int k = 0; k < 1440; k++) {
      for (int j : J)
        w[j] = trans[k][a[j]];
      sort(w.begin(), w.end());
      if (w > b)
        continue;
      if (w < b) {
        r.to.clear();
        r.maps.clear();
        b = w;
      }
      Ind q;
      for (int j : J)
        q[j] = find(w.begin(), w.end(), trans[k][a[j]]) - w.begin();
      r.to.push_back(q);
      r.maps.push_back(k);
    }
    int k = names.size();
    auto e = names.emplace(b, k);
    r.key = e.first->second;
    if (e.second)
      lv.push_back(b);
  }
  return r;
}
struct BoardData {
  Board b;
  int type;
  array<Translate *, 12> fix;
  array<Line, 12> lines;
  array<Ind, 12> pos;
};
vector<BoardData> data;
void load(int argc, char **argv) {
  init();
  for (int k = 1; k < argc; k++) {
    ifstream in(argv[k]);
    assert(in);
    int i;
    Board a;
    while (in >> i) {
      assert(i >= 0 && i < 17);
      for (auto &h : a) {
        in >> h;
        assert(h < 4320);
      }
      assert(in);
      BoardData u;
      u.b = a;
      u.type = i;
      for (int axis = 0; axis < 12; axis++) {
        auto &r = u.lines[axis];
        for (int j : J)
          r[j] = a[axis < 6 ? 6 * axis + j : axis - 6 + 6 * j];
        Line original = r;
        sort(r.begin(), r.end());
        auto &s = norm(r);
        u.fix[axis] = &s;
        for (int j : J)
          u.pos[axis][j] = find(r.begin(), r.end(), original[j]) - r.begin();
      }
      data.push_back(u);
    }
    assert(in.eof());
  }
  cout << "loaded " << data.size() << " raw " << raw.size() << " names "
       << lv.size() << " time " << double(clock()) / CLOCKS_PER_SEC << endl;
}
void check() {
  vector<int> marks(lv.size());
  int stats[7] = {}, tables[13] = {};
  for (auto &v : data)
    for (int a = 0; a < 12; a++) {
      auto &u = *v.fix[a];
      for (auto &e : u.to)
        marks[u.key] |= 1 << e[v.pos[a][a % 6]];
    }
  for (int i : marks)
    stats[__builtin_popcount(i)]++;
  for (auto &v : data) {
    int n = 0;
    for (auto &r : v.fix)
      n += __builtin_popcount(marks[r->key]) == 1;
    tables[n]++;
  }
  cout << "marks";
  for (auto s : stats)
    cout << " " << s;
  cout << " tables";
  for (auto s : tables)
    cout << " " << s;
  cout << endl;
}

struct Arc {
  Line line;
  int ownerMap, ownerY, remoteMap, remoteY, remoteKey, remotePos;
  int occupy = 0;
  vector<pair<int, int>> near;
};
struct Table {
  map<Line, int> index;
  vector<Arc> units;
  LL deg = 0;
  int edge(const Line &w, int h, int y, const Translate &r, int pos) {
    int q = index.size();
    auto s = index.emplace(w, q);
    if (s.second)
      units.push_back({w, h, y, r.maps[0], r.y, r.key, r.to[0][pos]});
    return s.first->second;
  }
};
using Family = array<Table, 6>;
vector<Family> fan;
Line act(const Line &v, int h, int y) {
  Line w;
  for (int i : J)
    w[i] = trans[h][second[y][v[i]]];
  sort(w.begin(), w.end());
  return w;
}
int invS[720], invT[1440];
void inverted() {
  for (int i = 0; i < 720; i++) {
    P p = perm[i], v;
    for (int j : J)
      v[p[j]] = j;
    invS[i] = invT[i] = look(v);
    invT[720 + i] = invT[i] + 720;
  }
}
// Change coordinates from the frame of a line to that of its neighbor.
Line turn(const Line &v, const Arc &a) {
  Line w;
  for (int i : J) {
    int m = second[invS[a.ownerY]][trans[invT[a.ownerMap]][v[i]]];
    w[i] = trans[a.remoteMap][second[a.remoteY][m]];
  }
  sort(w.begin(), w.end());
  return w;
}
LL nactions, nel, nde, nn;

using Mask = vector<U>;
struct Lens {
  map<Line, int> ix;
  vector<Line> vec;
  vector<unsigned char> shown, support;
  vector<int> mark;
  vector<int> used;
  int add(const Line &v) {
    int q = ix.size();
    auto r = ix.emplace(v, q);
    if (r.second) {
      vec.push_back(v);
      mark.push_back(-1);
    }
    return r.first->second;
  }
  void reset() {
    shown.assign(vec.size(), 0);
    support.assign(vec.size(), 0);
    used.clear();
  }
  void show(int k, Family &fam) {
    if (shown[k])
      return;
    shown[k] = 1;
    used.push_back(k);
    for (int j : J)
      fam[j].units[vec[k][j]].occupy = 1;
  }

  void sweep(int key) {
    auto &s = fan[key];
    int n = used.size();
    if (!n)
      return;
    int blocks = (n + 63) / 64;
    array<vector<Mask>, 6> allow;
    array<Mask, 6> color;
    for (auto &e : color)
      e.resize(blocks);
    for (int i = 0; i < n; i++) {
      int a = mark[used[i]];
      assert(a >= 0);
      color[a][i / 64] |= U(1) << (i % 64);
    }

    for (int j : J) {
      auto &t = s[j];
      vector<Mask> by(t.units.size(), Mask(blocks));
      allow[j] = by;
      for (int i = 0; i < n; i++)
        by[vec[used[i]][j]][i / 64] |= U(1) << (i % 64);
      for (int a = 0; a < (int)t.units.size(); a++)
        if (t.units[a].occupy) {
          auto &x = t.units[a];
          auto &b = fan[x.remoteKey][x.remotePos];
          for (auto h : x.near)
            if (t.units[h.first].occupy && b.units[h.second].occupy) {
              for (int v = 0; v < blocks; v++)
                allow[j][a][v] |= by[h.first][v];
            }
        }
    }
    for (int i : used) {
      auto &x = vec[i];
      // The second plane must satisfy all six incidence tests at once.
      for (int k = 0; k < blocks; k++) {
        U u = ~U(0);
        for (int j : J) {
          u &= allow[j][x[j]][k];
          if (!u)
            break;
        }
        if (u & color[mark[i]][k])
          support[i] |= 1;
        if (u & ~color[mark[i]][k])
          support[i] |= 2;
        if (support[i] == 3)
          break;
      }
    }
  }
};
vector<Lens> lenses;
vector<int> refs;

struct Loc {
  int key;
  Line ids;
  int first, last;
};
vector<array<Loc, 12>> base;
void records() {
  inverted();
  fan.resize(lv.size());
  lenses.resize(lv.size());
  base.resize(data.size());
  int idx = 0, maxaut = 0;
  for (auto &v : data) {
    for (int a = 0; a < 12; a++) {
      auto &q = *v.fix[a];
      auto &s = fan[q.key];
      int na = q.to.size();
      maxaut = max(maxaut, na);
      for (int n = 0; n < na; n++) {
        int k = q.maps[n];
        auto &d = base[idx][a];
        if (!n) {
          d.key = q.key;
          d.first = refs.size();
        }
        Line slot;
        nactions++;
        for (int j : J) {
          int col = j + (a < 6 ? 6 : 0), r = q.to[n][v.pos[a][j]];
          auto &w = s[r];
          Line z = act(v.lines[col], k, q.y);
          int x = w.edge(z, k, q.y, *v.fix[col], v.pos[col][a % 6]);
          w.deg++;
          if (!n) {
            assert(x < 65536);
            d.ids[r] = x;
          }
          slot[r] = x;
        }
        auto &l = lenses[d.key];
        int p = l.add(slot);
        int mark = q.to[n][v.pos[a][a % 6]];
        assert(l.mark[p] < 0 || l.mark[p] == mark);
        l.mark[p] = mark;
        refs.push_back(p);
        d.last = refs.size();
      }
    }
    idx++;
  }
  LL n = 0, nn = 0, peak = 0, deg = 0;
  for (auto &s : fan)
    for (auto &e : s) {
      LL r = e.units.size();
      n += r;
      nn += r * r;
      peak = max(peak, r);
      deg = max(deg, e.deg);
    }
  cout << "actions " << nactions << " maxaut " << maxaut << " edges " << n
       << " peak " << peak << " sumsqr " << nn << " maxuses " << deg << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
}
void neighbors() {
  for (auto &s : fan)
    for (auto &e : s)
      for (auto &a : e.units) {
        auto &r = fan[a.remoteKey][a.remotePos];
        for (int i = 0; i < (int)e.units.size(); i++) {
          auto &b = e.units[i];
          auto z = turn(b.line, a);
          auto t = r.index.find(z);
          if (t != r.index.end()) {
            a.near.push_back({i, t->second});
            nel++;
          }
        }
        if (!a.near.empty())
          nde++;
        nn++;
      }
  cout << "supported " << nde << "/" << nn << " triangles " << nel << " time "
       << clock() / double(CLOCKS_PER_SEC) << endl;
  int ok = 0;
  for (auto &v : base) {
    bool good = true;
    for (auto &d : v)
      for (int j : J)
        if (fan[d.key][j].units[d.ids[j]].near.empty()) {
          good = false;
          break;
        }
    ok += good;
  }
  cout << "left " << ok << endl;
}

// The two lines at a diagonal cell either both keep their mark or both move it.
int common(const Loc &a, const Loc &b) {
  return lenses[a.key].support[refs[a.first]] &
         lenses[b.key].support[refs[b.first]];
}
void propagate() {
  vector<int> active(base.size());
  iota(active.begin(), active.end(), 0);
  int peak = 0;
  LL total = 0;
  for (auto &u : lenses) {
    total += u.vec.size();
    peak = max(peak, (int)u.vec.size());
    u.ix.clear();
  }
  cout << "slots " << total << " peak " << peak << endl;
  while (!active.empty()) {
    for (auto &s : fan)
      for (auto &z : s)
        for (auto &a : z.units)
          a.occupy = 0;
    for (auto &t : lenses)
      t.reset();
    for (int i : active)
      for (auto &s : base[i])
        for (int p = s.first; p < s.last; p++)
          lenses[s.key].show(refs[p], fan[s.key]);
    for (int q = 0; q < (int)lv.size(); q++)
      lenses[q].sweep(q);
    int n = 0, nt = 0, types = 0;
    for (auto &u : lenses)
      if (u.used.size())
        nt += u.used.size(), types++;
    for (int i : active) {
      bool ok = true;
      for (auto &s : base[i]) {
        int y = lenses[s.key].support[refs[s.first]];
        for (int p = s.first + 1; p < s.last; p++)
          assert(y == lenses[s.key].support[refs[p]]);
        if (!y) {
          ok = false;
          break;
        }
      }
      for (int j : J)
        if (!common(base[i][j], base[i][j + 6]))
          ok = false;
      if (ok)
        active[n++] = i;
    }
    cout << "left " << n << " of " << active.size() << " slots " << nt
         << " types " << types << " time " << clock() / double(CLOCKS_PER_SEC)
         << endl;
    if (n == int(active.size()))
      break;
    active.resize(n);
  }
  vector<int> marks(lv.size());
  for (int i : active)
    for (int j = 0; j < 12; j++) {
      auto &u = data[i];
      auto &s = *u.fix[j];
      for (auto &p : s.to)
        marks[s.key] |= 1 << p[u.pos[j][j % 6]];
    }
  int stats[7] = {}, dist[13] = {}, whole[7] = {};

  for (int i : marks)
    stats[__builtin_popcount(i)]++;
  for (int i : active) {
    auto &v = data[i];
    int n = 0, m = 0;
    for (int j : J) {
      bool a = __builtin_popcount(marks[v.fix[j]->key]) == 1;
      bool b = __builtin_popcount(marks[v.fix[j + 6]->key]) == 1;
      n += a + b;
      m += !(common(base[i][j], base[i][j + 6]) & 2);
    }
    dist[n]++;
    whole[m]++;
  }
  for (int i = 0; i < 5; i++)
    assert(!whole[i]);
  assert(active.size() == 157529);
  cout << "after:";
  for (int x : stats)
    cout << " " << x;
  cout << " hist";
  for (int y : dist)
    cout << " " << y;
  cout << " whole";
  for (int y : whole)
    cout << " " << y;
  cout << endl;
}
} // namespace LineX
int main(int argc, char **argv) {
  assert(argc >= 2);
  LineX::load(argc, argv);
  assert(LineX::data.size() == 195188);
  LineX::check();
  LineX::records();
  LineX::neighbors();
  LineX::propagate();
}
