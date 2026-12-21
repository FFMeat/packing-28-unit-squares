// Standalone outer-cover checker for the centered 5.82445 board.
// C++17, plus the signed 128-bit integer type of Clang/GCC.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {
using std::array;
using std::string;
using std::vector;
using I = std::int64_t;
using Wide = __int128;
using Mask = std::uint32_t;
constexpr int M = 32, Kmax = 256, Vmax = 64, maxDepth = 64;
constexpr int unit = 4000000, half = unit / 2, board = 11648900;
constexpr int radius = 1998000, reach = 2840000, error = 4;
constexpr int capture = unit * 7 / 16, small = unit / 250;
constexpr I inf = I(1) << 60;
static_assert(std::numeric_limits<int>::digits >= 31);
static_assert(2*I(board)*100000 == I(582445)*unit);
static_assert(2*I(radius)*radius <= I(reach)*reach);

// All input coordinates have magnitude <=16,000,000. Intersections stay
// in their old axis box, even after rounding. Rays are bounded by 2^27,
// normal differences by 2^28, gaps by 2^55. Products of gaps, or of a
// threshold and a ray determinant, use signed 128-bit arithmetic.

void check(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
struct V {
    int x, y;
    V rot() const { return {-y, x}; }
    V operator-() const { return {-x, -y}; }
    V operator-(V b) const { return {x-b.x, y-b.y}; }
    bool operator==(V b) const { return x == b.x && y == b.y; }
    bool operator<(V b) const { return std::tie(x,y) < std::tie(b.x,b.y); }
};
I dot(V a, V b)   { return I(a.x)*b.x + I(a.y)*b.y; }
I cross(V a, V b) { return I(a.x)*b.y - I(a.y)*b.x; }
struct Plane { // dot(n,center) >= h
    V n;
    I h;
    I gap(V p) const { return dot(n,p) - h; }
};
struct Box {
    V lo = {board,board}, hi = {-board,-board};
    void include(V p) {
        lo.x = std::min(lo.x,p.x); lo.y = std::min(lo.y,p.y);
        hi.x = std::max(hi.x,p.x); hi.y = std::max(hi.y,p.y);
    }
    V top(V n) const {
        return {n.x >= 0 ? hi.x : lo.x, n.y >= 0 ? hi.y : lo.y};
    }
    bool apart(const Box& b) const {
        V d{std::max({0,lo.x-b.hi.x,b.lo.x-hi.x}),
            std::max({0,lo.y-b.hi.y,b.lo.y-hi.y})};
        return dot(d,d) >= 2*I(unit)*unit;
    }
};

// Outward round a + (b-a)*num/den. Both integer neighbors are kept
// unless the rational result is itself integral.
std::pair<int,int> bracket(int a, int b, I num, I den) {
    Wide z = Wide(a)*den + Wide(b-a)*num;
    int q = int(z/den);
    Wide r = z%den;
    int l = q - (r < 0), h = q + (r > 0);
    check(l >= std::min(a,b) && h <= std::max(a,b), "bad crossing");
    return {l,h};
}

struct Poly {
    V p[Vmax]{};
    int size = 0;
    Box box;

    void rectangle(int l, int r, int b, int t) {
        if (l > r || b > t) return;
        p[size++] = {l,b};
        if (r != l) p[size++] = {r,b};
        if (t != b) {
            if (r != l) p[size++] = {r,t};
            p[size++] = {l,t};
        }
        box = {{l,b},{r,t}};
    }

    // Rebuild a counterclockwise hull, also allowing a point or segment.
    // On excess complexity decline the cut and retain the previous cover.
    bool replaceHull(V* points, int count) {
        std::sort(points,points+count);
        count = int(std::unique(points,points+count)-points);
        check(count > 0, "no hull points");
        V hull[10*Vmax];
        int n = 0;
        auto add = [&](V v, int start) {
            while (n >= start+2 &&
                   cross(hull[n-1]-hull[n-2],v-hull[n-1]) <= 0) --n;
            hull[n++] = v;
        };
        for (int k=0; k<count; ++k) add(points[k],0);
        if (count > 1) {
            int base = n-1;
            for (int k=count-2; k>=0; --k) add(points[k],base);
            --n;
        }
        if (n > Vmax || (n == size && std::equal(hull,hull+n,p))) return false;
        size = n;
        box = {};
        for (int k=0; k<n; ++k) { p[k] = hull[k]; box.include(p[k]); }
        return true;
    }

    // Outer hull of the intersection with a UNION of closed half-planes.
    // Return whether our stored cover changed. A strict failure at both
    // ends excludes a whole edge. Two good ends already span the edge.
    bool cut(const Plane* planes, int count) {
        if (!size) return false;
        bool live[Vmax];
        int kept = 0;
        for (int k=0; k<size; ++k) {
            int j=0;
            while (j<count && planes[j].gap(p[k]) < 0) ++j;
            live[k] = j<count;
            kept += live[k];
        }
        if (kept == size) return false;
        if (!kept) { size = 0; return true; }
        V points[5*Vmax];
        int n = 0;
        for (int k=0; k<size; ++k) {
            if (live[k]) points[n++] = p[k];
            int next = k+1 == size ? 0 : k+1;
            if (live[k] == live[next]) continue;
            V a = p[live[k] ? next : k], b = p[live[k] ? k : next];
            I num = 0, den = 0;
            for (int j=0; j<count; ++j) {
                I end = planes[j].gap(b);
                if (end < 0) continue;
                I start = -planes[j].gap(a);
                // Earliest crossing measured from the rejected vertex.
                if (!den || Wide(start)*den < Wide(num)*(start+end)) {
                    num = start;
                    den = start+end;
                }
            }
            check(num > 0 && num <= den, "missing crossing");
            auto x = bracket(a.x,b.x,num,den), y = bracket(a.y,b.y,num,den);
            points[n++] = {x.first,y.first};
            if (x.second != x.first) points[n++] = {x.second,y.first};
            if (y.second != y.first) {
                points[n++] = {x.first,y.second};
                if (x.second != x.first) points[n++] = {x.second,y.second};
            }
        }
        return replaceHull(points,n);
    }
};

struct Mesh {
    vector<int> t;
    int K;
    V g[4*Kmax]{};
    I len[Kmax]{}, wall[Kmax]{};
    I width[Kmax][Kmax]{}; // [tile bin][ray modulo a quarter turn]

    explicit Mesh(vector<int> grid) : t(std::move(grid)), K(int(t.size())-1) {
        check(K >= 1 && K <= Kmax && t[0] == 0 && t[K] <= 8192, "grid range");
        for (int r=0; r<K; ++r) check(t[r] < t[r+1], "grid order");
        int Q = t[K], q2 = Q*Q;
        for (int r=0; r<K; ++r) {
            int k = t[r];
            g[r] = {q2-k*k,2*Q*k};
            len[r] = q2+k*k;
            for (int s=1; s<4; ++s) g[r+s*K] = g[r+(s-1)*K].rot();
        }
        // The chart endpoint t=1 is represented by rotating t=0.
        for (int a=0; a<K; ++a) {
            int b = (a+1)%K;
            auto edge = [&](int r) { return I(half)*(g[r].x+g[r].y)/len[r]; };
            wall[a] = board-std::min(edge(a),edge(b));
            int delta = t[a+1]-t[a];
            for (int r=0; r<K; ++r) {
                if (r == a || r == b) {
                    width[a][r] = I(Wide(half)*len[r]*(2*q2-delta*delta)/(2*q2));
                } else {
                    auto at = [&](int e) {
                        I sum = std::abs(dot(g[e],g[r])) + std::abs(cross(g[e],g[r]));
                        return I(Wide(half)*sum/len[e]);
                    };
                    width[a][r] = std::min(at(a),at(b));
                }
            }
        }
    }
    int endpoint(int a, int e, int s) const { return (a+e+s*K)%(4*K); }
};

struct Data {
    V mark[M]{}, ref[M]{};
    Mask labels = 0;
};
Mask bit(int m) { check(m >= 0 && m < M, "label range"); return Mask(1)<<m; }

struct Clause {
    Plane plane[8];
    int count = 0;
    void add(V n, I h) {
        check(count < 8, "clause overflow");
        plane[count++] = {n,h};
    }
};
using Rules = vector<Clause>;
bool enforce(Poly& p, const Rules& rules) {
    bool any = false;
    for (const Clause& c : rules) {
        any |= p.cut(c.plane,c.count);
        if (!p.size) break;
    }
    return any;
}

struct Slice { int bin; Poly poly; bool touched = false; };
struct Owner {
    vector<Slice> pieces;
    Box bounds;
    bool refresh() {
        pieces.erase(std::remove_if(pieces.begin(),pieces.end(),
                     [](const Slice& s) { return !s.poly.size; }),pieces.end());
        bounds = {};
        for (const Slice& s : pieces) {
            bounds.include(s.poly.box.lo);
            bounds.include(s.poly.box.hi);
        }
        return !pieces.empty();
    }
};
using State = array<Owner,M>;

// Keep just the most recent local pattern per mark across input rows.
struct Profile {
    bool ready = false;
    Mask pattern = 0;
    vector<Rules> rules;
    Owner start;

    void prepare(const Mesh& mesh, const Data& d, int m, Mask omitted) {
        V u = d.mark[m];
        Mask near = 0;
        // Only these marks could be strictly inside a tile owning u.
        // The center is at most sqrt(2)*radius from u in Euclidean norm.
        for (int j=0; j<M; ++j) {
            V diff = d.mark[j]-u;
            if (j != m && dot(diff,diff) < 2*I(half+radius)*(half+radius))
                near |= bit(j);
        }
        if (ready && pattern == (near & omitted)) return;
        ready = true;
        pattern = near & omitted;
        rules.resize(mesh.K);
        start.pieces.clear();
        start.pieces.reserve(mesh.K);
        for (int a=0; a<mesh.K; ++a) {
            Rules& list = rules[a];
            list.clear();
            int cap = int(mesh.wall[a]);
            Poly p;
            p.rectangle(std::max(-cap,u.x-reach),std::min(cap,u.x+reach),
                        std::max(-cap,u.y-reach),std::min(cap,u.y+reach));
            if (!p.size) continue;
            auto ray = [&](int s, int e) { return mesh.g[mesh.endpoint(a,e,s)]; };
            for (int s=0; s<4; ++s) {
                Clause c{};
                for (int e=0; e<2; ++e) {
                    V n = ray(s,e);
                    c.add(n,dot(n,u)-radius*mesh.len[(a+e)%mesh.K]);
                }
                list.push_back(c);
            }
            for (int j=0; j<M; ++j) if (near & bit(j)) {
                V v = d.mark[j];
                if (!(pattern & bit(j))) {
                    Clause c{};
                    for (int s=0; s<4; ++s) for (int e=0; e<2; ++e) {
                        V n = ray(s,e);
                        c.add(n,dot(n,v)+mesh.width[a][(a+e)%mesh.K]);
                    }
                    list.push_back(c);
                } else {
                    // For each n some signed d satisfies n.(u-x) <= d.(v-x).
                    for (int s=0; s<4; ++s) {
                        if (dot(ray(s,0),u-v) <= 0 || dot(ray(s,1),u-v) <= 0)
                            continue; // d=n already supplies an endpoint
                        Clause c{};
                        for (int e=0; e<2; ++e) for (int r=1; r<4; ++r) {
                            V n = ray(s,e), w = ray((s+r)%4,e);
                            c.add(n-w,dot(n,u)-dot(w,v));
                        }
                        list.push_back(c);
                    }
                }
            }
            for (int pass=0; pass<3 && p.size; ++pass) if (!enforce(p,list)) break;
            if (p.size) start.pieces.push_back({a,p});
        }
        start.refresh();
    }
};

// Lower bounds on min(g.center + support) for a single source owner.
// Compute "all" lazily, in groups of four signed axes. "incident" needs
// at most two source bins per ray and is available immediately.
struct Envelope {
    const Mesh& mesh;
    const Owner& source;
    const int K;
    const bool plain;
    I all[4*Kmax], incident[4*Kmax];
    bool computed[Kmax]{};
    struct Chain { int head[4*Kmax], prev[4*Kmax]; } prefix, suffix;

    void accumulate(I* h, const Slice& s, int r) const {
        V g = mesh.g[r], f = mesh.g[r+K];
        const Poly& p = s.poly;
        I xmin = dot(g,p.p[0]), xmax = xmin, ymin = dot(f,p.p[0]), ymax = ymin;
        for (int k=1; k<p.size; ++k) {
            I x = dot(g,p.p[k]), y = dot(f,p.p[k]);
            xmin = std::min(xmin,x); xmax = std::max(xmax,x);
            ymin = std::min(ymin,y); ymax = std::max(ymax,y);
        }
        I w = mesh.width[s.bin][r];
        h[r]     = std::min(h[r],    xmin+w);
        h[r+K]   = std::min(h[r+K],  ymin+w);
        h[r+2*K] = std::min(h[r+2*K],-xmax+w);
        h[r+3*K] = std::min(h[r+3*K],-ymax+w);
    }
    void need(int r) {
        if (!computed[r]) {
            for (const Slice& s : source.pieces) accumulate(all,s,r);
            computed[r] = true;
        }
    }

    // u,v,w ordered in one quadrant. Omit v when its source threshold
    // is at least the corresponding combination of the two outer ones.
    // Query chains only to one side of the target bin: for each possible
    // target pose its actual support is linear there, BEFORE rounding.
    bool redundant(int u, int v, int w) const {
        if (u>w) std::swap(u,w);
        V a = mesh.g[u], b = mesh.g[v], c = mesh.g[w];
        return Wide(cross(a,c))*incident[v] >=
               Wide(cross(b,c))*incident[u] + Wide(cross(a,b))*incident[w];
    }
    void build(Chain& c, int first, int step) {
        int top = -1;
        for (int k=0, r=first; k<K; ++k, r+=step) {
            if (incident[r] != inf) {
                if (!plain) {
                    while (top != -1 && c.prev[top] != -1 && redundant(c.prev[top],top,r))
                        top = c.prev[top];
                }
                c.prev[r] = top;
                top = r;
            }
            c.head[r] = top;
        }
    }
    Envelope(const Mesh& x, const Owner& j, bool disable)
        : mesh(x), source(j), K(x.K), plain(disable) {
        std::fill_n(all,4*K,inf);
        std::fill_n(incident,4*K,inf);
        for (const Slice& s : j.pieces) {
            accumulate(incident,s,s.bin);
            accumulate(incident,s,(s.bin+1)%K);
        }
        for (int q=0; q<4; ++q) {
            build(prefix,q*K,1);
            build(suffix,(q+1)*K-1,-1);
        }
    }
    bool constrain(Slice& s) {
        Poly& p = s.poly;
        const int a = s.bin, b = (a+1)%K;
        Plane candidates[4*Kmax];
        int count = 0;
        // Return true if the whole target polygon passes this alternative.
        auto offer = [&](int r, I h) {
            Plane f{mesh.g[r],h+mesh.width[a][r%K]};
            if (f.gap(p.box.top(f.n)) < 0) return false;
            if (f.gap(p.box.top(-f.n)) >= 0) return true;
            check(count < 4*K, "duplicate directions");
            candidates[count++] = f;
            return false;
        };
        need(a);
        for (int base=0; base<4*K; base+=K)
            if (offer(base+a,all[base+a])) return false;
        if (a != b) {
            need(b);
            for (int base=0; base<4*K; base+=K)
                if (offer(base+b,all[base+b])) return false;
        }
        for (int base=0; base<4*K; base+=K) {
            if (a > 0) {
                for (int r=prefix.head[base+a-1]; r!=-1; r=prefix.prev[r]) {
                    // In the wrap bin the zero ray was already offered via all.
                    if (r != base+b && offer(r,incident[r])) return false;
                }
            }
            if (a+2 < K) {
                for (int r=suffix.head[base+a+2]; r!=-1; r=suffix.prev[r])
                    if (offer(r,incident[r])) return false;
            }
        }
        return p.cut(candidates,count);
    }
};

struct Options {
    int sweeps = 12;
    int nodes = 511;
    bool trace = false, plain = false, refine = false;
    string grid = "coarse";
};

enum class Result { Empty, Local, Open, Refined, Fail };
const char* name(Result r) {
    switch (r) {
    case Result::Empty: return "EMPTY";
    case Result::Local: return "LOCAL";
    case Result::Open: return "OPEN";
    case Result::Refined: return "REFINED";
    case Result::Fail: return "FAIL";
    }
    throw std::runtime_error("unknown result");
}

struct Checker {
    const Data& data;
    const Mesh& mesh;
    const Options& opt;
    array<Profile,M> cache;
    vector<int> active;
    bool matching = false;
    I id = 0;
    int visited = 0;
    int emptyLabel = -1;

    bool blank(int m) {
        emptyLabel = m;
        if (opt.trace) std::cerr << id << " node " << std::max(visited,1)
                                 << " empty label " << m << '\n';
        return false;
    }
    bool initialize(State& state, Mask omit) {
        active.clear();
        matching = Mask(~omit) == data.labels;
        for (int m=0; m<M; ++m) if (!(omit & bit(m))) {
            active.push_back(m);
            cache[m].prepare(mesh,data,m,omit);
            state[m] = cache[m].start;
            if (state[m].pieces.empty()) return blank(m);
        }
        return true;
    }
    bool narrow(State& state, int m, Plane f) {
        Owner& o = state[m];
        for (Slice& s : o.pieces) if (s.poly.cut(&f,1)) {
            for (int pass=0; pass<2 && s.poly.size; ++pass)
                if (!enforce(s.poly,cache[m].rules[s.bin])) break;
        }
        return o.refresh() || blank(m);
    }
    bool localBox(State& state) {
        for (int m : active) {
            for (V n : {V{1,0},V{-1,0},V{0,1},V{0,-1}}) {
                if (!narrow(state,m,{n,dot(n,data.ref[m])-capture-error})) return false;
            }
        }
        return true;
    }
    bool captured(const State& state, int distance) const {
        if (!matching) return false;
        for (int m : active) {
            const Box& b = state[m].bounds;
            V a = data.ref[m]-b.lo, c = b.hi-data.ref[m];
            if (std::max({a.x,a.y,c.x,c.y}) + error > distance) return false;
        }
        return true;
    }

    // Sweep sources in label order, using each new bound immediately.
    // No pair is used to narrow its own source during this loop.
    bool sweep(State& state, bool& changed) {
        for (int j : active) {
            const Owner& from = state[j];
            Envelope env(mesh,from,opt.plain);
            for (int i : active) {
                Owner& to = state[i];
                if (i == j || from.bounds.apart(to.bounds)) continue;
                bool update = false;
                for (Slice& s : to.pieces) {
                    if (from.bounds.apart(s.poly.box)) continue;
                    if (env.constrain(s)) {
                        s.touched = true;
                        update = true;
                    }
                }
                if (update) {
                    if (!to.refresh()) return blank(i);
                    changed = true;
                }
            }
        }
        for (int i : active) {
            Owner& o = state[i];
            bool update = false;
            for (Slice& s : o.pieces) if (s.touched) {
                s.touched = false;
                update |= enforce(s.poly,cache[i].rules[s.bin]);
            }
            if (update && !o.refresh()) return blank(i);
        }
        return true;
    }

    void traceBoxes(const State& state) const {
        for (int m : active) {
            const Box& b = state[m].bounds;
            std::cerr << id << " owner " << m << " bins " << state[m].pieces.size()
                      << " x " << b.lo.x << " " << b.hi.x << " y " << b.lo.y << " " << b.hi.y << "\n";
        }
    }
    struct Split { int label = -1; V n{}; I h = 0, score = 0; };
    Split choose(const State& state) const {
        Split best;
        for (int m : active) {
            const Owner& o = state[m];
            // Bias toward central tiles, whose motion can affect many
            // neighbors. A row of six on a board narrower than six also
            // makes the perpendicular coordinate especially informative.
            V mark = data.mark[m];
            int row = 0;
            for (int i : active) row += data.mark[i].y == mark.y;
            I penalty = 1 + dot(mark,mark)/(I(half)*half);
            auto consider = [&](V n, I l, I r) {
                I span = r-l;
                I score = span*span/dot(n,n);
                score = score*1024 / (row == 6 && n.x == 0 ? 1 : penalty);
                if (span >= 2 && score > best.score) best = {m,n,l+span/2,score};
            };
            consider({1,0},o.bounds.lo.x,o.bounds.hi.x);
            consider({0,1},o.bounds.lo.y,o.bounds.hi.y);
            for (V n : {V{1,1},V{1,-1}}) {
                I l = inf, r = -inf;
                for (const Slice& s : o.pieces) for (int k=0; k<s.poly.size; ++k) {
                    I v = dot(n,s.poly.p[k]);
                    l = std::min(l,v); r = std::max(r,v);
                }
                consider(n,l,r);
            }
        }
        return best;
    }

    // Optional stronger conclusion. These are the proposed tilted labels
    // of the supplied reference; their identification is an external premise.
    static bool tilted(int m) {
        constexpr int tilt[] = {6,8,9,11,13,14,17,18,20,22,23,25};
        return std::binary_search(std::begin(tilt),std::end(tilt),m);
    }
    bool angleOK(int m, int a) const {
        I l = mesh.t[a], r = mesh.t[a+1], Q = mesh.t.back();
        if (!tilted(m)) return 500*r <= Q || 500*(Q-l) <= Q+l;
        return 1000000*l >= (270677-2000)*Q && 1000000*r <= (270676+2000)*Q;
    }
    bool refined(const State& state, bool diagnose) const {
        if (!matching) return false;
        bool success = true;
        for (int m : active) {
            const Owner& o = state[m];
            V l = data.ref[m]-o.bounds.lo, r = o.bounds.hi-data.ref[m];
            int d = std::max({l.x,l.y,r.x,r.y}) + error;
            int bad = -1;
            for (const Slice& s : o.pieces)
                if (!angleOK(m,s.bin)) { bad=s.bin; break; }
            success &= (d <= small && bad == -1);
            if (diagnose && (opt.trace || d > small || bad != -1)) {
                std::cerr << id << " label " << m << (tilted(m) ? " tilt" : " upright")
                          << " worst_coordinate " << d << '/' << unit
                          << " bins " << o.pieces.size();
                if (bad != -1) std::cerr << " first_unresolved_angle [" << mesh.t[bad]
                    << ',' << mesh.t[bad+1] << "]/" << mesh.t.back();
                std::cerr << '\n';
            }
        }
        return success;
    }
    void traceSweep(const State& state, int round) const {
        int count = 0, width = 0;
        for (int m : active) {
            const Owner& o = state[m];
            count += int(o.pieces.size());
            V v = o.bounds.hi-o.bounds.lo;
            width = std::max({width,v.x,v.y});
        }
        std::cerr << id << " node " << visited << " sweep " << round
                  << " pieces " << count << " max_span " << width << '\n';
    }

    Result unresolved(const char* why) const {
        if (opt.trace) std::cerr << id << " OPEN after " << visited << " nodes, " << why << '\n';
        return Result::Open;
    }

    // Budgets never establish an exclusion. On OPEN there is no reason to
    // explore the other child, since the whole case must already stay OPEN.
    Result search(State& state, int depth, int m = -1, Plane branch = {}) {
        if (visited >= opt.nodes) return unresolved("node limit");
        if (depth > maxDepth) return unresolved("depth limit");
        ++visited;
        if (m >= 0 && !narrow(state,m,branch)) return Result::Empty;
        for (int round=1; round<=opt.sweeps; ++round) {
            bool changed = false;
            if (!sweep(state,changed)) return Result::Empty;
            if (opt.trace) traceSweep(state,round);
            if (!opt.refine && captured(state,capture)) {
                if (opt.trace) std::cerr << id << " node " << visited << " LOCAL\n";
                return Result::Local;
            }
            if (!changed) break;
        }
        if (opt.refine) return refined(state,true) ? Result::Refined : Result::Open;
        if (opt.trace && depth == 0) traceBoxes(state);
        if (depth == maxDepth) return unresolved("depth limit");
        if (visited >= opt.nodes) return unresolved("node limit");
        Split s = choose(state);
        if (s.label < 0) return unresolved("no useful split");
        if (opt.trace) std::cerr << id << " split " << s.label << " (" << s.n.x
            << ',' << s.n.y << ") at " << s.h << '\n';
        Result left;
        {
            State copy = state;
            left = search(copy,depth+1,s.label,{s.n,s.h});
        }
        if (left == Result::Open) return left;
        Result right = search(state,depth+1,s.label,{-s.n,-s.h});
        if (right == Result::Open) return right;
        return left == Result::Local || right == Result::Local ? Result::Local : Result::Empty;
    }
    Result run(I caseID, Mask omit) {
        id = caseID;
        visited = 0;
        emptyLabel = -1;
        if (opt.refine && Mask(~omit) != data.labels) {
            std::cerr << id << " REFINE requires the exact reference labels\n";
            return Result::Open;
        }
        State state;
        Result result;
        if (!initialize(state,omit) || (opt.refine && !localBox(state))) {
            visited = 1;
            result = Result::Empty;
        } else {
            result = search(state,0);
        }
        if (matching && result == Result::Empty) {
            std::cerr << id << " CONTROL FAILURE: reference eliminated, last empty label "
                      << emptyLabel << " node " << visited << '\n';
            return Result::Fail;
        }
        return result;
    }
};

int number(const string& s, int maximum) {
    check(!s.empty() && s.find_first_not_of("0123456789") == string::npos, "expected integer");
    int v = std::stoi(s);
    check(v > 0 && v <= maximum, "option outside range");
    return v;
}
Options options(int argc, char** argv) {
    Options o;
    bool grid = false, sweeps = false;
    for (int i=1; i<argc; ++i) {
        string key = argv[i];
        auto value = [&]() {
            check(i+1 < argc, "missing option value");
            return string(argv[++i]);
        };
        if (key == "--refine") o.refine = true;
        else if (key == "--plain") o.plain = true;
        else if (key == "--trace") o.trace = true;
        else if (key == "--nodes") o.nodes = number(value(),1000000);
        else if (key == "--sweeps") { o.sweeps = number(value(),200); sweeps = true; }
        else if (key == "--grid") { o.grid = value(); grid = true; }
        else throw std::runtime_error("unknown option " + key);
    }
    if (o.refine && !grid) o.grid = "bridge";
    if (o.refine && !sweeps) o.sweeps = 100;
    return o;
}
vector<int> gridValues(string arg) {
    vector<int> out;
    if (arg.find(',') == string::npos) {
        if (arg.find_first_not_of("0123456789") == string::npos) {
            int n = number(arg,Kmax);
            for (int j=0; j<=n; ++j) out.push_back(j);
            return out;
        }
        check(arg.find_first_not_of("abcdefghijklmnopqrstuvwxyz") == string::npos,
              "expected grid name, bin count or integer list");
        std::ifstream in("proof/grids.json");
        check(in.good(),"cannot read proof/grids.json from working directory");
        string text((std::istreambuf_iterator<char>(in)),{});
        auto key = text.find("\"" + arg + "\"");
        check(key != string::npos,"unknown grid");
        auto l = text.find('[',key), r = text.find(']',l);
        check(l != string::npos && r != string::npos,"missing grid array");
        arg = text.substr(l+1,r-l-1);
    }
    std::istringstream is(arg);
    for (;;) {
        int v;
        check(bool(is >> v) && v >= 0 && v <= 8192, "invalid grid value");
        out.push_back(v);
        check(out.size() <= Kmax+1, "too many bins");
        is >> std::ws;
        if (is.eof()) break;
        check(is.get() == ',', "expected comma");
    }
    return out;
}
int nextInt() {
    int x;
    check(bool(std::cin >> x), "incomplete or invalid header");
    return x;
}
int coordinate() {
    int x = nextInt();
    check(x >= -4000000 && x <= 4000000, "coordinate outside range");
    return 4*x;
}
Data header() {
    Data d;
    check(nextInt() == M,"expected 32 marks");
    for (V& v : d.mark) v = {coordinate(),coordinate()};
    for (int j=0; j<28; ++j) {
        int m = nextInt();
        check(!(d.labels & bit(m)), "duplicate reference label");
        d.labels |= bit(m);
        d.ref[m] = {coordinate(),coordinate()};
    }
    return d;
}
} // namespace

int main(int argc, char** argv) {
    try {
        Options opt = options(argc,argv);
        Mesh mesh(gridValues(opt.grid));
        Data data = header();
        Checker checker{data,mesh,opt,{},{}};
        bool failure = false;
        string line;
        while (std::getline(std::cin,line)) {
            std::istringstream row(line);
            row >> std::ws;
            if (row.eof()) continue;
            I id;
            check(bool(row >> id) && id >= 0, "bad case ID");
            Mask omit = 0;
            for (int j=0; j<4; ++j) {
                int m;
                check(bool(row >> m), "expected four omissions");
                check(!(omit & bit(m)), "duplicate omission");
                omit |= bit(m);
            }
            row >> std::ws;
            check(row.eof(),"extra case fields");
            Result result = checker.run(id,omit);
            std::cout << id << ' ' << name(result) << ' ' << checker.visited << std::endl;
            check(bool(std::cout),"output error");
            failure |= result == Result::Fail;
        }
        check(std::cin.eof() && !std::cin.bad(), "input error");
        return failure ? 2 : 0;
    } catch (const std::exception& e) {
        std::cerr << "second: " << e.what() << '\n';
        return 1;
    }
}
