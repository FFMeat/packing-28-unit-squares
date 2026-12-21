// Discrete angular cover with integer outer polygons for possible centers.
// Based on the support argument in Joost de Winter's s20_proof/Geometry.md §§3-4.
// All decisions use integers. See PROOF.md for the inclusion invariant.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr int unit=4000000, H=11648900, rad=1998000, N=32;
int Q;
constexpr I INF=I(1)<<54;
struct Point {
    int x,y;
    Point operator+(Point p)const{return {x+p.x,y+p.y};}
    Point operator-(Point p)const{return {x-p.x,y-p.y};}
    bool operator<(Point p)const{return x!=p.x?x<p.x:y<p.y;}
    bool operator==(Point p)const{return x==p.x&&y==p.y;}
};
inline I dot(Point a,Point b){return I(a.x)*b.x+I(a.y)*b.y;}
inline I cross(Point a,Point b){return I(a.x)*b.y-I(a.y)*b.x;}
inline Point rot(Point p){return {-p.y,p.x};}
struct Ray {
    Point d;
    int norm;
    Ray turn()const{return {rot(d),norm};}
};
struct Plane { // allowed half-plane d.p >= t
    Point d;
    I t;
    I gap(Point p)const{return dot(d,p)-t;}
};
using Planes=vector<Plane>;
using Poly=vector<Point>;
using Tile=vector<Poly>;
using State=array<Tile,N>;
array<Point,N> marks,refpos;
int K,nd;
vector<Ray> dirs;
vector<vector<I>> width;
vector<int> edge;
vector<int> neighbors[N];
Poly hull(Poly &p){
    assert(p.size()<10000);
    sort(p.begin(),p.end());
    p.erase(unique(p.begin(),p.end()),p.end());
    if(p.size()<3)return p;
    Poly out(p.size()*2);
    int n=0;
    for(Point a:p){
        while(n>=2&&cross(out[n-1]-out[n-2],a-out[n-1])<=0)--n;
        out[n++]=a;
    }
    int stop=n;
    for(int i=int(p.size())-2;i>=0;--i){
        Point a=p[i];
        while(n>stop&&cross(out[n-1]-out[n-2],a-out[n-1])<=0)--n;
        out[n++]=a;
    }
    out.resize(n-1);
    return out;
}
I area(const Poly&p){
    I ans=0;
    if(!p.empty()){
        Point prev=p.back();
        for(auto a:p){ans+=cross(prev,a);prev=a;}
    }
    return ans;
}
inline void add_cross(Poly &out,Point a,Point b,I an,I bn){
    // a outside, b inside. Intersection (bn*a+an*b)/(an+bn).
    assert(an>0&&bn>=0);
    I den=an+bn;
    auto calc=[&](int x,int y){
        Wide z=Wide(bn)*x+Wide(an)*y;
        return int((z-(z<0?den-1:0))/den);
    };
    int x=calc(a.x,b.x), y=calc(a.y,b.y);
    assert(abs(x)<4*unit && abs(y)<4*unit);
    out.push_back({x,y});out.push_back({x,y+1});
    out.push_back({x+1,y});out.push_back({x+1,y+1});
}
uint64_t ncalls=0,ncuts=0,nkills=0;
bool restrict_to(Poly &p,const Planes& exits){
    // Outer hull of p intersected with a union of closed half-planes.
    if(p.empty())return false;
    ++ncalls;
    const int n=int(p.size());
    static vector<uint8_t> ok;
    ok.assign(n,0);
    int cnt=0;
    for(int k=0;k<n;++k){
        for(auto h:exits)if(h.gap(p[k])>=0){ok[k]=1;++cnt;break;}
    }
    if(cnt==n)return false;
    if(!cnt){p.clear();++nkills;return true;}
    static Poly q;
    q.clear();
    for(int i=0;i<n;++i)if(ok[i]){
        q.push_back(p[i]);
        for(int j:{i==0?n-1:i-1,i+1==n?0:i+1})if(!ok[j]){
            I an=1,bn=-1;
            for(auto h:exits){
                I b=h.gap(p[i]);if(b<0)continue;
                I a=-h.gap(p[j]);
                if(Wide(b)*an>Wide(a)*bn)an=a,bn=b;
            }
            add_cross(q,p[j],p[i],an,bn);
        }
    }
    auto r=hull(q);
    auto before=area(p),after=area(r);
    if(after>=before-before/1000)return false;
    p=std::move(r);++ncuts;
    return true;
}
Ray make_ray(int t){
    return {{Q*Q-t*t,2*Q*t},Q*Q+t*t};
}
int wall(Ray u){return H-int(I(unit/2)*(u.d.x+u.d.y)/u.norm);}
void init(){
    cin>>Q>>K;
    assert(cin&&Q>=2&&Q<=8192&&K>=4&&K<=256);
    edge.resize(K+1);
    for(int &e:edge){
        cin>>e;
        assert(cin&&0<=e&&e<=Q);
    }
    assert(4<=K&&K<=256);
    nd=K*4;
    dirs.resize(nd+1);
    for(int a=1;a<=K;++a)assert(edge[a]>edge[a-1]);
    assert(edge.front()==0&&edge.back()==Q);
    for(int a=0;a<K;++a){
        auto v=make_ray(edge[a]);
        for(int r=0;r<4;++r,v=v.turn())dirs[a+r*K]=v;
    }
    dirs[nd]=dirs[0];
    width.assign(K,vector<I>(nd));
    for(int a=0;a<K;++a){
        for(int g=0;g<nd;++g){
            Ray n=dirs[g];
            auto half=[&](Ray d){
                return I(Wide(unit/2)*(abs(dot(d.d,n.d))+abs(cross(d.d,n.d)))/d.norm);
            };
            I h=min(half(dirs[a]),half(dirs[a+1]));
            if(g%K==a||g%K==(a+1)%K){
                int dt=edge[a+1]-edge[a];
                h=I(Wide(unit/2)*n.norm*(2*Q*Q-dt*dt)/(2*Q*Q));
            }
            width[a][g]=h;
        }
    }
    for(int i=0;i<N;++i){
        for(int j=0;j<N;++j)if(i!=j&&dot(marks[i]-marks[j],marks[i]-marks[j])<=8LL*unit*unit)
            neighbors[i].push_back(j);
        sort(neighbors[i].begin(),neighbors[i].end(),[=](int j,int k){
            auto a=marks[j]-marks[i],b=marks[k]-marks[i];
            return dot(a,a)!=dot(b,b)?dot(a,a)<dot(b,b):j<k;
        });
    }
}
struct Cap {
    vector<I> all,owned;
    vector<Planes> exits;
    void update(const Tile &t){
        all.assign(nd,INF);owned.assign(nd,INF);
        for(int a=0;a<K;++a){
            auto &p=t[a];if(p.empty())continue;
            for(int g=0;g<nd;++g){
                Point d=dirs[g].d;
                I mn=INF;
                for(auto x:p)mn=min(mn,dot(d,x));
                I h=mn+width[a][g];
                all[g]=min(all[g],h);
                if(g%K==a||g%K==(a+1)%K)owned[g]=min(owned[g],h);
            }
        }
        exits.resize(K);
        for(int a=0;a<K;++a){
            auto &e=exits[a];e.clear();
            for(int g=0;g<nd;++g){
                I h=(g%K==a||g%K==(a+1)%K)?all[g]:owned[g];
                if(h==INF)continue;
                Plane w{dirs[g].d,h+width[a][g]};
                while(e.size()>=2){
                    Plane v=e.back(),u=e[e.size()-2];
                    auto z=cross(u.d,w.d);
                    if(z<=0||Wide(v.t)*z<Wide(u.t)*cross(v.d,w.d)+Wide(w.t)*cross(u.d,v.d))break;
                    e.pop_back();
                }
                e.push_back(w);
            }
        }
    }
};
// Static constraints. For each fixed direction on the tile, its owned
// mark cannot be farther away than the farthest signed projection of q.
using Rules=vector<Planes>;
Rules rules(int i,int a,uint32_t mask){
    Rules out;
    auto l=dirs[a],r=dirs[a+1];
    for(int z=0;z<4;++z,l=l.turn(),r=r.turn()){
        out.push_back({{l.d,dot(l.d,marks[i])-I(rad)*l.norm},
                       {r.d,dot(r.d,marks[i])-I(rad)*r.norm}});
    }
    for(int j:neighbors[i]){
        auto m=marks[i],q=marks[j];
        if(dot(m-q,m-q)>2LL*unit*unit)break;
        if(mask>>j&1){
            Planes ban;
            for(int k=0;k<4;++k)for(int dr=0;dr<2;++dr){
                int g=(a+k*K+dr)%nd;
                Point v=dirs[g].d;
                ban.push_back({v,dot(v,q)+width[a][g]});
            }
            out.push_back(std::move(ban));
        }else{
            for(int k=0;k<4;++k,l=l.turn(),r=r.turn()){
                if(dot(l.d,m-q)<=0||dot(r.d,m-q)<=0)continue;
                Planes near;
                for(auto d:{l.d,r.d}){
                    Point w=rot(d);
                    for(int u=0;u<3;++u,w=rot(w))
                        near.push_back({d-w,dot(d,m)-dot(w,q)});
                }
                out.push_back(std::move(near));
            }
        }
    }
    return out;
}
bool static_clip(Poly &p,const Rules &rules,int rounds){
    bool hit=false;
    for(int i=0;i<rounds;++i){
        bool change=false;
        for(auto &e:rules){
            change|=restrict_to(p,e);
            if(p.empty())return true;
        }
        if(!change)break;
        hit=true;
    }
    return hit;
}
struct Profile{
    State start;
    array<vector<Rules>,N> fixed;
    vector<int> ids;
    void reset(uint32_t mask){
        for(int i=0;i<N;++i)if(mask>>i&1){
            ids.push_back(i);
            start[i].resize(K);fixed[i].resize(K);
            for(int a=0;a<K;++a){
                int w=max(wall(dirs[a]),wall(dirs[a+1]));
                Point m=marks[i];
                int b=unit*71/100;
                int x0=max(-w,m.x-b),x1=min(w,m.x+b),y0=max(-w,m.y-b),y1=min(w,m.y+b);
                assert(x0<x1&&y0<y1);
                auto &p=start[i][a];p={{x0,y0},{x1,y0},{x1,y1},{x0,y1}};
                fixed[i][a]=rules(i,a,mask);
                static_clip(p,fixed[i][a],3);
            }
        }
    }
};
bool alive(const Tile&t){for(auto &p:t)if(!p.empty())return true;return false;}
struct Box{
    int x=H,y=H,X=-H,Y=-H,n=0;
    void fit(const Tile&t){
        for(auto &p:t)if(!p.empty()){
            ++n;
            for(auto z:p){
                x=min(x,z.x);X=max(X,z.x);y=min(y,z.y);Y=max(Y,z.y);
            }
        }
    }
};
uint64_t sweeps=0;
bool propagate(State &s,const Profile &pr,int rounds,int first=-1){
    static Cap c;
    array<bool,N> dirty{};array<Box,N> box{};
    for(int i:pr.ids){
        if(!alive(s[i]))return false;
        dirty[i]=first<0||first==i;box[i].fit(s[i]);
    }
    for(int r=0;r<rounds;++r){
        ++sweeps;bool any=false;
        for(int j:pr.ids)if(dirty[j]){
            any=true;dirty[j]=false;
            c.update(s[j]);
            for(int i:neighbors[j])if(!s[i].empty()){
                Box u=box[i],v=box[j];int d=unit*3/2;
                if(u.x>v.X+d||u.X+d<v.x||u.y>v.Y+d||u.Y+d<v.y)continue;
                bool changed=false;
                for(int a=0;a<K;++a){
                    Poly &p=s[i][a];
                    if(restrict_to(p,c.exits[a])){
                        changed=true;
                        if(!p.empty())static_clip(p,pr.fixed[i][a],1);
                    }
                }
                if(changed){
                    if(!alive(s[i]))return false;
                    box[i]=Box{};box[i].fit(s[i]);dirty[i]=true;
                }
            }
        }
        if(!any)break;
    }
    return true;
}

int nodes,lim,deep,captured,method;

int nref=0;
struct Split{
    int i=-1;
    Point d{0,0};
    I m=0;
    Wide weight=0;
    I divisor=1;
};
bool capture(const State&s,const Profile &pr){
    if(!nref)return false;
    for(int i:pr.ids){
        Box box;box.fit(s[i]);
        // The reference is enclosed within one millionth of the loaded centers.
        Point q=refpos[i];
        constexpr int d=7*unit/16-4;
        if(q.x-box.x>d||box.X-q.x>d||q.y-box.y>d||box.Y-q.y>d)return false;
    }
    return true;
}
Split suggest(const State&s,const Profile&pr){
    Split z;
    for(int i:pr.ids){
        Box box;box.fit(s[i]);
        for(Point d: {Point{1,0},Point{0,1},Point{1,1},Point{1,-1}}){
            if(!method && d.x&&d.y)continue;
            I l=INF,h=-INF,avg=0;
            for(auto &p:s[i])if(!p.empty()){
                I x=INF,y=-INF;
                for(auto v:p){I r=dot(d,v);x=min(x,r);y=max(y,r);}
                avg+=y-x;l=min(x,l);h=max(y,h);
            }
            if(h-l<100)continue;
            // Prefer broad projections. Ordering affects only runtime.
            I v=h-l;
            I denom=1;
            if(method==1){
                v=6*v*box.n-5*avg;
                denom=I(box.n)*box.n*dot(d,d);
            }
            assert(0<v && v<=I(6)*64000000*256);
            assert(1<=denom && denom<=256*256*2);
            Wide weight=Wide(v)*v;
            if(weight*z.divisor>z.weight*denom)
                z={i,d,(h+l)/2,weight,denom};
        }
    }
    return z;
}
bool dfs(State&s,const Profile&pr,int rounds,int depth,int first){
    if(nodes>=lim||depth>=80)return true;
    nodes++;deep=max(deep,depth);
    if(!propagate(s,pr,rounds,first))return false;
    if(capture(s,pr)){
        ++captured;
        return false;
    }
    if(nodes>=lim)return true;
    Split z=suggest(s,pr);
    if(z.i<0)return true;
    for(int side:{1,-1}){
        State t=s;
        Planes cut={{{z.d.x*side,z.d.y*side},z.m*side}};
        for(int a=0;a<K;++a){
            auto &p=t[z.i][a];
            if(restrict_to(p,cut))static_clip(p,pr.fixed[z.i][a],2);
        }
        if(dfs(t,pr,rounds,depth+1,z.i))return true;
    }
    return false;
}
void bridge(Profile &pr){
    assert(pr.ids.size()==28);
    // Cover all packings in the closed 7/16 center neighborhood.
    for(int i:pr.ids)for(auto &p:pr.start[i]){
        for(Point u:{Point{1,0},Point{-1,0},Point{0,1},Point{0,-1}})
            restrict_to(p,{{u,dot(u,refpos[i])-(7*unit/16+4)}});
    }
    assert(propagate(pr.start,pr,100));
    int pos=0,tilts=0,kept=0;
    for(int i:pr.ids){
        Box b;b.fit(pr.start[i]);
        assert(b.n>0);
        Point q=refpos[i];
        pos=max({pos,b.X-q.x,q.x-b.x,b.Y-q.y,q.y-b.y});
        // These are the upright labels verified in instances.py.
        bool upright=(i<=5||i==10||i==15||i==16||i==21||i>=26);
        tilts+=!upright;
        for(int a=0;a<K;++a)if(!pr.start[i][a].empty()){
            ++kept;
            I l=edge[a],r=edge[a+1];
            if(upright){
                // tan(theta/2) or tan((pi/2-theta)/2) <= 1/500.
                assert(500*r<=Q || 500*(Q-l)<=Q+l);
            }else{
                // t* is strictly between 270676 and 270677 millionths.
                assert(1000000*l>=I(Q)*(270677-2000));
                assert(1000000*r<=I(Q)*(270676+2000));
            }
        }
    }
    assert(pos+4<=unit/250 && tilts==12);
    cout<<"bridge OK: "<<K<<" bins, "<<sweeps<<" sweeps, "<<kept
        <<" live bins summed over 28 owners, max center error <= "
        <<pos+4<<"/"<<unit<<", angle error <= 1/250"<<endl;
}
int main(){
    int m;
    cin>>m;
    assert(cin&&m==N);
    for(auto &p:marks){
        cin>>p.x>>p.y;
        assert(cin&&abs(I(p.x))<2900000&&abs(I(p.y))<2900000);
        p.x*=unit/1000000;
        p.y*=unit/1000000;
    }
    uint32_t active=0;
    for(int j=0;j<28;++j){
        int i,x,y;cin>>i>>x>>y;
        assert(cin&&i>=0&&i<32&&!(active>>i&1)&&abs(I(x))<=3000000&&abs(I(y))<=3000000);
        active|=1u<<i;
        refpos[i]={x*4,y*4};
    }
    init();
    int rounds,refine,count;
    cin>>rounds>>lim>>method>>refine>>count;
    assert(cin&&0<rounds&&rounds<=200&&0<lim&&lim<=1000000);
    assert((method==0||method==1)&&(refine==0||refine==1));
    assert(1<=count&&count<=9094&&(!refine||count==1));
    while(count--){
        int id,a,b,c,d;
        cin>>id>>a>>b>>c>>d;
        assert(cin&&id>=0&&id<9094&&0<=a&&a<b&&b<c&&c<d&&d<32);
        ncalls=ncuts=nkills=sweeps=0;
        Profile pr;
        uint32_t mask=~((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d));
        pr.reset(mask);
        assert((id==8958)==(mask==active));
        if(refine){
            assert(mask==active);
            bridge(pr);
            continue;
        }
        nodes=deep=captured=0;
        nref=(mask==active);
        bool open=dfs(pr.start,pr,rounds,0,-1);
        assert(open||!nref||captured);
        cout<<id<<' '<<(open?"OPEN":(captured?"LOCAL":"EMPTY"))<<' '
            <<nodes<<" "<<deep<<" "<<captured<<" "<<sweeps<<' '<<ncalls
            <<' '<<ncuts<<' '<<nkills<<endl;
    }
    cin>>ws;
    assert(cin.eof());
}
