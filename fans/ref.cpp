// Exact rays of the common refinement of the normal fans of given polynomials (minimum convention: alpha -> t^v alpha, t -> 0).
// Depth-first: start fan = the n+1 simplicial cones on n of the vectors {e_1..e_n, -(1..1)} (covers R^n); every cone is cut into ALL its full-dimensional
// pieces by every polynomial in turn (double description, integers only). The union of the pieces is the whole cone, so every ray of the refinement is an
// extremal ray of some final piece. The start fan can add rays; a separate exact rank test removes them.
// usage: ref polys.txt i n k0 limit_seconds [sig [RAYFILE]]   with RAYFILE the maximal cones are printed instead of the rays;   work is split by the index of the cone after k0 polynomials
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <algorithm>
#include <chrono>
using namespace std; typedef int64_t I; typedef unsigned __int128 M;
int n,NP; struct V{int32_t x[8];}; struct Poly{vector<V> e;}; vector<Poly> P;
struct Cone{vector<V> r; vector<M> t; int nf;};      // t: tight facets of each ray
static inline I dot(const V&a,const V&b){I s=0;for(int i=0;i<n;i++)s+=(I)a.x[i]*b.x[i];return s;}
static I gcd_(I a,I b){if(a<0)a=-a;if(b<0)b=-b;while(b){I c=a%b;a=b;b=c;}return a;}
static inline int pc(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
void die(const char*s){fprintf(stderr,"%s\n",s);exit(3);}
long ncut=0,maxrays=0;
// intersect with h.v>=0 ; false if the result is not full-dimensional
bool cut(Cone&c,const V&h){ int m=c.r.size(); static thread_local vector<I> s; s.resize(m); bool pos=false,neg=false; for(int i=0;i<m;i++){s[i]=dot(h,c.r[i]);pos|=s[i]>0;neg|=s[i]<0;}
  if(!neg)return pos||false; if(!pos)return false; ncut++;
  if(c.nf>=127){ // drop redundant inequalities: tight set too small or contained in another
    vector<vector<int>> T(c.nf); for(int f=0;f<c.nf;f++)for(int i=0;i<m;i++)if(c.t[i]>>f&1)T[f].push_back(i);
    vector<int> keep; for(int f=0;f<c.nf;f++){ bool ok=(int)T[f].size()>=n-1; for(int g=0;ok&&g<c.nf;g++)if(g!=f&&includes(T[g].begin(),T[g].end(),T[f].begin(),T[f].end())&&(T[g].size()>T[f].size()||g<f))ok=false; if(ok)keep.push_back(f);} 
    for(int i=0;i<m;i++){M q=0;for(size_t k=0;k<keep.size();k++)if(c.t[i]>>keep[k]&1)q|=(M)1<<k;c.t[i]=q;} c.nf=keep.size(); if(c.nf>=127)die("too many facets"); }
  M bit=(M)1<<c.nf; Cone d; d.nf=c.nf+1; for(int i=0;i<m;i++)if(s[i]>=0){d.r.push_back(c.r[i]);d.t.push_back(c.t[i]|(s[i]==0?bit:0));}
  for(int i=0;i<m;i++)if(s[i]>0)for(int j=0;j<m;j++)if(s[j]<0){ M q=c.t[i]&c.t[j]; if(pc(q)<n-2)continue; bool adj=true; for(int k=0;k<m&&adj;k++)if(k!=i&&k!=j&&(c.t[k]&q)==q)adj=false; if(!adj)continue;
      I w[8],g=0; for(int k=0;k<n;k++){w[k]=s[i]*c.r[j].x[k]-s[j]*c.r[i].x[k];g=gcd_(g,w[k]);} V v; memset(&v,0,sizeof v); for(int k=0;k<n;k++){w[k]/=g; if(llabs(w[k])>1000000)die("entry overflow"); v.x[k]=w[k];} d.r.push_back(v); d.t.push_back(q|bit); }
  maxrays=max(maxrays,(long)d.r.size()); c=move(d); return true; }
unordered_set<uint64_t> R,SG; unordered_map<uint64_t,V> IP;  // IP: an interior point of every maximal cone
 bool sig=false; long leaves=0,nodes=0; int CI,CN,K0; long idx=0; double LIM; chrono::steady_clock::time_point T0; bool timeout_=false;
uint64_t pack(const V&v){uint64_t k=0;for(int i=0;i<8;i++){if(abs(v.x[i])>127)die("entry>127");k=k<<8|(uint8_t)(int8_t)v.x[i];}return k;}
void rec(const Cone&c,int k){ if(timeout_)return; nodes++; if((nodes&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-T0).count()>LIM){timeout_=true;return;}
  if(k==K0){ if(idx++%CN!=CI)return; }
  if(k==NP){ leaves++; for(auto&v:c.r)R.insert(pack(v)); if(sig){ V w; memset(&w,0,sizeof w); for(auto&v:c.r)for(int i=0;i<n;i++)w.x[i]+=v.x[i]; uint64_t h=1469598103934665603ull; for(auto&p:P){I b=INT64_MAX;int a=-1;for(size_t j=0;j<p.e.size();j++){I z=dot(p.e[j],w);if(z<b){b=z;a=j;}}h=(h^(a+1))*1099511628211ull;h^=h>>29;} SG.insert(h); IP.emplace(h,w);} return; }
  const auto&E=P[k].e; int m=c.r.size(),N=E.size(); vector<I> val(N*m),mn(m,INT64_MAX); for(int j=0;j<N;j++)for(int i=0;i<m;i++){I z=dot(E[j],c.r[i]);val[j*m+i]=z;mn[i]=min(mn[i],z);}
  for(int j=0;j<N;j++){bool ok=true;for(int i=0;i<m&&ok;i++)ok=val[j*m+i]==mn[i];if(ok){rec(c,k+1);return;}}
  for(int j=0;j<N;j++){ Cone d=c; bool ok=true; for(int l=0;l<N&&ok;l++)if(l!=j){ V h; memset(&h,0,sizeof h); for(int i=0;i<n;i++)h.x[i]=E[l].x[i]-E[j].x[i]; ok=cut(d,h);} if(ok)rec(d,k+1); if(timeout_)return; } }
int main(int a,char**v){ FILE*f=fopen(v[1],"r"); if(fscanf(f,"%d %d",&n,&NP)!=2)return 1; P.resize(NP); for(auto&p:P){int m;if(fscanf(f,"%d",&m)!=1)return 1;p.e.resize(m);for(auto&e:p.e){memset(&e,0,sizeof e);for(int i=0;i<n;i++)if(fscanf(f,"%d",&e.x[i])!=1)return 1;}}
  CI=atoi(v[2]);CN=atoi(v[3]);K0=atoi(v[4]);LIM=atof(v[5]);sig=a>6; T0=chrono::steady_clock::now(); int full_K0=K0,NPf=NP;
  // keep only the vertices of every Newton polytope: exponents that own a full-dimensional region of the start fan (same exact routine)
  auto start=[&](int s){Cone c;c.nf=n;for(int i=0;i<=n;i++)if(i!=s){V r;memset(&r,0,sizeof r);if(i<n)r.x[i]=1;else for(int k=0;k<n;k++)r.x[k]=-1;c.r.push_back(r);}M all=(((M)1)<<n)-1;for(int i=0;i<n;i++)c.t.push_back(all^((M)1<<i));return c;};
  int before=0,after=0; for(auto&p:P){vector<V> q;int N=p.e.size();before+=N;for(int j=0;j<N;j++){bool any=false;for(int s=0;s<=n&&!any;s++){Cone d=start(s);bool ok=true;for(int l=0;l<N&&ok;l++)if(l!=j){V h;memset(&h,0,sizeof h);for(int i=0;i<n;i++)h.x[i]=p.e[l].x[i]-p.e[j].x[i];ok=cut(d,h);}any=ok;}if(any)q.push_back(p.e[j]);}p.e=q;after+=q.size();}
  for(int s=0;s<=n;s++)rec(start(s),0);
  // exact ray test: tight exponent differences have rank n-1
  auto isray=[&](const V&w){ vector<vector<__int128>> B; const I Q=(1LL<<61)-1; (void)Q; vector<vector<double>> dm; for(auto&p:P){I b=INT64_MAX;for(auto&e:p.e)b=min(b,dot(e,w));const V*z=nullptr;for(auto&e:p.e)if(dot(e,w)==b){if(!z)z=&e;else{vector<__int128> r(n);for(int i=0;i<n;i++)r[i]=e.x[i]-z->x[i];
        for(auto&q:B){int c=0;while(!q[c])c++;if(r[c]){__int128 x=r[c],y=q[c],g=0;for(int i=0;i<n;i++)r[i]=r[i]*y-q[i]*x;for(int i=0;i<n;i++){__int128 A=r[i]<0?-r[i]:r[i],C=g;while(A){__int128 t=C%A;C=A;A=t;}g=C;}if(g>1)for(auto&t:r)t/=g;}}
        bool nzr=false;for(auto&t:r)nzr|=t!=0;if(nzr){B.push_back(r);if((int)B.size()==n-1)return true;}}}} return (int)B.size()==n-1; };
  // mode `cones RAYFILE`: every maximal cone as the 0-based line numbers of its rays in RAYFILE
  if(a>7){ vector<V> L; FILE*g=fopen(v[7],"r"); if(!g)die("no ray file"); for(;;){V w;memset(&w,0,sizeof w);bool ok=true;for(int i=0;i<n;i++)ok=ok&&fscanf(g,"%d",&w.x[i])==1;if(!ok)break;L.push_back(w);}
    if(timeout_)die("timeout"); vector<vector<int>> O; for(auto&kv:IP){ vector<char> in(L.size(),1); for(auto&p:P){ const V*z=nullptr;I b=INT64_MAX;for(auto&e:p.e){I t=dot(e,kv.second);if(t<b){b=t;z=&e;}}
        for(size_t q=0;q<L.size();q++)if(in[q]){I t=dot(*z,L[q]);for(auto&e:p.e)if(dot(e,L[q])<t){in[q]=0;break;}} } vector<int> o; for(size_t q=0;q<L.size();q++)if(in[q])o.push_back(q); O.push_back(o); }
    sort(O.begin(),O.end()); for(auto&o:O){for(size_t i=0;i<o.size();i++)printf(i?" %d":"%d",o[i]);puts("");} return 0; }
  long nr=0; for(uint64_t k:R){V w;memset(&w,0,sizeof w);for(int i=0;i<8;i++)w.x[i]=(int8_t)(k>>(8*(7-i)));if(isray(w)){nr++;for(int i=0;i<n;i++)printf("%d ",w.x[i]);puts("");}}
  fprintf(stderr,"%s chunk %d/%d %s leaves %ld nodes %ld cuts %ld maxrays %ld exponents %d->%d candidate rays %zu rays %ld maxcones %zu time %.1f\n",v[1],CI,CN,timeout_?"TIMEOUT":"COMPLETE",leaves,nodes,ncut,maxrays,before,after,R.size(),nr,SG.size(),chrono::duration<double>(chrono::steady_clock::now()-T0).count()); }
