// qred.cpp: values of many targets in the masters, from below, with a given list of relations (lines "U sector seed ij" of joint.cpp, in their order).
// usage: qred hosts.map used targets.d out threads q K c stopat     (h = c*q, d = 4+2h; arithmetic: q-adic numbers with K digits; with -DMODP: d = c modulo 2^61-1)
// targets.d: lines "target family e1..eN nterms (a b coefficient)*": coefficient*d^a.  Labels in sectors with fewer than stopat lines are dropped.
// out (binary): see the end. Structure (families, relations, moves) taken from target/w/joint.cpp.
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <map>
#include <set>
#include <queue>
#include <thread>
#include <mutex>
#include <string>
#include <chrono>
#include <atomic>
#include <malloc.h>
#include <condition_variable>
#include <array>
#ifdef MODP
#include "pnum.hpp"
#else
#include "qnum.hpp"
#endif
using namespace std;
static V ONE; static V pw(V a,int e){V r=ONE;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
__int128 atoL(const char*s){bool g=*s=='-';if(g)s++;__int128 r=0;while(*s>='0'&&*s<='9')r=r*10+(*s++-'0');return g?-r:r;}
V rat0(const char*s){V r=num(atoL(s));const char*q=strchr(s,'/');return q?mul(r,inv(num(atoL(q+1)))):r;}
static unordered_map<string,V> ratc;static V rat(const char*s){auto i=ratc.find(s);if(i!=ratc.end())return i->second;V r=rat0(s);if(ratc.size()<2000000)ratc.emplace(s,r);return r;} /* reading is not parallel */
int L,N,n0,NF; V dd; int idx(int a,int b){if(a>b)swap(a,b);if(b==L)return L*(L+1)/2+a;int k=0;for(int i=0;i<a;i++)k+=L-i;return k+b-a;}
typedef vector<pair<int,V>> Lin; struct Fam{vector<vector<V>> D,B;vector<vector<vector<Lin>>> G;}; vector<Fam> F;
const int OFF=6;
static inline u key(const signed char*e){u h=0;for(int a=0;a<N;a++){if(e[a]<-OFF||e[a]>15-OFF){fprintf(stderr,"range %d\n",e[a]);exit(1);}h=h<<4|(u)(e[a]+OFF);}return h;}
static inline void unkey(u h,signed char*e){for(int a=N-1;a>=0;a--){e[a]=(int)(h&15)-OFF;h>>=4;}}
static inline int mask(const signed char*e){int s=0;for(int a=0;a<n0;a++)if(e[a]>0)s|=1<<a;return s;}
static inline int maskk(u k){int s=0;for(int a=0;a<n0;a++)if((int)(k>>(4*(N-1-a))&15)>OFF)s|=1<<a;return s;}
static inline u rk(const signed char*e){int r=0,n=0;for(int a=0;a<N;a++){if(e[a]>0)r+=e[a]-1;else n-=e[a];}int w=r+n;if(w>29||n>7){fprintf(stderr,"weight\n");exit(1);}return (u)(16+8*w+n)<<56|key(e);}
struct ImT{vector<vector<pair<u,long>>> r;vector<long> den;vector<int> line;bool ok=false;};/* map of a sector to its representative with whole numbers: row a = r[a]/den[a] */
struct Sec{int rep;vector<vector<vector<V>>> T;ImT I;}; map<int,Sec> secs;
typedef unordered_map<u,V> Vec; static inline void acc(Vec&v,u k,const V&c){V&z=v[k];z=add(z,c);}
void image(const vector<vector<V>>&T,const signed char*e,const V&c,Vec&out){signed char g[16];memset(g,0,16);
 for(int a=0;a<n0;a++)if(e[a]>0){int b=-1;for(int m=0;m<=N;m++)if(T[a][m]){if(b>=0||memcmp(&T[a][m].w,&ONE.w,sizeof ONE.w)||m==N){fprintf(stderr,"line not mapped to a line\n");exit(1);}b=m;}g[b]=e[a];}
 Vec v;v[key(g)]=c;for(int a=0;a<N;a++)for(int q=e[a];q<0;q++){Vec w;w.reserve(v.size()*4);for(auto&x:v)for(int m=0;m<=N;m++)if(T[a][m]){u k=m==N?x.first:x.first-(1ULL<<(4*(N-1-m)));acc(w,k,mul(x.second,T[a][m]));}v.swap(w);}
 for(auto&x:v)if(x.second)acc(out,x.first,x.second);}
#ifndef MODP
// small rational number from its q-adic value: den*x must be a whole number below 2^31 in size, checked with all digits
static bool smallrat(const V&x,long&n,long&d){for(d=1;d<=48;d++){V y=mul(x,num(d));if(y.v()!=0||y.r()!=KD)continue;B b=plain(y);auto sm=[&](const B&c){for(int i=1;i<WL;i++)if(c.a[i])return false;return c.a[0]<(1ULL<<31);};if(sm(b)){n=(long)b.a[0];return true;}B c=NQ;subb(c,b);if(sm(c)){n=-(long)c.a[0];return true;}}return false;}
static void mkint(Sec&S){auto&T=S.T[0];ImT&I=S.I;I.r.assign(N,{});I.den.assign(N,1);I.line.assign(n0,-1);
 for(int a=0;a<N;a++){vector<array<long,3>> q;for(int m=0;m<=N;m++)if(T[a][m]){long n,d;if(!smallrat(T[a][m],n,d))return;q.push_back({m,n,d});}long D=1;for(auto&x:q)D=D/__gcd(D,x[2])*x[2];I.den[a]=D;for(auto&x:q)I.r[a].push_back({x[0]==N?0ULL:1ULL<<(4*(N-1-x[0])),x[1]*(D/x[2])});if(a<n0&&q.size()==1&&q[0][0]<N&&q[0][1]==1&&q[0][2]==1)I.line[a]=q[0][0];}
 I.ok=true;}
static void imageint(const ImT&I,const signed char*e,vector<pair<u,long>>&out,long&den){signed char g[16];memset(g,0,16);for(int a=0;a<n0;a++)if(e[a]>0){if(I.line[a]<0){fprintf(stderr,"line not mapped to a line\n");exit(1);}g[I.line[a]]=e[a];}
 vector<pair<u,__int128>> v,w;v.push_back({key(g),1});den=1;for(int a=0;a<N;a++)for(int q=e[a];q<0;q++){den*=I.den[a];w.clear();for(auto&x:v)for(auto&y:I.r[a])w.push_back({x.first-y.first,x.second*y.second});sort(w.begin(),w.end(),[](const pair<u,__int128>&p,const pair<u,__int128>&r){return p.first<r.first;});v.clear();for(auto&x:w){if(v.size()&&v.back().first==x.first)v.back().second+=x.second;else v.push_back(x);}}
 out.clear();for(auto&x:v)if(x.second){if(x.second>(1LL<<60)||x.second<-(1LL<<60)){fprintf(stderr,"image too large\n");exit(1);}out.push_back({x.first,(long)x.second});}}
#endif
typedef vector<pair<u,V>> Row;
void eqn(const Fam&fm,const signed char*e,int i,int j,Row&out,Row&sub,int s){
 auto put=[&](const signed char*g,const V&c){if((mask(g)&s)==s)out.push_back({rk(g),c});else sub.push_back({key(g),c});};
 if(i==j)put(e,dd);signed char g[16];for(int a=0;a<N;a++)if(e[a]){V n=neg(num(e[a]));memcpy(g,e,16);g[a]++;for(auto&m:fm.G[a][i][j]){if(m.first==N)put(g,mul(n,m.second));else{g[m.first]--;put(g,mul(n,m.second));g[m.first]++;}}}}
static void merge(Row&v){sort(v.begin(),v.end(),[](const pair<u,V>&a,const pair<u,V>&b){return a.first<b.first;});size_t k=0;for(size_t i=0;i<v.size();){V c;u x=v[i].first;for(;i<v.size()&&v[i].first==x;i++)c=add(c,v[i].second);if(c)v[k++]={x,c};}v.resize(k);}
// all relations of a sector: in-sector part (ranks), lower part (keys)
void relation(int sf,u seed,int ij,Row&v,Row&sb){v.clear();sb.clear();signed char e[16];memset(e,0,16);unkey(seed,e);const Sec&sc=secs.at(sf);int s=sf&4095;
 if(ij>=100){Vec w;image(sc.T.at(ij-100+1),e,neg(ONE),w);acc(w,key(e),ONE);signed char h[16];memset(h,0,16);for(auto&x:w)if(x.second){unkey(x.first,h);if((mask(h)&s)==s)v.push_back({rk(h),x.second});else sb.push_back(x);}}
 else eqn(F[sf>>12],e,ij/5,ij%5,v,sb,s); merge(v);merge(sb);}
struct Val{vector<int> sup;unordered_map<u,int> pos;vector<unsigned> off;vector<unsigned short> cx;vector<V> m;};/* rows: only the nonzero entries, column cx in sup */ // values of the demanded labels of a sector
map<int,Val> val; vector<pair<int,u>> masters; map<pair<int,u>,int> mid; mutex mu; map<int,set<u>> known;
int stopat; static inline int pc(int x){return __builtin_popcount(x&4095);}
static bool live(int sf){return pc(sf)>=stopat&&secs.count(sf);}
int main(int c,char**v){ if(c<10){puts("usage");return 1;} qinit(atoll(v[6]),atoi(v[7]));ONE=num(1);int nt=atoi(v[5]);stopat=atoi(v[9]);
#ifdef MODP
 dd=num(atoL(v[8]));
#else
 dd=add(num(4),mul(num(2),mul(num(atoL(v[6])),num(atoL(v[8])))));
#endif
 FILE*f=fopen(v[1],"r");char s[256];if(fscanf(f,"%d %d %d %d",&NF,&L,&N,&n0)!=4)return 1;F.resize(NF);
 for(auto&fm:F){auto&D=fm.D;auto&B=fm.B;auto&G=fm.G;D.assign(N,vector<V>(N+1));for(auto&r:D)for(int k=0;k<N;k++){if(fscanf(f,"%255s",s)!=1)return 1;r[k]=rat(s);}for(int a=0;a<n0;a++){if(fscanf(f,"%255s",s)!=1)return 1;char*q=strchr(s,':');*q=0;D[a][N]=add(rat(s),neg(num(atol(q+1))));}
  vector<vector<V>> A(N,vector<V>(2*N));for(int a=0;a<N;a++){for(int i=0;i<N;i++)A[a][i]=D[a][i];A[a][N+a]=ONE;}
  for(int i=0;i<N;i++){int p=i;while(p<N&&!A[p][i])p++;if(p==N){puts("singular");return 1;}swap(A[p],A[i]);V q=inv(A[i][i]);for(auto&x:A[i])x=mul(x,q);for(int r=0;r<N;r++)if(r!=i&&A[r][i]){V g=neg(A[r][i]);for(int j=0;j<2*N;j++)A[r][j]=add(A[r][j],mul(g,A[i][j]));}}
  B.assign(N,vector<V>(N+1));for(int i=0;i<N;i++)for(int a=0;a<N;a++){B[i][a]=A[i][N+a];B[i][N]=add(B[i][N],neg(mul(A[i][N+a],D[a][N])));}
  G.assign(N,vector<vector<Lin>>(L,vector<Lin>(L+1)));
  for(int a=0;a<N;a++)for(int i=0;i<L;i++)for(int j=0;j<=L;j++){vector<V> x(N+1);auto ai=[&](int p,int q,V co){if(p==L&&q==L){x[N]=add(x[N],neg(co));return;}int k=idx(p,q);for(int m=0;m<=N;m++)x[m]=add(x[m],mul(co,B[k][m]));};
   for(int p=0;p<L;p++)for(int q=p;q<=L;q++){V co=D[a][idx(p,q)];if(!co)continue;if(p==i)ai(q,j,co);if(q==i)ai(p,j,co);}for(int m=0;m<=N;m++)if(x[m])G[a][i][j].push_back({m,x[m]});}}
 int f1,f0,s1,s0,k;while(fscanf(f,"%d %d %d %d %d",&f1,&s1,&f0,&s0,&k)==5){Sec&S=secs[f1<<12|s1];S.rep=f0<<12|s0;auto&D=F[f1].D;auto&B=F[f0].B;for(int g=0;g<=k;g++){vector<vector<V>> X(L,vector<V>(L+1));for(int i=0;i<L;i++)for(int j=0;j<L;j++){if(fscanf(f,"%255s",s)!=1)return 1;X[i][j]=rat(s);}for(int i=0;i<L;i++){if(fscanf(f,"%255s",s)!=1)return 1;X[i][L]=rat(s);}
  vector<vector<V>> T(N,vector<V>(N+1));for(int a=0;a<N;a++){T[a][N]=D[a][N];auto ai=[&](int p,int q,V co){if(!co)return;if(p==L&&q==L){T[a][N]=add(T[a][N],neg(co));return;}int k=idx(p,q);for(int m=0;m<=N;m++)T[a][m]=add(T[a][m],mul(co,B[k][m]));};
   for(int p=0;p<L;p++)for(int q=p;q<=L;q++){V co=D[a][idx(p,q)];if(!co)continue;for(int x=0;x<=L;x++){if(q==L)ai(x,L,mul(co,X[p][x]));else for(int y=0;y<=L;y++)ai(x,y,mul(co,mul(X[p][x],X[q][y])));}}}
  S.T.push_back(T);}}fclose(f);
#ifndef MODP
 {vector<Sec*> q;for(auto&x:secs)if(x.first!=x.second.rep)q.push_back(&x.second);atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&]{for(;;){size_t i=nx++;if(i>=q.size())break;mkint(*q[i]);}});for(auto&x:th)x.join();long ok=0;for(auto*x:q)ok+=x->I.ok;fprintf(stderr,"maps with whole numbers %ld of %zu\n",ok,q.size());}
#endif

 map<int,vector<pair<u,int>>> only;f=fopen(v[2],"r");static char ln[1<<20];while(fgets(ln,sizeof ln,f))if(ln[0]=='U'){int a,b;u q;sscanf(ln+1,"%d %llx %d",&a,&q,&b);only[a].push_back({q,b});}fclose(f);
 {const char*al=getenv("ALLOWED");f=al?fopen(al,"r"):0;int sf,n;u kx;while(f&&fscanf(f,"%d %d",&sf,&n)==2)while(n--){if(fscanf(f,"%llx",&kx)!=1)return 1;known[sf].insert(kx);}if(f)fclose(f);}
 if(known.empty()){fprintf(stderr,"ALLOWED is needed\n");return 1;}
 // targets
 struct Tg{int id;vector<pair<int,pair<u,V>>> t;};vector<Tg> tg;map<int,int> tpos;map<int,unordered_set<u>> dem;f=fopen(v[3],"r");{int x,tn,fa;signed char e[16];memset(e,0,16);while(fscanf(f,"%d %d",&tn,&fa)==2){for(int a=0;a<N;a++){if(fscanf(f,"%d",&x)!=1)return 1;e[a]=x;}if(fscanf(f,"%d",&k)!=1)return 1;V z;for(int i=0;i<k;i++){int a,b;if(fscanf(f,"%d %d %255s",&a,&b,s)!=3)return 1;{static vector<V> pd;while((int)pd.size()<=a)pd.push_back(pd.empty()?ONE:mul(pd.back(),dd));z=add(z,mul(rat(s),pd[a]));}}
  if(!tpos.count(tn)){tpos[tn]=tg.size();tg.push_back({tn,{}});}int sf=fa<<12|mask(e);if(z&&live(sf)){u q=key(e);dem[sf].insert(q);tg[tpos[tn]].t.push_back({sf,{q,z}});}}}fclose(f);
 auto t0=chrono::steady_clock::now();auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 // downwards: which labels are needed. A master candidate or label without relation stays.
 mutex dm; long nd=0; map<int,int> refs; map<int,vector<int>> uses; /* qredm: values of a sector are freed when no higher sector needs them */ for(auto&x:only)if(pc(x.first)>=stopat&&secs.count(x.first))dem[x.first]; // every sector of the relation list, also those that no label needs: relations between the functions come from there
 /* env DEMIN=file: needed labels from a file written by an earlier run with DEMOUT=file (same relations, same targets); a label missing there stops the program (at()) */
 const char*din=getenv("DEMIN"),*dout=getenv("DEMOUT");if(din){FILE*g=fopen(din,"rb");if(!g){fprintf(stderr,"no DEMIN\n");return 1;}auto ri=[&]{long x;if(fread(&x,8,1,g)!=1){fprintf(stderr,"DEMIN too short\n");exit(1);}return x;};long n=ri();for(long i=0;i<n;i++){int sf=ri();long c=ri();vector<u> b(c);if(c&&(long)fread(b.data(),8,c,g)!=c){fprintf(stderr,"DEMIN too short\n");exit(1);}auto&D=dem[sf];D.reserve(c);D.insert(b.begin(),b.end());int r=ri();if(r)refs[sf]=r;long m=ri();for(long j=0;j<m;j++)uses[sf].push_back(ri());nd+=c;}fclose(g);fprintf(stderr,"needed labels read: %ld in %ld sectors, time %.0f\n",nd,n,sec());}
 for(int t=din?-1:n0;t>=stopat;t--){vector<int> on;for(auto&x:dem)if(pc(x.first)==t)on.push_back(x.first);
  auto par=[&](const vector<int>&todo,auto fn){atomic<size_t> nx(0);vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=todo.size())break;fn(todo[i]);}flushstat();});for(auto&x:th)x.join();};
  vector<int> nr,rp;for(int s1:on)if(secs[s1].rep!=s1)nr.push_back(s1);
  par(nr,[&](int s1){int fr=secs.at(s1).rep>>12<<12;map<int,unordered_set<u>> o;signed char e[16];memset(e,0,16);for(u q:dem.at(s1)){Vec im;unkey(q,e);image(secs.at(s1).T[0],e,ONE,im);for(auto&x:im)if(x.second){int sf=fr|maskk(x.first);if(live(sf))o[sf].insert(x.first);}}lock_guard<mutex> g(dm);for(auto&x:o){dem[x.first].insert(x.second.begin(),x.second.end());refs[x.first]++;uses[s1].push_back(x.first);}});
  for(auto&x:dem)if(pc(x.first)==t&&secs[x.first].rep==x.first)rp.push_back(x.first);
  par(rp,[&](int s1){int fr=s1>>12<<12;map<int,unordered_set<u>> o;Row a,b;auto it=only.find(s1);if(it!=only.end())for(auto&y:it->second){relation(s1,y.first,y.second,a,b);for(auto&x:b){int sf=fr|maskk(x.first);if(live(sf))o[sf].insert(x.first);}}lock_guard<mutex> g(dm);for(auto&x:o){dem[x.first].insert(x.second.begin(),x.second.end());refs[x.first]++;uses[s1].push_back(x.first);}});
  long n=0;for(auto&x:dem)if(pc(x.first)==t)n+=x.second.size();nd+=n;fprintf(stderr,"down t %d sectors %zu labels %ld time %.0f\n",t,rp.size()+nr.size(),n,sec());}
 if(dout){FILE*g=fopen(dout,"wb");auto wi=[&](long x){fwrite(&x,8,1,g);};wi(dem.size());for(auto&x:dem){wi(x.first);wi(x.second.size());vector<u> b(x.second.begin(),x.second.end());fwrite(b.data(),8,b.size(),g);auto r=refs.find(x.first);wi(r==refs.end()?0:r->second);auto w=uses.find(x.first);wi(w==uses.end()?0:w->second.size());if(w!=uses.end())for(int q:w->second)wi(q);}fclose(g);fprintf(stderr,"needed labels written\n");if(getenv("DEMONLY"))return 0;}
 for(auto&x:dem)val[x.first];
 // targets are summed as soon as a sector is known
 map<int,vector<pair<int,pair<u,V>>>> bys;for(size_t i=0;i<tg.size();i++){for(auto&y:tg[i].t)bys[y.first].push_back({(int)i,y.second});vector<pair<int,pair<u,V>>>().swap(tg[i].t);}
 vector<map<int,V>> trow(tg.size());mutex tm;double live_cells=0,peak=0;
 auto finish=[&](int s1){auto&z=val.at(s1);size_t m=z.sup.size();auto it=bys.find(s1);if(it!=bys.end()){map<int,vector<V>> loc;for(auto&y:it->second){auto&r=loc[y.first];r.resize(m);int w=z.pos.at(y.second.first);for(unsigned k=z.off[w];k<z.off[w+1];k++){auto&t=r[z.cx[k]];t=add(t,mul(y.second.second,z.m[k]));}}
   lock_guard<mutex> g(tm);for(auto&x:loc)for(size_t j=0;j<m;j++)if(x.second[j]){auto&w=trow[x.first][z.sup[j]];w=add(w,x.second[j]);}vector<pair<int,pair<u,V>>>().swap(it->second);}
  lock_guard<mutex> g(tm);live_cells+=z.m.size();peak=max(peak,live_cells);unordered_set<u>().swap(dem.at(s1));auto drop=[&](int q){auto&y=val.at(q);live_cells-=y.m.size();vector<V>().swap(y.m);vector<int>().swap(y.sup);vector<unsigned>().swap(y.off);vector<unsigned short>().swap(y.cx);unordered_map<u,int>().swap(y.pos);};
  auto us=uses.find(s1);if(us!=uses.end())for(int q:us->second)if(--refs.at(q)==0)drop(q);if(!refs.count(s1)||refs.at(s1)==0)drop(s1);};
 // upwards; column 0 collects all labels that are not in the list of masters, each with a fixed random weight: it must vanish in the targets
 masters.push_back({-1,0});
 struct Piece{vector<V> c;vector<unsigned> oi,os;vector<u> ki,ks;vector<unsigned> ci,cs;};const size_t PS=4000;
 struct VH{size_t operator()(const V&a)const{const u*w=(const u*)&a;u h=0;for(size_t i=0;i<sizeof(V)/8;i++)h=(h^w[i])*0x9E3779B97F4A7C15ULL,h^=h>>29;return h;}};struct VE{bool operator()(const V&a,const V&b)const{return !memcmp(&a,&b,sizeof(V));}};
 double cells=0; mutex pm; int bi=0,bn=1; if(getenv("BLOCK"))if(sscanf(getenv("BLOCK"),"%d/%d",&bi,&bn)!=2){fprintf(stderr,"bad BLOCK\n");return 1;}
 auto inblock=[&](int sf,u kx){u h=(kx^(u)sf*0x9E3779B97F4A7C15ULL)*11400714819323198485ULL;return bn==1||(int)((h>>40)%bn)==bi;};
 double budget=getenv("MAXC")?atof(getenv("MAXC")):1e18,maxl=getenv("MAXL")?atof(getenv("MAXL")):1e18,trel1=0,tcells=0,tpeak=0,apeak=0,nzc=0;mutex bm;condition_variable bv; // cells of the temporary matrices, at most MAXC at once
 vector<pair<int,vector<pair<int,V>>>> hidden; // relations between the masters from dependent relations, written as targets 900000001..
 long tops=0,tfill=0,trel=0;
 auto getmaster=[&](int sf,u kx){lock_guard<mutex> g(mu);auto r=mid.insert({{sf,kx},(int)masters.size()});if(r.second)masters.push_back({sf,kx});return r.first->second;};
 auto support=[&](const vector<const Val*>&vs,const vector<int>&own){vector<int> s=own;for(auto*p:vs)s.insert(s.end(),p->sup.begin(),p->sup.end());sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());return s;};
 for(int t=stopat;t<=n0;t++){vector<int> rp,nr;for(auto&x:dem)if(pc(x.first)==t)(secs[x.first].rep==x.first?rp:nr).push_back(x.first);
  auto cnt=[&](int s1){auto i=only.find(s1);return i==only.end()?0:i->second.size();};sort(rp.begin(),rp.end(),[&](int a,int b){return cnt(a)>cnt(b);});sort(nr.begin(),nr.end(),[&](int a,int b){return dem[a].size()>dem[b].size();});
  auto par=[&](const vector<int>&todo,auto fn){atomic<size_t> nx(0);vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=todo.size())break;fn(todo[i]);}flushstat();});for(auto&x:th)x.join();};
  map<int,vector<Piece>> pcs;{vector<int> todo;vector<pair<int,int>> job;for(int s1:rp){size_t n=cnt(s1);auto&P=pcs[s1];P.resize((n+PS-1)/PS);for(size_t i=0;i<P.size();i++){todo.push_back(job.size());job.push_back({s1,(int)i});}}
   par(todo,[&](int j){int s1=job[j].first;size_t a=job[j].second*PS;const auto&rel=only.at(s1);size_t b=min(rel.size(),a+PS);Piece&P=pcs.at(s1)[job[j].second];unordered_map<V,unsigned,VH,VE> at;auto code=[&](const V&x){auto r=at.insert({x,(unsigned)P.c.size()});if(r.second)P.c.push_back(x);return r.first->second;};Row in,sb;P.oi.push_back(0);P.os.push_back(0);
    for(size_t i=a;i<b;i++){relation(s1,rel[i].first,rel[i].second,in,sb);for(auto&x:in){P.ki.push_back(x.first);P.ci.push_back(code(x.second));}for(auto&x:sb){P.ks.push_back(x.first);P.cs.push_back(code(x.second));}P.oi.push_back(P.ki.size());P.os.push_back(P.ks.size());}
    P.ki.shrink_to_fit();P.ks.shrink_to_fit();P.ci.shrink_to_fit();P.cs.shrink_to_fit();P.c.shrink_to_fit();});
   size_t nc=0,ne=0;for(auto&x:pcs)for(auto&P:x.second){nc+=P.c.size();ne+=P.ki.size()+P.ks.size();}fprintf(stderr,"relations with %d lines generated: entries %zu, coefficients stored %zu, time %.0f\n",t,ne,nc,sec());}
  par(rp,[&](int s1){ int fr=s1>>12<<12; static const vector<pair<u,int>> none;auto&PC=pcs.at(s1); auto it=only.find(s1);const auto&rel=it==only.end()?none:it->second; const u KM=(1ULL<<56)-1; signed char e[16];memset(e,0,16);
      vector<u> lab;for(auto&P:PC){size_t k=lab.size();lab.insert(lab.end(),P.ki.begin(),P.ki.end());sort(lab.begin()+k,lab.end());lab.erase(unique(lab.begin()+k,lab.end()),lab.end());}
   for(u q:dem.at(s1)){unkey(q,e);lab.push_back(rk(e));}sort(lab.begin(),lab.end());lab.erase(unique(lab.begin(),lab.end()),lab.end());size_t nl=lab.size();
   unordered_map<u,int> id;id.reserve(nl*2);for(size_t i=0;i<nl;i++)id[lab[i]]=i;
   // columns: 0.. functions of the lower values (sorted, column 0 = other labels), then room for the own functions; the values are carried along in the elimination, no list of operations is stored
   auto kn=known.find(s1);int ownmax=0;if(kn!=known.end())for(u x:kn->second)ownmax+=inblock(s1,x);
   set<int> subs;for(auto&P:PC)for(u x:P.ks){int sf=fr|maskk(x);if(live(sf))subs.insert(sf);}
   vector<const Val*> vs;for(int q:subs)vs.push_back(&val.at(q));vector<int> sup=support(vs,vector<int>{0});size_t nlow=sup.size(),ns=nlow+ownmax;map<int,vector<int>> where;for(int q:subs){auto&y=val.at(q);vector<int> p;for(int m:y.sup)p.push_back(lower_bound(sup.begin(),sup.begin()+nlow,m)-sup.begin());where[q]=p;}
   double need=(double)rel.size()*(ns+4);{unique_lock<mutex> g(bm);bv.wait(g,[&]{return tcells==0||tcells+need<=budget;});tcells+=need;tpeak=max(tpeak,tcells);}
   vector<V> R(rel.size()*ns);
   struct Piv{vector<pair<int,V>> rest;int lead;};vector<Piv> piv(rel.size());vector<int> has(nl,-1);vector<V> w(nl);vector<char> inh(nl,0);priority_queue<int> h;auto put=[&](int k,const V&c){if(!inh[k]){inh[k]=1;h.push(k);}w[k]=add(w[k],c);};long no=0,nf=0;vector<pair<int,V>> tmp;
   for(size_t i=0;i<rel.size();i++){Piv&p=piv[i];p.lead=-1;V li,iv;V*r=&R[i*ns];tmp.clear();{Piece&P=PC[i/PS];size_t w=i%PS;for(unsigned k=P.oi[w];k<P.oi[w+1];k++)put(id[P.ki[k]],P.c[P.ci[k]]);
     for(unsigned kk=P.os[w];kk<P.os[w+1];kk++){int sf=fr|maskk(P.ks[kk]);if(!live(sf))continue;auto&y=val.at(sf);int p=y.pos.at(P.ks[kk]);if(y.off[p]==y.off[p+1])continue;auto&wh=where.at(sf);V cc=neg(P.c[P.cs[kk]]);for(unsigned k=y.off[p];k<y.off[p+1];k++){auto&t=r[wh[y.cx[k]]];t=add(t,mul(cc,y.m[k]));}}}
    while(!h.empty()){int k=h.top();h.pop();inh[k]=0;V z=w[k];w[k]=V();if(!z)continue;if(has[k]>=0){Piv&q=piv[has[k]];no++;for(auto&x:q.rest)put(x.first,mul(z,x.second));const V*zz=&R[(size_t)has[k]*ns];V cc=neg(z);for(size_t j=0;j<nlow;j++)if(zz[j])r[j]=add(r[j],mul(cc,zz[j]));}else if(p.lead<0){p.lead=k;iv=inv(z);li=neg(iv);}else tmp.push_back({k,mul(z,li)});}
    if(p.lead<0){bool nz=false;for(size_t j=0;j<nlow;j++)if(r[j])nz=true;if(nz){lock_guard<mutex> g(pm);hidden.push_back({s1,{}});for(size_t j=0;j<nlow;j++)if(r[j])hidden.back().second.push_back({sup[j],r[j]});}continue;}
    for(size_t j=0;j<nlow;j++)if(r[j])r[j]=mul(r[j],iv);
    p.rest.assign(tmp.begin(),tmp.end());has[p.lead]=i;nf+=p.rest.size();}
   vector<V>().swap(w);
   vector<V> junk;vector<int> mst(nl,-1),col(nl,-1);for(size_t i=0;i<nl;i++)if(has[i]<0){bool ok=kn!=known.end()&&kn->second.count(lab[i]&KM);if(!ok){mst[i]=-2-(int)junk.size();junk.push_back(num((__int128)((lab[i]*11400714819323198485ULL^(u)s1*0x9E3779B97F4A7C15ULL)>>8|1)));continue;}if(!inblock(s1,lab[i]&KM))continue;mst[i]=getmaster(s1,lab[i]&KM);col[i]=sup.size();sup.push_back(mst[i]);if(sup.size()>ns){fprintf(stderr,"too many own functions\n");exit(1);}}
   ns=ns;auto unit=[&](size_t k,V&c)->int{if(mst[k]==-1)return -1;if(mst[k]<-1){c=junk[-2-mst[k]];return 0;}c=ONE;return col[k];};size_t nsu=sup.size();
   for(size_t i=0;i<nl;i++)if(has[i]>=0){V*r=&R[(size_t)has[i]*ns];for(auto&o:piv[has[i]].rest){if(has[o.first]<0){V c;int j=unit(o.first,c);if(j>=0)r[j]=add(r[j],mul(o.second,c));continue;}const V*z=&R[(size_t)has[o.first]*ns];for(size_t j=0;j<nsu;j++)if(z[j])r[j]=add(r[j],mul(o.second,z[j]));}}
   Val&y=val.at(s1);auto&dl=dem.at(s1);vector<char> use(ns,0);vector<int> li;vector<u> ky;for(u q:dl){unkey(q,e);int i=id[rk(e)];li.push_back(i);ky.push_back(q);if(has[i]<0){V c;int j=unit(i,c);if(j>=0)use[j]=1;continue;}const V*z=&R[(size_t)has[i]*ns];for(size_t j=0;j<nsu;j++)if(z[j])use[j]=1;}
   vector<int> cj;for(size_t j=0;j<nsu;j++)if(use[j]){cj.push_back(j);y.sup.push_back(sup[j]);}{size_t nz=0;for(int i:li){if(has[i]<0){nz+=mst[i]!=-1;continue;}const V*z=&R[(size_t)has[i]*ns];for(int j:cj)nz+=(bool)z[j];}y.m.reserve(nz);y.cx.reserve(nz);}
   y.off.push_back(0);y.pos.reserve(li.size());for(size_t i=0;i<li.size();i++){y.pos[ky[i]]=i;if(has[li[i]]<0){V c;int j=unit(li[i],c);if(j>=0){y.cx.push_back(lower_bound(cj.begin(),cj.end(),j)-cj.begin());y.m.push_back(c);}}else{const V*z=&R[(size_t)has[li[i]]*ns];for(size_t j=0;j<cj.size();j++)if(z[cj[j]]){y.cx.push_back(j);y.m.push_back(z[cj[j]]);}}y.off.push_back(y.m.size());}
   vector<V>().swap(R);{lock_guard<mutex> g(bm);tcells-=need;}vector<Piv>().swap(piv);vector<Piece>().swap(PC);bv.notify_all();{long z=0;for(auto&c:y.m)z+=(bool)c;lock_guard<mutex> g(bm);nzc+=z;}
   {lock_guard<mutex> g(pm);tops+=no;tfill+=nf;trel+=rel.size();cells+=y.m.size();}finish(s1);});
  par(nr,[&](int s1){int fr=secs.at(s1).rep>>12<<12;auto&dl=dem.at(s1);struct Te{int sf,pos;unsigned c;};vector<pair<u,vector<Te>>> im;im.reserve(dl.size());vector<V> cv;set<int> subs;signed char e[16];memset(e,0,16);auto&SC=secs.at(s1);map<pair<long,long>,unsigned> cm;
   for(u q:dl){unkey(q,e);im.push_back({q,{}});auto&tv=im.back().second;
#ifndef MODP
    if(SC.I.ok){vector<pair<u,long>> o;long den;imageint(SC.I,e,o,den);tv.reserve(o.size());for(auto&x:o){int sf=fr|maskk(x.first);if(live(sf)){subs.insert(sf);auto r=cm.insert({{x.second,den},(unsigned)cv.size()});if(r.second)cv.push_back(den==1?num(x.second):mul(num(x.second),inv(num(den))));tv.push_back({sf,val.at(sf).pos.at(x.first),r.first->second});}}continue;}
#endif
    Vec o;image(SC.T[0],e,ONE,o);for(auto&x:o)if(x.second){int sf=fr|maskk(x.first);if(live(sf)){subs.insert(sf);tv.push_back({sf,val.at(sf).pos.at(x.first),(unsigned)cv.size()});cv.push_back(x.second);}}}
   vector<const Val*> vs;for(int q:subs)vs.push_back(&val.at(q));Val&y=val.at(s1);y.sup=support(vs,{});size_t ns=y.sup.size();map<int,vector<int>> where;for(int q:subs){auto&z=val.at(q);vector<int> p;for(int m:z.sup)p.push_back(lower_bound(y.sup.begin(),y.sup.end(),m)-y.sup.begin());where[q]=p;}
   y.off.push_back(0);y.pos.reserve(dl.size());vector<V> r(ns);for(size_t i=0;i<im.size();i++){y.pos[im[i].first]=i;for(auto&x:im[i].second){auto&z=val.at(x.sf);int w=x.pos;if(z.off[w]==z.off[w+1])continue;auto&wh=where.at(x.sf);const V&cc=cv[x.c];bool one=!memcmp(&cc,&ONE,sizeof(V));for(unsigned k=z.off[w];k<z.off[w+1];k++){auto&t=r[wh[z.cx[k]]];t=add(t,one?z.m[k]:mul(cc,z.m[k]));}}
    for(size_t j=0;j<ns;j++)if(r[j]){y.cx.push_back(j);y.m.push_back(r[j]);r[j]=V();}y.off.push_back(y.m.size());vector<Te>().swap(im[i].second);}y.m.shrink_to_fit();y.cx.shrink_to_fit();
   {lock_guard<mutex> g(pm);cells+=y.m.size();}finish(s1);});
  malloc_trim(0);fprintf(stderr,"cells kept %.0f, most %.0f, temporary at most %.0f, nonzero in the representatives %.0f\n",live_cells,peak,tpeak,nzc);fprintf(stderr,"up t %d sectors %zu+%zu relations %ld ops %ld fill %ld masters %zu cells %.0f time %.0f\n",t,rp.size(),nr.size(),trel,tops,tfill,masters.size(),cells,sec());}
 // targets in the masters
 
 FILE*o=fopen(v[4],"wb");auto wi=[&](long x){fwrite(&x,8,1,o);};wi(masters.size());wi(tg.size()+hidden.size());
#ifdef MODP
 wi(1);
#else
 wi(WL);
#endif
 for(auto&m:masters){wi(m.first);wi((long)m.second);}
 long used=0;vector<char> um(masters.size(),0);for(size_t ti=0;ti<tg.size();ti++){auto&x=tg[ti];vector<V> r(masters.size());for(auto&y:trow[ti])r[y.first]=y.second;
  long n=0;for(auto&y:r)n+=(bool)y;wi(x.id);wi(n);for(size_t j=0;j<r.size();j++)if(r[j]){um[j]=1;wi(j);wi(r[j].v());wi(r[j].r());
#ifdef MODP
   wi(r[j].w);
#else
   B w=plain(r[j]);for(int i=0;i<WL;i++)wi((long)w.a[i]);
#endif
  }}
 for(size_t h=0;h<hidden.size();h++){wi(900000001+h);wi(hidden[h].second.size());for(auto&x:hidden[h].second){wi(x.first);wi(x.second.v());wi(x.second.r());
#ifdef MODP
   wi(x.second.w);
#else
   B w=plain(x.second);for(int i=0;i<WL;i++)wi((long)w.a[i]);
#endif
  }fprintf(stderr,"relation between the masters from sector %d:%d, terms %zu%s\n",hidden[h].first>>12,hidden[h].first&4095,hidden[h].second.size(),hidden[h].second[0].first==0?" (with other labels)":"");}
 fclose(o);flushstat();for(char x:um)used+=x;
 int ukn=0;for(size_t j=0;j<masters.size();j++)if(um[j]){auto&m=masters[j];if(m.first<0){fprintf(stderr,"WARNING: the column of the other labels does not vanish\n");continue;}auto i=known.find(m.first);if(i==known.end()||!i->second.count(m.second)){ukn++;if(ukn<=20)fprintf(stderr,"not in the list: %d %llx\n",m.first,m.second);}}
 printf("targets %zu masters met %zu used %ld (not in the list %d) labels %ld relations %ld ops %ld fill %ld cells %.0f time %.0f\n",tg.size(),masters.size(),used,ukn,nd,trel,tops,tfill,cells,sec());
#ifndef MODP
 printf("digits verified at vanishing sums:");for(int i=0;i<=KD;i++)printf(" %d:%ld",i,(long)zstat[i]);printf(" ; digits left after a cancellation:");for(int i=0;i<=KD;i++)printf(" %d:%ld",i,(long)nstat[i]);puts("");
#endif
}
