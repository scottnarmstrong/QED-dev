// dump.cpp (head taken from qred.cpp): values of many targets in the masters, from below, with a given list of relations (lines "U sector seed ij" of joint.cpp, in their order).
// usage: qred hosts.map used targets.d out threads q K c stopat     (h = c*q, d = 4+2h; arithmetic: q-adic numbers with K digits; with -DMODP: d = c modulo 2^61-1)
// targets.d: lines "target family e1..eN nterms (a b coefficient)*": coefficient*d^a.  Labels in sectors with fewer than stopat lines are dropped.
// out (binary): see the end. Structure (families, relations, moves) taken from target/w/joint.cpp.
#include <vector>
#include <functional>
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
#ifdef MODP
#include "pnum.hpp"
#else
#include "qnum.hpp"
#endif
using namespace std;
static V ONE; static V pw(V a,int e){V r=ONE;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
__int128 atoL(const char*s){bool g=*s=='-';if(g)s++;__int128 r=0;while(*s>='0'&&*s<='9')r=r*10+(*s++-'0');return g?-r:r;}
V rat(const char*s){V r=num(atoL(s));const char*q=strchr(s,'/');return q?mul(r,inv(num(atoL(q+1)))):r;}
int L,N,n0,NF; V dd,MV; int idx(int a,int b){if(a>b)swap(a,b);if(b==L)return L*(L+1)/2+a;int k=0;for(int i=0;i<a;i++)k+=L-i;return k+b-a;}
typedef vector<pair<int,V>> Lin; struct Fam{vector<vector<V>> D,B;vector<vector<vector<Lin>>> G;}; vector<Fam> F;
const int OFF=6;
static inline u key(const signed char*e){u h=0;for(int a=0;a<N;a++){if(e[a]<-OFF||e[a]>15-OFF){fprintf(stderr,"range %d\n",e[a]);exit(1);}h=h<<4|(u)(e[a]+OFF);}return h;}
static inline void unkey(u h,signed char*e){for(int a=N-1;a>=0;a--){e[a]=(int)(h&15)-OFF;h>>=4;}}
static inline int mask(const signed char*e){int s=0;for(int a=0;a<n0;a++)if(e[a]>0)s|=1<<a;return s;}
static inline int maskk(u k){int s=0;for(int a=0;a<n0;a++)if((int)(k>>(4*(N-1-a))&15)>OFF)s|=1<<a;return s;}
static inline u rk(const signed char*e){int r=0,n=0;for(int a=0;a<N;a++){if(e[a]>0)r+=e[a]-1;else n-=e[a];}int w=r+n;if(w>29||n>7){fprintf(stderr,"weight\n");exit(1);}return (u)(16+8*w+n)<<56|key(e);}
struct Sec{int rep;vector<vector<vector<V>>> T;}; map<int,Sec> secs;
typedef unordered_map<u,V> Vec; static inline void acc(Vec&v,u k,const V&c){V&z=v[k];z=add(z,c);}
void image(const vector<vector<V>>&T,const signed char*e,const V&c,Vec&out){signed char g[16];memset(g,0,16);
 for(int a=0;a<n0;a++)if(e[a]>0){int b=-1;for(int m=0;m<=N;m++)if(T[a][m]){if(b>=0||memcmp(&T[a][m].w,&ONE.w,sizeof ONE.w)||m==N){fprintf(stderr,"line not mapped to a line\n");exit(1);}b=m;}g[b]=e[a];}
 Vec v;v[key(g)]=c;for(int a=0;a<N;a++)for(int q=e[a];q<0;q++){Vec w;w.reserve(v.size()*4);for(auto&x:v)for(int m=0;m<=N;m++)if(T[a][m]){u k=m==N?x.first:x.first-(1ULL<<(4*(N-1-m)));acc(w,k,mul(x.second,T[a][m]));}v.swap(w);}
 for(auto&x:v)if(x.second)acc(out,x.first,x.second);}
typedef vector<pair<u,V>> Row;
void eqn(const Fam&fm,const signed char*e,int i,int j,Row&out,Row&sub,int s){
 auto put=[&](const signed char*g,const V&c){if((mask(g)&s)==s)out.push_back({rk(g),c});else sub.push_back({key(g),c});};
 if(i==j)put(e,dd);signed char g[16];for(int a=0;a<N;a++)if(e[a]){V n=neg(num(e[a]));memcpy(g,e,16);g[a]++;for(auto&m:fm.G[a][i][j]){if(m.first==N)put(g,mul(n,m.second));else{g[m.first]--;put(g,mul(n,m.second));g[m.first]++;}}}}
static void merge(Row&v){sort(v.begin(),v.end(),[](const pair<u,V>&a,const pair<u,V>&b){return a.first<b.first;});size_t k=0;for(size_t i=0;i<v.size();){V c;u x=v[i].first;for(;i<v.size()&&v[i].first==x;i++)c=add(c,v[i].second);if(c)v[k++]={x,c};}v.resize(k);}
// all relations of a sector: in-sector part (ranks), lower part (keys)
void relation(int sf,u seed,int ij,Row&v,Row&sb){v.clear();sb.clear();signed char e[16];memset(e,0,16);unkey(seed,e);const Sec&sc=secs.at(sf);int s=sf&4095;
 if(ij>=100){Vec w;image(sc.T.at(ij-100+1),e,neg(ONE),w);acc(w,key(e),ONE);signed char h[16];memset(h,0,16);for(auto&x:w)if(x.second){unkey(x.first,h);if((mask(h)&s)==s)v.push_back({rk(h),x.second});else sb.push_back(x);}}
 else eqn(F[sf>>12],e,ij/5,ij%5,v,sb,s); merge(v);merge(sb);}
struct Val{vector<int> sup;unordered_map<u,int> pos;vector<V> m;}; // values of the demanded labels of a sector
map<int,Val> val; vector<pair<int,u>> masters; map<pair<int,u>,int> mid; mutex mu; map<int,set<u>> known;
int stopat; static inline int pc(int x){return __builtin_popcount(x&4095);}
static bool live(int sf){return pc(sf)>=stopat&&secs.count(sf);}
static bool conv(int sf,u kx);
int main(int c,char**v){ if(c<10){puts("usage");return 1;} qinit(atoll(v[6]),atoi(v[7]));ONE=num(1);int nt=atoi(v[5]);stopat=atoi(v[9]);
#ifdef MODP
 dd=num(atoL(v[8]));
#else
 dd=add(num(4),mul(num(2),mul(num(atoL(v[6])),num(atoL(v[8])))));
#endif
 MV=rat(getenv("MVAL"));FILE*f=fopen(v[1],"r");char s[256];if(fscanf(f,"%d %d %d %d",&NF,&L,&N,&n0)!=4)return 1;F.resize(NF);
 for(auto&fm:F){auto&D=fm.D;auto&B=fm.B;auto&G=fm.G;D.assign(N,vector<V>(N+1));for(auto&r:D)for(int k=0;k<N;k++){if(fscanf(f,"%255s",s)!=1)return 1;r[k]=rat(s);}for(int a=0;a<n0;a++){if(fscanf(f,"%255s",s)!=1)return 1;char*q=strchr(s,':');*q=0;D[a][N]=add(s[0]=='M'?MV:rat(s),neg(num(atol(q+1))));}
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
 map<int,vector<pair<u,int>>> only;f=fopen(v[2],"r");static char ln[1<<20];while(fgets(ln,sizeof ln,f))if(ln[0]=='U'){int a,b;u q;sscanf(ln+1,"%d %llx %d",&a,&q,&b);only[a].push_back({q,b});}fclose(f);
 {const char*al=getenv("ALLOWED");f=al?fopen(al,"r"):0;int sf,n;u kx;while(f&&fscanf(f,"%d %d",&sf,&n)==2)while(n--){if(fscanf(f,"%llx",&kx)!=1)return 1;known[sf].insert(kx);}if(f)fclose(f);}

 // usage: dump map used rows.d outprefix threads q K c stopat ; env HULL=1: all relations of every seed ; SPLIT=1: multipliers free of d ; NEAR=k: seeds with up to k... not used
 bool hull=getenv("HULL"),split=getenv("SPLIT"); string pre=v[4]; struct Lb{int sf;u k;};
 map<pair<int,u>,long> id; vector<Lb> lb; auto lab=[&](int sf,u k){auto r=id.insert({{sf,k},(long)lb.size()});if(r.second)lb.push_back({sf,k});return r.first->second;};
 // canonical form of a label: list of (label, coefficient)
 map<int,unordered_map<u,vector<pair<long,V>>>> me;
 function<const vector<pair<long,V>>&(int,u)> canon=[&](int sf,u k)->const vector<pair<long,V>>&{auto&mm_=me[sf];auto it=mm_.find(k);if(it!=mm_.end())return it->second;vector<pair<long,V>> o;if(live(sf)){if(secs.at(sf).rep==sf)o.push_back({lab(sf,k),ONE});else{Vec im;signed char e[16];memset(e,0,16);unkey(k,e);image(secs.at(sf).T[0],e,ONE,im);int fr=secs.at(sf).rep>>12<<12;for(auto&x:im)if(x.second){int s2=fr|maskk(x.first);if(!live(s2))continue;if(secs.at(s2).rep==s2)o.push_back({lab(s2,x.first),x.second});else{auto c2=canon(s2,x.first);for(auto&y:c2)o.push_back({y.first,mul(y.second,x.second)});}}}}map<long,V> q;for(auto&x:o){V&z=q[x.first];z=add(z,x.second);}o.clear();for(auto&x:q)if(x.second)o.push_back(x);return me[sf][k]=o;};
 struct Eq{vector<pair<long,V>> a;long d;}; vector<Eq> eq; map<int,set<pair<u,int>>> S; for(auto&x:only)for(auto&y:x.second)if(pc(x.first)>=stopat&&secs.count(x.first)){if(!hull)S[x.first].insert({y.first,y.second});else{for(int i=0;i<L;i++)for(int j=0;j<=L;j++)S[x.first].insert({y.first,5*i+j});for(size_t g=1;g<secs[x.first].T.size();g++)S[x.first].insert({y.first,99+(int)g});}}
 if(getenv("FULL")){int hf,hm,R9,Smx,Qx;sscanf(getenv("FULL"),"%d:%d,%d,%d,%d",&hf,&hm,&R9,&Smx,&Qx);set<int> al;vector<int> st={secs.at(hf<<12|hm).rep};int t9=pc(hm);while(st.size()){int x=st.back();st.pop_back();if(!al.insert(x).second)continue;for(int a=0;a<n0;a++)if(x>>a&1){int y=x&~(1<<a);if(live(y))st.push_back(secs.at(y).rep);}}
  if(!getenv("KEEPU"))S.clear();else for(auto i=S.begin();i!=S.end();)if(!al.count(i->first))i=S.erase(i);else ++i;
  for(int sf:al){vector<int> on,off;for(int a=0;a<N;a++)((a<n0&&(sf>>a&1))?on:off).push_back(a);int R=R9+t9-pc(sf);vector<vector<vector<signed char>>> P(R+1),W(Smx+1);function<void(vector<signed char>,const vector<int>&,size_t,int,int,vector<vector<signed char>>&)> rec=[&](vector<signed char> e,const vector<int>&X,size_t i,int left,int sg,vector<vector<signed char>>&out){if(i+1==X.size()){e[X[i]]+=sg*left;out.push_back(e);return;}for(int k=0;k<=left;k++){auto g=e;g[X[i]]+=sg*k;rec(g,X,i+1,left-k,sg,out);}};
   vector<signed char> e0(16,0),z(16,0);for(int a:on)e0[a]=1;for(int r=0;r<=R;r++)rec(e0,on,0,r,1,P[r]);for(int n=0;n<=Smx;n++)rec(z,off,0,n,-1,W[n]);long c=0;
   for(int r=0;r<=R;r++)for(int n=0;n<=Smx&&r+n<=Qx+t9-pc(sf);n++)for(auto&p:P[r])for(auto&q:W[n]){signed char g[16];for(int m=0;m<16;m++)g[m]=p[m]+q[m];bool two=false;for(int m=0;m<L;m++)if(g[m]>2)two=true;if(two)continue;u k=key(g);c++;for(int i=0;i<L;i++)for(int j=0;j<=L;j++)S[sf].insert({k,5*i+j});if(n<=1||r+n<=2)for(size_t g=1;g<secs[sf].T.size();g++)S[sf].insert({k,99+(int)g});}
   printf("sector %d:%d lines %d dots <= %d seeds %ld\n",sf>>12,sf&4095,pc(sf),R,c);}}
 if(getenv("TOUT")){FILE*g=fopen(getenv("TOUT"),"w");for(auto&x:secs)for(size_t j=0;j<x.second.T.size();j++){if(x.second.rep==x.first&&j==0)continue;if(j&&x.second.rep!=x.first)break;fprintf(g,"%d %d %zu",x.first,x.second.rep,j);for(int a=0;a<N;a++)for(int m=0;m<=N;m++)fprintf(g," %llu",(u)x.second.T[j][a][m].w);fprintf(g,"\n");}for(auto&x:secs)if(x.second.rep==x.first)fprintf(g,"%d %d -1\n",x.first,x.first);fclose(g);return 0;}
 bool cntm=true;set<long> ned;{FILE*g=fopen(getenv("NEED"),"r");long a,b;while(fscanf(g,"%ld %ld",&a,&b)==2)ned.insert(b);fclose(g);}long ct[2][9]={};set<pair<int,u>> ms;set<int> mpair;size_t mxs=0;
 V four=num(4); dd=four; Row a,b; for(auto&x:S)for(auto&y:x.second){relation(x.first,y.first,y.second,a,b);map<long,V> m;const u KM=(1ULL<<56)-1;for(auto&t:a){V&z=m[lab(x.first,t.first&KM)];z=add(z,t.second);}for(auto&t:b){int sf=(x.first>>12<<12)|maskk(t.first);if(!live(sf))continue;for(auto&w:canon(sf,t.first)){V&z=m[w.first];z=add(z,mul(w.second,t.second));}}if(cntm){bool nd=ned.count((long)eq.size());int big=pc(x.first)>=9;if(nd||big){auto&T=ct[big];T[0]++;T[1]+=a.size();for(auto&t:b){int sf=(x.first>>12<<12)|maskk(t.first);if(!live(sf)){T[6]++;continue;}T[1]++;if(secs.at(sf).rep!=sf){T[2]++;auto&w=canon(sf,t.first);T[3]+=w.size();if(ms.insert({sf,t.first}).second){T[4]++;T[5]+=w.size();if(w.empty())T[7]++;mxs=max(mxs,w.size());mpair.insert(sf);}}}T[8]+=m.size();}}
 Eq e;e.d=(y.second<100&&y.second/5==y.second%5)?lab(x.first,y.first):-1;for(auto&t:m)if(t.second||t.first==e.d)e.a.push_back(t);if(e.d>=0&&!m.count(e.d))e.a.push_back({e.d,V()});if(e.a.size()){if(getenv("CODES")){static FILE*g=fopen(getenv("CODES"),"w");fprintf(g,"%zu %d %d %014llx %d\n",eq.size(),x.first>>12,x.first&4095,y.first,y.second);fflush(g);}eq.push_back(e);}}
 for(int g=0;g<2;g++)printf("%s: relations %ld ; raw entries in live sectors %ld (dropped, zero sectors %ld) ; of them in sectors that are moved %ld with %ld image terms ; new labels moved %ld with %ld terms (%ld with image 0) ; entries of the rows as used %ld\n",g?"9 and more lines, all relations":"needed below",ct[g][0],ct[g][1],ct[g][6],ct[g][2],ct[g][3],ct[g][4],ct[g][5],ct[g][7],ct[g][8]);printf("equations %zu ; moved sectors %zu ; longest image %zu\n",eq.size(),mpair.size(),mxs);return 0;
 // rows: targets of rows.d
 map<int,map<long,V>> tg;{f=fopen(v[3],"r");int x,tn,fa,k;signed char e[16];memset(e,0,16);while(fscanf(f,"%d %d",&tn,&fa)==2){for(int a=0;a<N;a++){if(fscanf(f,"%d",&x)!=1)return 1;e[a]=x;}if(fscanf(f,"%d",&k)!=1)return 1;V z;for(int i=0;i<k;i++){int a,b;if(fscanf(f,"%d %d %255s",&a,&b,s)!=3)return 1;z=add(z,mul(rat(s),pw(MV,b)));}int sf=fa<<12|mask(e);if(z&&live(sf))for(auto&w:canon(sf,key(e))){V&y=tg[tn][w.first];y=add(y,mul(z,w.second));}}fclose(f);}
 vector<map<long,V>> cc;if(getenv("CONV")){f=fopen(getenv("CONV"),"r");int x,tn,fa,k,last=-1;signed char e[16];memset(e,0,16);set<int> tops;for(auto&y:S)tops.insert(y.first);while(fscanf(f,"%d %d",&tn,&fa)==2){for(int a=0;a<N;a++){if(fscanf(f,"%d",&x)!=1)return 1;e[a]=x;}if(fscanf(f,"%d",&k)!=1)return 1;V z;for(int i=0;i<k;i++){int a,b;if(fscanf(f,"%d %d %255s",&a,&b,s)!=3)return 1;z=add(z,mul(rat(s),pw(MV,b)));}int sf=fa<<12|mask(e);if(tn!=last){cc.push_back({});last=tn;}if(z&&live(sf))for(auto&w:canon(sf,key(e))){V&y=cc.back()[w.first];y=add(y,mul(z,w.second));}}fclose(f);}
 long nl=lb.size();vector<char> cv(nl);{atomic<long> nx(0);vector<thread> th;for(auto&x:lb)conv(x.sf,x.k);for(long i=0;i<nl;i++)cv[i]=conv(lb[i].sf,lb[i].k);}
 // order: basis elements first, then convergent labels, then divergent ones (two copies)
 int nb=0;for(auto&t:tg)if(t.first<500000)nb++; vector<long> o(nl);for(long i=0;i<nl;i++)o[i]=i;auto rkk=[&](long i){u r=rk([&]{static signed char e[16];memset(e,0,16);unkey(lb[i].k,e);return e;}());return make_tuple(split?!cv[i]:0,pc(lb[i].sf),r,lb[i].sf);};sort(o.begin(),o.end(),[&](long a,long b){return rkk(a)<rkk(b);});
 vector<long> nw(nl);long p=nb;for(long i:o){nw[i]=p;p+=(split&&!cv[i])?(getenv("LIN")?3:2):1;} long NL=p,ndiv=0;{FILE*q=fopen((pre+".lab").c_str(),"w");for(long i:o){signed char e[16];memset(e,0,16);unkey(lb[i].k,e);fprintf(q,"%ld %d %d:%d %d",nw[i],pc(lb[i].sf),lb[i].sf>>12,lb[i].sf&4095,(int)cv[i]);for(int a=0;a<N;a++)fprintf(q," %d",e[a]);fprintf(q,"\n");}fclose(q);}for(char x:cv)ndiv+=!x;
 if(getenv("WIN")){ // multipliers h^j, j=-wa..wb: convergent label: orders -wa..0, divergent label: orders -wa..wb+1, all must cancel except order 0 of the convergent ones
  int wa,wb;sscanf(getenv("WIN"),"%d,%d",&wa,&wb);vector<long> w0(nl,-1);long P=nb;for(long i:o)if(cv[i])w0[i]=P++;int ns=wa+wb+2;long S0=P;vector<long> rkp(nl);{long r=0;for(long i:o)rkp[i]=r++;}
  auto slot=[&](long l,int s)->long{if(cv[l]){if(s>0)return -1;if(s==0)return w0[l];}return S0+(long)(wb+1-s)*nl+rkp[l];};long NL2=S0+(long)ns*nl,neq=0;
  FILE*g=fopen((pre+".sys").c_str(),"wb");vector<long> w={NL2,(long)eq.size()*(wa+wb+1)+nb};long ent=0;auto fl=[&](){fwrite(w.data(),8,w.size(),g);w.clear();};
  for(auto&e:eq)for(int j=-wa;j<=wb;j++){long c0=w.size(),n=0;w.push_back(0);for(auto&t:e.a){bool dl=t.first==e.d;long k;if(t.second&&(k=slot(t.first,j))>=0){w.insert(w.end(),{k,1,0,0,(long)t.second.w});n++;}if(dl&&(k=slot(t.first,j+1))>=0){w.insert(w.end(),{k,1,0,0,2});n++;}}w[c0]=n;ent+=n;if(w.size()>1<<20)fl();}
  int k=0;FILE*h=fopen((pre+".bas").c_str(),"w");FILE*r=fopen((pre+".req").c_str(),"w");FILE*ri=fopen((pre+".rows").c_str(),"w");
  long ncomb=0;auto comb=[&](const map<long,V>&m){bool dv=false;for(auto&x:m)dv|=x.second&&!cv[x.first];if(!dv)return;ncomb++;for(int s=1;s<=wb+1;s++){long c0=w.size(),n=0;w.push_back(0);for(auto&x:m)if(x.second&&!cv[x.first]){w.insert(w.end(),{slot(x.first,s),1,0,0,(long)x.second.w});n++;}w[c0]=n;neq++;}};
  for(auto&x:cc)comb(x);for(auto&t:tg){if(t.first>=500000)continue;comb(t.second);long c0=w.size(),n=1;w.insert(w.end(),{0,k,1,0,0,-1});for(auto&x:t.second)if(x.second){w.insert(w.end(),{slot(x.first,0),1,0,0,(long)x.second.w});n++;}w[c0]=n;fprintf(h,"%d\n",k);k++;}
  for(auto&t:tg)if(t.first>=500000){long n=0;for(auto&x:t.second)n+=(bool)x.second;fprintf(r,"c %ld",n);for(auto&x:t.second)if(x.second){fprintf(r," %ld 1 0 0 %llu",slot(x.first,0),x.second.w);}fprintf(r,"\n");fprintf(ri,"%d\n",t.first);}
  fl();{long q=(long)eq.size()*(wa+wb+1)+nb+neq;fseek(g,8,SEEK_SET);fwrite(&q,8,1,g);}fclose(g);fclose(h);fclose(r);fclose(ri);printf("convergent combinations %ld ; ",ncomb);printf("window %d..%d relations %zu entries %ld labels %ld divergent %ld unknowns %ld ; basis %d rows %zu\n",-wa,wb,eq.size(),ent,nl,ndiv,NL2,nb,tg.size()-nb);return 0;}
 f=fopen((pre+".sys").c_str(),"wb");vector<long> w;auto fl=[&](){fwrite(w.data(),8,w.size(),f);w.clear();};long ncc=0;vector<map<long,V>> c3;if(split)for(auto&x:cc){bool dv=false;for(auto&y:x)dv|=y.second&&!cv[y.first];if(dv)c3.push_back(x);}ncc=c3.size();long C0=NL;NL+=ncc;bool lin=split&&getenv("LIN"),pole=split&&getenv("POLE");vector<long> nm(nl);if(pole){for(long i:o)nm[i]=NL++;}w={NL,(long)eq.size()*(1+lin+pole)+nb+2*ncc};long ent=0;
 for(auto&e:eq){long c0=w.size();w.push_back(0);long n=0;for(auto&t:e.a){bool dl=t.first==e.d;V z=t.second;if(!split){long k=(z?1:0)+(dl?1:0);if(!k)continue;w.push_back(nw[t.first]);w.push_back(k);if(z){w.push_back(0);w.push_back(0);w.push_back((long)z.w);}if(dl){w.push_back(1);w.push_back(0);w.push_back(2);}n++;}
   else{if(z){w.push_back(nw[t.first]);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)z.w);n++;}if(dl&&!cv[t.first]){w.push_back(nw[t.first]+1);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back(2);n++;}}}
  w[c0]=n;ent+=n;if(lin){long c1=w.size(),n1=0;w.push_back(0);for(auto&t:e.a)if(!cv[t.first]){bool dl=t.first==e.d;if(t.second){w.push_back(nw[t.first]+1);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)t.second.w);n1++;}if(dl){w.push_back(nw[t.first]+2);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back(2);n1++;}}w[c1]=n1;ent+=n1;}if(pole){long c1=w.size(),n1=0;w.push_back(0);for(auto&t:e.a){bool dl=t.first==e.d;if(t.second){w.push_back(nm[t.first]);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)t.second.w);n1++;}if(dl){w.push_back(nw[t.first]);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back(2);n1++;}}w[c1]=n1;ent+=n1;}if(w.size()>1<<20)fl();}
 k=0;FILE*g=fopen((pre+".bas").c_str(),"w");FILE*r=fopen((pre+".req").c_str(),"w");FILE*ri=fopen((pre+".rows").c_str(),"w");
 for(auto&t:tg)if(t.first<500000){w.push_back(1+t.second.size());w.push_back(k);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back(-1);for(auto&x:t.second){w.push_back(nw[x.first]);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)x.second.w);}fprintf(g,"%d\n",k);k++;}
 for(long i=0;i<ncc;i++){long n=0;for(auto&y:c3[i])n+=(bool)y.second;w.push_back(n+1);w.push_back(C0+i);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back(-1);for(auto&y:c3[i])if(y.second){w.push_back(nw[y.first]);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)y.second.w);}
  n=0;for(auto&y:c3[i])n+=y.second&&!cv[y.first];w.push_back(n);for(auto&y:c3[i])if(y.second&&!cv[y.first]){w.push_back(nw[y.first]+1);w.push_back(1);w.push_back(0);w.push_back(0);w.push_back((long)y.second.w);}ent+=2*n;}
 for(auto&t:tg)if(t.first>=500000){long n=0;for(auto&x:t.second)n+=(bool)x.second;fprintf(r,"c %ld",n);for(auto&x:t.second)if(x.second)fprintf(r," %ld 1 0 0 %llu",nw[x.first],x.second.w);fprintf(r,"\n");fprintf(ri,"%d\n",t.first);}
 fl();fclose(f);fclose(g);fclose(r);fclose(ri);printf("convergent combinations %ld ; relations %zu entries %ld labels %ld divergent %ld ; basis %d rows %zu\n",ncc,eq.size(),ent,nl,ndiv,nb,tg.size()-nb);
}
// convergence for z<1 by power counting; a negative power of D_a counts as two vector factors (hard) and, for the auxiliary squares and photons, as two soft factors
static int rnk(vector<vector<int>> A){int r=0;if(A.empty())return 0;for(size_t c=0;c<A[0].size();c++){size_t p=r;while(p<A.size()&&!A[p][c])p++;if(p==A.size())continue;swap(A[r],A[p]);for(size_t i=r+1;i<A.size();i++)if(A[i][c]){int x=A[r][c],y=A[i][c];for(size_t j=0;j<A[i].size();j++)A[i][j]=A[i][j]*x-A[r][j]*y;}r++;}return r;}
struct Reg{vector<int> out,ph;int n;vector<int> in;};static map<int,vector<vector<int>>> V2;struct Rg{vector<Reg> h,s;};static map<int,Rg> RG;static map<int,vector<vector<int>>> VC;
static vector<vector<int>>& vecs(int fa){auto it=VC.find(fa);if(it!=VC.end())return it->second;vector<vector<int>> r;const V two=num(2);for(int a=0;a<N;a++){vector<int> v(L,0);int i0=-1;for(int i=0;i<L;i++)if(F[fa].D[a][idx(i,i)]){if(i0<0)i0=i;v[i]=1;}
  if(i0<0){int p=-1,q=-1;for(int i=0;i<L;i++)for(int j=i+1;j<L;j++)if(F[fa].D[a][idx(i,j)]){p=i;q=j;}vector<int> x(L,0),y(L,0);x[p]=1;y[q]=1;r.push_back(x);V2[fa].push_back(y);continue;}for(int j=0;j<L;j++)if(j!=i0&&v[j]){V x=F[fa].D[a][idx(i0,j)];if(x.w==two.w)v[j]=1;else if(add(x,two).w==0)v[j]=-1;else{fprintf(stderr,"vector %d %d\n",fa,a);exit(1);}}r.push_back(v);V2[fa].push_back(v);}return VC[fa]=r;}
static bool conv(int sf,u kx){int fa=sf>>12,s=sf&4095;auto&vc=vecs(fa);signed char e[16];memset(e,0,16);unkey(kx,e);auto it=RG.find(sf);if(it==RG.end()){Rg g;vector<int> on;for(int a=0;a<n0;a++)if(s>>a&1)on.push_back(a);set<vector<int>> seen,seen2;int m=on.size();
  for(int b=0;b<1<<m;b++){if(__builtin_popcount(b)>L)continue;vector<vector<int>> A;bool ph=true;for(int i=0;i<m;i++)if(b>>i&1){A.push_back(vc[on[i]]);ph&=on[i]<L;}int r=rnk(A);if(r<(int)A.size())continue;vector<int> cl,out;for(int a:on){auto B=A;B.push_back(vc[a]);if(r&&rnk(B)==r)cl.push_back(a);else out.push_back(a);}
   vector<int> in(N);for(int a=0;a<N;a++){auto B=A;B.push_back(vc[a]);auto C=A;C.push_back(V2[fa][a]);in[a]=(r&&rnk(B)==r)+(r&&rnk(C)==r);}
   if(r<L&&seen.insert(cl).second){Reg q;q.out=out;q.n=2*(L-r);q.in=in;g.h.push_back(q);}
   if(r&&ph&&seen2.insert(cl).second){Reg q;for(int a:cl)if(a<L)q.ph.push_back(a);q.n=4*r;q.in=in;g.s.push_back(q);}}
  it=RG.insert({sf,g}).first;}
 for(auto&q:it->second.h){int x=-2*q.n;for(int a:q.out)x+=2*e[a];for(int a=0;a<N;a++)if(e[a]<0)x+=e[a]*(2-q.in[a]);if(x<=0)return false;}
 for(auto&q:it->second.s){int x=q.n;for(int a:q.ph)x-=2*e[a];for(int a=0;a<N;a++)if(e[a]<0&&(a<L||a>=n0))x-=e[a]*q.in[a];if(x<=0)return false;}
 return true;}
