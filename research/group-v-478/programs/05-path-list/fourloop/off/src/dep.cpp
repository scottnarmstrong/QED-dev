// red2.cpp for many targets at once: the elimination in a sector is done once, the weights are computed for each target.
// usage: red3 mapsall.txt out threads d M2 opts targets.txt   ; lines of targets.txt: target number, family, exponents, terms as before
// red.cpp for several families with common representatives, and with other orders of the labels and relations. usage: red2 mapsall.txt out threads d M2 opts target1 [target2 ..] (- for none)
//   opts: xr,xs,xt,sym,wr,wn,sec,eqord : weight wr*r+wn*n, then n (sec 0) or -n (sec 1); eqord 1: relations sorted by their highest label and length
// Reduction of one target (a sum of labels) modulo 2^61-1, sector by sector from the top, with the weights of the relations that are really used.
// usage: red maps.txt target.txt d M2 out threads [xr xs xt sym minlines]   : seeds with r<=rmax+xr, n<=nmax+xs, r+n<=max(r+n)+xt of the demand in the sector
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <map>
#include <set>
#include <algorithm>
#include <array>
#include <tuple>
#include <queue>
#include <thread>
#include <mutex>
#include <atomic>
#include <cstring>
#include <string>
#include <chrono>
using namespace std; typedef unsigned long long u; 
#ifndef K
#define K 8
#endif
#define SBASE (1000000+(size_t)todo[i]*10000)
static u PC[K],MM[K]; static const u MK=(1ULL<<61)-1;
struct V{u a[K]; explicit operator bool()const{u r=0;for(int k=0;k<K;k++)r|=a[k];return r!=0;} bool operator<(const V&b)const{return memcmp(a,b.a,sizeof a)<0;} V(){memset(a,0,sizeof a);} };
static inline u mul1(u a,u b,int k){unsigned __int128 x=(unsigned __int128)a*b; x=(u)(x&MK)+(unsigned __int128)(u)(x>>61)*PC[k]; u y=(u)(x&MK)+(u)(x>>61)*PC[k]; while(y>=MM[k])y-=MM[k]; return y;}
static inline V mul(const V&a,const V&b){V r;for(int k=0;k<K;k++)r.a[k]=mul1(a.a[k],b.a[k],k);return r;}
static inline V add(const V&a,const V&b){V r;for(int k=0;k<K;k++){u c=a.a[k]+b.a[k];r.a[k]=c>=MM[k]?c-MM[k]:c;}return r;}
static inline V neg(const V&a){V r;for(int k=0;k<K;k++)r.a[k]=a.a[k]?MM[k]-a.a[k]:0;return r;}
static V pw(V a,u e){V r;for(int k=0;k<K;k++)r.a[k]=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
static V inv(const V&a){V r;for(int k=0;k<K;k++){u e=MM[k]-2,x=a.a[k],y=1;for(;e;e>>=1,x=mul1(x,x,k))if(e&1)y=mul1(y,x,k);r.a[k]=y;}return r;}
static V num(__int128 x){V r;for(int k=0;k<K;k++){__int128 y=x%(__int128)MM[k];r.a[k]=y<0?(u)(y+MM[k]):(u)y;}return r;}
static V ONE;
__int128 atoL(const char*s){bool g=*s=='-';if(g)s++;__int128 r=0;while(*s>='0'&&*s<='9')r=r*10+(*s++-'0');return g?-r:r;}
V rat(const char*s){__int128 a=atoL(s);const char*q=strchr(s,'/');V r=num(a);return q?mul(r,inv(num(atol(q+1)))):r;}
int L,N,n0,NI,NF; V dd,M2; int wr=1,wn=1,sec2=0,eqord=0; int idx(int a,int b){if(a>b)swap(a,b);if(b==L)return L*(L+1)/2+a;int k=0;for(int i=0;i<a;i++)k+=L-i;return k+b-a;}
typedef vector<pair<int,V>> Lin; struct Fam{vector<vector<V>> D,B;vector<vector<vector<Lin>>> G;}; vector<Fam> F;
typedef signed char E[16]; const int OFF=6; int smin=0; // exponents -6..9
static inline u key(const signed char*e){u h=0;for(int a=0;a<N;a++){if(e[a]<-OFF||e[a]>15-OFF){fprintf(stderr,"range %d\n",e[a]);exit(1);}h=h<<4|(u)(e[a]+OFF);}return h;} static inline void unkey(u h,signed char*e){for(int a=N-1;a>=0;a--){e[a]=(int)(h&15)-OFF;h>>=4;}}
static inline int mask(const signed char*e){int s=0;for(int a=0;a<n0;a++)if(e[a]>0)s|=1<<a;return s;}
static thread_local int curfa=0; static unordered_map<u,int> PREF[32]; // preferred labels: key -> class 0..15
static inline u rk(const signed char*e){u k=key(e);if(!PREF[curfa].empty()){auto it=PREF[curfa].find(k);if(it!=PREF[curfa].end())return (u)it->second<<56|k;} int r=0,n=0;for(int a=0;a<N;a++){if(e[a]>0)r+=e[a]-1;else n-=e[a];}int w=wr*r+wn*n;if(w>29||n>7){fprintf(stderr,"weight\n");exit(1);}return (u)(16+8*w+(sec2?7-n:n))<<56|k;} // preferred first, then r+n, numerators, lexicographic
struct Sec{int rep;vector<vector<vector<V>>> T;}; map<int,Sec> secs;   // T[a][b]: D_a(k) = sum T[a][b] D_b(k') + T[a][N]
typedef unordered_map<u,V> Vec; static inline void acc(Vec&v,u k,const V&c){V&z=v[k];z=add(z,c);}
// the image of a label under a change of momenta, all sectors
void image(const vector<vector<V>>&T,const signed char*e,const V&c,Vec&out){ signed char g[16]; memset(g,0,16);
 for(int a=0;a<n0;a++)if(e[a]>0){int b=-1;for(int m=0;m<=N;m++)if(T[a][m]){if(b>=0||T[a][m].a[0]!=1||m==N){fprintf(stderr,"line not mapped to a line\n");exit(1);}b=m;}g[b]=e[a];}
 Vec v;v[key(g)]=c; for(int a=0;a<N;a++)for(int q=e[a];q<0;q++){Vec w;w.reserve(v.size()*4);for(auto&x:v)for(int m=0;m<=N;m++)if(T[a][m]){u k=m==N?x.first:x.first-(1ULL<<(4*(N-1-m)));acc(w,k,mul(x.second,T[a][m]));}v.swap(w);}
 for(auto&x:v)if(x.second)acc(out,x.first,x.second);}
struct Used{u seed;int ij;V c;}; // ij = 5 i + j, or 100+g for a symmetry
struct Per{vector<Used> y;vector<pair<u,V>> ms;Vec sub;long ent=0;}; struct Res{vector<Used> ul;map<int,Per> p;long neq=0,rank=0,nlab=0,ops=0,fill=0,un=0,uent=0,dem=0;double sec=0;int R=0,S=0,Q=0;}; typedef map<int,Vec> MVec;
bool eqn(const Fam&fm,const signed char*e,int i,int j,vector<pair<u,V>>&out,vector<pair<u,V>>*sub,const vector<int>&on){ for(int a=0;a<N;a++)if(e[a]>14-OFF||e[a]<=-OFF)return false; // relation; keys as ranks inside the sector, as keys for subsectors
 auto put=[&](const signed char*g,const V&c){bool in=true;for(int a:on)if(g[a]<=0){in=false;break;}if(in)out.push_back({rk(g),c});else if(sub)sub->push_back({key(g),c});};
 if(i==j)put(e,dd); signed char g[16]; for(int a=0;a<N;a++)if(e[a]){V n=neg(num(e[a]));memcpy(g,e,16);g[a]++;for(auto&m:fm.G[a][i][j]){if(m.first==N)put(g,mul(n,m.second));else{g[m.first]--;put(g,mul(n,m.second));g[m.first]++;}}} return true;}
static void merge(vector<pair<u,V>>&v){sort(v.begin(),v.end());size_t k=0;for(size_t i=0;i<v.size();){V c;u x=v[i].first;for(;i<v.size()&&v[i].first==x;i++)c=add(c,v[i].second);if(c)v[k++]={x,c};}v.resize(k);}
int samp=1; map<int,int> seltg; int xr=0,xs=0,xt=0,usesym=1; map<int,vector<pair<u,int>>> only; bool replay=false; static const vector<pair<u,int>> none0; static const vector<pair<u,int>>& onlyat(int s){auto i=only.find(s);return i==only.end()?none0:i->second;}
static map<int, map<u,int>> candidates;
static int tune=0, stopat=4,tell=0;
Res solve0(int sf,const MVec&dems,int xr,int xs,int xt){ int s=sf&4095,fa=sf>>12; curfa=fa; const Fam&fm=F[fa]; auto t0=chrono::steady_clock::now(); Res Z; vector<int> on,off;for(int a=0;a<N;a++)((a<n0&&(s>>a&1))?on:off).push_back(a); int rm=0,nm=0,qm=0; signed char e[16]; memset(e,0,16);
 for(auto&td:dems)for(auto&x:td.second)if(x.second){Z.dem++;unkey(x.first,e);int r=0,n=0;for(int a=0;a<N;a++){if(e[a]>0)r+=e[a]-1;else n-=e[a];}if(n>6){fprintf(stderr,"numerator overflow\n");abort();}rm=max(rm,r);nm=max(nm,n);qm=max(qm,r+n);}
 bool hi=true; int R=rm+(hi?xr:0),S=min(max(nm+(hi?xs:0),smin),OFF-1),Q=qm+(hi?xt:0); R=max(R,2);S=max(S,2);Q=max(Q,3);
     if(rm>0)R=max(R,rm-1);
     if(nm>0)S=max(S,nm-1);
     S=min(S,OFF-1);
     if(qm>0)Q=max(Q,qm-2);
     Z.R=R;Z.S=S;Z.Q=Q; const Sec&sc=secs.at(sf); int ns=usesym?(int)sc.T.size()-1:0;
 vector<u> seeds; if(!replay){vector<vector<vector<signed char>>> P(R+1),W(S+1); auto rec=[&](auto&&self,vector<signed char>&e,const vector<int>&X,size_t i,int left,int sg,vector<vector<signed char>>&out)->void{if(X.empty()){if(!left)out.push_back(e);return;}if(i+1==X.size()){auto g=e;g[X[i]]+=sg*left;out.push_back(g);return;}for(int k=0;k<=left;k++){auto g=e;g[X[i]]+=sg*k;self(self,g,X,i+1,left-k,sg,out);}};
  vector<signed char> e0(16,0),z(16,0);for(int a:on)e0[a]=1;for(int r=0;r<=R;r++)rec(rec,e0,on,0,r,1,P[r]);for(int n=0;n<=S;n++)rec(rec,z,off,0,n,-1,W[n]);
  for(int r=0;r<=R;r++)for(int n=0;n<=S&&r+n<=Q;n++)for(auto&a:P[r])for(auto&b:W[n]){signed char g[16];bool ok=true;for(int m=0;m<16;m++){g[m]=a[m]+b[m];if(g[m]>14-OFF||g[m]<=-OFF)ok=false;}if(ok)seeds.push_back(rk(g));} sort(seeds.begin(),seeds.end());}
 // all labels of the sector which occur
 const u KM=(1ULL<<56)-1; vector<u> lab; vector<pair<u,V>> v; auto symeq=[&](const signed char*e,int g,vector<pair<u,V>>&v,vector<pair<u,V>>*sub){
      if(!replay){
        int n=0,w=0;
        for(int i=0;i<N;i++){if(e[i]<0)n-=e[i];if(e[i]>0)w+=e[i]-1;}
        if(n+w>2 && (sc.T.size()>8 || n>2))return;
      }
      Vec w;image(sc.T[g+1],e,neg(ONE),w);acc(w,key(e),ONE);signed char h[16];memset(h,0,16);for(auto&x:w)if(x.second){unkey(x.first,h);bool in=true;for(int a:on)if(h[a]<=0){in=false;break;}if(in)v.push_back({rk(h),x.second});else if(sub)sub->push_back(x);}};
 {size_t lim=1<<22; auto flush=[&](){sort(lab.begin(),lab.end());lab.erase(unique(lab.begin(),lab.end()),lab.end());lim=max<size_t>(1<<22,2*lab.size());};
  if(replay)for(auto&x:onlyat(sf)){unkey(x.first,e);v.clear();if(x.second>=100)symeq(e,x.second-100,v,0);else eqn(fm,e,x.second/5,x.second%5,v,0,on);for(auto&x:v)lab.push_back(x.first);if(lab.size()>lim)flush();}
  else for(u q:seeds){unkey(q&KM,e);for(int g=0;g<ns;g++){v.clear();symeq(e,g,v,0);for(auto&x:v)lab.push_back(x.first);}for(int i=0;i<L;i++)for(int j=0;j<=L;j++){v.clear();eqn(fm,e,i,j,v,0,on);for(auto&x:v)lab.push_back(x.first);}if(lab.size()>lim)flush();}
  for(auto&td:dems)for(auto&x:td.second)if(x.second){unkey(x.first,e);lab.push_back(rk(e));} flush();}
 unordered_map<u,int> id;id.reserve(lab.size()*2);for(size_t i=0;i<lab.size();i++)id[lab[i]]=i; size_t nl=lab.size(); Z.nlab=nl;
 struct Piv{vector<pair<int,V>> rest,ops;V iv;u seed;int ij;}; vector<int> has(nl,-1); vector<Piv> piv; vector<V> w(nl); vector<char> inh(nl,0); priority_queue<int> h;
 auto put=[&](int k,const V&c){if(!inh[k]){inh[k]=1;h.push(k);}w[k]=add(w[k],c);};
 auto process=[&](u seed,int ij){Z.neq++;Piv p;int lead=-1;V li; while(!h.empty()){int k=h.top();h.pop();inh[k]=0;V z=w[k];w[k]=V();if(!z)continue;if(has[k]>=0){Piv&q=piv[has[k]];p.ops.push_back({has[k],z});for(auto&x:q.rest)put(x.first,mul(z,x.second));}else if(lead<0){lead=k;p.iv=inv(z);li=neg(p.iv);}else p.rest.push_back({k,mul(z,li)});}
  if(lead>=0){p.seed=seed;p.ij=ij;p.rest.shrink_to_fit();p.ops.shrink_to_fit();Z.ops+=p.ops.size();Z.fill+=p.rest.size();has[lead]=piv.size();piv.push_back(move(p));}};
 if(replay)for(auto&y:onlyat(sf)){unkey(y.first,e);v.clear();if(y.second>=100)symeq(e,y.second-100,v,0);else eqn(fm,e,y.second/5,y.second%5,v,0,on);for(auto&x:v)put(id[x.first],x.second);process(y.first,y.second);}
 else if(eqord){struct Q{u top;int len;u seed;int ij;};vector<Q> qs;qs.reserve(seeds.size()*(L*(L+1)+min(8,ns)));for(u q:seeds){unkey(q&KM,e);for(int g=0;g<ns+L*(L+1);g++){v.clear();if(g<ns)symeq(e,g,v,0);else eqn(fm,e,(g-ns)/(L+1),(g-ns)%(L+1),v,0,on);merge(v);if(v.empty())continue;qs.push_back({v.back().first,(int)v.size(),q&KM,g<ns?100+g:5*((g-ns)/(L+1))+(g-ns)%(L+1)});}}
   sort(qs.begin(),qs.end(),[](const Q&a,const Q&b){return a.top!=b.top?a.top<b.top:a.len!=b.len?a.len<b.len:a.seed!=b.seed?a.seed<b.seed:a.ij<b.ij;});
   for(auto&y:qs){unkey(y.seed,e);v.clear();if(y.ij>=100)symeq(e,y.ij-100,v,0);else eqn(fm,e,y.ij/5,y.ij%5,v,0,on);for(auto&x:v)put(id[x.first],x.second);process(y.seed,y.ij);}}
 else for(u q:seeds){unkey(q&KM,e);for(int g=0;g<ns;g++){v.clear();symeq(e,g,v,0);for(auto&x:v)put(id[x.first],x.second);process(q&KM,100+g);}
  for(int i=0;i<L;i++)for(int j=0;j<=L;j++){v.clear();eqn(fm,e,i,j,v,0,on);for(auto&x:v)put(id[x.first],x.second);process(q&KM,5*i+j);}}
 Z.rank=piv.size(); vector<V> W(piv.size()); vector<int> un(piv.size(),0);
 for(auto&td:dems){Per&z=Z.p[td.first]; for(auto&x:td.second)if(x.second){unkey(x.first,e);put(id[rk(e)],x.second);} long hq=-1;
 while(!h.empty()){int k=h.top();h.pop();inh[k]=0;V q=w[k];w[k]=V();if(!q)continue;if(has[k]>=0){hq=max(hq,(long)has[k]);W[has[k]]=add(W[has[k]],q);for(auto&x:piv[has[k]].rest)put(x.first,mul(q,x.second));}else z.ms.push_back({lab[k]&KM,q});}
 for(long q=hq;q>=0;q--)if(W[q]){un[q]=1;V c=mul(W[q],piv[q].iv);W[q]=V();z.y.push_back({piv[q].seed,piv[q].ij,c});for(auto&x:piv[q].ops)W[x.first]=add(W[x.first],neg(mul(c,x.second)));}
 vector<pair<u,V>> sb; for(auto&y:z.y){unkey(y.seed,e);v.clear();sb.clear();if(y.ij>=100)symeq(e,y.ij-100,v,&sb);else eqn(fm,e,y.ij/5,y.ij%5,v,&sb,on);merge(v);merge(sb);z.ent+=v.size();for(auto&x:sb){unkey(x.first,e);if(!secs.count(fa<<12|mask(e)))continue;z.ent++;acc(z.sub,x.first,neg(mul(y.c,x.second)));}}}
 {vector<pair<u,V>> sb;for(size_t q=0;q<piv.size();q++)if(un[q]){Z.un++;Z.ul.push_back({piv[q].seed,piv[q].ij,V()});unkey(piv[q].seed,e);v.clear();sb.clear();int ij=piv[q].ij;if(ij>=100)symeq(e,ij-100,v,&sb);else eqn(fm,e,ij/5,ij%5,v,&sb,on);merge(v);merge(sb);Z.uent+=v.size();for(auto&x:sb){unkey(x.first,e);if(secs.count(fa<<12|mask(e)))Z.uent++;}}}
 Z.sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); return Z;}
Res solve(int sf,const MVec&dems){
 auto& expected=candidates.at(sf);

 for(int i=0;;i++){
   int a=i==0?xr:i==1?0:1,b=i==0?xs:i==1?0:1,c=i==0?xt:i==1?0:1;
   Res r=solve0(sf,dems,a,b,c);
   map<u,int> missing,all;
   for(auto &pair:r.p)for(auto &p:pair.second.ms){
     all[p.first]++;
     if(!expected.count(p.first))missing[p.first]++;
   }
   if(tell||missing.size())fprintf(stderr,"Status %d %d R %d S %d Q %d demands %ld used %ld all %zu missing %zu exp %zu time %.3f\n",sf,i,r.R,r.S,r.Q,r.dem,r.un,all.size(),missing.size(),expected.size(),r.sec);
   if(!missing.size()||replay||i>=tune)return r;
 }
}

// dependent relations of one sector: NC random combinations; only labels of lower sectors survive. Also the list of the dependent relations.
static int DR=1,DS=1,DQ=2,NC=3,SINGLE=0; static map<int,vector<vector<pair<u,int>>>> closure;
void depend(int sf,vector<Vec>&out,long&ndep,long&npiv,vector<pair<u,int>>&lst){ int s=sf&4095,fa=sf>>12;curfa=fa;const Fam&fm=F[fa];vector<int> on,off;for(int a=0;a<N;a++)((a<n0&&(s>>a&1))?on:off).push_back(a);const Sec&sc=secs.at(sf);int ns=(int)sc.T.size()-1;signed char e[16];memset(e,0,16);
 vector<u> seeds;{vector<vector<vector<signed char>>> P(DR+1),W(DS+1);auto rec=[&](auto&&self,vector<signed char>&e,const vector<int>&X,size_t i,int left,int sg,vector<vector<signed char>>&out)->void{if(X.empty()){if(!left)out.push_back(e);return;}if(i+1==X.size()){auto g=e;g[X[i]]+=sg*left;out.push_back(g);return;}for(int k=0;k<=left;k++){auto g=e;g[X[i]]+=sg*k;self(self,g,X,i+1,left-k,sg,out);}};
  vector<signed char> e0(16,0),z(16,0);for(int a:on)e0[a]=1;for(int r=0;r<=DR;r++)rec(rec,e0,on,0,r,1,P[r]);for(int n=0;n<=DS;n++)rec(rec,z,off,0,n,-1,W[n]);for(int r=0;r<=DR;r++)for(int n=0;n<=DS&&r+n<=DQ;n++)for(auto&a:P[r])for(auto&b:W[n]){signed char g[16];for(int m=0;m<16;m++)g[m]=a[m]+b[m];seeds.push_back(rk(g));}sort(seeds.begin(),seeds.end());}
 const u KM=(1ULL<<56)-1;vector<pair<u,V>> v,sb;auto symeq=[&](const signed char*e,int g){Vec w;image(sc.T[g+1],e,neg(ONE),w);acc(w,key(e),ONE);signed char h[16];memset(h,0,16);for(auto&x:w)if(x.second){unkey(x.first,h);bool in=true;for(int a:on)if(h[a]<=0){in=false;break;}if(in)v.push_back({rk(h),x.second});else sb.push_back(x);}};
 map<u,int> has;struct Pv{vector<pair<u,V>> rest;vector<pair<int,V>> ops;V iv;u seed;int ij;};vector<Pv> piv;vector<Pv> dp;
 auto gen=[&](u q,int ij){v.clear();sb.clear();unkey(q,e);if(ij>=100)symeq(e,ij-100);else eqn(fm,e,ij/5,ij%5,v,&sb,on);merge(v);};
 for(u qq:seeds){u q=qq&KM;for(int g=0;g<ns+L*(L+1);g++){int ij=g<ns?100+g:5*((g-ns)/(L+1))+(g-ns)%(L+1);gen(q,ij);merge(sb);if(v.empty()&&sb.empty())continue;map<u,V> w;for(auto&x:v)w[x.first]=x.second;Pv p;p.seed=q;p.ij=ij;u lead=0;V li;while(!w.empty()){auto it=prev(w.end());u k=it->first;V z=it->second;w.erase(it);if(!z)continue;auto h=has.find(k);if(h!=has.end()){auto&P=piv[h->second];p.ops.push_back({h->second,z});for(auto&x:P.rest){V&y=w[x.first];y=add(y,mul(z,x.second));}}else if(!lead){lead=k;p.iv=inv(z);li=neg(p.iv);}else p.rest.push_back({k,mul(z,li)});}
   if(lead){has[lead]=piv.size();piv.push_back(move(p));}else dp.push_back(move(p));}}
 ndep=dp.size();npiv=piv.size();for(auto&x:dp)lst.push_back({x.seed,x.ij});if(dp.empty())return;u rs=88172645463325252ULL^((u)sf*2654435761ULL);auto rnd=[&](){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;V z=num((__int128)(rs>>4));return z;};
 if(SINGLE){int z0=0;for(auto&x:dp){Vec o;vector<V> W(piv.size());vector<pair<u,int>> cl;auto sub=[&](u q,int ij,const V&y){gen(q,ij);for(auto&t:sb){unkey(t.first,e);if(secs.count(fa<<12|mask(e)))acc(o,t.first,mul(y,t.second));}};
   sub(x.seed,x.ij,ONE);cl.push_back({x.seed,x.ij});for(auto&z:x.ops)W[z.first]=add(W[z.first],neg(z.second));
   for(long q=(long)piv.size()-1;q>=0;q--)if(W[q]){V cc=mul(W[q],piv[q].iv);sub(piv[q].seed,piv[q].ij,cc);cl.push_back({piv[q].seed,piv[q].ij});for(auto&t:piv[q].ops)W[t.first]=add(W[t.first],neg(mul(cc,t.second)));}
   long nz=0;for(auto&t:o)nz+=(bool)t.second;if(nz){z0++;reverse(cl.begin(),cl.end());out.push_back(move(o));closure[sf].push_back(cl);}if(z0>=NC)break;}return;}
 for(int c=0;c<NC;c++){Vec o;vector<V> W(piv.size());auto sub=[&](u q,int ij,const V&y){gen(q,ij);for(auto&x:sb){unkey(x.first,e);if(secs.count(fa<<12|mask(e)))acc(o,x.first,mul(y,x.second));}};
  for(auto&x:dp){V r=rnd();sub(x.seed,x.ij,r);for(auto&z:x.ops)W[z.first]=add(W[z.first],neg(mul(r,z.second)));}
  for(long q=(long)piv.size()-1;q>=0;q--)if(W[q]){V cc=mul(W[q],piv[q].iv);/* row_q normalised: lead + .. : row = lead/iv */cc=W[q];cc=mul(cc,piv[q].iv);sub(piv[q].seed,piv[q].ij,cc);for(auto&x:piv[q].ops)W[x.first]=add(W[x.first],neg(mul(cc,x.second)));}
  out.push_back(move(o));}
}
int main(int c,char**v){
 if(getenv("TUNE"))tune=atoi(getenv("TUNE"));
 if(getenv("STOPAT"))stopat=atoi(getenv("STOPAT"));
 if(getenv("TELL"))tell=atoi(getenv("TELL"));
 FILE* cf=fopen("allowed.txt","r");int sf,n;u keyx;
 while(fscanf(cf,"%d %d",&sf,&n)==2){auto& target=candidates[sf]; for(int a=0;a<n;a++){if(fscanf(cf,"%llx",&keyx)!=1)abort(); target[keyx]=1;}}
 fclose(cf); if(getenv("SMIN"))smin=atoi(getenv("SMIN")); {FILE*g=fopen(getenv("PTS"),"r");char a[64],b[64];long c;vector<array<string,2>> q;for(int k=0;k<K;k++){if(fscanf(g,"%ld %63s %63s",&c,a,b)!=3)return 1;PC[k]=c;MM[k]=(1ULL<<61)-c;q.push_back({a,b});}fclose(g);for(int k=0;k<K;k++){dd.a[k]=rat(q[k][0].c_str()).a[k];M2.a[k]=rat(q[k][1].c_str()).a[k];}ONE=num(1);} FILE*f=fopen(v[1],"r"); char s[256]; if(fscanf(f,"%d %d %d %d",&NF,&L,&N,&n0)!=4)return 1; int nt=atoi(v[3]);  sscanf(v[6],"%d,%d,%d,%d,%d,%d,%d,%d",&xr,&xs,&xt,&usesym,&wr,&wn,&sec2,&eqord); F.resize(NF);
 for(auto&fm:F){auto&D=fm.D;auto&B=fm.B;auto&G=fm.G; D.assign(N,vector<V>(N+1)); for(auto&r:D)for(int k=0;k<N;k++){if(fscanf(f,"%255s",s)!=1)return 1;r[k]=rat(s);} for(int a=0;a<n0;a++){if(fscanf(f,"%255s",s)!=1)return 1;char*q=strchr(s,':');*q=0;D[a][N]=add(s[0]=='M'?M2:rat(s),neg(num(atol(q+1))));}
 vector<vector<V>> A(N,vector<V>(2*N)); for(int a=0;a<N;a++){for(int i=0;i<N;i++)A[a][i]=D[a][i];A[a][N+a]=ONE;}
 for(int i=0;i<N;i++){int p=i;while(p<N&&!A[p][i])p++;if(p==N){puts("singular");return 1;}swap(A[p],A[i]);V q=inv(A[i][i]);for(auto&x:A[i])x=mul(x,q);for(int r=0;r<N;r++)if(r!=i&&A[r][i]){V g=neg(A[r][i]);for(int j=0;j<2*N;j++)A[r][j]=add(A[r][j],mul(g,A[i][j]));}}
 B.assign(N,vector<V>(N+1)); for(int i=0;i<N;i++)for(int a=0;a<N;a++){B[i][a]=A[i][N+a];B[i][N]=add(B[i][N],neg(mul(A[i][N+a],D[a][N])));}
 G.assign(N,vector<vector<Lin>>(L,vector<Lin>(L+1)));
 for(int a=0;a<N;a++)for(int i=0;i<L;i++)for(int j=0;j<=L;j++){vector<V> x(N+1);auto ai=[&](int p,int q,V co){if(p==L&&q==L){x[N]=add(x[N],neg(co));return;}int k=idx(p,q);for(int m=0;m<=N;m++)x[m]=add(x[m],mul(co,B[k][m]));};
  for(int p=0;p<L;p++)for(int q=p;q<=L;q++){V co=D[a][idx(p,q)];if(!co)continue;if(p==i)ai(q,j,co);if(q==i)ai(p,j,co);} for(int m=0;m<=N;m++)if(x[m])G[a][i][j].push_back({m,x[m]});}}
 int f1,f0,s1,s0,k; while(fscanf(f,"%d %d %d %d %d",&f1,&s1,&f0,&s0,&k)==5){Sec&S=secs[f1<<12|s1];S.rep=f0<<12|s0;auto&D=F[f1].D;auto&B=F[f0].B;for(int g=0;g<=k;g++){vector<vector<V>> X(L,vector<V>(L+1));for(int i=0;i<L;i++)for(int j=0;j<L;j++){if(fscanf(f,"%255s",s)!=1)return 1;X[i][j]=rat(s);}for(int i=0;i<L;i++){if(fscanf(f,"%255s",s)!=1)return 1;X[i][L]=rat(s);}
   vector<vector<V>> T(N,vector<V>(N+1)); for(int a=0;a<N;a++){T[a][N]=D[a][N];auto ai=[&](int p,int q,V co){if(!co)return;if(p==L&&q==L){T[a][N]=add(T[a][N],neg(co));return;}int k=idx(p,q);for(int m=0;m<=N;m++)T[a][m]=add(T[a][m],mul(co,B[k][m]));};
    for(int p=0;p<L;p++)for(int q=p;q<=L;q++){V co=D[a][idx(p,q)];if(!co)continue;for(int x=0;x<=L;x++){if(q==L)ai(x,L,mul(co,X[p][x]));else for(int y=0;y<=L;y++)ai(x,y,mul(co,mul(X[p][x],X[q][y])));}}}
   S.T.push_back(T);}} fclose(f);
 if(c>8){replay=true;samp=atoi(v[9]);char*q=strtok(v[10],",");while(q){seltg[atoi(q)]=1;q=strtok(0,",");}f=fopen(v[8],"r");static char ln[1<<20];while(fgets(ln,sizeof ln,f))if(ln[0]=='U'){int a,b;u q;sscanf(ln+1,"%d %llx %d",&a,&q,&b);only[a].push_back({q,b});}fclose(f);}
 if(getenv("PREFER")){FILE*g=fopen(getenv("PREFER"),"r");int fa,x;signed char e[16];while(fscanf(g,"%d",&fa)==1){for(int a=0;a<N;a++){if(fscanf(g,"%d",&x)!=1)return 1;e[a]=x;}if(fscanf(g,"%d",&x)!=1)return 1;PREF[fa][key(e)]=x;}fclose(g);}
 map<int,MVec> dem; map<int,array<long,4>> tot; f=fopen(v[7],"r"); {int x,tn,fa;signed char e[16];memset(e,0,16);while(fscanf(f,"%d %d",&tn,&fa)==2){for(int a=0;a<N;a++){if(fscanf(f,"%d",&x)!=1)return 1;e[a]=x;}if(fscanf(f,"%d",&k)!=1)return 1;V z;for(int i=0;i<k;i++){int a,b;if(fscanf(f,"%d %d %255s",&a,&b,s)!=3)return 1;z=add(z,mul(rat(s),mul(pw(dd,a),pw(M2,b))));}int sf=fa<<12|mask(e);tot[tn];if(z&&secs.count(sf))acc(dem[sf][tn],key(e),z);}} fclose(f);
 if(getenv("DEP")){sscanf(getenv("DEP"),"%d,%d,%d,%d",&DR,&DS,&DQ,&NC);int lo=getenv("LO")?atoi(getenv("LO")):4,hi=getenv("HI")?atoi(getenv("HI")):n0;vector<int> todo;SINGLE=getenv("SINGLE")?1:0;set<int> pick;if(SINGLE){char*q=strdup(getenv("SINGLE"));for(char*t=strtok(q,",");t;t=strtok(0,","))pick.insert(atoi(t));}for(auto&x:secs)closure[x.first];for(auto&x:secs)if(x.second.rep==x.first&&(!SINGLE||pick.count(x.first))){int t=__builtin_popcount(x.first&4095);if(t>=lo&&t<=hi)todo.push_back(x.first);}FILE*o=fopen(v[2],"w");FILE*ol=fopen((string(v[2])+".list").c_str(),"w");atomic<size_t> nx(0);mutex mu;vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=todo.size())return;vector<Vec> r;long nd=0,np=0;vector<pair<u,int>> ls;depend(todo[i],r,nd,np,ls);lock_guard<mutex> g(mu);printf("sector %d lines %d pivots %ld dependent %ld\n",todo[i],__builtin_popcount(todo[i]&4095),np,nd);if(SINGLE)for(size_t c=0;c<closure[todo[i]].size();c++)for(auto&x:closure[todo[i]][c])fprintf(ol,"%zu %d %llx %d\n",SBASE+c,todo[i],x.first,x.second);for(size_t c=0;c<r.size();c++)for(auto&x:r[c])if(x.second){signed char e[16];memset(e,0,16);unkey(x.first,e);fprintf(o,"%zu %d",SINGLE?SBASE+c:1000+(size_t)todo[i]*10+c,todo[i]>>12);for(int a=0;a<N;a++)fprintf(o," %d",e[a]);fprintf(o," 1 0 0 %llu\n",x.second.a[0]);}}});for(auto&x:th)x.join();return 0;}
 FILE*o=fopen(v[2],"w"); long U=0,UE=0; double Tt=0; mutex mu; auto pc=[](int x){return __builtin_popcount(x&4095);};
 for(int t=n0;t>=stopat;t--){ vector<int> on;for(auto&x:dem)if(pc(x.first)==t)on.push_back(x.first); long mv=0;
  for(int s1:on)if(secs[s1].rep!=s1){MVec d0;d0.swap(dem[s1]);int fr=secs[s1].rep>>12<<12;signed char e[16];memset(e,0,16);for(auto&td:d0){Vec im;for(auto&x:td.second)if(x.second){unkey(x.first,e);mv++;tot[td.first][3]++;image(secs[s1].T[0],e,x.second,im);}for(auto&x:im)if(x.second){unkey(x.first,e);if(secs.count(fr|mask(e)))acc(dem[fr|mask(e)][td.first],x.first,x.second);}}}
  vector<int> todo;map<int,long> sz;for(auto&x:dem)if(pc(x.first)==t&&secs[x.first].rep==x.first){long nz=0;for(auto&td:x.second)for(auto&y:td.second)nz+=(bool)y.second;if(nz){todo.push_back(x.first);sz[x.first]=nz;}}
  sort(todo.begin(),todo.end(),[&](int a,int b){return sz[a]>sz[b];}); atomic<size_t> nx(0); vector<thread> th; double lt=0; vector<tuple<int,int,Vec>> subs; map<int,int> rmx; long lu=0,le=0;
  auto work=[&](){for(;;){size_t i=nx++;if(i>=todo.size())return;int s1=todo[i];Res r=solve(s1,dem.at(s1));lock_guard<mutex> g(mu);lt+=r.sec;rmx[r.R]++;U+=r.un;UE+=r.uent;lu+=r.un;le+=r.uent;
    fprintf(o,"S %d t %d targets %zu demand %ld R %d S %d Q %d labels %ld eq %ld rank %ld union %ld entries %ld sec %.1f\n",s1,t,r.p.size(),r.dem,r.R,r.S,r.Q,r.nlab,r.neq,r.rank,r.un,r.uent,r.sec);
    for(auto&pp:r.p){auto&q=tot[pp.first];q[0]+=pp.second.y.size();if(replay&&seltg.count(pp.first))for(auto&y:pp.second.y)if((y.seed*11400714819323198485ULL>>40^(u)y.ij*7919)%samp==0){fprintf(o,"Y %d %d %llx %d",pp.first,s1,y.seed,y.ij);for(int k=0;k<K;k++)fprintf(o," %llu",y.c.a[k]);fputc(10,o);}q[1]+=pp.second.ent;for(auto&x:pp.second.ms){q[2]++;fprintf(o,"M %d %d %llx",pp.first,s1,x.first);for(int k=0;k<K;k++)fprintf(o," %llu",x.second.a[k]);fputc(10,o);}subs.push_back({s1>>12<<12,pp.first,move(pp.second.sub)});}if(!replay)for(auto&y:r.ul)fprintf(o,"U %d %llx %d\n",s1,y.seed,y.ij);fflush(o);dem.at(s1).clear();}};
  for(int i=0;i<(t<=5?min(nt,2):nt);i++)th.emplace_back(work);for(auto&x:th)x.join(); for(auto&x:subs)for(auto&y:get<2>(x))if(y.second){signed char e[16];memset(e,0,16);unkey(y.first,e);acc(dem[get<0>(x)|mask(e)][get<1>(x)],y.first,y.second);}
  Tt+=lt; printf("lines %d sectors %zu moved %ld used by some target %ld entries %ld cpu %.0f ; dots",t,todo.size(),mv,lu,le,lt);for(auto&x:rmx)printf(" %d:%d",x.first,x.second);puts("");fflush(stdout);}
 long a0=0,a1=0,a2=0;for(auto&x:tot){fprintf(o,"T %d relations %ld entries %ld masters %ld moved %ld\n",x.first,x.second[0],x.second[1],x.second[2],x.second[3]);a0+=x.second[0];a1+=x.second[1];a2+=x.second[2];}
 printf("TOTAL targets %zu: relations summed over the targets %ld, entries %ld, masters %ld ; union %ld relations, %ld entries ; cpu %.0f\n",tot.size(),a0,a1,a2,U,UE,Tt);}
