// tr.cpp: traces of open words in d dimensions as labels of a host. usage: tr hosts.map jobs out threads [DIM4=1 in the environment: spin algebra in 4 dimensions]
// job line: id kind word probe l r family perm   kind P: 2(Y-(d-1)^2 T) = 16(d-1)(d-2) Pauli ; C: T = 8 charge ; S: tr((1+p)Sigma) = 4 Sigma.
//   word e.g. ABAB, probe = gap 0.. (after letter number probe), -1 for S; l, r: extra propagators left and right of the probe (S: l only), all distributions summed
//   perm: digits, photon letter i is the photon perm[i] of the host. Lines of the host: K_E^2+1 with K_E = p + sum of active photons; photons k_E^2. p_E^2=-1. Factor 1/k^2 per photon, measure d^dk/(i pi^(d/2)).
// out: "id e1..eN n c0 c1 .. c(n-1)" : coefficient sum c_i d^i / SC, SC = 2^12
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <unordered_map>
#include <map>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 U; typedef __int128 I;
const int ND=9; static bool D4=false; struct Pd{I c[ND];Pd(){memset(c,0,sizeof c);}bool z()const{for(int i=0;i<ND;i++)if(c[i])return false;return true;}
 Pd&operator+=(const Pd&o){for(int i=0;i<ND;i++)c[i]+=o.c[i];return *this;} Pd scl(I x)const{Pd r;for(int i=0;i<ND;i++)r.c[i]=c[i]*x;return r;}
 Pd timesd()const{Pd r;if(D4){for(int i=0;i<ND;i++)r.c[i]=4*c[i];return r;}if(c[ND-1]){fprintf(stderr,"degree\n");exit(1);}for(int i=1;i<ND;i++)r.c[i]=c[i-1];return r;} Pd realD()const{Pd r;if(c[ND-1]){fprintf(stderr,"degree\n");exit(1);}for(int i=1;i<ND;i++)r.c[i]=c[i-1];return r;}};
struct K{U s;u m;bool operator==(const K&o)const{return s==o.s&&m==o.m;}}; struct HK{size_t operator()(const K&k)const{u x=(u)k.s*0x9E3779B97F4A7C15ULL^(u)(k.s>>64)*0xC2B2AE3D27D4EB4FULL^k.m*0x165667B19E3779F9ULL;return x^x>>29;}};
typedef unordered_map<K,Pd,HK> M; typedef unsigned char ch; // letters 1..7 index gammas, 8 = p, 9.. = momenta
struct Str{ch a[25];int n;}; static U enc(const Str&s){U r=1;for(int i=0;i<s.n;i++)r=r<<5|s.a[i];return r;} static Str dec(U x){Str s;s.n=0;ch t[26];while(x>1){t[s.n++]=(ch)(x&31);x>>=5;}for(int i=0;i<s.n;i++)s.a[i]=t[s.n-1-i];return s;}
static int pid[32][32]; static int pa[64],pb[64]; static int npid=0; // pair numbers 1..
static u ins(u m,int p){int f[12],n=0;while(m){f[n++]=m&63;m>>=6;}f[n++]=p;if(n>10){fprintf(stderr,"mono\n");exit(1);}sort(f,f+n);u r=0;for(int i=n-1;i>=0;i--)r=r<<6|f[i];return r;}
// simplify equal neighbours (cyclic) , p p = 1
static void norm(Str&s,u&m){bool ch_=true;while(ch_&&s.n>1){ch_=false;for(int i=0;i<s.n;i++){int j=(i+1)%s.n;if(i!=j&&s.a[i]==s.a[j]&&s.a[i]>=8){ch x=s.a[i];if(x>8)m=ins(m,pid[x][x]);Str t;t.n=0;for(int k=0;k<s.n;k++)if(k!=i&&k!=j)t.a[t.n++]=s.a[k];s=t;ch_=true;break;}}}}
static void canon(Str&s){Str b=s;for(int r=0;r<2;r++){for(int i=0;i<s.n;i++){Str t;t.n=s.n;for(int k=0;k<s.n;k++)t.a[k]=r?s.a[(i+s.n-k)%s.n]:s.a[(i+k)%s.n];if(memcmp(t.a,b.a,s.n)<0)b=t;}}s=b;}
static void put(M&o,Str s,u m,const Pd&c){norm(s,m);canon(s);Pd&z=o[K{enc(s),m}];z+=c;}
static void contract(M&in,int x){M o;o.reserve(in.size()*2);for(auto&kv:in){if(kv.second.z())continue;Str s=dec(kv.first.s);u m=kv.first.m;int i=-1,j=-1;for(int k=0;k<s.n;k++)if(s.a[k]==x){if(i<0)i=k;else j=k;}if(j<0){fprintf(stderr,"index\n");exit(1);}
  int in1=j-i-1,in2=s.n-2-in1;Str a,b;a.n=b.n=0;if(in1<=in2){for(int k=i+1;k<j;k++)a.a[a.n++]=s.a[k];for(int k=1;k<=in2;k++)b.a[b.n++]=s.a[(j+k)%s.n];}else{for(int k=1;k<=in2;k++)a.a[a.n++]=s.a[(j+k)%s.n];for(int k=i+1;k<j;k++)b.a[b.n++]=s.a[k];}
  // gamma a1..an gamma = sum (-1)^(k-1) 2 (without ak) ak + (-1)^n d a1..an
  auto emit=[&](const Str&q,const Pd&c){Str t;t.n=0;for(int k=0;k<q.n;k++)t.a[t.n++]=q.a[k];for(int k=0;k<b.n;k++)t.a[t.n++]=b.a[k];put(o,t,m,c);};
  int n=a.n;for(int k=0;k<n;k++){Str q;q.n=0;for(int l=0;l<n;l++)if(l!=k)q.a[q.n++]=a.a[l];q.a[q.n++]=a.a[k];emit(q,kv.second.scl(k%2?-2:2));}
  Pd e=kv.second.timesd();emit(a,n%2?e.scl(-1):e);}
 in.swap(o);}
static void trace(M&in,unordered_map<u,Pd>&out){vector<M> lv(26);for(auto&kv:in)if(!kv.second.z()){Str s=dec(kv.first.s);if(s.n%2==0)lv[s.n][kv.first]+=kv.second;}
 for(int n=24;n>=2;n-=2){for(auto&kv:lv[n]){if(kv.second.z())continue;Str s=dec(kv.first.s);
   // start at the letter that occurs most often nearby: take position 0
   for(int k=1;k<n;k++){Str t;t.n=0;for(int l=1;l<n;l++)if(l!=k)t.a[t.n++]=s.a[l];int x=s.a[0],y=s.a[k];u m=kv.first.m;if(!(x==8&&y==8))m=ins(m,pid[x][y]);norm(t,m);canon(t);lv[t.n][K{enc(t),m}]+=(k%2?kv.second:kv.second.scl(-1));}}lv[n].clear();}
 for(auto&kv:lv[0])if(!kv.second.z())out[kv.first.m]+=kv.second.scl(4);}
int L,N,n0,NF; struct Fam{vector<vector<double>> dummy;vector<vector<long>> D;vector<long> cst;vector<vector<long>> B2;vector<long> Bc2;/* invariants = (B2.D + Bc2)/2 */}; vector<Fam> F; static int idx(int a,int b){if(a>b)swap(a,b);if(b==L)return L*(L+1)/2+a;int k=0;for(int i=0;i<a;i++)k+=L-i;return k+b-a;}
struct Job{int id;char kind;string w;int probe,l,r,fam;string perm;};
struct Out{map<vector<signed char>,Pd> t;};
static mutex mu;
void run(const Job&J,Out&O){int n=J.w.size()/2;vector<int> act(2*n-1);{int v=0;for(int i=0;i<2*n-1;i++){v^=1<<(J.w[i]-'A');act[i]=v;if(!v){fprintf(stderr,"word\n");exit(1);}}}
 vector<int> mom;for(int a:act)if(find(mom.begin(),mom.end(),a)==mom.end())mom.push_back(a);auto let=[&](int a){return 9+(int)(find(mom.begin(),mom.end(),a)-mom.begin());};
 vector<int> slot;int nl=0;if(J.probe>=0){for(int i=0;i<=J.probe;i++)slot.push_back(act[i]);nl=slot.size();for(int i=J.probe;i<2*n-1;i++)slot.push_back(act[i]);}else{slot=act;nl=slot.size();}int ns=slot.size();
 // vertex gammas: before slot 0 letter w[0]; after slot i ...
 map<vector<int>,unordered_map<u,Pd>> res; // multiplicity per slot group -> denominators
 vector<int> dot(ns,0);
 auto body=[&](const vector<int>&dt){ // one placement
  vector<int> cp;for(int i=0;i<ns;i++)for(int k=0;k<=dt[i];k++)cp.push_back(i);int nc=cp.size();
  auto line=[&](int cut,vector<vector<int>>&toks){ // tokens: positive letter, or -letter for (K+1); cut: copy whose S is replaced by S gamma_a S (letter 6)
   toks.clear();vector<int> t;auto vert=[&](int i){return 1+(J.w[i]-'A');};int wi=0;t.push_back(vert(wi++));for(int c=0;c<nc;c++){int i=cp[c],k=-let(slot[i]);t.push_back(k);if(c==cut){t.push_back(6);t.push_back(k);}if(c+1==nc||cp[c+1]!=i){if(J.probe>=0&&i==nl-1)t.push_back(5);else t.push_back(vert(wi++));}}toks.push_back(t);};
  M all;auto addtr=[&](const vector<int>&pre,const vector<int>&tk,Pd c){ // expand (K+1) and (p+1) factors: pre uses -8 for 1+p
   vector<int> s=pre;s.insert(s.end(),tk.begin(),tk.end());struct St{Str s;u m;};unordered_map<K,I,HK> cur;cur[K{1,0}]=1;for(int x:s){unordered_map<K,I,HK> nx;for(auto&kv:cur){auto app=[&](int l){Str q=dec(kv.first.s);u m=kv.first.m;if(l>=8&&q.n&&q.a[q.n-1]==l){q.n--;if(l>8)m=ins(m,pid[l][l]);}else{if(q.n>=24){fprintf(stderr,"long\n");exit(1);}q.a[q.n++]=l;}nx[K{enc(q),m}]+=kv.second;};if(x<0){nx[kv.first]+=kv.second;app(-x);}else app(x);}cur.swap(nx);}
   for(auto&kv:cur)if(kv.second){Str q=dec(kv.first.s);if(q.n%2==0)put(all,q,kv.first.m,c.scl(kv.second));}};
  Pd one;one.c[0]=1;vector<vector<int>> tk;line(-1,tk);auto&V=tk[0];
  map<int,int> mult;auto finish=[&](M&x,vector<int> idxs,vector<int> dm){ // contraction: order by growth
   while(!idxs.empty()){int bi=0;double bc=1e300;for(size_t q=0;q<idxs.size();q++){double c=0;int cnt=0;for(auto&kv:x){if(++cnt>200)break;Str s=dec(kv.first.s);int i=-1,j=-1;for(int k=0;k<s.n;k++)if(s.a[k]==idxs[q]){if(i<0)i=k;else j=k;}int e=min(j-i-1,s.n-2-(j-i-1));c+=e+1;}if(c<bc){bc=c;bi=q;}}contract(x,idxs[bi]);idxs.erase(idxs.begin()+bi);}
   unordered_map<u,Pd> o;trace(x,o);sort(dm.begin(),dm.end());auto&R=res[dm];for(auto&kv:o)R[kv.first]+=kv.second;x.clear();};
  vector<int> dm0;for(int c=0;c<nc;c++)dm0.push_back(slot[cp[c]]);vector<int> ph;for(int i=0;i<n;i++)ph.push_back(1+i);I sg=(nc%2)?-1:1; // S = -(K+1)/D
  if(J.kind=='S'){addtr({-8},V,one.scl(sg));finish(all,ph,dm0);return;}
  if(J.kind=='C'){addtr({-8,5,-8},V,one.scl(sg));auto id=ph;id.push_back(5);finish(all,id,dm0);return;}
  // -2(d-1)^2 T : d here is the dimension of the integration (angular average), not of the spin algebra
  {Pd c1=one.realD().realD();c1+=one.realD().scl(-2);c1+=one;auto id=ph;id.push_back(5);
   if(D4){/* polynomial in the true d stays separate from contraction factors, which are numbers */}
   addtr({-8,5,-8},V,c1.scl(-2*sg));
   // -(H B g^a - g^a B H) V, a spatial = full - p p ; B = g5 a - a g5 (g5 = probe index). full a sum: contraction of adjacent letters done by the general routine
   auto add4=[&](Pd c,int a){ // a=6 full contraction, a=8: p
    addtr({-8,5,a,a},V,c.scl(-1));addtr({-8,a,5,a},V,c);addtr({a,5,a,-8},V,c);addtr({a,a,5,-8},V,c.scl(-1));};
   // full: letters a,a must be contracted: use direct identities a a = d, a g a = (2-d) g
   {Pd c=one.scl(-sg);/* gamma^a gamma^a (both upper, spatial) = -(full - p p) */Pd d1=c.timesd();addtr({-8,5},V,d1.scl(-1));Pd e=c.scl(2);e+=d1.scl(-1);addtr({-8,5},V,e);addtr({5,-8},V,e);addtr({5,-8},V,d1.scl(-1));}
   add4(one.scl(sg),8);
   finish(all,id,dm0);}
  // 2 tr[H B H W_a]: W copy c: -(s/2) S g_a S, s=+1 left of the probe
  for(int c=0;c<nc;c++){int s=cp[c]<nl?1:-1;line(c,tk);auto&W=tk[0];I g=-s*(-sg); // one more S: sign flips
   addtr({-8,5,6,-8},W,one.scl(g));addtr({-8,6,5,-8},W,one.scl(-g));auto id=ph;id.push_back(5);id.push_back(6);auto dm=dm0;dm.push_back(slot[cp[c]]);finish(all,id,dm);}
 };
 // distributions of dots
 int rs=ns-nl;auto rec=[&](auto&&self,int i,int l,int r)->void{if(i==ns){if(l==0&&r==0)body(dot);return;}bool left=i<nl;int mx=left?l:r;if(i==nl-1&&left){dot[i]=l;self(self,i+1,0,r);dot[i]=0;return;}if(i==ns-1){dot[i]=mx;self(self,i+1,left?0:l,left?r:0);dot[i]=0;return;}for(int k=0;k<=mx;k++){dot[i]=k;self(self,i+1,left?l-k:l,left?r:r-k);}dot[i]=0;};(void)rs;rec(rec,0,J.l,J.r);
 // to labels of the host
 const Fam&fm=F[J.fam];vector<int> hp(n);for(int i=0;i<n;i++)hp[i]=J.perm[i]-'0';auto vecof=[&](int a){vector<int> v(L,0);for(int i=0;i<n;i++)if(a>>i&1)v[hp[i]]=1;return v;};
 auto lineof=[&](const vector<int>&v,int e){for(int a=0;a<n0;a++){bool ok=true;for(int i=0;i<L&&ok;i++){for(int j=i;j<L;j++)if(fm.D[a][idx(i,j)]!=v[i]*v[j]*(i==j?1:2))ok=false;if(fm.D[a][idx(i,L)]!=2*v[i]*e)ok=false;}if(ok)return a;}return -1;};
 vector<int> li(mom.size());for(size_t i=0;i<mom.size();i++){li[i]=lineof(vecof(mom[i]),1);if(li[i]<0){fprintf(stderr,"job %d: line missing in host\n",J.id);exit(1);}}vector<int> pl(n);for(int i=0;i<n;i++){vector<int> v(L,0);v[hp[i]]=1;pl[i]=lineof(v,0);if(pl[i]<0){fprintf(stderr,"photon missing\n");exit(1);}}
 // linear forms: 2 * (a.b) Minkowski = - 2 (a.b)_E in D's ; -(2) * 2(a.b) scaled by 2 again since invariants have denominators 2: form4 = 4 a.b... here: 2*(a.b) = -(sum inv coefficient * (B2 D + Bc2))
 vector<vector<long>> lf(64);auto form=[&](int x,int y){vector<int> vx=x==8?vector<int>(L,0):vecof(mom[x-9]),vy=y==8?vector<int>(L,0):vecof(mom[y-9]);vector<long> r(N+1,0);auto ad=[&](int k,long co){for(int b=0;b<N;b++)r[b]-=co*fm.B2[k][b];r[N]-=co*fm.Bc2[k];};for(int i=0;i<L;i++)for(int j=0;j<L;j++)if(vx[i]&&vy[j])ad(idx(i,j),1);for(int i=0;i<L;i++){if(vx[i])ad(idx(i,L),1);if(vy[i])ad(idx(i,L),1);}r[N]+=2;return r;}; // p.p=1 -> 2
 for(int x=8;x<9+(int)mom.size();x++)for(int y=x;y<9+(int)mom.size();y++)if(x!=8||y!=8)lf[pid[x][y]]=form(x,y);
 for(auto&rr:res){vector<signed char> base(N,0);for(int a:rr.first){int x=find(mom.begin(),mom.end(),a)-mom.begin();base[li[x]]++;}for(int i=0;i<n;i++)base[pl[i]]++;
  // states: remaining mono -> labels
  map<u,map<vector<signed char>,Pd>> st;for(auto&kv:rr.second)if(!kv.second.z()){int dg=0;for(u m=kv.first;m;m>>=6)dg++;if(dg>12){fprintf(stderr,"scale\n");exit(1);}st[kv.first][base]+=kv.second.scl((I)1<<(12-dg));}
  while(!st.empty()){auto it=prev(st.end());u m=it->first;auto cur=move(it->second);st.erase(it);if(!m){for(auto&x:cur)if(!x.second.z())O.t[x.first]+=(n%2)?x.second.scl(-1):x.second;break;}int p=m&63;auto&to=st[m>>6];auto&f=lf[p];for(auto&x:cur){if(x.second.z())continue;for(int b=0;b<=N;b++)if(f[b]){auto e=x.first;if(b<N)e[b]--;to[e]+=x.second.scl(f[b]);}}}}
}
int main(int c,char**v){D4=getenv("DIM4")&&atoi(getenv("DIM4"));for(int x=8;x<18;x++)for(int y=x;y<18;y++)if((x!=8||y!=8)&&npid<62){npid++;pid[x][y]=pid[y][x]=npid;pa[npid]=x;pb[npid]=y;}
 FILE*f=fopen(v[1],"r");char s[256];if(fscanf(f,"%d %d %d %d",&NF,&L,&N,&n0)!=4)return 1;F.resize(NF);for(auto&m:F){m.D.assign(N,vector<long>(N));for(auto&r:m.D)for(auto&x:r)if(fscanf(f,"%ld",&x)!=1)return 1;m.cst.assign(N,0);for(int a=0;a<n0;a++){if(fscanf(f,"%255s",s)!=1)return 1;m.cst[a]=atol(s)-atol(strchr(s,':')+1);}
  // inverse over the rationals with doubles is exact enough for these small matrices; check afterwards
  vector<vector<double>> A(N,vector<double>(2*N,0));for(int a=0;a<N;a++){for(int i=0;i<N;i++)A[a][i]=m.D[a][i];A[a][N+a]=1;}for(int i=0;i<N;i++){int p=i;for(int r=i;r<N;r++)if(abs(A[r][i])>abs(A[p][i]))p=r;swap(A[p],A[i]);double q=A[i][i];for(auto&x:A[i])x/=q;for(int r=0;r<N;r++)if(r!=i&&A[r][i]!=0){double g=A[r][i];for(int j=0;j<2*N;j++)A[r][j]-=g*A[i][j];}}
  m.B2.assign(N,vector<long>(N));m.Bc2.assign(N,0);for(int i=0;i<N;i++)for(int a=0;a<N;a++){m.B2[i][a]=lround(2*A[i][N+a]);m.Bc2[i]-=m.B2[i][a]*m.cst[a];}
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){long x=0;for(int a=0;a<N;a++)x+=m.B2[i][a]*m.D[a][j];if(x!=(i==j?2:0)){fprintf(stderr,"inverse\n");return 1;}}}fclose(f);
 vector<Job> js;f=fopen(v[2],"r");{int id,p,l,r,fa;char k[9],w[64],pe[64];while(fscanf(f,"%d %8s %63s %d %d %d %d %63s",&id,k,w,&p,&l,&r,&fa,pe)==8)js.push_back({id,k[0],w,p,l,r,fa,pe});}fclose(f);
 FILE*o=fopen(v[3],"w");atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<atoi(v[4]);t++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=js.size())return;Out O;run(js[i],O);lock_guard<mutex> g(mu);for(auto&x:O.t){int n=ND;while(n&&!x.second.c[n-1])n--;if(!n)continue;fprintf(o,"%d",js[i].id);for(int e:x.first)fprintf(o," %d",e);fprintf(o," %d",n);for(int k=0;k<n;k++){I y=x.second.c[k];if(y>(I)4e18||y<-(I)4e18){fprintf(stderr,"big\n");exit(1);}fprintf(o," %lld",(long long)y);}fputc(10,o);}fflush(o);}});for(auto&x:th)x.join();fclose(o);}
