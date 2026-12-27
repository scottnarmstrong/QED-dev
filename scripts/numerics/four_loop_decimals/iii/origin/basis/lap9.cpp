// Laporta mod p, 9 propagators, 3 loops, on-shell, one massive photon (mass^2 T).
// usage: lap3 file.in MODE extraDots extraNum eqfile   with lines "p d T" on stdin
// MODE=find : run all seeds once, write the used equations to eqfile, print masters.  MODE=run : only equations from eqfile.
// prints for each point: "TARGET lab:coef ..." and with file <in>.want (labels) one line per wanted label.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128; const int N=9; typedef array<int,N> I9;
const u64 q=32749; const int D=NWORDS*4,NW=NWORDS; 
struct U{u64 w[NW]; bool z()const{for(int i=0;i<NW;i++)if(w[i])return false;return true;}};
bool ge(const U&a,const U&b){for(int i=NW-1;i>=0;i--)if(a.w[i]!=b.w[i])return a.w[i]>b.w[i];return true;}
U plus_(const U&a,const U&b){U r;u64 c=0;for(int i=0;i<NW;i++){u128 x=(u128)a.w[i]+b.w[i]+c;r.w[i]=x;c=x>>64;}return r;}
U minus_(const U&a,const U&b){U r;u64 c=0;for(int i=0;i<NW;i++){u128 x=(u128)a.w[i]-b.w[i]-c;r.w[i]=x;c=(x>>64)?1:0;}return r;}
u64 modq(const U&a){u64 r=0;for(int i=NW-1;i>=0;i--)r=(((u128)r<<64)|a.w[i])%q;return r;}
U divq(const U&a){U s;u64 r=0;for(int i=NW-1;i>=0;i--){u128 x=((u128)r<<64)|a.w[i];s.w[i]=x/q;r=x%q;}return s;}
U small(u64 x){U r{};r.w[0]=x;return r;}
U mulq(const U&a,u64 m,u64 add=0){U r;u64 c=add;for(int i=0;i<NW;i++){u128 x=(u128)a.w[i]*m+c;r.w[i]=x;c=x>>64;}return r;}
U N0,R2,ONE,MQ[D+1]; u64 NI; 
U mont(const U&a,const U&b){u64 t[NW+2]={0};for(int i=0;i<NW;i++){u64 c=0;for(int j=0;j<NW;j++){u128 x=(u128)a.w[j]*b.w[i]+t[j]+c;t[j]=x;c=x>>64;}u128 y=(u128)t[NW]+c;t[NW]=y;t[NW+1]=y>>64;
 u64 m=t[0]*NI;u128 x=(u128)m*N0.w[0]+t[0];c=x>>64;for(int j=1;j<NW;j++){x=(u128)m*N0.w[j]+t[j]+c;t[j-1]=x;c=x>>64;}y=(u128)t[NW]+c;t[NW-1]=y;t[NW]=t[NW+1]+(u64)(y>>64);}
 U r;memcpy(r.w,t,8*NW);if(t[NW]||ge(r,N0))r=minus_(r,N0);return r;}
const u64 P=2305843009213693951ull; u64 pm(u64 a,u64 b){u128 x=(u128)a*b;u64 r=(u64)(x&P)+(u64)(x>>61);return r>=P?r-P:r;} u64 pp(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=pm(a,a))if(e&1)r=pm(r,a);return r;}
int lost=0,lostpiv=0;
struct E{U u;int v,r;u64 s;}; // unit, valuation, known digits, shadow modulo P at a generic point; zero iff the shadow is zero
E zeroE(){return {small(0),0,0,0};}
E norm(U u,int v,int r,u64 s){if(!s)return zeroE(); while(r>0){if(modq(u))return {u,v,r,s};u=divq(u);v++;r--;} lost++;return {small(0),v,0,s};}
E add(const E&a,const E&b){ if(!a.s)return b; if(!b.s)return a; if(a.v>b.v)return add(b,a); u64 s=a.s+b.s;if(s>=P)s-=P; int ab=min(a.v+a.r,b.v+b.r),k=b.v-a.v; U u=a.u; if(k<D){u=plus_(u,k?mont(b.u,MQ[k]):b.u); if(ge(u,N0))u=minus_(u,N0);} return norm(u,a.v,ab-a.v,s);}
E mul(const E&a,const E&b){ if(!a.s||!b.s)return zeroE(); return {mont(a.u,b.u),a.v+b.v,min(a.r,b.r),pm(a.s,b.s)};}
E neg(E a){if(a.s){a.s=P-a.s;if(!a.u.z())a.u=minus_(N0,a.u);}return a;}
U toM(u128 x){return mont([&]{U r{};r.w[0]=x;r.w[1]=x>>64;return r;}(),R2);}
E md(__int128 x){ if(!x)return zeroE(); bool s=x<0; u128 y=s?-x:x; int v=0; while(y%q==0){y/=q;v++;} E e{toM(y),v,D,(u64)((s?-x:x)%P)}; return s?neg(e):e;}
E pw(E a,u64 e){E r=md(1);for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
E inv(const E&a){ if(!a.r){lostpiv++;return {small(0),-a.v,0,pp(a.s,P-2)};} // Newton from the inverse modulo q
 U o=small(1);u64 x=modq(mont(a.u,o)),y=1,e=q-2,b=x;for(;e;e>>=1,b=b*b%q)if(e&1)y=y*b%q; U r=toM(y),two=toM(2);for(int k=1;k<D;k*=2){U t=mont(a.u,r);t=t.z()?two:(ge(two,t)?minus_(two,t):minus_(plus_(two,N0),t));r=mont(r,t);}return {r,-a.v,a.r,pp(a.s,P-2)};}
void setup(){N0=small(1);for(int i=0;i<D;i++)N0=mulq(N0,q); u64 x=1;for(int i=0;i<6;i++)x*=2-N0.w[0]*x; NI=-x; U r=small(1); for(int i=0;i<128*NW;i++){if(i==64*NW)ONE=r;r=plus_(r,r);if(ge(r,N0))r=minus_(r,N0);} R2=r; U p=small(1);for(int i=0;i<=D;i++){MQ[i]=i<D?mont(p,R2):small(0);if(i<D-1)p=mulq(p,q);}}
string dec(U x){string s;do{u64 r=0;for(int i=NW-1;i>=0;i--){u128 y=((u128)r<<64)|x.w[i];x.w[i]=y/10;r=y%10;}s+=char('0'+r);}while(!x.z());reverse(s.begin(),s.end());return s;}
string sh(const E&e){U x=mont(e.u,small(1)); vector<u64> dg;for(int i=0;i<e.r;i++){dg.push_back(modq(x));x=divq(x);} U y=small(0);for(int i=e.r-1;i>=0;i--)y=mulq(y,q,dg[i]);return to_string(e.v)+":"+to_string(e.r)+":"+dec(y);}
struct Term{I9 sh;int k;int c;int lab;}; vector<vector<Term>> ops; vector<int> zeros; 
struct Tg{I9 n;int e,t;__int128 c;}; vector<Tg> tg;
int idOf(const I9&n){int id=0;for(int i=0;i<N;i++)if(n[i]>0)id|=1<<i;return id;}
bool zero(const I9&n){return zeros[idOf(n)];}
u64 key(const I9&n){int t=0,id=0,r=0,s=0;for(int i=0;i<N;i++){if(n[i]>0){t++;id|=1<<i;r+=n[i]-1;}else s-=n[i];}
  u64 k=t;k=k<<9|id;k=k<<4|(r+s);k=k<<4|s; for(int i=0;i<N;i++)k=k<<4|(8-n[i]);return k;}
I9 unkey(u64 k){I9 n;for(int i=N-1;i>=0;i--){n[i]=8-(int)(k&15);k>>=4;}return n;}
typedef vector<pair<u64,E>> Row; // keys descending
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;return x;}};
unordered_map<u64,Row,H> R; 
struct Prov{int s,o;}; unordered_map<u64,Prov,H> prov; unordered_map<u64,vector<u64>,H> deps; bool track=false;
// full reduction of v (map descending)
void reduceAll(map<u64,E,greater<u64>>&v, vector<u64>*dep){ auto it=v.begin(); while(it!=v.end()){ if(!it->second.s){it=v.erase(it);continue;} auto f=R.find(it->first); if(f==R.end()){++it;continue;} if(dep)dep->push_back(it->first); E c=neg(it->second); for(auto&e:f->second){E&x=v[e.first]; x=add(x,mul(c,e.second));} it=v.erase(it);} }
int minpr=99;
int main(int ac,char**av){ setup(); string fn=av[1],mode=av[2];int XR=atoi(av[3]),XS=atoi(av[4]);string eqf=av[5];
 {ifstream f(fn);int n;f>>n;ops.resize(n);for(auto&o:ops){int m;f>>m;o.resize(m);for(auto&t:o){for(int&x:t.sh)f>>x;f>>t.k>>t.c>>t.lab;}}
  zeros.resize(512);for(int&z:zeros)f>>z; f>>n;tg.resize(n);for(auto&t:tg){for(int&x:t.n)f>>x;string c;f>>t.e>>t.t>>c;bool ng=c[0]=='-';__int128 v=0;for(char h:c)if(isdigit(h))v=v*10+(h-'0');t.c=ng?-v:v;}}
 vector<I9> want;{ifstream f(fn+".want");I9 n;while(f>>n[0]){for(int i=1;i<N;i++)f>>n[i];want.push_back(n);}}
 vector<pair<I9,I9>> sym;{ifstream f(fn.substr(0,fn.size()-3)+".sym");I9 a,b;while(f>>a[0]){for(int i=1;i<N;i++)f>>a[i];for(int i=0;i<N;i++)f>>b[i];sym.push_back({a,b});}} int symrows=0;
 // needed sectors
 vector<char> need(512,0); map<int,pair<int,int>> mx; auto see=[&](const I9&n){int id=idOf(n),t=__builtin_popcount(id),r=0,s=0;for(int x:n)if(x>0)r+=x-1;else s-=x;for(int j=id;;j=(j-1)&id){if(!zeros[j])need[j]=1;if(!j)break;}auto&m=mx[t];m.first=max(m.first,r);m.second=max(m.second,s);};
 for(auto&t:tg)see(t.n); for(auto&w:want)see(w);
 vector<pair<I9,int>> eqs; 
 if(mode=="find"){ vector<I9> seeds; for(int id=0;id<512;id++)if(need[id]){int t=__builtin_popcount(id);int R0=(mx.count(t)?mx[t].first:0)+XR,S0=(mx.count(t)?mx[t].second:0)+XS; 
   function<void(int,int,int,I9)> rec=[&](int i,int r,int s,I9 n){if(i==N){seeds.push_back(n);return;} if(id>>i&1)for(int q=0;q<=r;q++){n[i]=1+q;rec(i+1,r-q,s,n);} else for(int q=0;q<=s;q++){n[i]=-q;rec(i+1,r,s-q,n);}}; rec(0,R0,S0,I9{});}
  sort(seeds.begin(),seeds.end(),[](const I9&a,const I9&b){return key(a)<key(b);}); for(auto&s:seeds)for(int o=0;o<(int)ops.size();o++)eqs.push_back({s,o}); fprintf(stderr,"seeds %zu eqs %zu\n",seeds.size(),eqs.size()); track=true; }
 else {ifstream f(eqf);I9 n;int o;while(f>>n[0]){for(int i=1;i<N;i++)f>>n[i];f>>o;eqs.push_back({n,o});}}
 string line; while(getline(cin,line)){ stringstream ss(line);long long d0;string Ts;ss>>d0>>Ts;__int128 T0=0;for(char h:Ts)T0=T0*10+(h-'0');E d=md((__int128)d0+q),T=md(T0);d.s=987654321987654321ull%P;T.s=1234567890987654321ull%P;E lab[2]={md(1),T}; R.clear();prov.clear();deps.clear(); size_t cnt=0;auto t0=time(0);
  for(size_t q=0;q<eqs.size();q++){auto&s=eqs[q].first; map<u64,E,greater<u64>> v; for(auto&t:ops[eqs[q].second]){E c;if(t.k<0)c=mul(d,md(t.c));else{if(s[t.k]==0)continue;c=mul(md(t.c),md(s[t.k]));} c=mul(c,lab[t.lab]);I9 m;for(int i=0;i<N;i++)m[i]=s[i]+t.sh[i];if(zero(m))continue;E&x=v[key(m)];x=add(x,c);}
   vector<u64> dep; reduceAll(v,track?&dep:nullptr); if(v.empty())continue; u64 l=v.begin()->first;E ic=inv(v.begin()->second);if(ic.r<minpr)minpr=ic.r; Row r;r.reserve(v.size());for(auto&e:v)r.push_back({e.first,mul(e.second,ic)}); R[l]=move(r); if(track){prov[l]={(int)q,0};sort(dep.begin(),dep.end());dep.erase(unique(dep.begin(),dep.end()),dep.end());deps[l]=dep;} cnt++;
   if(track&&q%200000==0)fprintf(stderr,"%zu rows %zu %lds\n",q,cnt,(long)(time(0)-t0)); }
  for(auto&q:sym){ map<u64,E,greater<u64>> v; u64 a=key(q.first),b=key(q.second); if(a==b)continue; v[a]=md(1); v[b]=md(-1); vector<u64> dep; reduceAll(v,track?&dep:nullptr); if(v.empty())continue; u64 l=v.begin()->first;E ic=inv(v.begin()->second);if(ic.r<minpr)minpr=ic.r; Row r; for(auto&e:v)r.push_back({e.first,mul(e.second,ic)}); R[l]=move(r); symrows++; if(track){prov[l]={-1-(int)(&q-&sym[0]),0};sort(dep.begin(),dep.end());dep.erase(unique(dep.begin(),dep.end()),dep.end());deps[l]=dep;} }
  if(track)fprintf(stderr,"new rows from symmetries %d\n",symrows);
  set<u64> used; auto out=[&](map<u64,E,greater<u64>>&v,const string&nm){vector<u64> dep;reduceAll(v,track?&dep:nullptr);for(u64 x:dep)used.insert(x);printf("%s",nm.c_str());for(auto&e:v){I9 n=unkey(e.first);string z;for(int i=0;i<N;i++)z+=(i?",":"")+to_string(n[i]);printf(" %s:%s",z.c_str(),sh(e.second).c_str());}puts("");};
  {map<u64,E,greater<u64>> v;if(!getenv("NOTG"))for(auto&t:tg){E c=mul(md(t.c),mul(pw(d,t.e),pw(T,t.t)));E&x=v[key(t.n)];x=add(x,c);}out(v,"TARGET");}
  for(auto&w:want){map<u64,E,greater<u64>> v;if(!zero(w))v[key(w)]=md(1);string z="W";for(int i=0;i<N;i++)z+=(i?",":"")+to_string(w[i]);out(v,z);} fflush(stdout); fprintf(stderr,"point d=%lld T=%s rows %zu lost %d, lost pivots %d, least digits of a pivot %d, time %lds\n",d0,Ts.c_str(),cnt,lost,lostpiv,minpr,(long)(time(0)-t0));
  if(track){ // closure of used
   vector<u64> st(used.begin(),used.end());while(!st.empty()){u64 x=st.back();st.pop_back();for(u64 y:deps[x])if(used.insert(y).second)st.push_back(y);} vector<int> qs;for(u64 x:used)if(prov[x].s>=0)qs.push_back(prov[x].s);sort(qs.begin(),qs.end());ofstream f(eqf);for(int q:qs){for(int x:eqs[q].first)f<<x<<" ";f<<eqs[q].second<<"\n";}fprintf(stderr,"rows %zu used eqs %zu time %lds\n",cnt,qs.size(),(long)(time(0)-t0));}
 }}
