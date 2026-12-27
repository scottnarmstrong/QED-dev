// Laporta mod p, 9 propagators, 3 loops, on-shell, one massive photon (mass^2 T).
// usage: lap3 file.in MODE extraDots extraNum eqfile   with lines "p d T" on stdin
// MODE=find : run all seeds once, write the used equations to eqfile, print masters.  MODE=run : only equations from eqfile.
// prints for each point: "TARGET lab:coef ..." and with file <in>.want (labels) one line per wanted label.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128; const int N=9; typedef array<int,N> I9;
u64 P; u64 mul(u64 a,u64 b){return (u128)a*b%P;} u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
u64 inv(u64 a){return pw(a,P-2);} u64 md(__int128 x){x%=(__int128)P;return x<0?x+P:x;}
struct Term{I9 sh;int k;int c;int lab;}; vector<vector<Term>> ops; vector<int> zeros; 
struct Tg{I9 n;int e,t;__int128 c;}; vector<Tg> tg;
int idOf(const I9&n){int id=0;for(int i=0;i<N;i++)if(n[i]>0)id|=1<<i;return id;}
bool zero(const I9&n){return zeros[idOf(n)];}
u64 key(const I9&n){int t=0,id=0,r=0,s=0;for(int i=0;i<N;i++){if(n[i]>0){t++;id|=1<<i;r+=n[i]-1;}else s-=n[i];}
  u64 k=t;
#ifdef SUMFIRST
  k=k<<4|(r+s);k=k<<9|id;
#else
  k=k<<9|id;k=k<<4|(r+s);
#endif
  k=k<<4|s; for(int i=0;i<N;i++)k=k<<4|(8-n[i]);return k;}
I9 unkey(u64 k){I9 n;for(int i=N-1;i>=0;i--){n[i]=8-(int)(k&15);k>>=4;}return n;}
typedef vector<pair<u64,u64>> Row; // keys descending
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;return x;}};
unordered_map<u64,Row,H> R; 
struct Prov{int s,o;}; unordered_map<u64,Prov,H> prov; unordered_map<u64,vector<u64>,H> deps; bool track=false;
// full reduction of v (map descending)
void reduceAll(map<u64,u64,greater<u64>>&v, vector<u64>*dep){ auto it=v.begin(); while(it!=v.end()){ if(!it->second){it=v.erase(it);continue;} auto f=R.find(it->first); if(f==R.end()){++it;continue;} if(dep)dep->push_back(it->first); u64 c=it->second; for(auto&e:f->second){u64&x=v[e.first]; x=(x+P-mul(c,e.second))%P;} it=v.erase(it);} }
int main(int ac,char**av){ string fn=av[1],mode=av[2];int XR=atoi(av[3]),XS=atoi(av[4]);string eqf=av[5];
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
 string line; while(getline(cin,line)){ stringstream ss(line);u64 d,T;ss>>P>>d>>T;u64 lab[2]={1,T}; R.clear();prov.clear();deps.clear(); size_t cnt=0;auto t0=time(0);
  for(size_t q=0;q<eqs.size();q++){auto&s=eqs[q].first; map<u64,u64,greater<u64>> v; for(auto&t:ops[eqs[q].second]){u64 c;if(t.k<0)c=mul(d,md(t.c));else{if(s[t.k]==0)continue;c=mul(md(t.c),md(s[t.k]));} c=mul(c,lab[t.lab]);I9 m;for(int i=0;i<N;i++)m[i]=s[i]+t.sh[i];if(zero(m))continue;u64&x=v[key(m)];x=(x+c)%P;}
   vector<u64> dep; reduceAll(v,track?&dep:nullptr); if(v.empty())continue; u64 l=v.begin()->first,ic=inv(v.begin()->second); Row r;r.reserve(v.size());for(auto&e:v)r.push_back({e.first,mul(e.second,ic)}); R[l]=move(r); if(track){prov[l]={(int)q,0};sort(dep.begin(),dep.end());dep.erase(unique(dep.begin(),dep.end()),dep.end());deps[l]=dep;} cnt++;
   if(track&&q%200000==0)fprintf(stderr,"%zu rows %zu %lds\n",q,cnt,(long)(time(0)-t0)); }
  for(auto&q:sym){ map<u64,u64,greater<u64>> v; u64 a=key(q.first),b=key(q.second); if(a==b)continue; v[a]=1; v[b]=P-1; vector<u64> dep; reduceAll(v,track?&dep:nullptr); if(v.empty())continue; u64 l=v.begin()->first,ic=inv(v.begin()->second); Row r; for(auto&e:v)r.push_back({e.first,mul(e.second,ic)}); R[l]=move(r); symrows++; if(track){prov[l]={-1-(int)(&q-&sym[0]),0};sort(dep.begin(),dep.end());dep.erase(unique(dep.begin(),dep.end()),dep.end());deps[l]=dep;} }
  if(track)fprintf(stderr,"new rows from symmetries %d\n",symrows);
  set<u64> used; auto out=[&](map<u64,u64,greater<u64>>&v,const string&nm){vector<u64> dep;reduceAll(v,track?&dep:nullptr);for(u64 x:dep)used.insert(x);printf("%s",nm.c_str());for(auto&e:v){I9 n=unkey(e.first);string z;for(int i=0;i<N;i++)z+=(i?",":"")+to_string(n[i]);printf(" %s:%llu",z.c_str(),e.second);}puts("");};
  {map<u64,u64,greater<u64>> v;for(auto&t:tg){u64 c=mul(md(t.c),mul(pw(d,t.e),pw(T,t.t)));u64&x=v[key(t.n)];x=(x+c)%P;}out(v,"TARGET");}
  for(auto&w:want){map<u64,u64,greater<u64>> v;if(!zero(w))v[key(w)]=1;string z="W";for(int i=0;i<N;i++)z+=(i?",":"")+to_string(w[i]);out(v,z);} fflush(stdout);
  if(track){ // closure of used
   vector<u64> st(used.begin(),used.end());while(!st.empty()){u64 x=st.back();st.pop_back();for(u64 y:deps[x])if(used.insert(y).second)st.push_back(y);} vector<int> qs;for(u64 x:used)if(prov[x].s>=0)qs.push_back(prov[x].s);sort(qs.begin(),qs.end());ofstream f(eqf);for(int q:qs){for(int x:eqs[q].first)f<<x<<" ";f<<eqs[q].second<<"\n";}fprintf(stderr,"rows %zu used eqs %zu time %lds\n",cnt,qs.size(),(long)(time(0)-t0));}
 }}
