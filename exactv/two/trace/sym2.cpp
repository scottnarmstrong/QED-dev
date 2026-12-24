// Exact symbolic d-dimensional trace of the merged F2-projected numerator (same definition as trd.py's tracept).
// letters: 3..7 electron line momenta, 9 = p, >=20 contracted indices. Coefficients in Z[d], __int128.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cstring>
using namespace std; typedef __int128 I; typedef uint64_t u64; const int ND=9;
struct Pd{ I c[ND]; Pd(){for(auto&x:c)x=0;} bool z()const{for(auto x:c)if(x!=0)return false;return true;} };
static void add(Pd&a,const Pd&b,I k,int sh=0){for(int i=0;i<ND;i++)if(b.c[i]!=0){assert(i+sh<ND);a.c[i+sh]+=k*b.c[i];}}
typedef map<u64,Pd> Dp;           // dot monomial (sorted pair ids, 6 bits each) -> Z[d]
int pid(int a,int b){ auto f=[](int x){return x==9?5:x-3;}; a=f(a);b=f(b); if(a>b)swap(a,b); return 1+a*6+b; }
u64 mulm(u64 m,int q){ int v[11],n=0; while(m){v[n++]=m&63;m>>=6;} v[n++]=q; assert(n<=10); sort(v,v+n); u64 r=0; for(int i=n-1;i>=0;i--)r=(r<<6)|v[i]; return r; }
unordered_map<string,Dp> memo;
static void addD(Dp&r,const Dp&s,I k,int q=0,int sh=0){ for(auto&t:s){ add(r[q?mulm(t.first,q):t.first],t.second,k,sh);} }
const Dp& tr(string w){
  // canonical index names
  { map<char,char> nm; char nx=20; for(auto&c:w) if(c>=20){ if(!nm.count(c))nm[c]=nx++; c=nm[c]; } }
  auto it=memo.find(w); if(it!=memo.end())return it->second;
  Dp r; int n=w.size();
  if(n==0){ Pd one; one.c[0]=4; r[0]=one; return memo[w]=r; }
  if(n&1) return memo[w]=r;
  for(int i=0;i<n;i++){ int j=(i+1)%n; if(w[i]==w[j]&&w[i]<20&&n>1){ int q=w[i]; string v; for(int k=0;k<n;k++)if(k!=i&&k!=j)v+=w[k]; addD(r,tr(v),1,q==9?0:pid(q,q)); return memo[w]=r; } }
  int bi=-1,bd=99; for(int i=0;i<n;i++)if(w[i]>=20)for(int s=1;s<n;s++)if(w[(i+s)%n]==w[i]){ if(s<bd){bd=s;bi=i;} break; }
  if(bi>=0){ string v=w.substr(bi)+w.substr(0,bi); int m=bd-1; string X=v.substr(1,m),R=v.substr(bd+1);
    for(int k=0;k<m;k++){ string Y=string(1,X[k])+X.substr(0,k)+X.substr(k+1); addD(r,tr(Y+R),((m-1-k)&1)?-2:2); }
    addD(r,tr(X+R),(m&1)?-1:1,0,1); }
  else for(int k=1;k<n;k++){ string Y=w.substr(1,k-1)+w.substr(k+1); addD(r,tr(Y),(k&1)?1:-1,(w[0]==9&&w[k]==9)?0:pid(w[0],w[k])); }
  for(auto i2=r.begin();i2!=r.end();) if(i2->second.z())i2=r.erase(i2); else ++i2;
  return memo[w]=r;
}
typedef map<u64,I> Lp;  // polynomial in D1..D9 (4 bits each)
map<int,Lp> lin; unordered_map<u64,Lp> em;
const int SC=10; // every dot is scaled by 2; monomials rescaled to 2^SC
const Lp& expd(u64 m){ auto it=em.find(m); if(it!=em.end())return it->second; Lp r; if(!m){r[0]=1;return em[m]=r;} const Lp a=expd(m>>6); for(auto&x:a)for(auto&y:lin[m&63])r[x.first+y.first]+=x.second*y.second; return em[m]=r; }
map<array<int,9>,Pd> out;
void emit(const Dp&s,const array<int,9>&den){ for(auto&t:s){ int n=0; for(u64 m=t.first;m;m>>=6)n++; I k=(I)1<<(SC-n); for(auto&x:expd(t.first)){ if(x.second==0)continue; auto l=den; for(int i=0;i<9;i++)l[i]-=(x.first>>(4*i))&15; add(out[l],t.second,k*x.second); } } }

// input: kind(0=p,1=t,2=S) ntok tokens (>=100: photon chord id-100 ; 3..8 electron line ; 99 mass insertion) ; then dot table as before
int main(){ int kind,nt; scanf("%d %d",&kind,&nt); vector<int> tk(nt); for(auto&x:tk)scanf("%d",&x); int a,b; int nph=0; for(int x:tk)if(x>=100)nph=max(nph,x-99); int uph[3]; for(int i=0;i<nph;i++)scanf("%d",&uph[i]);
  while(scanf("%d %d",&a,&b)==2){ Lp q; long long c; for(int i=0;i<10;i++){scanf("%lld",&c); if(c)q[i<9?(u64)1<<(4*i):0]=c;} lin[pid(a,b)]=q; }
  const char MU=30,A=31; const string H[2]={"",string(1,9)};
  vector<int> sp; for(int i=0;i<nt;i++)if(tk[i]<99)sp.push_back(i);
  for(int j=0;j<(kind==2?1:(int)sp.size());j++){ // external vertex splits propagator sp[j]
    vector<int> t; int pos=-1; for(int i=0;i<nt;i++){ t.push_back(tk[i]); if(kind!=2&&i==sp[j]){ pos=t.size(); t.push_back(98); t.push_back(tk[i]); } }
    vector<int> pr; for(int i=0;i<(int)t.size();i++)if(t[i]<98)pr.push_back(i);
    for(int der=-1;der<(kind==0?(int)pr.size():0);der++){ array<int,9> den{}; for(int i=0;i<nph;i++)den[uph[i]]=1; for(int i:pr)den[t[i]]++; if(der>=0)den[t[pr[der]]]++;
      Dp s; int nq=pr.size()+(der>=0);
      for(int msk=0;msk<(1<<nq);msk++)for(int ap=0;ap<(der>=0?2:1);ap++){ string ch; int q=0; char al=ap?9:A;
        for(int i=(int)t.size()-1;i>=0;i--){ int x=t[i]; if(x==98)ch+=MU; else if(x==99)continue; else if(x>=100)ch+=(char)(20+x-100); else { if(msk>>q++&1)ch+=(char)x; if(der>=0&&pr[der]==i){ ch+=al; if(msk>>q++&1)ch+=(char)x; } } }
        if(kind==2){ for(int x=0;x<2;x++)addD(s,tr(H[x]+ch),2); continue; }
        if(kind==1){ for(int x=0;x<4;x++)addD(s,tr(H[x&1]+string(1,MU)+H[x>>1]+ch),2); continue; }
        if(der>=0){ int sg=(pr[der]<pos?1:-1)*(ap?1:-1); for(int x=0;x<4;x++)for(int o=0;o<2;o++){ string B=o?string{al,MU}:string{MU,al}; addD(s,tr(H[x&1]+B+H[x>>1]+ch),-sg*(o?-1:1)); } }
        else for(int pp=0;pp<2;pp++){ char c=pp?9:A; int sg=pp?1:-1; string C(1,c);
          for(int x=0;x<2;x++)for(int o=0;o<2;o++){ string B=o?string{c,MU}:string{MU,c}; int k=-sg*(o?-1:1); addD(s,tr(H[x]+B+C+ch),k); addD(s,tr(C+B+H[x]+ch),-k); }
          if(!pp)for(int x=0;x<4;x++){ const Dp&u=tr(H[x&1]+string(1,MU)+H[x>>1]+ch); addD(s,u,-2); addD(s,u,4,0,1); addD(s,u,-2,0,2); } }
      }
      emit(s,den); } }
  I D=(I)1<<(SC+1);
  for(auto&t:out){ if(t.second.z())continue; for(int i=0;i<9;i++)printf("%d ",t.first[i]); for(auto x:t.second.c){ if(x%D!=0){fprintf(stderr,"nonintegral\n");return 1;} printf(" %lld",(long long)(x/D));} puts(""); }
}
