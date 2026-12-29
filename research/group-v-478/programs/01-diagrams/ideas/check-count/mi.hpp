// Independent count of master integrals, written from scratch 2026-12-28 (check-count). Common part:
// prime field (Montgomery, 63 bit), families, polynomials U and F, canonical form of sectors, momentum maps.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128; typedef int64_t i64;
struct Field{ // odd p < 2^63
  u64 p,ni,r2,one;
  static u64 powm(u64 a,u64 e,u64 p){u64 r=1%p;a%=p;while(e){if(e&1)r=(u128)r*a%p;a=(u128)a*a%p;e>>=1;}return r;}
  static bool prime(u64 n){ if(n<2)return false; for(u64 q:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%q==0)return n==q;}
    u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;} for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=powm(a,d,n);if(x==1||x==n-1)continue;
      bool ok=false;for(int i=1;i<s&&!ok;i++){x=(u128)x*x%n;ok=(x==n-1);} if(!ok)return false;}return true;}
  void init(u64 q){p=q; if(!prime(q)||q>>63){fprintf(stderr,"bad prime\n");exit(1);} u64 x=1;for(int i=0;i<6;i++)x*=2-p*x; ni=-x; one=(u64)((((u128)1)<<64)%p); r2=(u128)one*one%p;}
  u64 red(u128 t)const{u64 m=(u64)t*ni; u64 r=(u64)((t+(u128)m*p)>>64); return r>=p?r-p:r;}
  u64 mul(u64 a,u64 b)const{return red((u128)a*b);}
  u64 add(u64 a,u64 b)const{a+=b;return a>=p?a-p:a;}
  u64 sub(u64 a,u64 b)const{return a>=b?a-b:a+p-b;}
  u64 neg(u64 a)const{return a?p-a:0;}
  u64 from(i64 a)const{u64 v=a>=0?(u64)a%p:p-((u64)(-a))%p; if(v==p)v=0; return mul(v,r2);}
  u64 fromu(u64 a)const{return mul(a%p,r2);}
  u64 to(u64 a)const{return red(a);}
  u64 pw(u64 a,u64 e)const{u64 r=one;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
  u64 inv(u64 a)const{ if(!a){fprintf(stderr,"div 0\n");abort();} return pw(a,p-2);}
};
extern Field K; extern u64 Kd,Kpp; // d and p^2 in the field
const int MX=14;
struct Fam{ string name; int L,nl,N; int A[MX][4],B[MX],m[MX]; vector<vector<u64>> M,Inv; vector<u64> c; // D = M*sp + c
  int spi(int i,int j)const{ if(i>j)swap(i,j); if(j==L)return L*(L+1)/2+i; int k=0; for(int a=0;a<L;a++)for(int b=a;b<L;b++){if(a==i&&b==j)return k;k++;} return -1;}
  // quadratic form (sum a_j l_j + b p)^2 in scalar products; returns constant
  static vector<u64> quad(const Fam&f,const vector<u64>&a,u64 b,u64&cst){ int n=f.L*(f.L+1)/2+f.L; vector<u64> v(n,0); for(int i=0;i<f.L;i++)for(int j=0;j<f.L;j++){int s=f.spi(i,j);v[s]=K.add(v[s],K.mul(a[i],a[j]));}
    for(int i=0;i<f.L;i++){int s=f.spi(i,f.L);v[s]=K.add(v[s],K.mul(K.from(2),K.mul(a[i],b)));} cst=K.mul(K.mul(b,b),Kpp); return v;}
};
inline int rankOf(vector<vector<u64>> M){int r=0;if(M.empty())return 0;int n=M[0].size();for(int c=0;c<n&&r<(int)M.size();c++){int q=-1;for(int i=r;i<(int)M.size();i++)if(M[i][c]){q=i;break;}if(q<0)continue;swap(M[q],M[r]);u64 iv=K.inv(M[r][c]);
  for(int i=r+1;i<(int)M.size();i++)if(M[i][c]){u64 f=K.mul(M[i][c],iv);for(int j=c;j<n;j++)M[i][j]=K.sub(M[i][j],K.mul(f,M[r][j]));}r++;}return r;}
inline vector<vector<u64>> inverse(vector<vector<u64>> M){int n=M.size();for(int i=0;i<n;i++){M[i].resize(2*n,0);M[i][n+i]=K.one;}
  for(int c=0;c<n;c++){int q=-1;for(int i=c;i<n;i++)if(M[i][c]){q=i;break;} if(q<0){fprintf(stderr,"singular\n");abort();} swap(M[q],M[c]);u64 iv=K.inv(M[c][c]);for(auto&x:M[c])x=K.mul(x,iv);
    for(int i=0;i<n;i++)if(i!=c&&M[i][c]){u64 f=M[i][c];for(int j=0;j<2*n;j++)M[i][j]=K.sub(M[i][j],K.mul(f,M[c][j]));}}
  vector<vector<u64>> R(n);for(int i=0;i<n;i++)R[i].assign(M[i].begin()+n,M[i].end());return R;}
inline Fam readFam(const string&fn,int ispChoice=0){ Fam f; ifstream g(fn); if(!g){fprintf(stderr,"no file %s\n",fn.c_str());exit(1);} f.name=fn; g>>f.L>>f.nl; int L=f.L; f.N=L*(L+1)/2+L; memset(f.A,0,sizeof f.A);
  auto row=[&](const int*A,int B,u64&c){vector<u64>a(L);for(int j=0;j<L;j++)a[j]=K.from(A[j]);return Fam::quad(f,a,K.from(B),c);};
  for(int i=0;i<f.nl;i++){for(int j=0;j<L;j++)g>>f.A[i][j];g>>f.B[i]>>f.m[i];u64 c;f.M.push_back(row(f.A[i],f.B[i],c));f.c.push_back(K.add(c,K.from(f.m[i])));}
  if(rankOf(f.M)!=f.nl){fprintf(stderr,"%s: denominators linearly dependent (rank %d of %d)\n",fn.c_str(),rankOf(f.M),f.nl);exit(1);}
  int n=f.nl; vector<array<int,5>> cand; for(int i=0;i<L;i++)for(int j=i+1;j<L;j++){array<int,5>x{};x[i]=1;x[j]=ispChoice?1:-1;cand.push_back(x);} for(int i=0;i<L;i++){array<int,5>x{};x[i]=1;x[4]=ispChoice?-1:1;cand.push_back(x);} for(int i=0;i<L;i++){array<int,5>x{};x[i]=1;cand.push_back(x);}
  if(ispChoice)reverse(cand.begin(),cand.end());
  for(auto&x:cand){if(n==f.N)break;int A[4]={x[0],x[1],x[2],x[3]};u64 c;auto r=row(A,x[4],c);auto M2=f.M;M2.push_back(r);if(rankOf(M2)==n+1){f.M=M2;f.c.push_back(c);for(int j=0;j<4;j++)f.A[n][j]=A[j];f.B[n]=x[4];f.m[n]=0;n++;}}
  if(n!=f.N){fprintf(stderr,"cannot complete\n");exit(1);} f.Inv=inverse(f.M); return f;}
// ---------- polynomials in the line parameters, exponents packed 4 bits per line
typedef map<u64,u64> Poly;
inline Poly padd(const Poly&a,const Poly&b,u64 s){Poly r=a;for(auto&t:b){u64&x=r[t.first];x=K.add(x,K.mul(s,t.second));if(!x)r.erase(t.first);}return r;}
inline Poly pmul(const Poly&a,const Poly&b){Poly r;for(auto&s:a)for(auto&t:b){u64&x=r[s.first+t.first];x=K.add(x,K.mul(s.second,t.second));}for(auto it=r.begin();it!=r.end();)it=it->second?next(it):r.erase(it);return r;}
inline Poly pdet(const vector<vector<Poly>>&M){int n=M.size();if(n==0)return Poly{{0,K.one}};if(n==1)return M[0][0];Poly r;for(int j=0;j<n;j++){if(M[0][j].empty())continue;vector<vector<Poly>>S(n-1);for(int i=1;i<n;i++)for(int k=0;k<n;k++)if(k!=j)S[i-1].push_back(M[i][k]);r=padd(r,pmul(M[0][j],pdet(S)),j%2?K.neg(K.one):K.one);}return r;}
inline void UF(const Fam&f,Poly&U,Poly&F){int L=f.L;vector<vector<Poly>>M(L,vector<Poly>(L));vector<Poly>V(L);Poly J;
  for(int a=0;a<f.nl;a++){u64 x=1ull<<(4*a);for(int i=0;i<L;i++)for(int j=0;j<L;j++)if(f.A[a][i]*f.A[a][j])M[i][j]=padd(M[i][j],Poly{{x,K.from(f.A[a][i]*f.A[a][j])}},K.one);
    for(int i=0;i<L;i++)if(f.A[a][i]*f.B[a])V[i]=padd(V[i],Poly{{x,K.from(f.A[a][i]*f.B[a])}},K.one);
    u64 c=K.add(K.mul(Kpp,K.from(f.B[a]*f.B[a])),K.from(f.m[a]));if(c)J=padd(J,Poly{{x,c}},K.one);}
  U=pdet(M);F=pmul(U,J);
  for(int i=0;i<L;i++)for(int j=0;j<L;j++){if(V[i].empty()||V[j].empty())continue;vector<vector<Poly>>S;for(int r=0;r<L;r++)if(r!=j){vector<Poly>w;for(int c=0;c<L;c++)if(c!=i)w.push_back(M[r][c]);S.push_back(w);}
    u64 s=K.mul((i+j)%2?K.one:K.neg(K.one),Kpp);F=padd(F,pmul(pmul(V[i],V[j]),pdet(S)),s);}}
struct Mono{vector<uint8_t>e;u64 c;}; // over the lines of the sector
inline vector<Mono> restrictTo(const Poly&U,const Poly&F,int mask,int nl,bool&hasU){vector<int>v;u64 bad=0;for(int a=0;a<nl;a++)if(mask>>a&1)v.push_back(a);else bad|=15ull<<(4*a);vector<Mono>r;hasU=false;
  for(int q=0;q<2;q++)for(auto&t:(q?F:U))if(!(t.first&bad)){Mono m;m.c=t.second;for(int a:v)m.e.push_back(t.first>>(4*a)&15);r.push_back(m);if(!q)hasU=true;}return r;}
// scaleless iff k.e=1 for all exponents e of U+F is solvable
inline bool scaleless(const vector<Mono>&G,int t){vector<vector<u64>>M;int r=0;vector<int>piv;for(auto&m:G){vector<u64>w(t+1);for(int i=0;i<t;i++)w[i]=K.from(m.e[i]);w[t]=K.one;for(size_t k=0;k<M.size();k++)if(w[piv[k]]){u64 f=w[piv[k]];for(int j=0;j<=t;j++)w[j]=K.sub(w[j],K.mul(f,M[k][j]));}
    int c=-1;for(int i=0;i<t;i++)if(w[i]){c=i;break;}if(c<0){if(w[t])return false;continue;}u64 iv=K.inv(w[c]);for(auto&x:w)x=K.mul(x,iv);M.push_back(w);piv.push_back(c);r++;}return true;}
inline u64 mix(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdull;x^=x>>33;x*=0xc4ceb9fe1a85ec53ull;x^=x>>33;return x;}
struct Canon{vector<pair<vector<uint8_t>,u64>> form;vector<vector<int>> perms;}; // perms: all leaves giving the minimal form; perm[pos]=variable
inline void refine(const vector<Mono>&G,vector<u64>&col){int t=col.size();size_t nc=set<u64>(col.begin(),col.end()).size();for(;;){vector<u64>nw(t);for(int i=0;i<t;i++)nw[i]=mix(col[i]^0x1234567);
    for(auto&m:G){u64 h=mix(m.c+0x9e3779b97f4a7c15ull);for(int i=0;i<t;i++)if(m.e[i])h+=mix(col[i]*31+m.e[i]);h=mix(h);for(int i=0;i<t;i++)if(m.e[i])nw[i]+=mix(h*7+m.e[i]);}
    size_t n2=set<u64>(nw.begin(),nw.end()).size();if(n2<nc){fprintf(stderr,"hash\n");abort();}col=nw;if(n2==nc)return;nc=n2;}}
inline void canonRec(const vector<Mono>&G,vector<u64>col,Canon&C){refine(G,col);int t=col.size();map<u64,vector<int>>cells;for(int i=0;i<t;i++)cells[col[i]].push_back(i);const vector<int>*tc=nullptr;for(auto&c:cells)if(c.second.size()>1&&(!tc||c.second.size()<tc->size()))tc=&c.second;
  if(!tc){vector<int>perm;for(auto&c:cells)perm.push_back(c.second[0]);vector<pair<vector<uint8_t>,u64>>f;for(auto&m:G){vector<uint8_t>e(t);for(int i=0;i<t;i++)e[i]=m.e[perm[i]];f.push_back({e,m.c});}sort(f.begin(),f.end());
    if(C.perms.empty()||f<C.form){C.form=f;C.perms.assign(1,perm);}else if(f==C.form)C.perms.push_back(perm);return;}
  auto cell=*tc;for(int v:cell){auto c2=col;c2[v]=mix(c2[v]+0xabcdef);canonRec(G,c2,C);}}
inline Canon canon(const vector<Mono>&G,int t){Canon C;canonRec(G,vector<u64>(t,1),C);return C;}
// ---------- momentum maps l -> C l + c p sending lines v[i] of f to lines w[i] of g (up to sign): all solutions, as integer L x (L+1) matrices mod p
typedef vector<vector<u64>> Map;
inline vector<Map> momentumMaps(const Fam&f,const vector<int>&v,const Fam&g,const vector<int>&w){int L=f.L,t=v.size();vector<int>bas;vector<vector<u64>>R;for(int i=0;i<t&&(int)bas.size()<L;i++){vector<u64>r(L);for(int j=0;j<L;j++)r[j]=K.from(f.A[v[i]][j]);auto R2=R;R2.push_back(r);if(rankOf(R2)==(int)R2.size()){R=R2;bas.push_back(i);}}
  vector<Map>out;if((int)bas.size()<L)return out;auto Ri=inverse(R);
  for(int s=0;s<(1<<L);s++){vector<vector<u64>>rhs(L,vector<u64>(L+1));for(int k=0;k<L;k++){int sg=s>>k&1?-1:1;for(int j=0;j<L;j++)rhs[k][j]=K.from(sg*g.A[w[bas[k]]][j]);rhs[k][L]=K.from(sg*g.B[w[bas[k]]]-f.B[v[bas[k]]]);}
    Map T(L,vector<u64>(L+1,0));for(int i=0;i<L;i++)for(int j=0;j<=L;j++)for(int k=0;k<L;k++)T[i][j]=K.add(T[i][j],K.mul(Ri[i][k],rhs[k][j]));
    bool ok=true;for(int i=0;i<t&&ok;i++){vector<u64>q(L+1,0);for(int j=0;j<L;j++)for(int k=0;k<=L;k++)q[k]=K.add(q[k],K.mul(K.from(f.A[v[i]][j]),T[j][k]));q[L]=K.add(q[L],K.from(f.B[v[i]]));bool p1=true,p2=true;for(int k=0;k<=L;k++){u64 x=K.from(k<L?g.A[w[i]][k]:g.B[w[i]]);if(q[k]!=x)p1=false;if(q[k]!=K.neg(x))p2=false;}ok=p1||p2;}
    if(ok)out.push_back(T);}
  return out;}
