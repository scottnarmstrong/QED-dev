// comb DIR IDS OUT PREC : solves target 1 = sum c_i target_i over power series in e = d-4 (labels left after the reduction), pivots of smallest order first (Smith form, so the poles of the c_i are the smallest possible). OUT: i order_of_pole c (series), first line the shift
// ser PRC ORDER FIX TARGET QM1 GQ OUT < rowsh.bin : all multipliers y with q' = q/GQ, as power series in e = d-4 modulo p = 2^61-PRC and e^T. ORDER from sched, FIX: known rows (sector row;N;c).
// OUT: 17 numbers (uint64) for each row in the order of rowsh.bin. Every equation (own label) and at the end every label is tested modulo e^17.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_map>
#include <map>
#include <algorithm>
#include <chrono>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 uu; typedef long long ll;
#ifndef T
#define T 37
#endif
u P,PC; static inline u red(uu x){u lo=(u)x&((1ULL<<61)-1);uu hi=x>>61;uu y=(uu)lo+hi*PC;lo=(u)y&((1ULL<<61)-1);u z=lo+(u)(y>>61)*PC;while(z>=P)z-=P;return z;}
static inline u mul(u a,u b){return red((uu)a*b);} static inline u add(u a,u b){u c=a+b;return c>=P?c-P:c;} static inline u neg(u a){return a?P-a:0;} u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;} u inv(u a){return pw(a,P-2);}
struct S{u c[T];}; static const S Z{}; static inline int val(const S&a){int i=0;while(i<T&&!a.c[i])i++;return i;}
static inline void mac(S&r,const S&a,const S&b){ // r += a b
 int va=val(a),vb=val(b); for(int n=va+vb;n<T;n++){uu s=r.c[n];for(int i=va;i<=n-vb;i++)s+=(uu)a.c[i]*b.c[n-i];r.c[n]=red(s);}}
static inline S mulS(const S&a,const S&b){S r=Z;mac(r,a,b);return r;} static inline void mac2(S&r,u k,u h,const S&y){if(h){for(int n=T-1;n>0;n--)r.c[n]=red((uu)k*y.c[n]+(uu)h*y.c[n-1]+r.c[n]);r.c[0]=red((uu)k*y.c[0]+r.c[0]);}else for(int n=0;n<T;n++)r.c[n]=red((uu)k*y.c[n]+r.c[n]);}
S invS(const S&a){S r=Z;u w=inv(a.c[0]);r.c[0]=w;for(int n=1;n<T;n++){uu s=0;for(int i=1;i<=n;i++)s+=(uu)a.c[i]*r.c[n-i];r.c[n]=mul(neg(red(s)),w);}return r;} static inline S negS(S a){for(int i=0;i<T;i++)a.c[i]=neg(a.c[i]);return a;}

#include <set>
S shr(const S&a,int b){S r=Z;for(int i=0;i+b<T;i++)r.c[i]=a.c[i+b];return r;}
int main(int c,char**v){ PC=c>5?atoll(v[5]):1;P=(1ULL<<61)-PC; string d=v[1]; int PR=atoi(v[4]); vector<int> id;{FILE*f=fopen(v[2],"r");int x;while(fscanf(f,"%d",&x)==1)id.push_back(x);fclose(f);}
 map<ll,int> ri; vector<map<int,S>> col; auto rd=[&](int n){map<int,S> m;FILE*f=fopen((d+"/"+to_string(n)+".left").c_str(),"r");if(!f){fprintf(stderr,"no file %d\n",n);exit(1);}ll L;while(fscanf(f,"%lld",&L)==1){S s;for(int i=0;i<T;i++){if(fscanf(f,"%llu",&s.c[i])!=1)exit(1);if(i>=PR)s.c[i]=0;}int r=ri.insert({L,(int)ri.size()}).first->second;m[r]=s;}fclose(f);return m;};
 map<int,S> t; for(int n:id){if(n==1)t=rd(n);else col.push_back(rd(n));} vector<int> nm;for(int n:id)if(n!=1)nm.push_back(n);
 int R=ri.size(),C=col.size(); vector<vector<S>> A(R,vector<S>(C+1,Z));for(int j=0;j<C;j++)for(auto&x:col[j])A[x.first][j]=x.second;for(auto&x:t)A[x.first][C]=x.second;
 vector<ll> lab(R);for(auto&x:ri)lab[x.second]=x.first; int lim=PR-4;
 vector<char> ur(R,0),uc(C,0);struct P_{int r,c,v;};vector<P_> pv;
 for(;;){int bv=T,br=0,bc=0;for(int r=0;r<R;r++)if(!ur[r])for(int j=0;j<C;j++)if(!uc[j]){int x=val(A[r][j]);if(x<bv){bv=x;br=r;bc=j;}} if(bv>=lim)break; S iv=invS(shr(A[br][bc],bv)); ur[br]=uc[bc]=1;pv.push_back({br,bc,bv});
  for(int r=0;r<R;r++)if(!ur[r]&&val(A[r][bc])<T){S f=negS(mulS(shr(A[r][bc],bv),iv));for(int j=0;j<=C;j++)if(j!=bc&&(!uc[j]||j==C)&&val(A[br][j])<T)mac(A[r][j],f,A[br][j]);A[r][bc]=Z;}}
 printf("labels %d unknowns %d rank %zu ; orders of the pivots:",R,C,pv.size());map<int,int> h;for(auto&p:pv)h[p.v]++;for(auto&x:h)printf(" %d:%d",x.first,x.second);puts("");
 int bad=0;for(int r=0;r<R;r++)if(!ur[r]&&val(A[r][C])<lim){bad++;printf("not reached: label %llx order %d\n",lab[r],val(A[r][C]));}
 // back substitution, unknowns times e^SH
 const int SH=PR/2-2; vector<S> x(C,Z); for(int i=pv.size()-1;i>=0;i--){auto&p=pv[i];S r=Z;auto up=[&](const S&a){S q=Z;for(int k=T-1;k>=SH;k--)q.c[k]=a.c[k-SH];return q;}; r=up(A[p.r][C]);for(int j=0;j<C;j++)if(j!=p.c&&val(x[j])<T&&val(A[p.r][j])<T)mac(r,negS(A[p.r][j]),x[j]);
  if(val(r)<p.v){printf("pole of unknown %d deeper than %d\n",nm[p.c],SH);return 1;} S iv=invS(shr(A[p.r][p.c],p.v));x[p.c]=mulS(shr(r,p.v),iv);}
 FILE*o=fopen(v[3],"w");fprintf(o,"%d\n",SH);map<int,int> hf,hh;for(int j=0;j<C;j++){int w=val(x[j]);int pole=w>=T-6?-99:SH-w;(nm[j]<1000?hf:hh)[pole]++;fprintf(o,"%d %d",nm[j],pole);for(int k=0;k<T;k++)fprintf(o," %llu",x[j].c[k]);fputc(10,o);}fclose(o);
 printf("order of the pole of the coefficient (-99: zero): functions");for(auto&q:hf)printf(" %d:%d",q.first,q.second);printf(" ; hidden rows");for(auto&q:hh)printf(" %d:%d",q.first,q.second);printf(" ; labels not reached %d\n",bad);}
