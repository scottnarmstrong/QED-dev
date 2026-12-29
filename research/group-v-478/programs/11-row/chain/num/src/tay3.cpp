// tay3.cpp: as tay.cpp, same numbers bit for bit, but a column is used only for the functions it reaches from its start values, a complex product takes 3 real ones, and leading words that are zero are not multiplied (numbers as sign and magnitude, positive and negative products summed apart). One Taylor step, complex. q_i(t) F_i' = sum_j a_ij(t) F_j , q_i(0) = 1 ; F at t = 1. usage: tay sys.bin start.bin out.bin K threads
#include "fx.hpp"
using namespace std;struct Cx{N r,i;};
struct M{u a[L];int n;bool s;};      // magnitude, number of words used, sign
static inline M mg(const N&x){M r;r.s=ng(x);N y=r.s?negn(x):x;int n=L;while(n&&!y.a[n-1])n--;r.n=n;memcpy(r.a,y.a,sizeof r.a);return r;}
static inline void amul(A*s,const M&x,const M&y){      // s[0] sum of the positive, s[1] of the negative products
 if(!x.n||!y.n)return;u*d=s[x.s!=y.s].a;for(int i=0;i<x.n;i++){u c=0,xi=x.a[i];int k=i;for(int j=0;j<y.n;j++,k++){U t=(U)xi*y.a[j]+d[k]+c;d[k]=(u)t;c=(u)(t>>64);}for(;c&&k<=2*L;k++){U t=(U)d[k]+c;d[k]=(u)t;c=(u)(t>>64);}}}
struct P2{A v[2];};
int main(int c,char**v){int K=atoi(v[4]),nt=atoi(v[5]);In f(v[1]);int n=f.i();struct R{vector<Cx> q;vector<int> j;vector<vector<Cx>> a;};vector<R> S(n);for(auto&r:S){int g=f.i(),m=f.i();r.q.resize(g+1);f.n((N*)r.q.data(),2*(g+1));r.j.resize(m);r.a.resize(m);for(int k=0;k<m;k++){r.j[k]=f.i();r.a[k].resize(f.i()+1);f.n((N*)r.a[k].data(),2*r.a[k].size());}}
 In s(v[2]);int w=s.i();size_t sz=(size_t)n*w;vector<vector<Cx>> F(K+1,vector<Cx>(sz));s.n((N*)F[0].data(),2*sz);
 vector<vector<int>> act(n);{vector<vector<int>> inv(n);for(int i=0;i<n;i++)for(int j:S[i].j)inv[j].push_back(i);
  for(int y=0;y<w;y++){vector<char> in(n,0);vector<int> st;for(int i=0;i<n;i++){const Cx&x=F[0][(size_t)i*w+y];if(!zero(x.r)||!zero(x.i)){in[i]=1;st.push_back(i);}}while(!st.empty()){int j=st.back();st.pop_back();for(int i:inv[j])if(!in[i]){in[i]=1;st.push_back(i);}}for(int i=0;i<n;i++)if(in[i])act[i].push_back(y);}}
 auto sm=[](const Cx&x){N z=x.r;addn(z,x.i);return z;};vector<vector<M>> Fr(K+1,vector<M>(sz)),Fi=Fr,Fs=Fr;auto put=[&](int k,size_t y){const Cx&x=F[k][y];Fr[k][y]=mg(x.r);Fi[k][y]=mg(x.i);Fs[k][y]=mg(sm(x));};for(size_t y=0;y<sz;y++)put(0,y);      // real, imaginary part and their sum
 auto suba=[](A&s,const A&t){u b=0;for(int i=0;i<=2*L;i++){U d=(U)s.a[i]-t.a[i]-b;s.a[i]=(u)d;b=(d>>64)?1:0;}};
 struct C3{M r,i,s;};vector<vector<vector<C3>>> co(n);for(int i=0;i<n;i++)for(auto&a:S[i].a){co[i].emplace_back();for(auto&c:a)co[i].back().push_back({mg(c.r),mg(c.i),mg(sm(c))});}
 for(int k=0;k<K;k++)par(nt,n,[&](int i){if(act[i].empty())return;vector<P2> p(w),q(w),t(w);for(int y:act[i])for(int b=0;b<2;b++){p[y].v[b].clr();q[y].v[b].clr();t[y].v[b].clr();}auto&r=S[i];
   for(size_t e=0;e<r.j.size();e++){int j=r.j[e];if(act[j].empty())continue;for(size_t m=0;m<r.a[e].size()&&(int)m<=k;m++){size_t o=(size_t)j*w;const M*xr=&Fr[k-m][o],*xi=&Fi[k-m][o],*xs=&Fs[k-m][o];const C3&c=co[i][e][m];for(int y:act[j]){amul(p[y].v,c.r,xr[y]);amul(q[y].v,c.i,xi[y]);amul(t[y].v,c.s,xs[y]);}}}
   for(size_t m=1;m<r.q.size()&&(int)m<=k;m++){ll h=-(ll)(k+1-m);Cx z={muls(r.q[m].r,h),muls(r.q[m].i,h)};M zr=mg(z.r),zi=mg(z.i),zs=mg(sm(z));size_t o=(size_t)i*w;const M*xr=&Fr[k+1-m][o],*xi=&Fi[k+1-m][o],*xs=&Fs[k+1-m][o];for(int y:act[i]){amul(p[y].v,zr,xr[y]);amul(q[y].v,zi,xi[y]);amul(t[y].v,zs,xs[y]);}}
   for(int y:act[i]){A&P=p[y].v[0],&Q=q[y].v[0],&T=t[y].v[0];suba(P,p[y].v[1]);suba(Q,q[y].v[1]);suba(T,t[y].v[1]);suba(T,P);suba(T,Q);suba(P,Q);size_t o=(size_t)i*w+y;F[k+1][o]={divs(cut(P),k+1),divs(cut(T),k+1)};put(k+1,o);}});
 double l=0,b=0;for(auto&x:F[K]){double z=abs(dbl(x.r))+abs(dbl(x.i));if(z>l)l=z;}for(int k=K-1;k>=0;k--)for(size_t y=0;y<sz;y++){addn(F[K][y].r,F[k][y].r);addn(F[K][y].i,F[k][y].i);}
 for(auto&x:F[K]){double z=abs(dbl(x.r))+abs(dbl(x.i));if(z>b)b=z;}FILE*o=fopen(v[3],"wb");ll W=w;fwrite(&W,8,1,o);fwrite(F[K].data(),sizeof(Cx),sz,o);fclose(o);printf("last term %.1e largest value %.2e overflow %d\n",l,b,(int)OVER);return OVER;}
