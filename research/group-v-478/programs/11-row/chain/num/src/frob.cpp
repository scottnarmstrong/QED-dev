// frob.cpp: t D(t) G' = N(t) G, G = sum t^(m+s) log(t)^j G_mj ; start orders given, further orders with given inverse matrices; result sum of G_m0 (value at t = 1)
// usage: frob in.bin out.bin threads
#include "fx.hpp"
using namespace std;
int main(int c,char**v){In f(v[1]);int nt=atoi(v[3]);int n=f.i(),w=f.i(),J=f.i(),deg=f.i(),m0=f.i(),m1=f.i(),m2=f.i(),half=f.i(); // start orders m0..m1, computed m1+1..m2
 vector<N> D(deg+1);f.n(D.data(),deg+1);struct E{int j;N a;};vector<vector<vector<E>>> Nk(deg+1,vector<vector<E>>(n));for(int k=0;k<=deg;k++){ll z=f.i();for(ll q=0;q<z;q++){int i=f.i(),j=f.i();E e;e.j=j;f.n(&e.a,1);Nk[k][i].push_back(e);}}
 auto sz=(size_t)n*w;vector<vector<vector<N>>> G(m2-m0+1);N Z;memset(&Z,0,sizeof Z);for(int m=m0;m<=m1;m++){G[m-m0].assign(J,vector<N>(sz,Z));for(int j=0;j<J;j++)f.n(G[m-m0][j].data(),sz);}
 double last=0,big=0;vector<N> inv((size_t)n*n);
 for(int m=m1+1;m<=m2;m++){f.n(inv.data(),(size_t)n*n);vector<vector<N>> R(J,vector<N>(sz,Z));auto&out=G[m-m0];out.assign(J,vector<N>(sz,Z));
  par(nt,n*J,[&](int q){int i=q%n,j=q/n;vector<A> s(w);for(auto&x:s)x.clr();for(int k=1;k<=deg&&m-k>=m0;k++){auto&g=G[m-k-m0];if(g.empty())continue;for(auto&e:Nk[k][i]){const N*x=&g[j][(size_t)e.j*w];for(int y=0;y<w;y++)if(!zero(x[y]))mac(s[y],e.a,x[y]);}
    if(!zero(D[k])){N dk=muls(D[k],2*(m-k)+half);dk=divs(dk,2);N dl=muls(D[k],-(j+1));dk=negn(dk);const N*x=&g[j][(size_t)i*w];for(int y=0;y<w;y++)mac(s[y],dk,x[y]);if(j+1<J){const N*x2=&g[j+1][(size_t)i*w];for(int y=0;y<w;y++)mac(s[y],dl,x2[y]);}}}
   for(int y=0;y<w;y++)R[j][(size_t)i*w+y]=cut(s[y]);});
  for(int j=J-1;j>=0;j--){if(j+1<J)for(size_t q=0;q<sz;q++){N t=muls(out[j+1][q],j+1);subn(R[j][q],t);}
   par(nt,n,[&](int i){vector<A> s(w);for(auto&x:s)x.clr();for(int l=0;l<n;l++){const N&a=inv[(size_t)i*n+l];if(zero(a))continue;const N*x=&R[j][(size_t)l*w];for(int y=0;y<w;y++)if(!zero(x[y]))mac(s[y],a,x[y]);}for(int y=0;y<w;y++)out[j][(size_t)i*w+y]=cut(s[y]);});}
  last=0;for(auto&g:out)for(auto&x:g){double z=dbl(x);if(z<0)z=-z;if(z>last)last=z;}if(last>big)big=last;if(m-m0-deg>=0){vector<vector<N>>().swap(G[m-m0-deg]);} // the sum is collected below
  if(m==m1+1){} 
  static vector<N> S;if(S.empty()){S.assign(sz,Z);for(int q=m0;q<=m1;q++)if(!G[q-m0].empty())for(size_t y=0;y<sz;y++)addn(S[y],G[q-m0][0][y]);}
  for(size_t y=0;y<sz;y++)addn(S[y],out[0][y]);
  if(m==m2){FILE*o=fopen(v[2],"wb");fwrite(S.data(),sizeof(N),sz,o);fclose(o);}}
 printf("orders %d..%d largest new term %.2e last %.2e overflow %d\n",m0,m2,big,last,(int)OVER);return OVER;}
