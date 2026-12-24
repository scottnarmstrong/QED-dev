// E[prod D_i^K_i], D_i=l_i^2-2 e_i l_i.p, k_j=s_j p+xi_j, <xi_j xi_k>=c_jk, p^2=-1, over truncated ring F_p[t1,t2,t3]/(t_i^n_i)
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <cstdio>
using namespace std; typedef unsigned long long u; typedef __uint128_t U; const u P=(1ULL<<61)-1;
u md(U x){u r=(u)(x&P)+(u)(x>>61); r=(r&P)+(r>>61); return r>=P?r-P:r;} u mul(u a,u b){return md((U)a*b);} u add(u a,u b){a+=b;return a>=P?a-P:a;}
u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
int n1,n2,n3,N; typedef vector<u> R; vector<array<int,3>> TT;
void mac(R&r,const R&a,const R&b,u k){ for(auto&t:TT){u x=a[t[0]],y=b[t[1]]; if(x&&y) r[t[2]]=add(r[t[2]],mul(mul(x,y),k));}}
u d,L[9][3],e[9],Mi[9][9],c0[9]; R s[3],c[3][3],sg[9],g[9][9],mean[9]; 
R lin[9][9][10]; // (l_i-2e_i p+sg_i p).(l_m-e_m p) = lin[9]+sum lin[n] D_n
typedef array<signed char,9> K; map<K,R> memo; u neg(u a){return a?P-a:0;}
const R& E(const K&k){auto it=memo.find(k); if(it!=memo.end())return it->second; int i=0;while(!k[i])i++; K q=k;q[i]--; R r(N,0); mac(r,mean[i],E(q),1);
 for(int m=0;m<9;m++)if(q[m]){K z=q;z[m]--; R t(N,0); mac(t,lin[i][m][9],E(z),1); for(int n=0;n<9;n++){bool nz=0;for(u x:lin[i][m][n])nz|=x!=0; if(!nz)continue; K y=z;y[n]++; mac(t,lin[i][m][n],E(y),1);} mac(r,g[i][m],t,2*(u)q[m]);}
 return memo[k]=r;}
int main(){auto rd=[&](){long long x;cin>>x;return (u)((x%(long long)P+(long long)P)%(long long)P);}; cin>>n1>>n2>>n3;N=n1*n2*n3; auto ix=[&](int a,int b,int c){return (a*n2+b)*n3+c;};
 for(int a=0;a<n1;a++)for(int b=0;b<n2;b++)for(int c_=0;c_<n3;c_++)for(int x=0;x+a<n1;x++)for(int y=0;y+b<n2;y++)for(int z=0;z+c_<n3;z++)TT.push_back({ix(a,b,c_),ix(x,y,z),ix(a+x,b+y,c_+z)});
 d=rd(); for(int i=0;i<9;i++){for(int j=0;j<3;j++)L[i][j]=rd(); e[i]=rd();}
 auto rR=[&](){R r(N);for(auto&x:r)x=rd();return r;}; for(int j=0;j<3;j++)s[j]=rR(); for(int j=0;j<3;j++)for(int k=j;k<3;k++)c[j][k]=c[k][j]=rR();
 // scalar basis: (jk) 6, k_j.p 3
 int pj[6]={0,0,0,1,1,2},pk[6]={0,1,2,1,2,2}; u A[9][18]={}; for(int n=0;n<9;n++){for(int r=0;r<6;r++)A[n][r]=mul(mul(L[n][pj[r]],L[n][pk[r]]),pj[r]==pk[r]?1:2); for(int j=0;j<3;j++)A[n][6+j]=neg(mul(2,mul(e[n],L[n][j]))); A[n][9+n]=1;}
 for(int a=0;a<9;a++){int p=a;while(p<9&&!A[p][a])p++; if(p==9){puts("SING");return 1;} swap_ranges(A[p],A[p]+18,A[a]); u v=pw(A[a][a],P-2); for(auto&x:A[a])x=mul(x,v); for(int b=0;b<9;b++)if(b!=a&&A[b][a]){u f=neg(A[b][a]);for(int q=0;q<18;q++)A[b][q]=add(A[b][q],mul(f,A[a][q]));}}
 for(int r=0;r<9;r++)for(int n=0;n<9;n++)Mi[r][n]=A[r][9+n];
 R one(N,0);one[0]=1; auto ax=[&](R&r,const R&a,u k){for(int i=0;i<N;i++)r[i]=add(r[i],mul(a[i],k));};
 for(int i=0;i<9;i++){sg[i]=R(N,0);for(int j=0;j<3;j++)ax(sg[i],s[j],L[i][j]); for(int m=0;m<9;m++){g[i][m]=R(N,0);for(int j=0;j<3;j++)for(int k=0;k<3;k++)ax(g[i][m],c[j][k],mul(L[i][j],L[m][k]));}}
 for(int i=0;i<9;i++){mean[i]=R(N,0);ax(mean[i],g[i][i],d);mac(mean[i],sg[i],sg[i],P-1);ax(mean[i],sg[i],mul(2,e[i]));
  R tt=sg[i]; tt[0]=add(tt[0],neg(mul(2,e[i]))); // t p
  for(int m=0;m<9;m++){R row[9]; for(auto&x:row)x=R(N,0); for(int r=0;r<6;r++){u v=mul(L[i][pj[r]],L[m][pk[r]]); if(pj[r]!=pk[r])v=add(v,mul(L[i][pk[r]],L[m][pj[r]])); row[r][0]=v;}
   for(int j=0;j<3;j++){row[6+j][0]=neg(mul(e[m],L[i][j])); ax(row[6+j],tt,L[m][j]);}
   for(int n=0;n<9;n++){lin[i][m][n]=R(N,0);for(int r=0;r<9;r++)ax(lin[i][m][n],row[r],Mi[r][n]);} lin[i][m][9]=R(N,0); ax(lin[i][m][9],tt,e[m]); /* -e_m t p.p = +e_m t */ }}
 memo[K{}]=one; int T;cin>>T; R tot(N,0); while(T--){K k;for(auto&x:k){int y;cin>>y;x=y;} u co=rd(); ax(tot,E(k),co);} for(u x:tot)cout<<x<<' '; cout<<memo.size()<<endl;}
