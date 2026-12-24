// Exact projected traces of the set (e) families in integer dimension d = 4..DMAX, mod p.
// Explicit gamma matrices: gamma_mu = g_mu (x) 1 for mu < 4, gamma_e = g5 (x) Gamma_e for the d-4
// extra directions; the loop momenta span the first four directions (rotation invariance).
// usage: trace fam seed npoints   (kinematics on stdin: order[6] seg[5] coeffs[9][4] mass[9])
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <random>
#include <vector>
typedef uint64_t u; typedef unsigned __int128 U;
const int DMAX=13, ND=DMAX-3;
static u P=0, PI, R2;
static u redc(U x){ u m=(u)x*PI; u t=(u)((x+(U)m*P)>>64); return t>=P?t-P:t; }
static u mul(u a,u b){return redc((U)a*b);} 
static u add(u a,u b){u c=a+b;return c>=P?c-P:c;} static u sub(u a,u b){return a>=b?a-b:a+P-b;}
static u pw(u a,u e){u r=redc((U)R2);for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
static u enc(long long x){long long m=x%(long long)P;if(m<0)m+=P;return mul((u)m,R2);} static u dec(u a){return redc(a);}
struct M{u a[4][4];};
static M operator*(const M&x,const M&y){M z;for(int i=0;i<4;i++)for(int j=0;j<4;j++){U s=0;for(int k=0;k<4;k++)s+=(U)x.a[i][k]*y.a[k][j];z.a[i][j]=redc(s);}return z;}
static M operator+(const M&x,const M&y){M z;for(int i=0;i<4;i++)for(int j=0;j<4;j++)z.a[i][j]=add(x.a[i][j],y.a[i][j]);return z;}
static M sc(u c,const M&x){M z;for(int i=0;i<4;i++)for(int j=0;j<4;j++)z.a[i][j]=mul(c,x.a[i][j]);return z;}
static u tr2(const M&x,const M&y){u s=0;for(int i=0;i<4;i++){U t=0;for(int k=0;k<4;k++)t+=(U)x.a[i][k]*y.a[k][i];s=add(s,redc(t));}return s;}
static bool isp(u n){ if(n%2==0)return false; u d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){U r=1,b=a;for(u e=d;e;e>>=1){if(e&1)r=r*b%n;b=b*b%n;}
  if(r==1||r==n-1)continue;bool ok=false;for(int i=1;i<s;i++){r=r*r%n;if(r==n-1){ok=true;break;}}if(!ok)return false;}return true;}
// chord letters: 0,1,2 photons, 3 mu, 4 a. word: list of letters. weight of extra set E in dimension 4+n
static long long wt(const std::vector<int>&w,int E,int n){
  int L[5],k=0;for(int x=0;x<5;x++)if(E>>x&1)L[k++]=x;
  bool cr[5][5]={};
  for(int x=0;x<5;x++)for(int y=0;y<5;y++)if(x!=y){int px[2],py[2],a=0,b=0;for(size_t i=0;i<w.size();i++){if(w[i]==x)px[a++]=i;if(w[i]==y)py[b++]=i;}
    if(a==2&&b==2)cr[x][y]=(px[0]<py[0]&&py[0]<px[1]&&px[1]<py[1])||(py[0]<px[0]&&px[0]<py[1]&&py[1]<px[1]);}
  // sum over explicit assignments of extra directions, grouped by set partition
  long long tot=0; int b[5]={};
  auto rec=[&](auto&&self,int i,int nb)->void{
    if(i==k){long long f=1;for(int t=0;t<nb;t++)f*=n-t;int s=k&1;for(int x=0;x<k;x++)for(int y=0;y<x;y++)if(b[x]!=b[y]&&cr[L[x]][L[y]])s^=1;tot+=s?-f:f;return;}
    for(int c=0;c<=nb;c++){b[i]=c;self(self,i+1,c==nb?nb+1:nb);} };
  rec(rec,0,0);return tot;}
int main(int c,char**v){
  int fam=atoi(v[1]);int seed=atoi(v[2]),np=atoi(v[3]);
  P=((u)1<<61)-3; while(!(P%4==1&&isp(P)))P-=2;
  PI=1;for(int i=0;i<6;i++)PI*=2-P*PI;PI=-PI; R2=(u)((((U)-1)%P+1)%P);
  int ord[6],seg[5],C[9][4],ms[9];for(int&x:ord)scanf("%d",&x);for(int&x:seg)scanf("%d",&x);for(auto&r:C)for(int&x:r)scanf("%d",&x);for(int&x:ms)scanf("%d",&x);
  u one=enc(1),I=0;for(int a=2;;a++){u t=pw(enc(a),(P-1)/4);if(mul(t,t)==sub(0,one)){I=t;break;}}
  u mi=sub(0,one),mI=sub(0,I);
  M g[5]={};
  auto S=[&](int m,int i,int j,u x){g[m].a[i][j]=x;};
  S(0,0,2,one);S(0,1,3,one);S(0,2,0,one);S(0,3,1,one);
  S(1,0,3,one);S(1,1,2,one);S(1,2,1,mi);S(1,3,0,mi);
  S(2,0,3,mI);S(2,1,2,I);S(2,2,1,I);S(2,3,0,mI);
  S(3,0,2,one);S(3,1,3,mi);S(3,2,0,mi);S(3,3,1,one);
  S(4,0,0,mi);S(4,1,1,mi);S(4,2,2,one);S(4,3,3,one);
  M Id={};for(int i=0;i<4;i++)Id.a[i][i]=one;
  u eta[5]={mi,one,one,one,one};
  // self-check of the 4-dimensional Clifford relations
  for(int m=0;m<5;m++)for(int n=0;n<5;n++){M s=g[m]*g[n]+g[n]*g[m];u e=m!=n?0:(m==0||m==4)?enc(2):enc(-2);for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(s.a[i][j]!=(i==j?e:0)){fprintf(stderr,"clifford\n");return 1;}}
  M H=Id+g[0]; u half=pw(enc(2),P-2);
  M gl[5];for(int m=0;m<5;m++)gl[m]=sc(eta[m],g[m]);
  // weights: kind 0: mu a ; 1: a mu ; 2: mu a a ; 3: a mu a ; 4: a a mu ; 5: mu   (then the line)
  static u WT[5][7][6][32][ND];
  std::vector<int> pre[6]={{3,4},{4,3},{3,4,4},{4,3,4},{4,4,3},{3}};
  for(int j=0;j<5;j++)for(int i=0;i<7;i++)for(int k=0;k<6;k++){
    if((i<6)!=(k<2))continue;
    std::vector<int> w=pre[k];
    auto G=[&](int q){w.push_back(q==j+1?3:ord[q<j+1?q:q-1]);};
    G(6);for(int s=5;s>=0;s--){if(s==i)w.push_back(4);G(s);}
    for(int E=0;E<32;E++)for(int n=0;n<ND;n++)WT[j][i][k][E][n]=(k==5&&(E&16))?0:enc(wt(w,E,n));}
  std::mt19937_64 rng(1000003ull*seed+fam*0);
  printf("%lu\n",(unsigned long)P);
  for(int pt=0;pt<np;pt++){
    u q[4][4];for(int i=0;i<3;i++)for(int m=0;m<4;m++)q[i][m]=enc((long long)(rng()%P));
    for(int m=0;m<4;m++)q[3][m]=m==0?one:0;
    for(int i=0;i<3;i++)for(int k=i;k<4;k++){u s=0;for(int m=0;m<4;m++)s=add(s,mul(eta[m],mul(q[i][m],q[k][m])));printf("%lu ",dec(s));}
    M N[5];for(int s=0;s<5;s++){int l=seg[s];M t=Id;for(int m=0;m<4;m++){u x=0;for(int r=0;r<4;r++)x=add(x,mul(enc(C[l][r]),q[r][m]));t=t+sc(sub(0,mul(eta[m],x)),g[m]);}N[s]=t;}
    for(int j=0;j<5;j++){
      M Ns[6];for(int s=0;s<6;s++)Ns[s]=N[s<=j?s:s-1];
      for(int i=0;i<7;i++){
        static u acc[6][32];for(auto&r:acc)for(u&x:r)x=0;
        int a0=1,a1=i<6?5:2;
        for(int r=0;r<125;r++){int R[3]={r%5,r/5%5,r/25};int Er=(R[0]==4)|(R[1]==4)<<1|(R[2]==4)<<2;
          u sg=mul(eta[R[0]],mul(eta[R[1]],eta[R[2]]));
          for(int a=a0;a<a1;a++){
            auto Pm=[&](int s){return s==i?Ns[s]*g[a]*Ns[s]:Ns[s];};
            auto Gm=[&](int k)->const M&{return g[R[ord[k<j+1?k:k-1]]];};
            // line = L g_mu Rr
            M Rr=Id;for(int s=0;s<=j;s++)Rr=Pm(s)*(Gm(s)*Rr);
            M L=Gm(6==j+1?0:6);if(j+1==6)L=Id;
            for(int s=5;s>=j+1;s--){L=L*Pm(s);if(s!=j+1)L=L*Gm(s);} 
            if(j+1<=5){}
            for(int mu=0;mu<5;mu++){M V=sc(sg,L*g[mu]*Rr);int E=Er|(mu==4)<<3;
              M HVH=H*V*H;
              if(i<6){int F=E|(a==4)<<4;
                acc[0][F]=sub(acc[0][F],tr2(gl[mu]*g[a],HVH));
                acc[1][F]=add(acc[1][F],tr2(g[a]*gl[mu],HVH));
              }else{
                acc[5][E]=sub(acc[5][E],tr2(gl[mu],HVH));
                for(int b=1;b<5;b++){int F=E|(b==4)<<4;M x=gl[mu]*g[b],y=g[b]*gl[mu];
                  // 1/2 [ H (mu b - b mu) b - b (mu b - b mu) H ]
                  acc[2][F]=add(acc[2][F],mul(half,tr2(H*x*g[b],V)));
                  acc[3][F]=sub(acc[3][F],mul(half,tr2(H*y*g[b],V)));
                  acc[3][F]=sub(acc[3][F],mul(half,tr2(g[b]*x*H,V)));
                  acc[4][F]=add(acc[4][F],mul(half,tr2(g[b]*y*H,V)));}
              }}}}
        for(int n=0;n<ND;n++){u t=0;int d=4+n;
          for(int k=0;k<6;k++){if((i<6)!=(k<2))continue;u s=0;for(int E=0;E<32;E++)s=add(s,mul(acc[k][E],WT[j][i][k][E][n]));
            if(k==5)s=mul(s,enc(-(long long)(d-1)*(d-1)));t=add(t,s);}
          if(i<6)t=mul(t,i<=j?half:sub(0,half));
          printf("%lu ",dec(t));}
      }}
    puts("");}
}
