// Exact orders over F_p[[s]] of  E[N] for alpha_i = c_i s^{w_i}. p = 2^61-1.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <algorithm>
#include <cstring>
#include <array>
#include <functional>
using namespace std; typedef unsigned long long u; typedef __uint128_t U2; typedef long long ll;
const u P=(1ULL<<61)-1; const int INF=1<<20;
inline u add(u a,u b){u c=a+b;return c>=P?c-P:c;} inline u sub(u a,u b){return a>=b?a-b:a+P-b;}
inline u mul(u a,u b){U2 t=(U2)a*b;u r=(u)(t&P)+(u)(t>>61);return r>=P?r-P:r;}
u pw(u a,u e){u r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;} u inv(u a){return pw(a,P-2);}
u I(ll x){x%=(ll)P;if(x<0)x+=P;return x;}
int N;                                   // series length
typedef vector<u> S;
S sm(const S&a,const S&b){S r(N,0);for(int i=0;i<N;i++)if(a[i])for(int j=0;i+j<N;j++)if(b[j])r[i+j]=add(r[i+j],mul(a[i],b[j]));return r;}
void sa(S&a,const S&b,u c=1){for(int i=0;i<N;i++)if(b[i])a[i]=add(a[i],mul(b[i],c));}
int sv(const S&a){for(int i=0;i<N;i++)if(a[i])return i;return INF;}
struct La{int v;S c;};                  // Laurent, relative window N
int main(int ac,char**av){ (void)ac;
  int V[9][4],m2[9],nu[9];u d;int nt; 
  for(auto&r:V)for(int&x:r)scanf("%d",&x); for(int&x:m2)scanf("%d",&x); for(int&x:nu)scanf("%d",&x);
  scanf("%llu %d",&d,&nt); vector<array<int,9>> T(nt); vector<u> C(nt); int nmax=0;
  for(int t=0;t<nt;t++){int o=0;for(int i=0;i<9;i++){scanf("%d",&T[t][i]);o+=T[t][i];}scanf("%llu",&C[t]);nmax=max(nmax,o);}
  // linear relations: Gram variables in terms of D
  // gram index: z_ab (a<=b<3):0..5, y_a:6..8 ; D_i = sum + const
  int gi[4][4],k=0;for(int a=0;a<3;a++)for(int b=a;b<3;b++)gi[a][b]=gi[b][a]=k++; for(int a=0;a<3;a++)gi[a][3]=gi[3][a]=k++;
  auto form=[&](int i,int j,u*o,u&c){for(int q=0;q<9;q++)o[q]=0;c=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++){ll x=(ll)V[i][a]*V[j][b];if(a==3&&b==3)c=add(c,I(-x));else o[gi[a][b]]=add(o[gi[a][b]],I(x));}};
  u M[9][18];u cc[9];for(int i=0;i<9;i++){u o[9],c;form(i,i,o,c);cc[i]=add(c,I(m2[i]));for(int q=0;q<9;q++){M[i][q]=o[q];M[i][9+q]=(q==i);}}
  for(int c=0;c<9;c++){int r=c;while(r<9&&!M[r][c])r++;if(r==9){puts("singular");return 1;}for(int q=0;q<18;q++)swap(M[r][q],M[c][q]);u iv=inv(M[c][c]);for(int q=0;q<18;q++)M[c][q]=mul(M[c][q],iv);
    for(int i=0;i<9;i++)if(i!=c&&M[i][c]){u f=M[i][c];for(int q=0;q<18;q++)M[i][q]=sub(M[i][q],mul(f,M[c][q]));}}
  // gram_q = sum_l M[q][9+l](D_l - cc_l)
  static u R[9][9][9],r0[9][9],Y[9][9],y0[9];
  auto toD=[&](u*o,u c,u*out,u&o0){o0=c;for(int l=0;l<9;l++){u s=0;for(int q=0;q<9;q++)s=add(s,mul(o[q],M[q][9+l]));out[l]=s;o0=sub(o0,mul(s,cc[l]));}};
  for(int i=0;i<9;i++)for(int j=0;j<9;j++){u o[9],c;form(i,j,o,c);toD(o,c,R[i][j],r0[i][j]);}
  for(int j=0;j<9;j++){u o[9]={0},c=I(-V[j][3]);for(int a=0;a<3;a++)o[gi[a][3]]=I(V[j][a]);toD(o,c,Y[j],y0[j]);}
  // multi-indices with |a|<=nmax
  vector<array<int,9>> idx;map<array<int,9>,int> id;
  // restrict to needed set: closure
  {vector<vector<array<int,9>>> lev(nmax+1);array<int,9> a{};
   for(int o=0;o<=nmax;o++){function<void(int,int)>* f=0;(void)f;
     // enumerate compositions
     vector<array<int,9>> st;array<int,9> z{};
     struct E{static void go(int p,int left,array<int,9>&z,vector<array<int,9>>&out){if(p==8){z[8]=left;out.push_back(z);return;}for(int x=0;x<=left;x++){z[p]=x;go(p+1,left-x,z,out);}z[p]=0;}};
     E::go(0,o,z,st);for(auto&x:st){id[x]=idx.size();idx.push_back(x);}}}
  int ni=idx.size();vector<int> up(ni*9,-1),dn(ni*9,-1),tot(ni);
  for(int i=0;i<ni;i++){int o=0;for(int q=0;q<9;q++)o+=idx[i][q];tot[i]=o;for(int q=0;q<9;q++){auto a=idx[i];if(o<nmax){a[q]++;up[i*9+q]=id[a];a[q]--;}if(a[q]){a[q]--;dn[i*9+q]=id[a];}}}
  vector<int> tid(nt);for(int t=0;t<nt;t++)tid[t]=id[T[t]];
  int w[9],cut;unsigned seed;
  int K=4;while(scanf("%d %u",&cut,&seed)==2){for(int&x:w)scanf("%d",&x);
    srand48(seed);u c[9];for(u&x:c)x=1+(((u)lrand48()<<30)^lrand48())%(P-1);
    int wm=INF;for(int i=0;i<9;i++)if(nu[i])wm=min(wm,w[i]);
    int sp=0;for(int i=0;i<9;i++)if(nu[i])sp=max(sp,w[i]-wm);
    int N1=3*sp+4,vd,vphi,vU,gmin,g,sh,base;S G[9][9],mu[9],DT;
    for(int pass=0;pass<2;pass++){
    // hat alpha = alpha s^{-wm}; A = s^{wm} Ahat
    N=N1; S z(N,0);S A[3][3],b[3];S dg=z;for(auto&r:A)for(S&x:r)x=z;for(S&x:b)x=z;
    for(int i=0;i<9;i++)if(nu[i]&&w[i]-wm<N){int e=w[i]-wm;for(int p=0;p<3;p++){for(int q=0;q<3;q++)A[p][q][e]=add(A[p][q][e],mul(c[i],I(V[i][p]*V[i][q])));b[p][e]=add(b[p][e],mul(c[i],I(V[i][p]*V[i][3])));}
      dg[e]=add(dg[e],mul(c[i],I(m2[i]-V[i][3]*V[i][3])));}
    S adj[3][3];for(int p=0;p<3;p++)for(int q=0;q<3;q++){int p1=(p+1)%3,p2=(p+2)%3,q1=(q+1)%3,q2=(q+2)%3;S x=sm(A[p1][q1],A[p2][q2]);sa(x,sm(A[p1][q2],A[p2][q1]),P-1);adj[q][p]=x;}
    S det=z;for(int q=0;q<3;q++)sa(det,sm(A[0][q],adj[q][0]));vd=sv(det);if(vd==INF){puts("det0");return 1;}DT=det;
    S ui(N,0);{S dd(N,0);for(int i=0;i+vd<N;i++)dd[i]=det[i+vd];u iv=inv(dd[0]);ui[0]=iv;for(int n=1;n<N;n++){u s=0;for(int j=1;j<=n;j++)s=add(s,mul(dd[j],ui[n-j]));ui[n]=mul(sub(0,s),iv);}}
    // Ahat^{-1} = s^{-vd} adj*ui (valid to N-vd)
    S Ai[3][3];for(int p=0;p<3;p++)for(int q=0;q<3;q++)Ai[p][q]=sm(adj[p][q],ui);
    // mean m = -Ahat^{-1} bhat
    S m[3];for(int p=0;p<3;p++){m[p]=z;for(int q=0;q<3;q++)sa(m[p],sm(Ai[p][q],b[q]),P-1);} // s^{-vd}
    S ph=z;{ // Phi = s^{wm}(dg + bhat Ahat^-1 bhat)  (p^2=-1)
      for(int p=0;p<3;p++)sa(ph,sm(m[p],b[p]),P-1); } // s^{-vd}
    S Ph(N,0);for(int i=0;i<N;i++)Ph[i]=add(dg[i],i+vd<N?ph[i+vd]:0);
    vphi=sv(Ph)+wm; vU=vd+3*wm;
    // G_ij = V Ai V^T /2 * s^{-vd-wm}; mu_i = V m s^{-vd}+u_i
    u h=inv(2);gmin=INF;
    for(int i=0;i<9;i++){for(int j=0;j<9;j++){G[i][j]=z;for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(V[i][p]*V[j][q])sa(G[i][j],Ai[p][q],mul(h,I(V[i][p]*V[j][q])));gmin=min(gmin,sv(G[i][j]));}
      S t=z;for(int p=0;p<3;p++)if(V[i][p])sa(t,m[p],I(V[i][p]));mu[i]=z;for(int q=0;q+vd<N;q++)mu[i][q]=t[q+vd];for(int q=0;q<vd;q++)if(t[q]){puts("bad mean");return 1;}mu[i][0]=add(mu[i][0],I(V[i][3]));}
    g=max(0,-(gmin-vd-wm)); // G = s^{-g} Ghat
    sh=g-vd-wm; // Ghat = s^{sh} G
    base=0;for(int i=0;i<9;i++)base+=w[i]*nu[i];base+=-2*vU-g*nmax; // margin = base+ord(sum hat)
    if(!pass)N1=max(1,cut-base+1)+vd+max(0,-sh)+max(0,sh)+4+K;}
    int NN=max(1,cut-base+1);bool shortw=NN>N-vd;
    for(int i=0;i<9;i++)for(int j=0;j<9;j++){S t(NN,0);for(int q=0;q<NN;q++){int e=q-sh;if(e>=0&&e<N)t[q]=G[i][j][e];else if(e>=N)shortw=true;}G[i][j]=t;}
    for(int i=0;i<9;i++)mu[i].resize(NN);
    N=NN; auto sp_=[&](const S&x){vector<pair<int,u>> r;for(int q=0;q<N;q++)if(x[q])r.push_back({q,x[q]});return r;};
    vector<pair<int,u>> sG[9][9],sM[9];for(int i=0;i<9;i++){sM[i]=sp_(mu[i]);for(int j=0;j<9;j++)sG[i][j]=sp_(G[i][j]);}
    auto fm=[&](S&o,const vector<pair<int,u>>&x,const u*y,u cf,int sft){static vector<int> nz;nz.clear();for(int q=0;q<N;q++)if(y[q])nz.push_back(q);for(auto&e:x){u t=mul(e.second,cf);int e0=e.first+sft;for(int q:nz){if(q+e0>=N)break;o[q+e0]=add(o[q+e0],mul(t,y[q]));}}};
    vector<u> E((size_t)ni*N,0);E[0]=1;
    // E_a = s^{-g|a|} Ehat_a
    S q1(N),acc(N),t1(N),t2(N),py(N);
    auto addsh=[&](S&x,int n,u cf,int shf){if(!cf)return;const u*e=&E[(size_t)n*N];for(int q=0;q+shf<N;q++)if(e[q])x[q+shf]=add(x[q+shf],mul(e[q],cf));};
    for(int a=1;a<ni;a++){int i=0;while(!idx[a][i])i++;int f=dn[a*9+i];
      fill(acc.begin(),acc.end(),0);fill(py.begin(),py.end(),0);
      addsh(acc,f,I(m2[i]),g);
      const u*ef=&E[(size_t)f*N];u c0=0;(void)c0;
      fm(py,sM[i],ef,P-1,0);fm(acc,sG[i][i],ef,d,0);
      for(int j=0;j<9;j++)if(idx[f][j]){int fj=dn[f*9+j];u c2=2*idx[f][j];
        fill(t1.begin(),t1.end(),0);fill(t2.begin(),t2.end(),0);
        for(int l=0;l<9;l++){int n=up[fj*9+l];addsh(t1,n,Y[j][l],0);addsh(t2,n,R[i][j][l],0);}
        addsh(t1,fj,y0[j],g);addsh(t2,fj,r0[i][j],g);
        fill(q1.begin(),q1.end(),0);fm(q1,sG[i][j],t1.data(),c2,0);
        fm(acc,sM[i],q1.data(),1,0);fm(acc,sG[i][j],t2.data(),c2,0);}
      fm(acc,sM[i],py.data(),1,g);
      memcpy(&E[(size_t)a*N],acc.data(),8*N);}
    S res(N,0);int naive=INF;for(int t=0;t<nt;t++){int o=tot[tid[t]];addsh(res,tid[t],C[t],g*(nmax-o));
       const u*e=&E[(size_t)tid[t]*N];for(int q=0;q<N;q++)if(e[q]){naive=min(naive,q+g*(nmax-o));break;}}
    int v=sv(res);printf("%d %d %d %d %d\n",vphi,vU,naive==INF?99:base+naive,v==INF?99:base+v,(int)shortw);if(av[1]){printf("C");for(int q=0;q<K;q++)printf(" %llu",v!=INF&&v+q<N?res[v+q]:0ULL);printf(" D");for(int q=0;q<K;q++)printf(" %llu",vd+q<(int)DT.size()?DT[vd+q]:0ULL);printf(" A");for(int q=0;q<9;q++)printf(" %llu",c[q]);puts("");}fflush(stdout);
  }}
