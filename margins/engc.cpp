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
S sm(const S&a,const S&b){S r(N,0);vector<int> z;for(int j=0;j<N;j++)if(b[j])z.push_back(j);for(int i=0;i<N;i++)if(a[i])for(int j:z){if(i+j>=N)break;r[i+j]=add(r[i+j],mul(a[i],b[j]));}return r;}
void sa(S&a,const S&b,u c=1){for(int i=0;i<N;i++)if(b[i])a[i]=add(a[i],mul(b[i],c));}
int sv(const S&a){for(int i=0;i<N;i++)if(a[i])return i;return INF;}
struct La{int v;S c;};                  // Laurent, relative window N
int ORD[9]={0,1,2,3,4,5,6,7,8};int pick(const array<int,9>&a){for(int k=0;k<9;k++)if(a[ORD[k]])return ORD[k];return -1;}
int main(int ac,char**av){ (void)ac;
  int V[9][4],m2[9],nu[9];u d;int nt; if(getenv("ORD"))for(int k=0;k<9;k++)ORD[k]=getenv("ORD")[k]-'0';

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
  vector<char> need(ni,0);{vector<int> st;for(int t:tid)if(!need[t]){need[t]=1;st.push_back(t);}
   auto pu=[&](int n){if(n>=0&&!need[n]){need[n]=1;st.push_back(n);}};
   while(st.size()){int a=st.back();st.pop_back();int i=pick(idx[a]);if(i<0)continue;int f=dn[a*9+i];pu(f);for(int j=0;j<9;j++)if(idx[f][j]){int fj=dn[f*9+j];pu(fj);for(int l=0;l<9;l++)if(Y[j][l]||R[i][j][l])pu(up[fj*9+l]);}}
   if(getenv("DBG")){int z=0;for(char x:need)z+=x;fprintf(stderr,"need %d of %d\n",z,ni);}}
  int w[9],cut;unsigned seed;
  int K=4;ll Mm;int X;while(scanf("%d %u %lld %d",&cut,&seed,&Mm,&X)==4){auto keep=[&](ll x){if(!Mm)return true;for(int l=0;l<4&&x;l++){ll r=((x%Mm)+Mm)%Mm;if(r>=Mm-Mm/4)r-=Mm;if(r>(l?X/2:X))return false;x=(x-r)/Mm;}return true;};for(int&x:w)scanf("%d",&x);
    srand48(seed);u c[9];for(u&x:c){x=1+(((u)lrand48()<<30)^lrand48())%(P-1);}for(u&x:c){ll mu_;scanf("%lld",&mu_);x=mul(x,I(mu_));}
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
    S ui(N,0);{S dd(N,0);for(int i=0;i+vd<N;i++)dd[i]=det[i+vd];u iv=inv(dd[0]);ui[0]=iv;vector<int> dz;for(int j=1;j<N;j++)if(dd[j])dz.push_back(j);for(int n=1;n<N;n++){u s=0;for(int j:dz){if(j>n)break;if(ui[n-j])s=add(s,mul(dd[j],ui[n-j]));}ui[n]=keep((ll)n-vd-3*wm)?mul(sub(0,s),iv):0;}}
    // Ahat^{-1} = s^{-vd} adj*ui (valid to N-vd)
    S Ai[3][3];for(int p=0;p<3;p++)for(int q=0;q<3;q++){Ai[p][q]=sm(adj[p][q],ui);for(int e=0;e<N;e++)if(Ai[p][q][e]&&!keep((ll)e-vd-wm))Ai[p][q][e]=0;}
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
    vector<pair<int,u>> sG[9][9],sM[9];for(int i=0;i<9;i++){for(int q=0;q<N;q++)if(!keep(q))mu[i][q]=0;sM[i]=sp_(mu[i]);for(int j=0;j<9;j++)sG[i][j]=sp_(G[i][j]);}
    typedef vector<pair<int,u>> SP; struct Sc{vector<u> v;vector<char> f;vector<int> t;};
    auto mk=[&](){Sc c;c.v.assign(N,0);c.f.assign(N,0);return c;}; Sc acc=mk(),t1=mk(),t2=mk(),q1=mk(),py=mk();
    auto put=[&](Sc&c,int q,u x){if(!c.f[q]){c.f[q]=1;c.t.push_back(q);c.v[q]=x;}else c.v[q]=add(c.v[q],x);};
    auto take=[&](Sc&c,int od){SP r;r.reserve(c.t.size());for(int q:c.t){if(c.v[q]&&keep((ll)q-(ll)g*od))r.push_back({q,c.v[q]});c.f[q]=0;c.v[q]=0;}c.t.clear();return r;};
    auto fm=[&](Sc&o,const SP&x,const SP&y,u cf,int sft){for(auto&e:x){int e0=e.first+sft;if(e0>=N)continue;u t=mul(e.second,cf);for(auto&z:y){if(z.first+e0>=N)continue;put(o,z.first+e0,mul(t,z.second));}}};
    vector<SP> E(ni);E[0]={{0,1}};
    auto addsh=[&](Sc&x,int n,u cf,int shf){if(!cf||n<0)return;for(auto&e:E[n]){if(e.first+shf>=N)continue;put(x,e.first+shf,mul(e.second,cf));}};
    for(int a=1;a<ni;a++){if(!need[a])continue;int i=pick(idx[a]);int f=dn[a*9+i];
      addsh(acc,f,I(m2[i]),g);
      fm(py,sM[i],E[f],P-1,0);fm(acc,sG[i][i],E[f],d,0);
      for(int j=0;j<9;j++)if(idx[f][j]&&(sG[i][j].size())){int fj=dn[f*9+j];u c2=2*idx[f][j];
        for(int l=0;l<9;l++){int n=up[fj*9+l];addsh(t1,n,Y[j][l],0);addsh(t2,n,R[i][j][l],0);}
        addsh(t1,fj,y0[j],g);addsh(t2,fj,r0[i][j],g);
        SP T1=take(t1,tot[f]),T2=take(t2,tot[f]);
        fm(q1,sG[i][j],T1,c2,0);SP Q=take(q1,tot[a]);
        fm(acc,sM[i],Q,1,0);fm(acc,sG[i][j],T2,c2,0);
        }
      SP p2=take(py,tot[f]);fm(acc,sM[i],p2,1,g);
      E[a]=take(acc,tot[a]);}
    if(getenv("DBG")){size_t z=0,mx=0;for(auto&e:E){z+=e.size();mx=max(mx,e.size());}fprintf(stderr,"g %d N %d N1 %d base %d nnzE %zu max %zu nzG %zu %zu mu %zu\n",g,N,N1,base,z/ni,mx,sG[4][4].size(),sG[3][5].size(),sM[4].size());}
    S res(N,0);int naive=INF;for(int t=0;t<nt;t++){int o=tot[tid[t]];for(auto&e:E[tid[t]]){int q=e.first+g*(nmax-o);naive=min(naive,q);if(q<N)res[q]=add(res[q],mul(e.second,C[t]));}}
    if(Mm)for(int q=0;q<N;q++)if(res[q]){ll x=(ll)base+q;for(int l=0;l<4&&x;l++){ll r=((x%Mm)+Mm)%Mm;if(r>=Mm-Mm/4)r-=Mm;if(r>(l?0:4)){res[q]=0;break;}x=(x-r)/Mm;}}
    if(getenv("COLS")){for(int t=0;t<nt;t++){int o=tot[tid[t]];printf("%d",t);for(auto&e:E[tid[t]]){int q=base+e.first+g*(nmax-o);if(q<cut)printf(" %d:%llu",q,mul(e.second,1));}puts("");}puts("END");fflush(stdout);continue;}
    int v=sv(res);printf("%d %d %d %d %d\n",vphi,vU,naive==INF?99:base+naive,v==INF?99:base+v,(int)shortw);if(av[1]){printf("C");for(int q=0;q<K;q++)printf(" %llu",v!=INF&&v+q<N?res[v+q]:0ULL);printf(" D");for(int q=0;q<K;q++)printf(" %llu",vd+q<(int)DT.size()?DT[vd+q]:0ULL);printf(" A");for(int q=0;q<9;q++)printf(" %llu",c[q]);puts("");}fflush(stdout);
  }}
