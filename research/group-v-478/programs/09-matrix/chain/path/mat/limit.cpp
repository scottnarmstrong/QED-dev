// limit.cpp: the matrix of the path at d = 4 for one z modulo p = 2^61-CC, from ordinary values of the rows at points (h_k, z).
// usage: limit FILE NT ND NHID NH NEED out threads [degfile] ; FILE, FILE.ix from gridrow ("row column" per entry; values uint64 [point][entry]); points h = 1000+379k, k=1..NH
//  rows 0..NT-1 functions, then ND derivatives, then NHID relations between the usual integrals (rows that are zero)
//  entry = rational function of h from the first NH points (smallest gap of the degrees is printed: it must be large) ; NEED = orders kept
//  T' = functions and h^-NEEDH * relations, square. Small V: columns are scaled by the order of their pole; as long as the limits are dependent, a dependent column is replaced by the combination divided by h. Then M = Q0 P0^-1.
// out: text "row column value" for the entries that are not zero
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <thread>
#include <atomic>
#include <algorithm>
#include <chrono>
#include <map>
#include <string>
#include <cstring>
using namespace std; typedef unsigned long long u;
#include <cmath>
typedef vector<u> Q; // prime: -DPR=p with p < 2^50 (products with doubles), or 2^61-CC
#ifdef PR
const u P=PR;static const double p_=(double)PR,pi_=1.0/(double)PR;static inline u mul(u a,u b){double x=(double)a,y=(double)b,h=x*y,l=fma(x,y,-h),q=floor(h*pi_),r=fma(-q,p_,h)+l;if(r<0)r+=p_;if(r>=p_)r-=p_;return (u)r;}
#else
#ifndef CC
#define CC 1
#endif
const u P=(1ULL<<61)-CC;
static inline u mul(u a,u b){unsigned __int128 z=(unsigned __int128)a*b;u lo=(u)z&((1ULL<<61)-1);u hi=(u)(z>>61);unsigned __int128 y=(unsigned __int128)hi*CC+lo;u r=((u)y&((1ULL<<61)-1))+(u)(y>>61)*CC;return r>=P?r-P:r;}
#endif
static inline u add(u a,u b){u t=a+b;return t>=P?t-P:t;} static inline u sub(u a,u b){return a>=b?a-b:a+P-b;} static inline u neg_(u a){return a?P-a:0;} u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
static void trim(Q&a){while(a.size()&&!a.back())a.pop_back();}
struct Lag{int n;Q m;vector<Q> L;Lag(const Q&x){n=x.size();m={1};for(u t:x){Q q(m.size()+1,0);for(size_t i=0;i<m.size();i++){q[i+1]=add(q[i+1],m[i]);q[i]=sub(q[i],mul(m[i],t));}m=q;}for(int k=0;k<n;k++){Q q(n);u r=0;for(int i=n;i>0;i--){r=add(mul(r,x[k]),m[i]);q[i-1]=r;}u d=0;for(int i=n-1;i>=0;i--)d=add(mul(d,x[k]),q[i]);d=pw(d,P-2);for(u&y:q)y=mul(y,d);L.push_back(q);}}
 int rat(const u*y,Q&bn,Q&bd)const{Q g(n,0);bool any=false;for(int k=0;k<n;k++)if(y[k]){any=true;for(int i=0;i<n;i++)g[i]=add(g[i],mul(y[k],L[k][i]));}if(!any)return -1;Q r0=m,r1=g,t0,t1={1};trim(r1);int best=0;while(r1.size()){int d=(int)r0.size()-(int)r1.size();if(d>best){best=d;bn=r1;bd=t1;}if(best>n/2)break;u iv=pw(r1.back(),P-2);Q t2=t0;t2.resize(max(t0.size(),t1.size()+d),0);while(r0.size()>=r1.size()){int sh=r0.size()-r1.size();u y=mul(r0.back(),iv);for(size_t i=0;i<r1.size();i++)r0[i+sh]=sub(r0[i+sh],mul(y,r1[i]));for(size_t i=0;i<t1.size();i++)t2[i+sh]=sub(t2[i+sh],mul(y,t1[i]));trim(r0);}trim(t2);swap(r0,r1);t0=t1;t1=t2;}return best;}};
template<class F>void par(int nt,size_t N,F f){atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=N)break;f(i);}});for(auto&x:th)x.join();}
int main(int c,char**v){auto t0=chrono::steady_clock::now();auto T_=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};string fn=v[1];int NT=atoi(v[2]),ND=atoi(v[3]),HH=atoi(v[4]),NH=atoi(v[5]),K=atoi(v[6]),nt=atoi(v[8]);const int OD=4,PH=getenv("PH")?atoi(getenv("PH")):6;const int NX=getenv("NX")?atoi(getenv("NX")):0,m=NT+HH+NX; // NX further rows at the end: they complete the functions to a basis where that is needed
 auto Rw=[&](int r){return r<NT?r:r>=NT+ND?r-ND:m+r-NT;}; // row in the table: functions, relations, further rows, derivatives

 vector<pair<int,int>> pat;string fi=fn;if(!fopen((fi+".ix").c_str(),"r")){fi=fn.substr(0,fn.rfind('.'));if(!fopen((fi+".ix").c_str(),"r"))fi=fi.substr(0,fi.rfind('.'));}FILE*f=fopen((fi+".ix").c_str(),"r");int a,b;while(fscanf(f,"%d %d",&a,&b)==2)pat.push_back({a,b});fclose(f);size_t N=pat.size();map<int,int> cn;int n=0;
 vector<u> V(N*NH);f=fopen(fn.c_str(),"rb");if(fread(V.data(),8,V.size(),f)!=V.size()){puts("short");return 1;}fclose(f);int bad0=0;{ // columns: at the first point the rows T and relations are eliminated; their pivot columns are used, the derivatives must vanish on all other columns too
  vector<char> nz(N,0);for(int i=0;i<NH;i++)for(size_t e=0;e<N;e++)if(V[i*N+e])nz[e]=1;map<int,int> cc;for(size_t e=0;e<N;e++)if(nz[e])cc[pat[e].second]=0;int nc=0;for(auto&x:cc)x.second=nc++;vector<int> lab(nc);for(auto&x:cc)lab[x.second]=x.first;
  auto row=Rw;int R0=m+ND;vector<Q> W(R0,Q(nc,0));for(size_t e=0;e<N;e++)if(nz[e])W[row(pat[e].first)][cc[pat[e].second]]=V[e];n=0;
  vector<int> used;for(int r=0;r<R0;r++){for(size_t k=0;k<used.size();k++){u y=W[r][used[k]];if(y){y=P-y;for(int j=0;j<nc;j++)if(W[k][j])W[r][j]=add(W[r][j],mul(y,W[k][j]));}}int q=-1;for(int j=0;j<nc;j++)if(W[r][j]){q=j;break;}if(r>=m){if(q>=0)bad0++;continue;}if(q<0&&r>=NT+HH)continue;if(q<0){printf("row %d depends on earlier rows\n",r);return 1;}u iv=pw(W[r][q],P-2);for(u&y:W[r])y=mul(y,iv);used.push_back(q);}
  for(auto&x:pat)cn[x.second]=-1;vector<int> us=used;sort(us.begin(),us.end());for(int q:us)cn[lab[q]]=n++;printf("entries %zu labels %zu, not zero %d, used %d; derivatives outside the span of the functions %d\n",N,cn.size(),nc,n,bad0);if(bad0)return 1;}
 Q xh;for(int i=1;i<=NH;i++)xh.push_back(1000+379*i);Lag A(xh);
 struct S{int val;Q s;int dn,dd,gap;Q bd;};vector<S> ser(N);
 // KNOWN=file: denominators known beforehand: "nf", nf lines "terms (h-power M-power coefficient).." , then for every line of FILE.ix the exponents "row column k (factor exponent).." ; MASS=M. Then the values times the denominator are a polynomial in h and fewer values are enough. DENS=file: denominators found, monic, lowest power first
 const char*KN=getenv("KNOWN");vector<Q> kp;vector<vector<pair<int,int>>> kx;vector<Q> kv;if(KN){u MM=strtoull(getenv("MASS"),0,10)%P;f=fopen(KN,"r");int nf;if(fscanf(f,"%d",&nf)!=1)return 1;for(int i=0;i<nf;i++){int t;if(fscanf(f,"%d",&t)!=1)return 1;Q q(16,0);while(t--){int x,y;long long w;if(fscanf(f,"%d %d %lld",&x,&y,&w)!=3)return 1;u z=w<0?P-(u)(-w)%P:(u)w%P;q[x]=add(q[x],mul(z,pw(MM,y)));}trim(q);kp.push_back(q);Q v(NH);for(int k=0;k<NH;k++){u z=0;for(int j=q.size()-1;j>=0;j--)z=add(mul(z,xh[k]),q[j]);v[k]=z;}kv.push_back(v);}map<pair<int,int>,vector<pair<int,int>>> mp;int a,b,k;while(fscanf(f,"%d %d %d",&a,&b,&k)==3){auto&z=mp[{a,b}];while(k--){int x,y;if(fscanf(f,"%d %d",&x,&y)!=2)return 1;z.push_back({x,y});}}fclose(f);kx.resize(N);for(size_t e=0;e<N;e++){auto g=mp.find(pat[e]);if(g==mp.end()){printf("no denominator for %d %d\n",pat[e].first,pat[e].second);return 1;}kx[e]=g->second;}}par(nt,(N+63)/64,[&](size_t B){Q y(NH),bn,bd;for(size_t e=B*64;e<min(N,B*64+64);e++){for(int i=0;i<NH;i++)y[i]=V[i*N+e];S&s=ser[e];if(cn.at(pat[e].second)<0){s.val=1<<20;s.gap=999;continue;}if(KN){bd={1};bool any=false;for(int i=0;i<NH;i++)any|=y[i]!=0;if(!any)s.gap=-1;else{for(auto&z:kx[e])for(int t=0;t<z.second;t++){for(int i=0;i<NH;i++)y[i]=mul(y[i],kv[z.first][i]);const Q&q=kp[z.first];Q w(bd.size()+q.size()-1,0);for(size_t i=0;i<bd.size();i++)for(size_t j=0;j<q.size();j++)w[i+j]=add(w[i+j],mul(bd[i],q[j]));bd=w;}bn.assign(NH,0);for(int k=0;k<NH;k++)if(y[k])for(int i=0;i<NH;i++)bn[i]=add(bn[i],mul(y[k],A.L[k][i]));trim(bn);s.gap=NH-(int)bn.size();}}else s.gap=A.rat(y.data(),bn,bd);if(getenv("DENS"))s.bd=bd;if(s.gap<0){s.val=1<<20;s.gap=999;continue;}int p=0,q=0;while(!bn[p])p++;while(!bd[q])q++;s.val=p-q;s.dn=bn.size()-1;s.dd=bd.size()-1;int L=K+12;u iv=pw(bd[q],P-2);s.s.assign(L,0);for(int k=0;k<L;k++){u z=p+k<(int)bn.size()?bn[p+k]:0;for(int j=1;j<=k&&q+j<(int)bd.size();j++)z=sub(z,mul(bd[q+j],s.s[k-j]));s.s[k]=mul(z,iv);}}});
 int gap=999,mn=0,md=0;for(auto&s:ser)if(s.val<1<<19){gap=min(gap,s.gap);mn=max(mn,s.dn);md=max(md,s.dd);}printf("series %.1f s; smallest gap %d, largest degrees in h: numerator %d denominator %d\n",T_(),gap,mn,md);
 if(c>9){f=fopen(v[9],"w");for(size_t e=0;e<N;e++)fprintf(f,"%d %d %d %d %d %d\n",pat[e].first,pat[e].second,ser[e].val<1<<19?ser[e].dn:-1,ser[e].val<1<<19?ser[e].dd:-1,ser[e].val<1<<19?ser[e].val:0,ser[e].gap);fclose(f);}
 if(getenv("DENS")){f=fopen(getenv("DENS"),"w");for(size_t e=0;e<N;e++)if(ser[e].val<1<<19){Q&d=ser[e].bd;u iv=pw(d.back(),P-2);fprintf(f,"%d %d",pat[e].first,pat[e].second);for(u z:d)fprintf(f," %llu",mul(z,iv));fprintf(f,"\n");}fclose(f);}
 vector<int> pole(n,-99);for(size_t e=0;e<N;e++)if(ser[e].val<1<<19&&cn[pat[e].second]>=0){int r=pat[e].first,o=-ser[e].val;if(r<NT||r>=NT+ND+HH)pole[cn[pat[e].second]]=max(pole[cn[pat[e].second]],o);else if(r>=NT+ND)pole[cn[pat[e].second]]=max(pole[cn[pat[e].second]],o+PH);}
 // X[row][col][k]: rows 0..n-1 T', then derivatives with OD orders before
 int R=m+ND,KK=K+OD;vector<u> X((size_t)R*n*KK,0);auto at=[&](int r,int j)->u*{return &X[((size_t)r*n+j)*KK];};
 for(size_t e=0;e<N;e++)if(ser[e].val<1<<19&&cn[pat[e].second]>=0){int r=pat[e].first,j=cn[pat[e].second],q=Rw(r),hd=r>=NT+ND&&r<NT+ND+HH,o=ser[e].val+pole[j]-(hd?PH:0)+OD;if(o<0){printf("a derivative has a pole that is higher by %d\n",OD-o);return 1;}u*x=at(q,j);for(int k=0;k+o<KK&&k<(int)ser[e].s.size();k++)x[k+o]=ser[e].s[k];}
 int rounds=0,left=K;Q M((size_t)m*n),I;for(;;){// column relations among the limits
  // eliminate on rows of the matrix M (rows = equations, columns = columns)
  for(int i=0;i<m;i++)for(int j=0;j<n;j++)M[(size_t)i*n+j]=at(i,j)[OD];vector<int> piv;int r=0;vector<char> isp(n,0);
  for(int j=0;j<n&&r<n;j++){int q=-1;for(int i=r;i<m;i++)if(M[(size_t)i*n+j]){q=i;break;}if(q<0)continue;if(q!=r)swap_ranges(&M[q*n],&M[q*n]+n,&M[r*n]);u iv=pw(M[r*n+j],P-2);for(int k=j;k<n;k++)M[r*n+k]=mul(M[r*n+k],iv);par(nt,m,[&](size_t i){if((int)i==r||!M[i*n+j])return;u y=neg_(M[i*n+j]);for(int k=j;k<n;k++)if(M[r*n+k])M[i*n+k]=add(M[i*n+k],mul(y,M[r*n+k]));});piv.push_back(j);isp[j]=1;r++;}
  printf("round %d rank %d of %d (%.1f s)\n",rounds,r,n,T_());fflush(stdout);if(r==n)break;if(--left<2){puts("more orders needed");return 1;}
  vector<int> fr;for(int j=0;j<n;j++)if(!isp[j])fr.push_back(j);
  par(nt,R,[&](size_t i){vector<u> z(KK);for(int g:fr){u*x=at(i,g);for(int k=0;k<KK;k++)z[k]=x[k];for(int p=0;p<r;p++){u y=M[p*n+g];if(!y)continue;y=P-y;u*w=at(i,piv[p]);for(int k=0;k<KK;k++)if(w[k])z[k]=add(z[k],mul(y,w[k]));}
    // divide by h
    for(int k=0;k+1<KK;k++)x[k]=z[k+1];x[KK-1]=0;if(z[0]||((int)i<m&&z[OD]))x[KK-1]=~0ULL;}});
  for(int i=0;i<R;i++)for(int g:fr)if(at(i,g)[KK-1]==~0ULL){printf("order lost in row %d\n",i);return 1;}rounds++;}
 long bad=0;for(int i=m;i<R;i++)for(int j=0;j<n;j++)for(int k=0;k<OD;k++)bad+=at(i,j)[k]!=0;printf("orders of the derivatives below the limit that are not zero: %ld\n",bad);if(bad){printf("row:lowest order");for(int i=m;i<R;i++){int o=OD;for(int j=0;j<n;j++)for(int k=0;k<o;k++)if(at(i,j)[k])o=k;if(o<OD)printf(" %d:%d",i-m,o-OD);}puts("");return 1;}
 // M0 P0 = Q0: solve by elimination of the columns: transpose (P0^T | Q0^T)
 vector<int> pick;{vector<Q> B;vector<int> pc;for(int i=0;i<m&&(int)pick.size()<n;i++){Q y(n);for(int j=0;j<n;j++)y[j]=at(i,j)[OD];for(size_t k=0;k<B.size();k++){u z=y[pc[k]];if(z){z=P-z;for(int j=0;j<n;j++)if(B[k][j])y[j]=add(y[j],mul(z,B[k][j]));}}int q=0;while(q<n&&!y[q])q++;if(q==n){if(i<NT+HH){printf("function %d depends on others at d = 4\n",i);return 1;}continue;}u iv=pw(y[q],P-2);for(u&z:y)z=mul(z,iv);B.push_back(y);pc.push_back(q);pick.push_back(i);}}
 {int W=n+ND;vector<u> G((size_t)n*W);for(int j=0;j<n;j++){for(int i=0;i<n;i++)G[(size_t)j*W+i]=at(pick[i],j)[OD];for(int i=0;i<ND;i++)G[(size_t)j*W+n+i]=at(m+i,j)[OD];}
  for(int j=0;j<n;j++){int q=j;while(!G[(size_t)q*W+j])q++;if(q!=j)swap_ranges(&G[(size_t)q*W],&G[(size_t)q*W]+W,&G[(size_t)j*W]);u iv=pw(G[(size_t)j*W+j],P-2);for(int k=j;k<W;k++)G[(size_t)j*W+k]=mul(G[(size_t)j*W+k],iv);par(nt,n,[&](size_t i){if((int)i==j)return;u y=G[i*W+j];if(!y)return;y=P-y;for(int k=j;k<W;k++)if(G[(size_t)j*W+k])G[i*W+k]=add(G[i*W+k],mul(y,G[(size_t)j*W+k]));});}
  f=fopen(v[7],"w");long nz=0,hz=0;for(int i=0;i<ND;i++)for(int j=0;j<n;j++){u y=G[(size_t)j*W+n+i];if(y){fprintf(f,"%d %d %llu\n",i,j,y);nz++;hz+=j>=NT;}}fclose(f);printf("entries of the matrix %ld, in the columns of relations and further rows %ld; total %.1f s\n",nz,hz,T_());}
}
