// matchk.cpp: explicit gamma matrices in integer dimension DIM (2,4,6,8) modulo 2^61-1 against the delivered files traces/D*.d, at random momenta. usage: matchk DIM threads [ids..]
// The index a in Q is contracted with both indices up, hence the factor g[a].
// Metric (+,-,+,-,..), real matrices of size 2^(DIM/2); p = e_0. Pauli projection written directly from link/p1/PROOF.md, section 1.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <array>
#include <fstream>
#include <sstream>
#include <iostream>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 U; const u P=(1ULL<<61)-1;
static inline u mul(u a,u b){U x=(U)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;} static inline u add(u a,u b){u c=a+b;return c>=P?c-P:c;} static inline u neg(u a){return a?P-a:0;} static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;} static u inv(u a){return pw(a,P-2);} static u num(long long x){return x<0?neg((u)(-x)%P):(u)x%P;}
int D,S,EVD; // EVD: value of d put into the file, normally D (env EVD for a control that must fail)
 typedef vector<u> Mat; static Mat Z(){return Mat(S*S,0);} static Mat id(){Mat m=Z();for(int i=0;i<S;i++)m[i*S+i]=1;return m;}
static Mat mm(const Mat&a,const Mat&b){Mat r=Z();for(int i=0;i<S;i++)for(int k=0;k<S;k++){u x=a[i*S+k];if(x)for(int j=0;j<S;j++)if(b[k*S+j])r[i*S+j]=add(r[i*S+j],mul(x,b[k*S+j]));}return r;}
static void axpy(Mat&r,u c,const Mat&a){if(c)for(int i=0;i<S*S;i++)if(a[i])r[i]=add(r[i],mul(c,a[i]));} static u tr(const Mat&a){u r=0;for(int i=0;i<S;i++)r=add(r,a[i*S+i]);return r;} static u trm(const Mat&a,const Mat&b){u r=0;for(int i=0;i<S;i++)for(int j=0;j<S;j++)if(a[i*S+j]&&b[j*S+i])r=add(r,mul(a[i*S+j],b[j*S+i]));return r;}
vector<Mat> G;vector<int> g;
void gammas(){ // pairs (sigma1, i sigma2 = eps) with string sigma3: real; sigma1^2=1, eps^2=-1
 int n=D/2;S=1<<n;auto kron=[&](vector<array<int,4>> f){Mat m=Z();for(int i=0;i<S;i++)for(int j=0;j<S;j++){int x=1;for(int k=0;k<n;k++)x*=f[k][((i>>k)&1)*2+((j>>k)&1)];m[i*S+j]=num(x);}return m;};array<int,4> I={1,0,0,1},s1={0,1,1,0},s3={1,0,0,-1},ep={0,1,-1,0};
 for(int k=0;k<n;k++)for(auto s:{s1,ep}){vector<array<int,4>> f(n,I);for(int l=0;l<k;l++)f[l]=s3;f[k]=s;G.push_back(kron(f));g.push_back(s==s1?1:-1);}
 for(int a=0;a<D;a++)for(int b=0;b<D;b++){Mat x=mm(G[a],G[b]);axpy(x,1,mm(G[b],G[a]));Mat y=Z();if(a==b)axpy(y,num(2*g[a]),id());if(x!=y){puts("clifford");exit(1);}}}
struct Job{string id,w;int gap,fam;string perm;};
int NF,L,N,n0;vector<vector<vector<long>>> DD;vector<vector<long>> cst;
int main(int c,char**v){D=atoi(v[1]);EVD=getenv("EVD")?atoi(getenv("EVD")):D;gammas();int nt=atoi(v[2]);vector<string> want;for(int i=3;i<c;i++)want.push_back(v[i]);
 string base=string(getenv("QED_WORK") && *getenv("QED_WORK") ? getenv("QED_WORK") : ".") + "/plans/v/";{ifstream f(base+"fourloop/traces/hosts.map");f>>NF>>L>>N>>n0;for(int q=0;q<NF;q++){vector<vector<long>> m(N,vector<long>(N));for(auto&r:m)for(auto&x:r)f>>x;vector<long> k(N,0);string s;for(int a=0;a<n0;a++){f>>s;k[a]=stol(s)-stol(s.substr(s.find(':')+1));}DD.push_back(m);cst.push_back(k);}}
 vector<Job> js;const bool DBG=getenv("DBG");if(DBG)js={{"x","AA",0,0,"0"},{"x","ABBA",1,0,"01"},{"x","ABAB",1,0,"01"},{"x","ABCABC",2,0,"012"}};else{ifstream f(base+"fourloop/w/bare.jobs");string id,k,w,pe;int gp,l,r,fa;while(f>>id>>k>>w>>gp>>l>>r>>fa>>pe){char b[9];sprintf(b,"D%04d",stoi(id));if(want.empty()||find(want.begin(),want.end(),id)!=want.end())js.push_back({b,w,gp,fa,pe});}}
 atomic<size_t> nx(0);mutex mu;int good=0,bad=0;vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){for(;;){size_t ji=nx++;if(ji>=js.size())return;auto&J=js[ji];u rs=88172645463325252ULL+ji*7919;auto rnd=[&](){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs%P;};
  int n=J.w.size()/2;vector<vector<u>> k(n,vector<u>(D));for(auto&x:k)for(auto&y:x)y=rnd();if(DBG){long t[4][4]={{2,1,0,3},{5,-1,0,2},{1,4,0,-2},{3,2,0,1}};for(int a=0;a<n;a++)for(int m=0;m<4;m++)k[a][m]=num(t[a][m]);}auto dot=[&](const vector<u>&a,const vector<u>&b){u r=0;for(int m=0;m<D;m++)r=add(r,g[m]>0?mul(a[m],b[m]):neg(mul(a[m],b[m])));return r;};auto slash=[&](const vector<u>&a){Mat m=Z();for(int x=0;x<D;x++)axpy(m,g[x]>0?a[x]:neg(a[x]),G[x]);return m;};
  vector<u> p(D,0);p[0]=1;vector<Mat> Sp;{vector<int> on(n,0);for(int i=0;i<2*n-1;i++){on[J.w[i]-'A']^=1;vector<u> K=p;for(int a=0;a<n;a++)if(on[a])for(int m=0;m<D;m++)K[m]=add(K[m],k[a][m]);u q=inv(add(dot(K,K),P-1));Mat s=slash(K);axpy(s,1,id());Mat r=Z();axpy(r,q,s);Sp.push_back(r);}}
  Mat H=id();axpy(H,1,G[0]);u h2=inv(2);
  // S^a-derivative pieces: left +1/2, right -1/2 : dS = -side/2 S gamma_a S, gamma_a = g_aa gamma^a
  vector<vector<Mat>> dS(2*n-1,vector<Mat>(D));for(int i=0;i<2*n-1;i++)for(int a=1;a<D;a++){Mat x=mm(mm(Sp[i],G[a]),Sp[i]);dS[i][a]=Z();axpy(dS[i][a],g[a]>0?neg(h2):h2,x);}
  u T=0,Y=0;vector<Mat> HgH(D);vector<vector<Mat>> HBH(D,vector<Mat>(D)),Q(D,vector<Mat>(D));for(int m=0;m<D;m++){Mat gm=Z();axpy(gm,num(g[m]),G[m]);HgH[m]=mm(mm(H,gm),H);for(int a=1;a<D;a++){Mat B=mm(gm,G[a]);axpy(B,P-1,mm(G[a],gm));HBH[m][a]=mm(mm(H,B),H);Q[m][a]=mm(mm(H,B),G[a]);axpy(Q[m][a],P-1,mm(mm(G[a],B),H));}}
  vector<int> idx(n,-1);auto rec=[&](auto&&self,int i,const Mat&V,const vector<Mat>&W,int mu_,bool hasW,u sg)->void{
   auto step=[&](const Mat&m,Mat&V2,vector<Mat>&W2){V2=mm(V2,m);if(hasW)for(int a=1;a<D;a++)W2[a]=mm(W2[a],m);};
   if(i==2*n){T=add(T,mul(sg,trm(HgH[mu_],V)));for(int a=1;a<D;a++){Y=add(Y,mul(sg,trm(HBH[mu_][a],W[a])));{u z=mul(sg,mul(h2,trm(Q[mu_][a],V)));Y=add(Y,g[a]>0?z:neg(z));}}return;}
   int l=J.w[i]-'A';int lo=0,hi=D;if(idx[l]>=0){lo=idx[l];hi=lo+1;}
   for(int r=lo;r<hi;r++){bool first=idx[l]<0;if(first)idx[l]=r;u s2=first&&g[r]<0?neg(sg):sg;Mat V2=V;vector<Mat> W2=W;bool hw=hasW;step(G[r],V2,W2);
    if(i==2*n-1)self(self,i+1,V2,W2,mu_,hw,s2);else{auto slot=[&](Mat&A,vector<Mat>&B,bool&hb,int side){vector<Mat> C(D);for(int a=1;a<D;a++){C[a]=Z();axpy(C[a],side>0?1:P-1,mm(A,dS[i][a]));if(hb)axpy(C[a],1,mm(B[a],Sp[i]));}A=mm(A,Sp[i]);B=C;hb=true;};
     auto cont=[&](Mat A,vector<Mat> B,bool hb,int m){self(self,i+1,A,B,m,hb,s2);};
     if(i<J.gap){slot(V2,W2,hw,1);cont(V2,W2,hw,mu_);}else if(i>J.gap){slot(V2,W2,hw,-1);cont(V2,W2,hw,mu_);}else{slot(V2,W2,hw,1);for(int m=0;m<D;m++){Mat V3=mm(V2,G[m]);vector<Mat> W3=W2;for(int a=1;a<D;a++)W3[a]=mm(W2[a],G[m]);bool h3=true;slot(V3,W3,h3,-1);cont(V3,W3,h3,m);}}}
    if(first)idx[l]=-1;}};
  rec(rec,0,id(),vector<Mat>(D),-1,false,1);
  u val=add(Y,neg(mul(num((long)(D-1)*(D-1)),T)));for(int a=0;a<n;a++)val=mul(val,inv(dot(k[a],k[a])));if(DBG){lock_guard<mutex> gd(mu);printf("%s %llu T %llu Y %llu\n",J.w.c_str(),mul(2,val),T,Y);continue;}val=mul(val,mul(num(4*16),inv(num(S)))); // file = 128(d-1)(d-2) P = 16 (Y-(d-1)^2 T), tr 1 = 4
  // labels
  vector<vector<u>> hk(L);for(int a=0;a<n;a++)hk[J.perm[a]-'0']=k[a];vector<u> in;for(int a=0;a<L;a++)for(int b=a;b<L;b++)in.push_back(neg(dot(hk[a],hk[b])));for(int a=0;a<L;a++)in.push_back(neg(dot(hk[a],p)));
  vector<vector<u>> pwv(N,vector<u>(24));for(int a=0;a<N;a++){u x=num(cst[J.fam][a]);for(int b=0;b<N;b++)x=add(x,mul(num(DD[J.fam][a][b]),in[b]));u y=inv(x);for(int e=-10;e<14;e++)pwv[a][e+10]=e>=0?pw(y,e):pw(x,-e);}
  u sum=0;long nl=0;{ifstream f(base+"fourloop/traces/"+J.id+".d");string ln;while(getline(f,ln)){istringstream q(ln);long x;q>>x;int fa;q>>fa;if(fa!=J.fam){puts("family");exit(1);}u z=1;for(int a=0;a<N;a++){q>>x;z=mul(z,pwv[a][x+10]);}int m;q>>m;u cc=0;for(int i=0;i<m;i++){long a,b,y;q>>a>>b>>y;cc=add(cc,mul(num(y),pw(EVD,a)));}sum=add(sum,mul(z,cc));nl++;}}
  lock_guard<mutex> gd(mu);if(sum==val)good++;else{bad++;printf("%s %s gap %d differs (labels %ld) ratio %llu\n",J.id.c_str(),J.w.c_str(),J.gap,nl,mul(sum,inv(val)));fflush(stdout);}}});for(auto&x:th)x.join();printf("dimension %d: files %zu equal %d different %d\n",D,js.size(),good,bad);}
