// trapezoidal rule on a lattice in log parameters; block flood fill.  usage: exe h eps map shift R ; prints integral
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <unordered_set>
#include <algorithm>
#include <cstdint>
#include <cstring>
using namespace std;
template<class T> inline T ipow(T x,int n){T r=T(1);while(n){if(n&1)r=r*x;x=x*x;n>>=1;}return r;}
inline double fab_(double x){return fabs(x);}
#include "dd.h"
#ifndef REAL
#define REAL double
#endif
inline double lo(double x){return x;} inline double lo(dd x){return x.h;}
#include HDR
const int D=DIM-1,B=4;
int main(int c,char**v){ if(c==2){ double a[5]; while(true){ for(int i=0;i<DIM;i++)if(scanf("%lf",a+i)!=1)return 0; REAL A_[5],S_,c_,m_; for(int i=0;i<DIM;i++)A_[i]=REAL(a[i]); dens<REAL>(A_,S_,c_,m_); printf("%.17g\n",lo(S_)); } }
 double h=atof(v[1]),eps=atof(v[2]); int mp=atoi(v[3]); double sh=atof(v[4]),Rm=c>5?atof(v[5]):1e9;
  // x_i = sum M[i][j] u_j ; last parameter has x=0 (then all shifted so that max = 0)
  double M[4][4]={}; for(int i=0;i<D;i++)M[i][i]=1; double det=1;
  if(mp==1){ // shear: unimodular but not an integer matrix
    M[0][1]=0.37;M[1][2]=-0.29;M[2][0]=0.41; if(D==4){M[2][3]=0.23;M[3][0]=-0.31;} }
  if(mp==2){ double a=1.15; for(int i=0;i<D;i++)M[i][i]=(i%2?a:0.9); M[0][D-1]=0.5;M[D-1][1]=-0.35; }
  {double Q[4][4];memcpy(Q,M,sizeof M);det=1;for(int i=0;i<D;i++){int p=i;for(int r=i;r<D;r++)if(fabs(Q[r][i])>fabs(Q[p][i]))p=r;if(p!=i){for(int k=0;k<D;k++)swap(Q[p][k],Q[i][k]);det=-det;}det*=Q[i][i];for(int r=i+1;r<D;r++){double f=Q[r][i]/Q[i][i];for(int k=i;k<D;k++)Q[r][k]-=f*Q[i][k];}}}
  auto key=[&](const int*b){uint64_t k=0;for(int i=0;i<D;i++)k=k<<16|(uint16_t)(b[i]+20000);return k;};
  unordered_set<uint64_t> seen; vector<array<int,4>> st; array<int,4> z{}; for(int s=-2;s<=2;s++)for(int i=0;i<D;i++){array<int,4> q{};q[i]=s;if(seen.insert(key(q.data())).second)st.push_back(q);}
  double sum=0,comp=0,abssum=0,edge=0,worst0=0,noise=0; long n=0,nb=0; int NP=1;for(int i=0;i<D;i++)NP*=B;
  while(!st.empty()){ auto b=st.back();st.pop_back();nb++; double mx=0,bs=0; bool out=false;
    for(int p=0;p<NP;p++){ double u[4],x[5]; int q=p; for(int i=0;i<D;i++){u[i]=h*(b[i]*B+q%B)+sh*h*(0.31+0.17*i);q/=B;} double m=0; for(int i=0;i<D;i++){x[i]=0;for(int j=0;j<D;j++)x[i]+=M[i][j]*u[j];m=max(m,x[i]);if(fabs(x[i])>Rm)out=true;} x[D]=0; double a[5]; for(int i=0;i<=D;i++)a[i]=exp(x[i]-m);
      double S,c0,mag; {REAL A_[5],S_,c_,m_; for(int i=0;i<=D;i++)A_[i]=REAL(a[i]); dens<REAL>(A_,S_,c_,m_); S=lo(S_);c0=lo(c_);mag=lo(m_);} if(!(S==S)){fprintf(stderr,"nan at");for(int i=0;i<=D;i++)fprintf(stderr," %g",a[i]);fprintf(stderr,"\n");return 1;} bs+=S; mx=max(mx,fabs(S)); abssum+=fabs(S); noise+=mag*mag; if(mag>0)worst0=max(worst0,fabs(c0)); n++; }
    double y=bs-comp,t=sum+y;comp=(t-sum)-y;sum=t;
    if(mx>eps&&!out)for(int i=0;i<D;i++)for(int s=-1;s<=1;s+=2){auto q=b;q[i]+=s;if(seen.insert(key(q.data())).second)st.push_back(q);} else edge+=fabs(bs); }
  double w=pow(h,D)*fabs(det); printf("h %g eps %g map %d shift %g R %g : I = %.12f  | abs %.4f edge %.2e rounding est %.1e max|sum c0| %.1e points %ld\n",h,eps,mp,sh,Rm,sum*w,abssum*w,edge*w,sqrt(noise)*(sizeof(REAL)>8?1e-31:1.1e-16)*w,worst0,n); }
