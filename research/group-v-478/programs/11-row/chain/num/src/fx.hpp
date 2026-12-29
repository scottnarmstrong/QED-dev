// fixed point numbers: L words of 64 bits, two's complement, FR = 64*(L-1) fractional bits; sums of products are collected in 2L+1 words and cut once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <thread>
#include <atomic>
typedef unsigned long u; typedef unsigned __int128 U; typedef long long ll;
#ifndef L
#define L 5
#endif
struct N{u a[L];};
static inline bool ng(const N&x){return x.a[L-1]>>63;}
static inline void addn(N&x,const N&y){U c=0;for(int i=0;i<L;i++){c+=(U)x.a[i]+y.a[i];x.a[i]=(u)c;c>>=64;}}
static inline N negn(const N&x){N r;U c=1;for(int i=0;i<L;i++){c+=(U)~x.a[i];r.a[i]=(u)c;c>>=64;}return r;}
static inline void subn(N&x,const N&y){N z=negn(y);addn(x,z);}
static inline bool zero(const N&x){for(int i=0;i<L;i++)if(x.a[i])return false;return true;}
struct A{u a[2*L+1];void clr(){memset(a,0,sizeof a);}};
static inline void mac(A&s,const N&x,const N&y){ // s += x*y (signed)
 u p[2*L+1];memset(p,0,sizeof p);for(int i=0;i<L;i++){u c=0;u xi=x.a[i];if(!xi)continue;for(int j=0;j<L;j++){U t=(U)xi*y.a[j]+p[i+j]+c;p[i+j]=(u)t;c=(u)(t>>64);}p[i+L]=c;}
 bool nx=ng(x),ny=ng(y);if(nx){u b=0;for(int j=0;j<L;j++){U t=(U)p[L+j]-y.a[j]-b;p[L+j]=(u)t;b=(t>>64)?1:0;}}
 if(ny){u b=0;for(int j=0;j<L;j++){U t=(U)p[L+j]-x.a[j]-b;p[L+j]=(u)t;b=(t>>64)?1:0;}}
 p[2*L]=(p[2*L-1]>>63)?~0ul:0;U c=0;for(int i=0;i<=2*L;i++){c+=(U)s.a[i]+p[i];s.a[i]=(u)c;c>>=64;}}
static inline void msub(A&s,const N&x,const N&y){N z=negn(y);mac(s,x,z);}
static std::atomic<int> OVER{0};
static inline N cut(const A&s){N r;for(int i=0;i<L;i++)r.a[i]=s.a[i+L-1];u h=(r.a[L-1]>>63)?~0ul:0;if(s.a[2*L-1]!=h||s.a[2*L]!=h)OVER=1;u rd=s.a[L-2]>>63;for(int i=0;i<L&&rd;i++){r.a[i]+=rd;rd=(r.a[i]==0);}return r;}
static inline N divs(N x,u d){bool n=ng(x);if(n)x=negn(x);U r=0;for(int i=L-1;i>=0;i--){r=(r<<64)|x.a[i];x.a[i]=(u)(r/d);r%=d;}return n?negn(x):x;}
static inline N muls(const N&x,ll d){N r;bool n=d<0;u e=n?-d:d;bool m=ng(x);N y=m?negn(x):x;U c=0;for(int i=0;i<L;i++){c+=(U)y.a[i]*e;r.a[i]=(u)c;c>>=64;}if(c||(r.a[L-1]>>63))OVER=1;return n!=m?negn(r):r;}
static inline double dbl(const N&x){bool n=ng(x);N y=n?negn(x):x;double r=0;for(int i=L-1;i>=0;i--)r=r*18446744073709551616.0+(double)y.a[i];for(int i=0;i<L-1;i++)r/=18446744073709551616.0;return n?-r:r;}
struct In{FILE*f;In(const char*p){f=fopen(p,"rb");if(!f){puts("open");exit(1);}}ll i(){ll x;if(fread(&x,8,1,f)!=1){puts("read");exit(1);}return x;}void n(N*p,size_t k){if(k&&fread(p,sizeof(N),k,f)!=k){puts("read n");exit(1);}}~In(){fclose(f);}};
template<class F>void par(int nt,int n,F fn){std::atomic<int> k{0};std::vector<std::thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){for(;;){int i=k++;if(i>=n)return;fn(i);}});for(auto&x:th)x.join();}
