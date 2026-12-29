// q-adic floating numbers: x = q^v * w, w a unit known modulo q^r (r <= KD digits). h = q * unit, so v is the order in h.
// WL limbs of 64 bits; the top 16 bits of the last limb hold v and r. q^KD < 2^(64 WL - 17).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <atomic>
#include <vector>
#ifndef WL
#define WL 4
#endif
typedef unsigned long long u; typedef unsigned __int128 U;
struct B{u a[WL];}; static u Q,QI; static int KD; static B NQ,R2,ONEB; static u NI; static B QP[128];
static std::atomic<long> zstat[128], nstat[128]; static thread_local long zst[128],nst[128];
static inline void flushstat(){for(int i=0;i<128;i++){zstat[i]+=zst[i];nstat[i]+=nst[i];zst[i]=nst[i]=0;}}
static inline bool geq(const B&a,const B&b){for(int i=WL-1;i>=0;i--)if(a.a[i]!=b.a[i])return a.a[i]>b.a[i];return true;}
static inline void subb(B&a,const B&b){u c=0;for(int i=0;i<WL;i++){U t=(U)a.a[i]-b.a[i]-c;a.a[i]=(u)t;c=(u)(t>>64)&1;}}
static inline B addm(const B&a,const B&b){B r;u c=0;for(int i=0;i<WL;i++){U t=(U)a.a[i]+b.a[i]+c;r.a[i]=(u)t;c=(u)(t>>64);}if(geq(r,NQ))subb(r,NQ);return r;}
#ifdef GMPMM
// same function with the assembler routines of libgmp.so.10 (no header installed, so declared here); 2.5 times faster with 31 words
extern "C"{void __gmpn_mul_n(unsigned long*,const unsigned long*,const unsigned long*,long);unsigned long __gmpn_addmul_1(unsigned long*,const unsigned long*,long,unsigned long);unsigned long __gmpn_add_n(unsigned long*,const unsigned long*,const unsigned long*,long);}
static inline B mm(const B&x,const B&y){typedef unsigned long L;L t[2*WL],c[WL];__gmpn_mul_n(t,(const L*)x.a,(const L*)y.a,WL);for(int i=0;i<WL;i++)c[i]=__gmpn_addmul_1(t+i,(const L*)NQ.a,WL,t[i]*NI);B r;u o=__gmpn_add_n((L*)r.a,t+WL,c,WL);if(o||geq(r,NQ))subb(r,NQ);return r;}
#else
static inline B mm(const B&x,const B&y){u t[WL+2]={0};for(int i=0;i<WL;i++){u c=0;for(int j=0;j<WL;j++){U z=(U)x.a[i]*y.a[j]+t[j]+c;t[j]=(u)z;c=(u)(z>>64);}U z=(U)t[WL]+c;t[WL]=(u)z;t[WL+1]=(u)(z>>64);
  u m=t[0]*NI;U w=(U)m*NQ.a[0]+t[0];c=(u)(w>>64);for(int j=1;j<WL;j++){w=(U)m*NQ.a[j]+t[j]+c;t[j-1]=(u)w;c=(u)(w>>64);}w=(U)t[WL]+c;t[WL-1]=(u)w;t[WL]=t[WL+1]+(u)(w>>64);}
 B r;for(int i=0;i<WL;i++)r.a[i]=t[i];if(geq(r,NQ))subb(r,NQ);return r;}
#endif
static inline bool isz(const B&a){u r=0;for(int i=0;i<WL;i++)r|=a.a[i];return !r;}
static inline bool divq(const B&s,B&o){u c=0;for(int i=0;i<WL;i++){u x=s.a[i];u y=x-c;u b=x<c;u t=y*QI;o.a[i]=t;c=(u)(((U)t*Q)>>64)+b;}return c==0;}
static const u TOP=(1ULL<<48)-1;
struct V{B w; V(){memset(&w,0,sizeof w);} explicit operator bool()const{return !isz(w);} int v()const{return (int)(w.a[WL-1]>>48&255)-128;} int r()const{return (int)(w.a[WL-1]>>56);} B un()const{B x=w;x.a[WL-1]&=TOP;return x;}};
static inline V mk(int v,int r,const B&x){if(v<-120||v>120){fprintf(stderr,"valuation %d\n",v);exit(1);}V z;z.w=x;z.w.a[WL-1]|=(u)(v+128)<<48|(u)r<<56;return z;}
static inline V mul(const V&a,const V&b){if(!a||!b)return V();return mk(a.v()+b.v(),a.r()<b.r()?a.r():b.r(),mm(a.un(),b.un()));}
static inline V neg(const V&a){if(!a)return a;B x=NQ;subb(x,a.un());return mk(a.v(),a.r(),x);}
static inline V add(const V&a,const V&b){if(!a)return b;if(!b)return a;int va=a.v(),vb=b.v();if(va>vb)return add(b,a);int dv=vb-va,ra=a.r(),rb=b.r();int r=ra<dv+rb?ra:dv+rb;
 if(dv>=KD)return mk(va,r,a.un());if(dv)return mk(va,r,addm(a.un(),mm(b.un(),QP[dv])));
 B s=addm(a.un(),b.un()),t;int j=0;if(isz(s))j=KD;else while(j<r&&divq(s,t)){s=t;j++;}
 if(j>=r){zst[r]++;return V();}if(j)nst[r-j]++;return mk(va+j,r-j,s);}
static B small(u x){B r;memset(&r,0,sizeof r);r.a[0]=x;return r;}
static V num(__int128 x){if(!x)return V();bool g=x<0;U y=g?-(U)x:(U)x;int v=0;while(y%Q==0){y/=Q;v++;}B b;memset(&b,0,sizeof b);b.a[0]=(u)y;b.a[1]=(u)(y>>64);if(geq(b,NQ)){fprintf(stderr,"number too large\n");exit(1);}V z=mk(v,KD,mm(b,R2));return g?neg(z):z;}
static B plain(const V&a){return mm(a.un(),small(1));}
static u modq(const B&b){U r=0;for(int i=WL-1;i>=0;i--)r=((r<<64)|b.a[i])%Q;return (u)r;}
static V inv(const V&a){u y=modq(plain(a)),e=Q-2,b=y,r=1;for(;e;e>>=1,b=(U)b*b%Q)if(e&1)r=(U)r*b%Q;B z=mm(small(r),R2),two=mm(small(2),R2),au=a.un();for(int d=1;d<KD;d*=2){B t=mm(au,z),n=NQ;subb(n,t);z=mm(z,addm(two,n));}return mk(-a.v(),a.r(),z);}
static void qinit(u q,int k){Q=q;KD=k;if(q>>31||k>120){fprintf(stderr,"q, K\n");exit(1);}NQ=small(1);for(int i=0;i<k;i++){u c=0;for(int j=0;j<WL;j++){U t=(U)NQ.a[j]*q+c;NQ.a[j]=(u)t;c=(u)(t>>64);}if(c||NQ.a[WL-1]>>47){fprintf(stderr,"q^k too large\n");exit(1);}}
 u x=1;for(int i=0;i<7;i++)x*=2-NQ.a[0]*x;NI=-x;x=1;for(int i=0;i<7;i++)x*=2-q*x;QI=x;B r=small(1);for(int i=0;i<128*WL;i++)r=addm(r,r);R2=r;B s=small(1);QP[0]=mm(s,R2);for(int i=1;i<128;i++){if(i<k){u c=0;for(int j=0;j<WL;j++){U t=(U)s.a[j]*q+c;s.a[j]=(u)t;c=(u)(t>>64);}QP[i]=mm(s,R2);}else QP[i]=small(0);}ONEB=QP[0];}
