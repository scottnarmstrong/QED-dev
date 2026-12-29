// numbers modulo 2^61-1 (same interface as qnum.hpp)
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef unsigned long long u; typedef unsigned __int128 U; static const u MP=(1ULL<<61)-1;
struct V{u w;V():w(0){}explicit operator bool()const{return w!=0;}int v()const{return 0;}int r()const{return 9;}};
static inline V mkp(u x){V z;z.w=x;return z;}
static inline V mul(const V&a,const V&b){U x=(U)a.w*b.w;u r=(u)(x&MP)+(u)(x>>61);return mkp(r>=MP?r-MP:r);}
static inline V add(const V&a,const V&b){u c=a.w+b.w;return mkp(c>=MP?c-MP:c);}
static inline V neg(const V&a){return mkp(a.w?MP-a.w:0);}
static V num(__int128 x){__int128 y=x%(__int128)MP;return mkp(y<0?(u)(y+MP):(u)y);}
static V inv(const V&a){u e=MP-2;V x=a,y=num(1);for(;e;e>>=1,x=mul(x,x))if(e&1)y=mul(y,x);return y;}
static void qinit(u,int){} static inline void flushstat(){}
