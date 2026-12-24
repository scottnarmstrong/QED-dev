#pragma once
#include <cmath>
struct dd{double h,l;dd(){} dd(double a):h(a),l(0){} dd(int a):h(a),l(0){} dd(double a,double b):h(a),l(b){}};
inline dd qts(double a,double b){double s=a+b;return dd(s,b-(s-a));}
inline dd ts(double a,double b){double s=a+b,z=s-a;return dd(s,(a-(s-z))+(b-z));}
inline dd operator+(dd a,dd b){dd s=ts(a.h,b.h),t=ts(a.l,b.l);s.l+=t.h;s=qts(s.h,s.l);s.l+=t.l;return qts(s.h,s.l);}
inline dd operator-(dd a){return dd(-a.h,-a.l);}
inline dd operator-(dd a,dd b){return a+(-b);}
inline dd operator*(dd a,dd b){double p=a.h*b.h,e=std::fma(a.h,b.h,-p);e+=a.h*b.l+a.l*b.h;return qts(p,e);}
inline dd operator/(dd a,dd b){double q=a.h/b.h;dd r=a-b*dd(q);double q2=r.h/b.h;r=r-b*dd(q2);double q3=r.h/b.h;return qts(q,q2)+dd(q3);}
inline dd log(dd a){return dd(std::log(a.h))+dd(a.l/a.h);}
inline dd fab_(dd a){return a.h<0?-a:a;}
