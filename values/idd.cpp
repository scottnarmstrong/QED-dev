// integ TABLE LOG2N SEED CUTRATIO WSCALE : tropical-sector Monte Carlo of the subtracted projective integral
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <cmath>
#include <random>
#include <algorithm>
#include <array>
using namespace std; typedef double D; typedef vector<int> VI;
struct Fo{int sg;int ex[3];VI lev,phl;struct M{int c,y,p,m,z;D v;};vector<M> t;vector<VI> cs,ys;vector<vector<array<int,2>>> ps;VI cN;};
int n,NE,NL;vector<VI> L;vector<Fo> F;vector<vector<D>> SB;vector<array<int,3>> ZZ; D lastabs; bool WB=false; int only=-1;
template<class T>int id(vector<T>&v,const T&x){for(size_t i=0;i<v.size();i++)if(v[i]==x)return i;v.push_back(x);return v.size()-1;}
D gam(int k){D r=1;for(int i=2;i<k;i++)r*=i;return r;}

struct DD{double h,l;DD(double a=0,double b=0):h(a),l(b){}};
static inline DD nz_(double a,double b){double s=a+b;return DD(s,b-(s-a));}
static inline DD operator+(DD a,DD b){double s=a.h+b.h,v=s-a.h,e=(a.h-(s-v))+(b.h-v);double t=a.l+b.l,w=t-a.l,f=(a.l-(t-w))+(b.l-w);e+=t;DD r=nz_(s,e);return nz_(r.h,r.l+f);}
static inline DD operator-(DD a){return DD(-a.h,-a.l);} static inline DD operator-(DD a,DD b){return a+(-b);}
static inline DD operator*(DD a,DD b){double p=a.h*b.h,e=fma(a.h,b.h,-p)+(a.h*b.l+a.l*b.h);return nz_(p,e);}
static inline DD operator/(DD a,DD b){double q=a.h/b.h;DD r=a-b*DD(q);double q2=r.h/b.h;r=r-b*DD(q2);double q3=r.h/b.h;return nz_(q,q2)+DD(q3);}
static inline DD&operator+=(DD&a,DD b){return a=a+b;} static inline DD&operator*=(DD&a,DD b){return a=a*b;} static inline DD&operator/=(DD&a,DD b){return a=a/b;}
static inline DD fabs(DD a){return a.h<0?-a:a;} static inline double hi(DD a){return a.h;} static inline double hi(double a){return a;}
vector<vector<DD>> SBd; long ndd=0; double shift=0;
typedef map<vector<int>,double> PM; struct PO{vector<double> c;vector<array<int,4>> ix;};   // exact integer polynomials in the parameters, sorted index lists
void addm(PM&p,vector<int> k,double c){sort(k.begin(),k.end());double&x=p[k];x+=c;if(x==0)p.erase(k);}
PO mk(const PM&p){PO r;for(auto&q:p){array<int,4> a={-1,-1,-1,-1};for(size_t i=0;i<q.first.size();i++)a[i]=q.first[i];r.c.push_back(q.second);r.ix.push_back(a);}return r;}
struct GP{PO U[3],Ph[3],y[8],C[8][8],z[256];bool has[3];};vector<GP> gp;
template<class R> R ev(const PO&p,const R*x){R s=0;for(size_t i=0;i<p.c.size();i++){R t=R(p.c[i])*x[p.ix[i][0]];for(int k=1;k<4&&p.ix[i][k]>=0;k++)t*=x[p.ix[i][k]];s+=t;}return s;}
GP prep(Fo&f){GP G; for(int q=0;q<=2;q++){vector<int> g;for(int i=0;i<n;i++)if(f.phl[i]==q)g.push_back(i);int k=g.size();G.has[q]=k;if(!k)continue; vector<int> id;vector<VI> v; for(int a=0;a<k;a++){VI e(k);e[a]=1;id.push_back(g[a]);v.push_back(e);} vector<int> E;for(int e=0;e<NE;e++)if(f.lev[e]==q){VI r;for(int a:g)r.push_back(L[e][a]);id.push_back(n+e);v.push_back(r);E.push_back(e);}
  int M=id.size();auto det3=[](const VI&a,const VI&b,const VI&c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);};auto det2=[](const VI&a,const VI&b){return a[0]*b[1]-a[1]*b[0];};
  PM U;map<pair<int,int>,PM> Q; auto lv=[&](int e){VI r;for(int a:g)r.push_back(L[e][a]);return r;};
  if(k==1){for(int a=0;a<M;a++)addm(U,{id[a]},v[a][0]*v[a][0]);for(int e:E)for(int h:E)addm(Q[{e,h}],{},lv(e)[0]*lv(h)[0]);}
  if(k==2){for(int a=0;a<M;a++)for(int b=a+1;b<M;b++){int d=det2(v[a],v[b]);if(d)addm(U,{id[a],id[b]},d*d);}for(int e:E)for(int h:E)for(int a=0;a<M;a++){int d=det2(lv(e),v[a])*det2(lv(h),v[a]);if(d)addm(Q[{e,h}],{id[a]},d);}}
  if(k==3){for(int a=0;a<M;a++)for(int b=a+1;b<M;b++)for(int c=b+1;c<M;c++){int d=det3(v[a],v[b],v[c]);if(d)addm(U,{id[a],id[b],id[c]},d*d);}for(int e:E)for(int h:E)for(int a=0;a<M;a++)for(int b=a+1;b<M;b++){int d=det3(lv(e),v[a],v[b])*det3(lv(h),v[a],v[b]);if(d)addm(Q[{e,h}],{id[a],id[b]},d);}}
  auto mul=[](const PM&p,int x,double c,PM&r){for(auto&t:p){auto z=t.first;z.push_back(x);addm(r,z,t.second*c);}};
  G.U[q]=mk(U);PM P;if(f.ex[q]){for(int a:g)addm(P,{a},1);}else for(int e:E)for(int h:E){PM t;mul(Q[{e,h}],n+e,1,t);mul(t,n+h,1,P);}G.Ph[q]=mk(P);
  for(int e:E){PM y=U;for(int h:E)mul(Q[{e,h}],n+h,-1,y);G.y[e]=mk(y);for(int h:E)G.C[e][h]=mk(Q[{e,h}]);}
  for(size_t i=0;i<ZZ.size();i++)if(ZZ[i][0]>=0&&ZZ[i][1]>=0&&f.lev[ZZ[i][1]]==q){PM z;for(auto&t:U)addm(z,t.first,60.*ZZ[i][2]*t.second);for(int h:E)mul(Q[{ZZ[i][1],h}],n+h,-round(60*SB[ZZ[i][0]][h]),z);G.z[i]=mk(z);}}
 return G;}
template<class R> R evk(const PO&p,const R*x){if(p.ix.size()&&p.ix[0][0]<0)return R(p.c[0]);return ev(p,x);}
template<class R> R evalT(int fi,const R*ph,double&LA){Fo&f=F[fi];GP&G=gp[fi];R U=1,Phi=0,Uq[3],y[8],C[8][8];for(int q=0;q<3;q++){if(!G.has[q])continue;Uq[q]=ev(G.U[q],ph);U*=Uq[q];Phi+=f.ex[q]?ev(G.Ph[q],ph):ev(G.Ph[q],ph)/Uq[q];}
 const R*el=ph+n;for(int e=0;e<NE;e++){int q=f.lev[e];if(!G.has[q])continue;y[e]=ev(G.y[e],ph)/Uq[q];for(int h=e;h<NE;h++)if(f.lev[h]==q)C[e][h]=C[h][e]=evk(G.C[e][h],ph)/(R(2)*Uq[q]);}
 static thread_local vector<R> cw,yw,pw; cw.assign(f.cs.size(),1);yw.assign(f.ys.size(),1);pw.assign(f.ps.size(),1);
 for(size_t i=0;i<f.cs.size();i++)for(int e=0;e<NE;e++){R r=1;for(int k=1;k<f.cs[i][e];k++)r*=el[e]/R(k);cw[i]*=r;}
 for(size_t i=0;i<f.ys.size();i++)for(int e=0;e<NE;e++)for(int k=0;k<f.ys[i][e];k++)yw[i]*=y[e];
 for(size_t i=0;i<f.ps.size();i++)for(auto&q:f.ps[i])pw[i]*=C[q[0]][q[1]];
 R pf[16];pf[0]=1;for(int i=1;i<16;i++)pf[i]=pf[i-1]/Phi; R s=0,ab=0;static thread_local vector<R> zw;zw.resize(ZZ.size());for(size_t i=0;i<ZZ.size();i++){int l=ZZ[i][1];zw[i]=ZZ[i][0]<0?R(1):l<0?R(.5)*R(ZZ[i][2]):G.has[f.lev[l]]?ev(G.z[i],ph)/(R(120)*Uq[f.lev[l]]):R(0);}
 for(auto&m:f.t){R t=R(m.v)*cw[m.c]*yw[m.y]*pw[m.p]*pf[m.m]*zw[m.z]; s+=t;ab+=fabs(t);}
 LA=max(LA,hi(ab/(U*U))); return R(f.sg)*s/(U*U);}

D total(const D*x){lastabs=0;D s=0;for(size_t i=0;i<F.size();i++)s+=evalT<D>(i,x,lastabs);D p=1;for(int i=0;i<NL;i++)p*=x[i];
 if(!(fabs(s)*1e8>lastabs)){ndd++;DD z[8];for(int i=0;i<NL;i++)z[i]=DD(x[i]);double la=0;DD q=0;for(size_t i=0;i<F.size();i++)q+=evalT<DD>(i,z,la);s=q.h;lastabs=la*1e-13;} else lastabs=0; lastabs*=p;return s*p;}
int main(int c,char**v){D CAP=c>6?atof(v[6]):3.;ifstream f(v[1]);int nf,nsb;f>>n>>NE>>nf>>nsb;NL=n+NE;L.assign(NE,VI(n));for(auto&r:L)for(int&x:r)f>>x;SB.assign(nsb,vector<D>(NE));for(auto&r:SB)for(D&x:r){std::string q;f>>q;x=stod(q);}
 for(int i=0;i<nf;i++){Fo o;int T;f>>o.sg>>T;o.lev.resize(NE);o.phl.resize(n);for(int&x:o.lev)f>>x;for(int&x:o.phl)f>>x;for(int&x:o.ex)f>>x;while(T--){VI a(NE),y(NE);for(int&x:a)f>>x;for(int&x:y)f>>x;int k;f>>k;vector<array<int,2>> p(k);for(auto&q:p)f>>q[0]>>q[1];array<int,3> z;for(int&x:z)f>>x;std::string sv;f>>sv;D w=stod(sv);int N=n;for(int x:a)N+=x;int m=N-2*n-k;if(m<=0){cerr<<"degree 0 term "<<w<<endl;continue;}
   o.t.push_back({id(o.cs,a),id(o.ys,y),id(o.ps,p),m,id(ZZ,z),w*gam(m)});}F.push_back(o);}
 for(auto&r:SB){vector<DD> w;for(D x:r){double k=round(x*60);if(fabs(k/60-x)>1e-12)abort();w.push_back(DD(k)/DD(60));}SBd.push_back(w);}
 if(ZZ.size()>256)abort();for(auto&f:F)gp.push_back(prep(f)); if(1){std::string s;D ww,tt;while(cin>>s>>ww>>tt){D x[8];for(int i=0;i<NL;i++)cin>>x[i];printf("%.12e\n",ww*total(x));}return 0;} int lg=atoi(v[2]);unsigned seed=atoi(v[3]);D cut=atof(v[4]),ws=atof(v[5]);

 int full=(1<<NL)-1;vector<D> om(1<<NL,1),J(1<<NL,0);mt19937_64 r0(777);uniform_real_distribution<D> u01(0,1);
 D mn=99;int mg=0;for(int g=1;g<full;g++){vector<D> sl;for(int t=0;t<9;t++){D x[8],z[8];for(int i=0;i<NL;i++)x[i]=exp(2*(u01(r0)-.5));D a[2];int k=0;for(D rho:{1e-3,1e-5}){for(int i=0;i<NL;i++)z[i]=x[i]*((g>>i&1)?rho:1);a[k++]=fabs(total(z))+1e-300;}sl.push_back(log(a[0]/a[1])/log(100.));}
   sort(sl.begin(),sl.end());D s=sl[4];if(s<mn){mn=s;mg=g;}om[g]=min(CAP,max(.25,s*ws));if(c>7)printf("%d %.3f\n",g,s);}
 printf("%s min median slope %.3f at subset %d\n",v[1],mn,mg);
 J[0]=1;for(int g=1;g<=full;g++)for(int i=0;i<NL;i++)if(g>>i&1)J[g]+=J[g^(1<<i)]/(g==(1<<i)?1:om[g^(1<<i)]);
 long N=1L<<lg;int B=64;vector<D> bs;D S2=0,big=0,zer=0,zmax=0;long nz=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:S2,zer,nz) reduction(max:big,zmax)
 for(int b=0;b<B;b++){mt19937_64 r(seed*1000003UL+b);D s=0;for(long i=0;i<N/B;i++){D x[8],k=1,q=1;int g=full;while(g){D u=u01(r)*J[g];int e=-1;for(int j=0;j<NL;j++)if(g>>j&1){e=j;int h=g^(1<<j);u-=J[h]/(h?om[h]:1);if(u<0)break;}x[e]=k;g^=1<<e;if(g){D xi=u01(r);if(xi<1e-300)xi=1e-300;q*=xi;k*=pow(xi,1/om[g]);}}
    if(k<1e-60){nz++;continue;} D w=J[full]/q;D t=total(x);if(fabs(t)*cut<lastabs||!isfinite(t)){nz++;D z=isfinite(t)?fabs(t)*w:0;zer+=z;zmax=max(zmax,z);continue;}t*=w;s+=t;S2+=t*t;big=max(big,fabs(t));}
   #pragma omp critical
   bs.push_back(s*B/N);}
 D m=0;for(D x:bs)m+=x/B;D e=0;for(D x:bs)e+=(x-m)*(x-m);printf("value %.6f +- %.6f (MC %.6f) largest/total-share %.2e zeroed %.2e of points, their |w| sum %.2e dd-share %.2e\n",m,sqrt(e/B/(B-1)),sqrt((S2/N-m*m)/N),big/N/fabs(m),(D)nz/N,zer/N,(double)ndd/N);}
