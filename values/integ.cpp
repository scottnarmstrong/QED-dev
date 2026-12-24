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
struct Fo{int sg;VI lev,phl;struct M{int c,y,p,m,z;D v;};vector<M> t;vector<VI> cs,ys;vector<vector<array<int,2>>> ps;VI cN;};
int n,NE,NL;vector<VI> L;vector<Fo> F;vector<vector<D>> SB;vector<array<int,3>> ZZ; D lastabs; bool WB=false; int only=-1;
template<class T>int id(vector<T>&v,const T&x){for(size_t i=0;i<v.size();i++)if(v[i]==x)return i;v.push_back(x);return v.size()-1;}
D gam(int k){D r=1;for(int i=2;i<k;i++)r*=i;return r;}
D evalF(Fo&f,const D*ph,const D*el){ D U=1,Phi=0; D y[8],C[8][8],Zs[8][8]; for(int e=0;e<NE;e++)y[e]=0;
 for(int q=0;q<=2;q++){ int g[3],k=0; for(int i=0;i<n;i++)if(f.phl[i]==q)g[k++]=i; if(!k)continue; D A[3][3]={},v[3]={}; for(int a=0;a<k;a++){A[a][a]+=ph[g[a]]; for(int e=0;e<NE;e++)if(f.lev[e]==q&&L[e][g[a]]){v[a]+=el[e];for(int b=0;b<k;b++)if(L[e][g[b]])A[a][b]+=el[e];}}
  D I[3][3],det; if(k==1){det=A[0][0];I[0][0]=1/det;} else if(k==2){det=A[0][0]*A[1][1]-A[0][1]*A[1][0];I[0][0]=A[1][1]/det;I[1][1]=A[0][0]/det;I[0][1]=I[1][0]=-A[0][1]/det;}
  else{for(int a=0;a<3;a++)for(int b=0;b<3;b++){int a1=(a+1)%3,a2=(a+2)%3,b1=(b+1)%3,b2=(b+2)%3;I[b][a]=A[a1][b1]*A[a2][b2]-A[a1][b2]*A[a2][b1];}det=A[0][0]*I[0][0]+A[0][1]*I[1][0]+A[0][2]*I[2][0];for(auto&r:I)for(D&x:r)x/=det;}
  U*=det; D m[3]={};for(int a=0;a<k;a++)for(int b=0;b<k;b++)m[a]+=I[a][b]*v[b];
  if(q==0)for(int a=0;a<k;a++)Phi+=m[a]*v[a]; else for(int a=0;a<k;a++)Phi+=ph[g[a]];
  if(q==0)for(int s=0;s<2*n-1;s++){D w[3]={},mz[3]={};for(int a=0;a<k;a++)for(int e=0;e<NE;e++)if(f.lev[e]==0&&L[e][g[a]])w[a]+=el[e]*SB[s][e]/2;for(int a=0;a<k;a++)for(int b=0;b<k;b++)mz[a]+=I[a][b]*w[b];for(int e=0;e<NE;e++){D t=0;for(int a=0;a<k;a++)if(L[e][g[a]])t+=mz[a];Zs[s][e]=-t;}}
  for(int e=0;e<NE;e++)if(f.lev[e]==q){D s=0;for(int a=0;a<k;a++)if(L[e][g[a]])s+=m[a];y[e]=q?0:1-s;for(int h=0;h<NE;h++)if(f.lev[h]==q){D c=0;for(int a=0;a<k;a++)for(int b=0;b<k;b++)if(L[e][g[a]]&&L[h][g[b]])c+=I[a][b];C[e][h]=c/2;}}}
 static thread_local vector<D> cw,yw,pw; cw.assign(f.cs.size(),1);yw.assign(f.ys.size(),1);pw.assign(f.ps.size(),1);
 for(size_t i=0;i<f.cs.size();i++)for(int e=0;e<NE;e++){D r=1;for(int k=1;k<f.cs[i][e];k++)r*=el[e]/k;cw[i]*=r;}
 for(size_t i=0;i<f.ys.size();i++)for(int e=0;e<NE;e++)for(int k=0;k<f.ys[i][e];k++)yw[i]*=y[e];
 for(size_t i=0;i<f.ps.size();i++)for(auto&q:f.ps[i])pw[i]*=C[q[0]][q[1]];
 D pf[16];pf[0]=1;for(int i=1;i<16;i++)pf[i]=pf[i-1]/Phi; D s=0,ab=0;static thread_local vector<D> zw;zw.resize(ZZ.size());for(size_t i=0;i<ZZ.size();i++)zw[i]=ZZ[i][0]<0?1:Zs[ZZ[i][0]][ZZ[i][1]]+.5*ZZ[i][2];
 for(auto&m:f.t){D t=m.v*cw[m.c]*yw[m.y]*pw[m.p]*pf[m.m]*zw[m.z]; s+=t;ab+=fabs(t);}
 lastabs=max(lastabs,ab/(U*U)); return f.sg*s/(U*U);}
D total(const D*x){lastabs=0;D s=0;for(size_t i=0;i<F.size();i++)if(only<0||only==(int)i){s+=evalF(F[i],x,x+n);}D p=1;for(int i=0;i<NL;i++)p*=x[i];lastabs*=p;return s*p;}
int main(int c,char**v){ifstream f(v[1]);int nf;f>>n>>NE>>nf;NL=n+NE;L.assign(NE,VI(n));for(auto&r:L)for(int&x:r)f>>x;SB.assign(2*n-1,vector<D>(NE));for(auto&r:SB)for(D&x:r){std::string q;f>>q;x=stod(q);}
 for(int i=0;i<nf;i++){Fo o;int T;f>>o.sg>>T;o.lev.resize(NE);o.phl.resize(n);for(int&x:o.lev)f>>x;for(int&x:o.phl)f>>x;while(T--){VI a(NE),y(NE);for(int&x:a)f>>x;for(int&x:y)f>>x;int k;f>>k;vector<array<int,2>> p(k);for(auto&q:p)f>>q[0]>>q[1];array<int,3> z;for(int&x:z)f>>x;std::string sv;f>>sv;D w=stod(sv);int N=n;for(int x:a)N+=x;int m=N-2*n-k;if(m<=0){cerr<<"degree 0 term "<<w<<endl;continue;}
   o.t.push_back({id(o.cs,a),id(o.ys,y),id(o.ps,p),m,id(ZZ,z),w*gam(m)});}F.push_back(o);}
 int lg=atoi(v[2]);unsigned seed=atoi(v[3]);D cut=atof(v[4]),ws=atof(v[5]);
 int full=(1<<NL)-1;vector<D> om(1<<NL,1),J(1<<NL,0);mt19937_64 r0(777);uniform_real_distribution<D> u01(0,1);
 D mn=99;int mg=0;for(int g=1;g<full;g++){vector<D> sl;for(int t=0;t<9;t++){D x[8],z[8];for(int i=0;i<NL;i++)x[i]=exp(2*(u01(r0)-.5));D a[2];int k=0;for(D rho:{1e-3,1e-5}){for(int i=0;i<NL;i++)z[i]=x[i]*((g>>i&1)?rho:1);a[k++]=fabs(total(z))+1e-13*lastabs;}sl.push_back(log(a[0]/a[1])/log(100.));}
   sort(sl.begin(),sl.end());D s=sl[4];if(s<mn){mn=s;mg=g;}om[g]=min(3.,max(.25,s*ws));if(c>6)printf("%d %.3f\n",g,s);}
 printf("%s min median slope %.3f at subset %d\n",v[1],mn,mg);
 J[0]=1;for(int g=1;g<=full;g++)for(int i=0;i<NL;i++)if(g>>i&1)J[g]+=J[g^(1<<i)]/(g==(1<<i)?1:om[g^(1<<i)]);
 long N=1L<<lg;int B=64;vector<D> bs;D S2=0,big=0,zer=0,zmax=0;long nz=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:S2,zer,nz) reduction(max:big,zmax)
 for(int b=0;b<B;b++){mt19937_64 r(seed*1000003UL+b);D s=0;for(long i=0;i<N/B;i++){D x[8],k=1,q=1;int g=full;while(g){D u=u01(r)*J[g];int e=-1;for(int j=0;j<NL;j++)if(g>>j&1){e=j;int h=g^(1<<j);u-=J[h]/(h?om[h]:1);if(u<0)break;}x[e]=k;g^=1<<e;if(g){D xi=u01(r);if(xi<1e-300)xi=1e-300;q*=xi;k*=pow(xi,1/om[g]);}}
    if(k<1e-60){nz++;continue;} D w=J[full]/q;D t=total(x);if(fabs(t)*cut<lastabs||!isfinite(t)){nz++;D z=isfinite(t)?fabs(t)*w:0;zer+=z;zmax=max(zmax,z);continue;}t*=w;s+=t;S2+=t*t;big=max(big,fabs(t));}
   #pragma omp critical
   bs.push_back(s*B/N);}
 D m=0;for(D x:bs)m+=x/B;D e=0;for(D x:bs)e+=(x-m)*(x-m);printf("value %.6f +- %.6f (MC %.6f) largest/total-share %.2e zeroed %.2e of points, their |w| sum %.2e\n",m,sqrt(e/B/(B-1)),sqrt((S2/N-m*m)/N),big/N/fabs(m),(D)nz/N,zer/N);}
