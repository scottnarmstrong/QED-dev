// sch2.cpp = sch.cpp with the derivative: also D = -dF/dm^2 (the integrand times the sum of the massive parameters a_e), variances and covariance of the means. Output: id log(t) samples F D var(F) var(D) cov(F,D) sign largest-weight rejected
// sch.cpp: value of a function at p^2 = t (Euclidean, mass 1) by Monte Carlo in Schwinger parameters, for any size of t.  own program; no matrix, no reduction, no power counting used.
// F = prod_e int da_e a_e^(nu_e-1)/Gamma(nu_e)  U^-2 exp(-sum_massive a_e - t V/U) <numerator>,  measure d^4k/pi^2 for each loop (four tadpoles with power 3 = 1/16).
// Sampling: y = log a is cut into cells of width h, from large a (soft) to small a (hard). State G = set of lines above the level. A step G -> G' in the cell with centre y has weight A(G')/A(G),
// A(G) = exp((nu(G)-2 rank G) y) h^|G| exp(-n_massive e^y) exp(-c t e^y)[p in span G] exp(-y/2)[each numerator vector in span G].  Sums over all supersets by partial sums, so the density is known exactly.
// The matrix of the quadratic form is written in the momenta of the greedy basis (largest a first), coefficients exact; so no loss of digits for widely different scales.
// input: lines "id n | n*(v0 v1 v2 v3 c m nu) | nn | nn*(v0..v3)"  (nn = 0, 2 (v.w) or 4 ((v.w)^2 as v w v w)); argv: samples seed logt1 logt2 ...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <cstring>
using namespace std; typedef long double R;
static int rk(vector<vector<double>> M){ int r=0,n=M.size(); if(!n) return 0; int m=M[0].size(); for(int c=0;c<m&&r<n;c++){ int p=-1; for(int i=r;i<n;i++) if(fabs(M[i][c])>1e-9&&(p<0||fabs(M[i][c])>fabs(M[p][c]))) p=i; if(p<0) continue; swap(M[p],M[r]); for(int i=0;i<n;i++) if(i!=r&&M[i][c]!=0){ double f=M[i][c]/M[r][c]; for(int j=0;j<m;j++) M[i][j]-=f*M[r][j]; } r++; } return r; }
int main(int ac,char**av){ long NS=atol(av[1]); unsigned seed=atoi(av[2]); const double h=0.4,Y1=14,Y2=26,cp=0.12; int id,n; bool per=(NS==0);   // samples = 0: every line begins with its own number of samples and seed
  while((!per||scanf("%ld %u",&NS,&seed)==2)&&scanf("%d %d",&id,&n)==2){ vector<vector<double>> v(n,vector<double>(5)); vector<int> m(n),nu(n); for(int e=0;e<n;e++){ for(int j=0;j<5;j++) scanf("%lf",&v[e][j]); scanf("%d %d",&m[e],&nu[e]); }
    int nn; scanf("%d",&nn); vector<vector<double>> N(nn,vector<double>(5,0.)); for(auto&x:N) for(int j=0;j<4;j++) scanf("%lf",&x[j]);
    int S=1<<n; vector<int> r4(S),om(S),nm(S),pin(S),nv(S),cnt(S);
    for(int G=0;G<S;G++){ vector<vector<double>> A,B; for(int e=0;e<n;e++) if(G>>e&1){ B.push_back(v[e]); A.push_back({v[e].begin(),v[e].begin()+4}); om[G]+=nu[e]; nm[G]+=m[e]; cnt[G]++; }
      r4[G]=rk(A); int r5=rk(B); om[G]-=2*r4[G]; auto C=B; C.push_back({0,0,0,0,1}); pin[G]=(rk(C)==r5); for(auto&x:N){ auto D=B; D.push_back(x); nv[G]+=(rk(D)==r5); } }
    if(r4[S-1]<4||nv[S-1]<nn){ printf("%d BAD rank or numerator outside the lines\n",id); continue; } double gam=1; for(int e=0;e<n;e++) gam*=tgamma((double)nu[e]);
    for(int a=3;a<ac;a++){ double T=atof(av[a]); int J=(int)ceil((T+Y1+Y2)/h); vector<double> yc(J); for(int j=0;j<J;j++) yc[j]=Y1-(j+.5)*h;
      auto lA=[&](int G,double y)->double{ return om[G]*y-nm[G]*exp(y)-(pin[G]?cp*exp(min(y+T,700.)):0.)-nv[G]*y/2; };
      vector<vector<R>> Z(J),Q0(J); vector<vector<double>> PS(J); vector<R> W(S,0.),X(S); W[S-1]=1; double lh=log(h);           // Z[j]: partial sums, layer b = bits < b summed over supersets
      for(int j=J-1;j>=0;j--){ Z[j].assign((size_t)S*(n+1),0.); for(int G=0;G<S;G++){ R x=W[G]; Z[j][G]= x==0?0:x*expl((R)lA(G,yc[j])+cnt[G]*lh); }
        for(int b=0;b<n;b++){ R*p=&Z[j][(size_t)S*b],*q=p+S; for(int G=0;G<S;G++) q[G]=(G>>b&1)?p[G]:p[G]+p[G|1<<b]; }
        Q0[j].assign(S,0.); PS[j].assign(S,0.); for(int G=0;G<S;G++){ Q0[j][G]=Z[j][G]; R x=Z[j][(size_t)S*n+G]; PS[j][G]= x>0?(double)(Z[j][G]/x):1.; } for(int G=0;G<S;G++){ R x=Z[j][(size_t)S*n+G]; double la=lA(G,yc[j])+cnt[G]*lh; if(la<-9000) PS[j][G]=1; else W[G]= x==0?0:x*expl(-(R)la); } }
      R W0=W[0]; mt19937_64 g(seed*1000003u+id*7u+a); uniform_real_distribution<double> u(0,1); double s1=0,s2=0,sa=0,mx=0,d1=0,d2=0,cd=0; long bad=0;
      for(long s=0;s<NS;s++){ int G=0; double lg=0; double y[16]; int ord[16],k=0;
        for(int j=0;j<J&&G!=S-1;j++){ if(u(g)<PS[j][G]) continue; int G2=G; R q0=Q0[j][G]; for(int b=n-1;b>=0;b--) if(!(G>>b&1)){ R*p=&Z[j][(size_t)S*b]; R p0=p[G2],p1=p[G2|1<<b]; if(G2==G) p0=max(p0-q0,(R)0); if(p1>0&&(R)u(g)*(p0+p1)>=p0) G2|=1<<b; }
          if(G2!=G){ lg+=lA(G2,yc[j])-lA(G,yc[j]); for(int b=0;b<n;b++) if((G2&~G)>>b&1){ y[b]=yc[j]+h*(u(g)-.5); int q=k++; while(q>0&&y[ord[q-1]]<y[b]){ ord[q]=ord[q-1]; q--; } ord[q]=b; } G=G2; } }
        // greedy basis and coefficients of all lines, p and numerators in it
        double B[4][5]; int bi[4],nb=0; { double E[4][4]; int pv[4]; for(int q=0;q<n&&nb<4;q++){ double x[4]; memcpy(x,v[ord[q]].data(),32); for(int i=0;i<nb;i++) if(x[pv[i]]!=0){ double f=x[pv[i]]; for(int c=0;c<4;c++) x[c]-=f*E[i][c]; }
            int pc=-1; for(int c=0;c<4;c++) if(fabs(x[c])>1e-9){ pc=c; break; } if(pc<0) continue; double f=x[pc]; for(int c=0;c<4;c++) x[c]/=f; for(int i=0;i<nb;i++) if(E[i][pc]!=0){ double w=E[i][pc]; for(int c=0;c<4;c++) E[i][c]-=w*x[c]; } memcpy(E[nb],x,32); pv[nb]=pc; bi[nb++]=ord[q]; } }
        double I[4][8]; for(int i=0;i<4;i++) for(int c=0;c<4;c++){ I[i][c]=v[bi[c]][i]; I[i][4+c]=(i==c); }   // columns = basis vectors; solve v = M c
        for(int c=0;c<4;c++){ int p=c; for(int i=c;i<4;i++) if(fabs(I[i][c])>fabs(I[p][c])) p=i; if(p!=c) for(int q=0;q<8;q++) swap(I[p][q],I[c][q]); double f=I[c][c]; for(int q=0;q<8;q++) I[c][q]/=f; for(int i=0;i<4;i++) if(i!=c&&I[i][c]!=0){ double w=I[i][c]; for(int q=0;q<8;q++) I[i][q]-=w*I[c][q]; } }
        auto co=[&](const vector<double>&x,double*o){ o[4]=x[4]; for(int i=0;i<4;i++){ o[i]=0; for(int q=0;q<4;q++) o[i]+=I[i][4+q]*x[q]; o[i]=rint(o[i]*12)/12; o[4]-=o[i]*v[bi[i]][4]; } o[4]=rint(o[4]*12)/12; };
        double M[5][5]={}; double lin=0; for(int e=0;e<n;e++){ double o[5]; co(v[e],o); double x=exp(y[e]); lin+=m[e]*x; for(int i=0;i<5;i++) if(o[i]!=0) for(int q=0;q<=i;q++) M[i][q]+=x*o[i]*o[q]; }
        double L[5][5]={},lU=0; bool ok=true; for(int i=0;i<4&&ok;i++){ for(int q=0;q<=i;q++){ double x=M[i][q]; for(int c=0;c<q;c++) x-=L[i][c]*L[q][c]; if(i==q){ if(!(x>0)){ ok=false; break; } L[i][i]=sqrt(x); lU+=log(x); } else L[i][q]=x/L[q][q]; } } if(!ok){ bad++; continue; }
        double z[4],VU=M[4][4]; for(int i=0;i<4;i++){ double x=M[4][i]; for(int c=0;c<i;c++) x-=L[i][c]*z[c]; z[i]=x/L[i][i]; VU-=z[i]*z[i]; }
        if(VU<1e-9*M[4][4]){ /* recompute as a minimum over the lines, sum of squares */ double k0[4]; for(int i=3;i>=0;i--){ double x=-z[i]; for(int c=i+1;c<4;c++) x-=L[c][i]*k0[c]; k0[i]=x/L[i][i]; } VU=0; for(int e=0;e<n;e++){ double o[5]; co(v[e],o); double d=o[4]; for(int i=0;i<4;i++) d+=o[i]*k0[i]; VU+=exp(y[e])*d*d; } }
        double t=exp(T); double num=1; if(nn){ double q[2][4],a_[2]; for(int w=0;w<2;w++){ double o[5]; co(N[w],o); for(int i=0;i<4;i++){ double x=o[i]; for(int c=0;c<i;c++) x-=L[i][c]*q[w][c]; q[w][i]=x/L[i][i]; } a_[w]=-o[4]; for(int i=0;i<4;i++) a_[w]+=q[w][i]*z[i]; }
          double vv=0,ww=0,vw=0; for(int i=0;i<4;i++){ vv+=q[0][i]*q[0][i]/2; ww+=q[1][i]*q[1][i]/2; vw+=q[0][i]*q[1][i]/2; } double ab=a_[0]*a_[1];
          if(nn==2) num=4*vw+t*ab; else num=16*vw*vw+4*(vv*ww+vw*vw)+2*ab*t*4*vw+ab*ab*t*t+t*(a_[1]*a_[1]*vv+2*ab*vw+a_[0]*a_[0]*ww); }
        double lf=-2*lU-lin-t*VU; for(int e=0;e<n;e++) lf+=nu[e]*y[e]; double w=exp(lf-lg)*num/gam; s1+=w; s2+=w*w; sa+=fabs(w); mx=max(mx,fabs(w)); double wl=w*lin; d1+=wl; d2+=wl*wl; cd+=w*wl; }
      double me=s1/NS,md=d1/NS; R w0=W0; printf("%d %.6g %ld %.12Le %.12Le %.6Le %.6Le %.6Le %.3f %.4f %ld\n",id,T,NS,(R)me*w0,(R)md*w0,(R)((s2/NS-me*me)/NS)*w0*w0,(R)((d2/NS-md*md)/NS)*w0*w0,(R)((cd/NS-me*md)/NS)*w0*w0,sa>0?s1/sa:0.,sa>0?mx/sa:0.,bad); fflush(stdout); } } }
