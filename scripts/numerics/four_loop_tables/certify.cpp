// Independent exact test that every modular epsilon loss is genuine over Q.
// Find the negative Laurent part of a triangular row combination, then
// multiply by the original integer equations to verify it over Z.
#include "factors.h"
#include <gmpxx.h>
using Z=mpz_class;
int bits(const Z&x){return mpz_sizeinbase(x.get_mpz_t(),2);}
struct Proof {
 const Input &a;
 const Builder&b;
 const int n;
 vector<int> depth;
 vector<u64> v,alpha,c;
 vector<i128> res;
 vector<Z> xs,check;
 vector<int> used;
 int maxdig=0,maxden=0;
 long terms=0;
 Proof(const Input&in,const Builder&bb):a(in),b(bb),n(a.n){
  int len=n*b.loss;
  v.resize(len);alpha.resize(len);c.resize(len);res.resize(len);
  xs.resize(len);check.resize(len);
  for(auto&p:b.piv){
   int d=0;for(auto z:p.lo)d+=z.j<0;
   depth.push_back(d);
  }
 }
 // Add a multiple of an original equation at epsilon^(-q-1).
 void axpy(int i,int q,i64 f){
  for(auto z:a.eq[b.piv[i].eq].terms){
   res[n*q+z.var]+=i128(f)*z.k;
   if(q)res[n*(q-1)+z.var]+=i128(f)*z.h;
  }
 }
 void step(int d){
  int len=n*d;
  fill_n(alpha.begin(),len,0);fill_n(c.begin(),len,0);
  for(int j=0;j<len;j++){
   i64 x=(res[j]>>61)+(u64(res[j])&P);
   if(x<0)x+=P;
   if(x>=i64(P))x-=P;
   v[j]=x;
  }
  // Eliminate each negative coefficient using normalized earlier rows.
  for(int q=d-1;q>=0;--q){
   auto*w=&v[n*q];
   for(int j=0;j<n && depth[j]<d-q;j++){
    auto&p=b.piv[j];u64 f=w[p.var];if(!f)continue;
    alpha[n*q+j]=f;w[p.var]=0;
    for(auto z:p.up)w[z.j]=add(w[z.j],mul(f,z.v));
    if(q)for(auto z:p.lag)v[n*(q-1)+z.j]=add(v[n*(q-1)+z.j],mul(f,z.v));
   }
   for(int j=0;j<n;j++)if(w[j])fail("unliftable dependency, sector %d depth %d",b.sec,d);
  }
  // Convert normalized weights back to the original equation basis.
  for(int j=n-1;j>=0;j--){
   const auto&p=b.piv[j];
   for(int q=0;q<d;q++)if(alpha[n*q+j]){
    int r=q;
    u64 f=mul(p.norm,alpha[n*q+j]);
    for(int k=int(p.lo.size())-1;k>=0;k--){
     Coef z=p.lo[k];
     if(z.j<0){if(++r>=d)fail("unexpected pole");continue;}
     u64&x=alpha[n*r+z.j];x=add(x,mul(f,z.v));
    }
    c[n*r+j]=f;
   }
  }
 }
 // Use rational reconstruction only to propose a common multiplier.
 // The accepting test below is an exact integer identity.
 bool verify(int i,int d,const Z&M){
  Z D=1,z,h;
  int bound=(bits(M)-1)/2;
  for(int j:used){
   z=xs[j]*D%M;
   if(bits(z)>bound)z-=M;
   if(bits(z)<=bound)continue;
   if(z<0)z+=M;
   Z t=1,s=0,x=M,q,m;
   while(bits(z)>bound&&z!=0){
    mpz_tdiv_qr(q.get_mpz_t(),m.get_mpz_t(),x.get_mpz_t(),z.get_mpz_t());
    swap(x,z);swap(z,m);
    mpz_submul(s.get_mpz_t(),q.get_mpz_t(),t.get_mpz_t());swap(s,t);
   }
   D*=abs(t);
   if(bits(D)>bound)return false;
  }
  if(mpz_fdiv_ui(D.get_mpz_t(),P)==0)return false;
  auto apply=[&](int e,int q,const Z&f){
   for(auto z:a.eq[b.piv[e].eq].terms){
    if(z.k)check[n*q+z.var]+=f*z.k;
    if(q&&z.h)check[n*(q-1)+z.var]+=f*z.h;
   }
  };
  apply(i,d-1,D);
  for(int j:used){
   if(j%n>=i)fail("not triangular");
   z=xs[j]*D%M;
   if(2*z>M)z-=M;
   apply(j%n,j/n,z);
  }
  bool ok=true;
  for(int j=0;j<n*d;j++)if(check[j]!=0){ok=false;check[j]=0;}
  if(ok){maxden=max(maxden,bits(D));terms+=used.size();}
  return ok;
 }
 int proof(int i){
  int d=depth[i];if(!d)return 0;
  int len=d*n;used.clear();
  fill_n(res.begin(),len,0);axpy(i,d-1,1);
  Z M=1;
  for(int dig=1;dig<=64;dig++){
   step(d);
   for(int j=0;j<len;j++)if(c[j]){
    if(xs[j]==0)used.push_back(j);
    mpz_addmul_ui(xs[j].get_mpz_t(),M.get_mpz_t(),c[j]);
    axpy(j%n,j/n,c[j]);
   }
   M*=P;
   for(int j=0;j<len;j++){
    i64 a=res[j]>>61,r=a+(u64(res[j])&P);
    if(r!=0&&r!=i64(P))fail("inexact dual carry");
    res[j]=a+(r==i64(P));
   }
   if(verify(i,d,M)){
    for(int j:used)xs[j]=0;
    maxdig=max(maxdig,dig);return 1;
   }
  }
  fail("unable to certify sector %d pivot %d",b.sec,i);
 }
};
int main(int argc,char**argv){
 setvbuf(stdout,nullptr,_IOLBF,0);
 if(argc<2)fail("certify SETTINGS [START END]");
 Paths p(argv[1]);double start=seconds();
 Mapped bin(p.rows),sh(p.order);auto v=index_input(bin,sh);
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):(int)v.size();
 if(begin<0||end<begin||end>int(v.size()))fail("invalid sector range");
 long det=0,nz=0,done=0,terms=0;int den=0,dig=0;
 #pragma omp parallel for schedule(dynamic,4) reduction(+:det,nz,done,terms) reduction(max:den,dig)
 for(int s=begin;s<end;s++){
  double t=seconds();
  Input a;a.load(v[s],sh.end());
  if(!a.ns)continue;
  Builder b(a,s);b.build();
  if(!b.loss)continue;
  Proof pr(a,b);long count=0;
  for(int i=a.np;i<a.n;i++)count+=pr.proof(i);
  det+=b.det;nz++;done+=count;terms+=pr.terms;
  den=max(den,pr.maxden);dig=max(dig,pr.maxdig);
  if(seconds()-t>0.5||s%1000==0)
   printf("sector %d proofs %ld loss %d det %d digits %d den bits %d terms %ld time %.3f\n",s,count,b.loss,b.det,pr.maxdig,pr.maxden,pr.terms,seconds()-t);
 }
 printf("CERTIFIED singular sectors %ld identities %ld sum valuations %ld terms %ld max digits %d max denominator bits %d wall %.3f cpu %.3f peak_KiB %ld\n",nz,done,det,terms,dig,den,seconds()-start,cpu(),rss());
}
