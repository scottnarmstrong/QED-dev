#include "verify.h"
int bits(const Z&x){return mpz_sizeinbase(x.get_mpz_t(),2);}
struct Shape{
 vector<int> sector;
 vector<char> letter;
 explicit Shape(const Paths&p){
  Mapped sh(p.order);
  int id=0;
  for(auto x=sh.b;x<sh.end();id++){
   if(*x++!='S')fail("sector header");
   int n=readnum(x,sh.end());
   if(n<=0||size_t(n)>size_t(p.count)-sector.size())fail("invalid sector size");
   sector.insert(sector.end(),n,id);
   for(int j=0;j<=n;j++){
    x=(const char*)memchr(x,'\n',sh.end()-x);
    if(!x)fail("truncated order");
    x++;
   }
  }
  if(!p.certificate.empty()){
   Mapped cert(p.certificate);
   for(auto x=cert.b;x<cert.end();){
    if(*x=='V'||(*x=='R'&&strncmp(x,"REM",3)))letter.push_back(*x=='R'?'R':'M');
    x=(const char*)memchr(x,'\n',cert.end()-x);
    if(!x)fail("truncated certificate");
    x++;
   }
  }else letter.assign(sector.size(),'R');
  if(letter.size()!=sector.size())fail("certificate length %zu / %zu",letter.size(),sector.size());
  if(sector.size()!=size_t(p.count))fail("row count");
 }
};
struct Stats{
 long rows=0,nz=0,rr=0,reuse=0,miss=0;
 int maxD=0,maxN=0;
 void add(const Stats&o){
  rows+=o.rows;nz+=o.nz;rr+=o.rr;reuse+=o.reuse;miss+=o.miss;
  maxD=max(maxD,o.maxD);maxN=max(maxN,o.maxN);
 }
};
struct Streams{
 vector<unique_ptr<Reader>> in;
 vector<vector<u64>> data;
 int nd;
 void open(const string&f){in.emplace_back(new Reader(f));data.emplace_back();}
 Streams(const Paths&p,int d):nd(d){
  int last=0;
  if(!(ifstream(p.dir+"/checkpoint")>>last)||last<d)fail("checkpoint short");
  for(int i=1;i<=d;i++)open(digitfile(p.dir,i));
 }
 void read(int n){
  #pragma omp parallel for schedule(dynamic)
  for(int j=0;j<in.size();j++){
   data[j].resize(size_t(n)*WW);
   in[j]->read(data[j].data(),size_t(n)*WW*8);
  }
 }
 void finish(){for(auto&r:in)r->finish();}
};
struct Numbers{
 Z M;
 int maxbits;
 const Streams&r;
 int nc;
 Numbers(const Streams&stream,int width):r(stream),nc(width){
  mpz_ui_pow_ui(M.get_mpz_t(),P,r.nd);
  maxbits=bits(M)-46;
 }
 void input(int i,Z&x)const{
  x=0;
  for(int j=r.nd-1;j>=0;j--){
   u64 y=r.data[j][i];
   if(y>=P)fail("digit out of range");
   if(x!=0)mpz_mul_ui(x.get_mpz_t(),x.get_mpz_t(),P);
   if(y)mpz_add_ui(x.get_mpz_t(),x.get_mpz_t(),y);
  }
 }
 // Continued fractions of x/M. Take a convergent only with a large
 // separation. The independent check primes never enter this search.
 bool fraction(Z&x,Z&den)const{
  Z a=M,b=x,s=0,t=1,q,m;
  if(b<0)b+=M;
  while(b!=0&&bits(t)<maxbits){
   if(bits(b)+bits(t)<=maxbits){
    if(t<0){den=-t;x=-b;}else{den=t;x=b;}
    return mpz_coprime(den);
   }
   mpz_tdiv_qr(q.get_mpz_t(),m.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
   swap(a,b);swap(b,m);
   mpz_submul(s.get_mpz_t(),q.get_mpz_t(),t.get_mpz_t());swap(s,t);
  }
  return false;
 }
 static bool mpz_coprime(const Z&x){return mpz_fdiv_ui(x.get_mpz_t(),P)!=0;}
 bool row(const Z*x,const Z&hint,Z&D,Z*n,Stats&st)const{
  D=hint;
  Z t,g;
  for(int j=0;j<nc;j++){
   if(!x[j]){n[j]=0;continue;}
   if(D==1)n[j]=x[j];
   else{n[j]=x[j]*D;mpz_mod(n[j].get_mpz_t(),n[j].get_mpz_t(),M.get_mpz_t());}
   if(bits(n[j])>maxbits)n[j]-=M;
   if(bits(n[j])<=maxbits)continue;
   if(!fraction(n[j],t))return false;
   ++st.rr;
   for(int k=0;k<j;k++)if(n[k])n[k]*=t;
   D*=t;
  }
  g=D;
  for(int j=0;j<nc&&g>1;j++)if(n[j])mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),n[j].get_mpz_t());
  if(g!=1){
   mpz_divexact(D.get_mpz_t(),D.get_mpz_t(),g.get_mpz_t());
   for(int j=0;j<nc;j++)if(n[j])mpz_divexact(n[j].get_mpz_t(),n[j].get_mpz_t(),g.get_mpz_t());
  }
  return mpz_coprime(D);
 }

};
string format_row(char kind,int sec,int offset,int nc,const Z&D,const Z*n,Stats&st){
 int j=0;while(j<nc&&!n[j])++j;
 string out=string(1,kind)+" "+to_string(sec)+" "+D.get_str(16)+" "+to_string(j-offset);
 for(;j<nc;j++){
  out+=' ';out+=n[j].get_str(16);
  st.nz+=n[j]!=0;st.maxN=max(st.maxN,bits(n[j]));
 }
 st.maxD=max(st.maxD,bits(D));out+='\n';return out;
}
int main(int argc,char**argv){
 if(argc!=5)fail("recover SETTINGS NDIGITS WIDTH OUTPUT");
 setvbuf(stdout,nullptr,_IOLBF,0);
 double t=seconds();Paths p(argv[1]);int d=atoi(argv[2]),nc=atoi(argv[3]);
 if(nc<1||nc>WW||d<2)fail("bad precision");
 omp_set_num_threads(min(16,omp_get_max_threads()));
 Shape shape(p);Streams r(p,d);Numbers alg(r,nc);
 string out=argv[4];
 FILE*f=fopen((out+".part").c_str(),"wb");
 if(!f)fail("open output");
 Stats all;int N=shape.sector.size();
 printf("digits %d modulus bits %d rows %d width %d\n",d,bits(alg.M),N,nc);
 constexpr int B=24576,C=256;
 for(int base=0;base<N;base+=B){
  int count=min(N-base,B);r.read(count);
  vector<string> lines(count);
  #pragma omp parallel for schedule(dynamic)
  for(int b=0;b<count;b+=C){
   Z x[WW],n[WW],D,hint=1;Stats st;
   for(int i=b;i<min(b+C,count);i++){
    const int g=base+i;
    if(i>b&&shape.sector[g]!=shape.sector[g-1])hint=1;
    for(int j=0;j<nc;j++)alg.input(i*WW+j,x[j]);
    bool ok=alg.row(x,hint,D,n,st);
    if(ok&&hint!=1)++st.reuse;
    if(!ok&&hint!=1)ok=alg.row(x,Z(1),D,n,st);
    if(!ok){
     if(st.miss++==0)fprintf(stderr,"unrecovered row %d sector %d\n",g,shape.sector[g]);
     continue;
    }
    ++st.rows;
    if(D!=1){
     mpz_lcm(hint.get_mpz_t(),hint.get_mpz_t(),D.get_mpz_t());
     if(bits(hint)>alg.maxbits-256)hint=D;
    }
    lines[i]=format_row(shape.letter[g],shape.sector[g],p.offset,nc,D,n,st);
   }
   #pragma omp critical
   all.add(st);
  }
  for(auto&l:lines)if(fwrite(l.data(),1,l.size(),f)!=l.size())fail("output failed");
  if(base%(B*10)==0||base+count==N)
   printf("processed %d missed %ld max bits %d/%d %.2f wall %.2f cpu\n",base+count,all.miss,all.maxN,all.maxD,seconds()-t,cpu());
 }
 r.finish();
 r.in.clear();
 r.data.clear();
 printf("RECOVER END rows %ld coefficients %ld nonzero %ld continued fractions %ld shared rows %ld missing %ld wall %.3f cpu %.3f peak_KiB %ld\n",all.rows,all.rows*nc,all.nz,all.rr,all.reuse,all.miss,seconds()-t,cpu(),rss());
 if(fclose(f))fail("closing output");
 if(all.rows!=N||all.miss)return 1;
 if(!verify_table(p,nc,out+".part"))return 1;
 if(rename((out+".part").c_str(),out.c_str()))fail("publishing output");
}
