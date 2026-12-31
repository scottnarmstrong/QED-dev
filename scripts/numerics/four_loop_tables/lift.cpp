#include "factors.h"
using Carry=int32_t;
// Each pivot stores a program for normalizing its right side. A negative
// column in lo means exact division of that series by epsilon.
struct Row {
 u64 scale;
 int label,var,begin,tail,upper;
 bool pure;
};
struct Seed {int label;int c[7];};
struct Edge {int slot,depth,start;};
struct Sector {
 int n=0,m=0,np=0,loss=0,depth=0,first=0;
 vector<int> ord,own,slots;
 vector<Term> terms,exports;
 vector<Edge> edges;
 vector<Row> rows;
 Vec lo,up;
 vector<Seed> seed;
 vector<Carry> carry;
 void factor(Input&a,int id){
  Builder b(a,id);b.build();
  n=a.n;m=a.eq.size();np=a.np;ord=move(a.ord);loss=b.loss;
  slots.assign(m,-1);
  size_t l=0,u=0,v=0;
  for(auto&p:b.piv){l+=p.lo.size();u+=p.up.size();}
  for(auto&e:a.eq)v+=e.terms.size();
  rows.reserve(n+1);lo.reserve(l);up.reserve(u);
  terms.reserve(v);own.reserve(m+1);
  for(auto&e:a.eq){
   own.push_back(terms.size());
   terms.insert(terms.end(),e.terms.begin(),e.terms.end());
   vector<Term>().swap(e.terms);
  }
  own.push_back(terms.size());
  for(auto&p:b.piv){
   int start=lo.size(),tail=start;
   for(auto z:p.lo){lo.push_back(z);if(z.j<0)tail=lo.size();}
   rows.push_back({p.norm,p.eq,p.var,start,tail,(int)up.size(),false});
   up.insert(up.end(),p.up.begin(),p.up.end());
  }
  rows.push_back({0,0,0,(int)l,0,(int)u,false});
  // Only these right sides are needed separately, for shifted equations.
  for(int i=n-1;i>=0;--i){
   auto &p=rows[i];
   for(int j=p.begin;j<(p.pure?rows[i+1].begin:p.tail);++j)
    if(lo[j].j>=0)rows[lo[j].j].pure=true;
  }
 }
};
struct Dictionary{
 vector<i64> key;vector<int> value;
 size_t mask;
 Dictionary(int n){
  size_t N=2;while(N<2u*n)N*=2;
  key.resize(N);value.resize(N);mask=N-1;
 }
 int& find(i64 x){
  if(!x)fail("zero label");
  size_t j=KeyHash{}(x)&mask;
  while(key[j]&&key[j]!=x)j=(j+1)&mask;
  if(!key[j])key[j]=x;
  return value[j];
 }
};
struct Table {
 Paths paths;
 vector<Sector> secs;
 int peak=0,top=0;
 long labels=0,total=0,edges=0;
 double origin=seconds();
 explicit Table(Paths p):paths(p){}
 void setup(){
  vector<Input> a;
  {
   Mapped bin(paths.rows),sh(paths.order);
   vector<Span> v=index_input(bin,sh);
   a.resize(v.size());secs.resize(v.size()+1);
   printf("indexed %zu sectors %.3f s\n",v.size(),seconds()-origin);
   #pragma omp parallel for schedule(dynamic,2)
   for(int i=0;i<a.size();i++){
    double st=seconds();a[i].load(v[i],sh.end());
    secs[i].factor(a[i],i);
    if(seconds()-st>1.0)printf("factor sector %d n %d deferred %d loss %d %.3f s\n",i,secs[i].n,a[i].ns,secs[i].loss,seconds()-st);
   }
  }
  printf("factored %.3f s cpu %.3f peak %ld KiB\n",seconds()-origin,cpu(),rss());
  int ns=a.size();
  for(auto&s:secs){s.first=labels;labels+=s.m;total+=s.n;}
  if(total!=paths.count)fail("wrong row count");
  Dictionary map(labels+65536);
  vector<int> owner(labels),start(labels,INT_MAX);
  for(int i=0;i<ns;i++){
   int j=secs[i].first;
   for(auto&e:a[i].eq){
    int &x=map.find(e.label);if(x)fail("duplicate own label %ld",e.label);
    owner[j]=i;x=++j;
   }
   vector<Eq>().swap(a[i].eq);
  }
  auto number=[&](i64 l){
   int&x=map.find(l);
   if(!x){owner.push_back(ns);start.push_back(INT_MAX);x=owner.size();}
   return x-1;
  };
  paths.check_q();
  {
   Mapped t(paths.target);
   for(auto p=t.b;p<t.end();){
    int lab=number(readnum(p,t.end())),s=owner[lab];
    Seed y{lab-secs[s].first,{}};
    for(int j=0;j<7;j++){
     i64 x=readnum(p,t.end());
     if(abs(x)>1000000000LL)fail("target coefficient range");
     y.c[j]=x;
    }
    if(p>=t.end()||*p++!='\n')fail("expected exactly seven integral target coefficients");
    secs[s].seed.push_back(y);
   }
  }
  // Assign dense indices to all outgoing labels before reordering the edges.
  for(int i=0;i<ns;i++)for(auto&r:a[i].out){
    int x=number(r.label);
    if(owner[x]<=i)fail("non-forward edge %d -> %d label %ld",i,owner[x],r.label);
    start[x]=min(start[x],i);r.label=x;
  }
  auto&last=secs.back();
  last.m=owner.size()-labels;last.slots.assign(last.m,-1);last.depth=WW;
  long count=0;
  for(int i=ns-1;i>=0;i--){
   auto&s=secs[i];int d=WW;
   for(auto&r:a[i].out)d=max(d,secs[owner[r.label]].depth);
   s.depth=d+s.loss;top=max(top,s.depth);
   count+=long(s.depth)*s.m;
  }
  if(top>128)fail("excessive depth %d",top);
  // One interval per live label. Slots return to the pool after their owner.
  vector<int> free;
  for(int i=0;i<ns;i++){
   auto&s=secs[i];
   for(auto&r:a[i].out)if(start[r.label]==i){
    int z=owner[r.label];int& slot=secs[z].slots[r.label-secs[z].first];
    if(slot<0){
     if(free.empty())slot=peak++;else {slot=free.back();free.pop_back();}
    }
   }
   for(int j:s.slots)if(j>=0)free.push_back(j);
  }
  printf("graph %.3f s cpu %.3f n %ld labels %ld terminals %d max depth %d mean %.2f live slots %d buffer %.3f GiB/lane, state %.3f GiB\n",seconds()-origin,cpu(),total,labels,last.m,top,double(count)/labels,peak,double(peak)*top*16/(1ull<<30),double(count)*sizeof(Carry)/(1ull<<30));
  #pragma omp parallel for schedule(dynamic,8)
  for(int i=0;i<ns;i++){
   Sector&s=secs[i];auto&v=a[i].out;
   sort(v.begin(),v.end(),[](auto&x,auto&y){return x.label<y.label;});
   s.exports.reserve(v.size());
   int prev=-1;
   for(auto &x:v){
    if(x.label!=prev){
     prev=x.label;auto &to=secs[owner[prev]];
     int slot=to.slots[prev-to.first];
     if(slot<0)fail("unassigned slot");
     s.edges.push_back({slot,to.depth,(int)s.exports.size()});
    }
    s.exports.push_back(x.t);
   }
   s.edges.push_back({-1,0,(int)v.size()});
   vector<Raw>().swap(v);
   s.carry.resize(size_t(s.m)*s.depth);
  }
  for(int i=0;i<ns;i++)edges+=secs[i].edges.size()-1;
  printf("exports %ld grouped edges\n",edges);
 }
};
inline u64 mod_signed(i128 x) {
 i64 r=(u64(x)&P)+(x>>61);
 if(r<0)r+=P;
 return r>=i64(P)?r-P:r;
}
inline void accumulate(i128* __restrict__ a,const u64* __restrict__ y,Term t,int j,int d){
 if(t.k==1)for(int i=j;i<d;++i)a[i]+=y[i];
 else if(t.k==-1)for(int i=j;i<d;++i)a[i]-=y[i];
 else if(t.k)for(int i=j;i<d;++i)a[i]+=i128(t.k)*y[i];
 if(t.h==1)for(int i=j+1;i<d;++i)a[i]+=y[i-1];
 else if(t.h==-1)for(int i=j+1;i<d;++i)a[i]-=y[i-1];
 else if(t.h)for(int i=j+1;i<d;++i)a[i]+=i128(t.h)*y[i-1];
}
inline u64 dot(const Vec &v,int b,int e,const u64*x,u128 z){
 for(;e-b>58;b+=58){
  for(int j=b;j<b+58;j++)z+=u128(v[j].v)*x[v[j].j];
  z=reduce(z);
 }
 for(int j=b;j<e;j++)z+=u128(v[j].v)*x[v[j].j];
 return reduce(z);
}
struct Work{
 vector<i128> live,raw;
 vector<u64> rhs,result,pure,f,x,written;
 vector<char> selected;
 long checked=0,nonzero=0;
 double load=0,solve=0,store=0,stream=0;
 Work(const Table&t):live(size_t(t.peak)*t.top){}
 // For equations divided by epsilon, evaluate the part before the last
 // shift once, with zero extension above the input precision.
 void prepare(const Sector&s,int id){
  const int d=s.depth;
  pure.resize(size_t(s.n)*d);
  for(int i=0;i<s.n;i++){
   auto p=s.rows[i];if(!p.pure&&p.begin==p.tail)continue;
   u64*r=&rhs[p.label*d],*v=&pure[i*d];
   copy_n(r,d,v);
   int b=p.begin,e=p.pure?s.rows[i+1].begin:p.tail;
   while(b<e){
    if(s.lo[b].j<0){
     if(v[0])fail("sector %d inexact shift at pivot %d",id,i);
     for(int j=1;j<d;j++)v[j-1]=v[j];
     v[d-1]=0;
     if(++b==p.tail)copy_n(v,d,r);
    }else{
     int end=b;
     while(end<e&&s.lo[end].j>=0&&end-b<60)++end;
     u128 acc[128];
     for(int j=0;j<d;j++)acc[j]=v[j];
     for(;b<end;b++){
      auto a=s.lo[b];auto z=&pure[d*a.j];
      for(int j=0;j<d;j++)acc[j]+=u128(a.v)*z[j];
     }
     for(int j=0;j<d;j++)v[j]=reduce(acc[j]);
    }
   }
   if(p.pure)for(int j=0;j<d;j++)v[j]=mul(v[j],p.scale);
  }
 }
 void system_solve(const Sector&s,int id,int begin){
  int d=s.depth,n=s.n;
  if(s.loss)prepare(s,id);
  f.resize(n);x.assign(n,0);
  for(int j=begin;j<d;j++){
   for(int i=0;i<n;++i){
    const auto &p=s.rows[i];
    int e=p.label;
    u64 a=rhs[e*d+j];
    if(p.begin==p.tail){
     i128 z=a;
     for(int k=s.own[e];k<s.own[e+1];k++){
      Term t=s.terms[k];z+=i128(t.h)*x[t.var];
     }
     a=mod_signed(z);
    }
    if(p.tail!=s.rows[i+1].begin)a=dot(s.lo,p.tail,s.rows[i+1].begin,f.data(),a);
    f[i]=mul(p.scale,a);
   }
   for(int i=n-1;i>=0;--i){
    auto &p=s.rows[i];u64 v=f[i];
    if(p.upper<s.rows[i+1].upper)v=dot(s.up,p.upper,s.rows[i+1].upper,x.data(),v);
    x[p.var]=v;result[p.var*d+j]=v;
   }
  }
 }
 int gather(const Sector&s,int dgt,const Table&t){
  int d=s.depth;
  raw.resize(size_t(s.m)*d);
  for(int i=0;i<s.m;i++){
   auto a=&raw[i*d];
   if(s.slots[i]<0)fill_n(a,d,0);
   else{
    i128*b=live.data()+size_t(s.slots[i])*t.top;
    copy_n(b,d,a);fill_n(b,d,0);
   }
  }
  if(dgt==1)for(auto &z:s.seed)
   for(int j=0;j<7;j++)raw[z.label*d+t.paths.offset+j]+=z.c[j];
  if(!s.n)return 0;
  rhs.resize(raw.size());
  int start=d;
  for(size_t j=0;j<raw.size();j++){
   raw[j]+=s.carry[j];
   u64 z=mod_signed(raw[j]);rhs[j]=z;
   if(z&&start)start=min(start,int(j%d));
  }
  return start==d?d:max(0,start-s.loss);
 }
 void scatter(Sector &s,int id,int dgt,int first,const Table&t){
  int d=s.depth;
  for(int i=0;i+1<s.edges.size();i++){
   Edge b=s.edges[i];if(first>=b.depth)continue;
   auto a=live.data()+size_t(b.slot)*t.top;
   for(int j=b.start;j<s.edges[i+1].start;j++){
    auto z=s.exports[j];accumulate(a,&result[z.var*d],z,first,b.depth);
   }
  }
  selected.assign(s.m,false);
  for(int i=0;i<s.n;i++)selected[s.rows[i].label]=true;
  for(int i=0;i<s.m;i++){
   auto a=&raw[i*d];
   int end=selected[i]?d:d-s.loss;
   for(int k=s.own[i];k<s.own[i+1];k++){
    auto z=s.terms[k];accumulate(a,&result[z.var*d],z,first,end);
   }
   auto c=&s.carry[i*d];
   for(int j=0;j<end;j++){
    i64 hi=a[j]>>61; i64 r=hi+(u64(a[j])&P);
    if(r!=0&&r!=i64(P))fail("nonintegral carry digit %d sector %d label %d order %d selected %d residue %ld",dgt,id,i,j,int(selected[i]),r);
    i64 q=hi+(r==i64(P));
    if(int32_t(q)!=q)fail("carry range exceeded");
    c[j]=q;
   }
   checked+=end;
  }
 }
 void run(Sector&s,int id,int dgt,const Table&t){
  double a=seconds(CLOCK_THREAD_CPUTIME_ID);
  int start=gather(s,dgt,t);
  double b=seconds(CLOCK_THREAD_CPUTIME_ID);
  result.assign(size_t(s.n)*s.depth,0);
  if(start<s.depth)system_solve(s,id,start);
  double c=seconds(CLOCK_THREAD_CPUTIME_ID);
  scatter(s,id,dgt,start,t);
  written.resize(size_t(s.n)*WW);
  for(int i=0;i<s.n;i++)copy_n(&result[i*s.depth],WW,&written[s.ord[i]*WW]);
  double e=seconds(CLOCK_THREAD_CPUTIME_ID);
  load+=b-a;solve+=c-b;store+=e-c;
 }
};
struct Step{mutex mu;condition_variable cv;int done=0;};
struct Run{
 Table&t;
 unique_ptr<Step[]> state;
 int first=1;
 Step commit;
 string dir;
 double start;
 Run(Table&table):t(table),state(new Step[t.secs.size()]),dir(t.paths.dir){
  ifstream checkpoint(dir+"/checkpoint");
  if(checkpoint){
   int d,top;long labels;
   if(!(checkpoint>>d>>top>>labels)||top!=t.top||labels!=t.labels||d<1)fail("wrong checkpoint");
   Reader r(carryfile(dir,d));
   for(auto&s:t.secs)if(s.n)r.read(s.carry.data(),s.carry.size()*sizeof(Carry));
   r.finish();first=d+1;
  }
  for(int i=0;i<t.secs.size();i++)state[i].done=first-1;
  commit.done=first-1;
 }
 void publish(int d,Writer&digits,Writer&carries){
  unique_lock<mutex> lk(commit.mu);commit.cv.wait(lk,[&]{return commit.done==d-1;});
  digits.publish();carries.publish();
  string mark=dir+"/checkpoint";
  FILE*file=fopen((mark+".part").c_str(),"w");
  if(!file||fprintf(file,"%d %d %ld\n",d,t.top,t.labels)<1||fflush(file)||fsync(fileno(file))||fclose(file)||rename((mark+".part").c_str(),mark.c_str()))fail("checkpoint");
  int fd=open(dir.c_str(),O_DIRECTORY|O_RDONLY);if(fd<0||fsync(fd))fail("checkpoint directory");close(fd);
  if(d>1)unlink(carryfile(dir,d-1).c_str());
  commit.done=d;
  lk.unlock();commit.cv.notify_all();
 }
 void digit(int d){
  double wall=seconds(),cpu0=seconds(CLOCK_THREAD_CPUTIME_ID),wait=0;
  Writer digits(digitfile(dir,d),1),carries(carryfile(dir,d),1);
  Work w(t);
  int last=t.secs.size()-1;
  for(int i=0;i<last;i++){
   auto &step=state[i];
   {
    unique_lock<mutex>lk(step.mu);
    if(step.done!=d-1){
     double ts=seconds();
     step.cv.wait(lk,[&]{return step.done==d-1;});
     wait+=seconds()-ts;
    }
   }
   auto&s=t.secs[i];w.run(s,i,d,t);
   double a=seconds(CLOCK_THREAD_CPUTIME_ID);
   carries.write(s.carry.data(),s.carry.size()*sizeof(Carry));
   {
    lock_guard<mutex>lk(step.mu);step.done=d;
   }
   step.cv.notify_all();
   digits.write(w.written.data(),w.written.size()*8);
   w.stream+=seconds(CLOCK_THREAD_CPUTIME_ID)-a;
   if((i+1)%2000==0)printf("digit %d sector %d elapsed %.3f s wall cpu %.3f s\n",d,i,seconds()-wall,seconds(CLOCK_THREAD_CPUTIME_ID)-cpu0);
  }
  if(d==1){
   w.gather(t.secs.back(),1,t);int left=0;
   for(int i=0;i<t.secs.back().m;i++)for(int j=0;j<WW;j++)if(mod_signed(w.raw[i*WW+j])){left++;break;}
   printf("first digit labels left %d\n",left);
  }
  digits.finish();carries.finish();publish(d,digits,carries);
  printf("DONE digit %d cpu %.3f wall %.3f cumulative_wall %.3f wait %.3f gather %.3f solve %.3f scatter %.3f compress %.3f checked %ld peak_KiB %ld\n",d,seconds(CLOCK_THREAD_CPUTIME_ID)-cpu0,seconds()-wall,seconds()-start,wait,w.load,w.solve,w.store,w.stream,w.checked,rss());
 }
};
int main(int argc,char**argv){
 if(argc!=4)fail("lift SETTINGS THROUGH_DIGIT LANES");
 int goal=atoi(argv[2]),lanes=atoi(argv[3]);
 if(lanes<1||lanes>16||goal<1)fail("digit/lanes");
 setvbuf(stdout,nullptr,_IOLBF,0);
 omp_set_num_threads(min(16,omp_get_max_threads()));
 Table t{Paths(argv[1])};
 filesystem::create_directories(t.paths.dir);
 t.setup();Run run(t);
 run.start=seconds();double cpu0=cpu();
 printf("SETUP wall %.3f cpu %.3f peak_KiB %ld start %d through %d lanes %d\n",run.start-t.origin,cpu0,rss(),run.first,goal,lanes);
 #pragma omp parallel for schedule(static,1) num_threads(lanes)
 for(int d=run.first;d<=goal;d++)run.digit(d);
 printf("END cpu %.3f wall %.3f peak_KiB %ld\n",cpu()-cpu0,seconds()-run.start,rss());
}
