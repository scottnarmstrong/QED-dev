#pragma once
#include "common.h"
struct Span { const i64*rows; const char*sh; int n; };
vector<Span> index_input(const Mapped&rows,const Mapped&sh){
 vector<Span> v;
 if(rows.size%sizeof(i64))fail("unaligned row input");
 const auto *p=(const i64*)rows.b,*end=(const i64*)rows.end();
 const char*q=sh.b;
 while(p<end){
  i64 n=*p++;if(n<=0 || n>1000000 || q>=sh.end()||*q++!='S'||readnum(q,sh.end())!=n)fail("bad input index %zu",v.size());
  v.push_back({p,q,(int)n});
  for(int j=0;j<n;j++){
   if(p>=end||*p<0||*p>1000000)fail("bad row");
   if(*p>(end-p-1)/4||q>=sh.end()-1)fail("truncated row or order");
   p+=1+4*(*p);
   q=(const char*)memchr(q+1,'\n',sh.end()-q-1);
   if(!q)fail("short order");
  }
  q++;
 }
 if(p!=end||q!=sh.end())fail("unexpected input length");
 return v;
}
struct KeyHash{
 size_t operator()(uint64_t x)const{
  x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
 }
};
using Index=unordered_map<i64,int,KeyHash>;
struct Term {int var,k,h;};
struct Raw{ i64 label;Term t;};
struct Eq {i64 label; vector<Term> terms;};
inline int decode(i64 x){
 if(x>i64(P/2))x-=P;
 if(x< -65535 || x>65535)fail("nonintegral or large row entry %ld",x);
 return (int)x;
}
struct Input {
 int n=0,np=0,ns=0;
 vector<int> ord;
 vector<Eq> eq;
 vector<Raw> out;
 void load(Span a,const char*end){
  n=a.n;
  vector<int> st;
  vector<i64> piv;
  vector<bool> seen(n);
  for(int i=0;i<n;i++){
   int j=readnum(a.sh,end);i64 l=readnum(a.sh,end);
   if(j<0||j>=n||seen[j])fail("bad permutation");
   seen[j]=true;
   if(l){ord.push_back(j);piv.push_back(l);}else st.push_back(j);
  }
  np=ord.size();ns=n-np;
  ord.insert(ord.end(),st.begin(),st.end());
  vector<const i64*> row(n);
  for(auto &b:row){b=a.rows;a.rows+=1+4*(*a.rows);}
  Index id;id.reserve(2*n);
  eq.reserve(n+ns+10);
  auto idx=[&](i64 l){
    auto [it,b]=id.emplace(l,eq.size());
    if(b)eq.push_back({l,{}});
    return it->second;
  };
  for(auto l:piv)idx(l);
  if(eq.size()!=np)fail("repeated pivot");
  for(int j=0;j<n;j++){
   auto b=row[ord[j]];i64 m=*b++;
   for(;m--;b+=4){
    Term t{j,decode(b[1]),decode(b[2])};
    if(b[3]==1){
     auto &v=eq[idx(*b)].terms;
     if(v.size()&&v.back().var==j){v.back().k+=t.k;v.back().h+=t.h;}
     else v.push_back(t);
    }else out.push_back({*b,t});
   }
  }
  if(eq.size()<n)fail("too few labels");
  vector<int> rest;
  for(int j=np;j<eq.size();++j)rest.push_back(j);
  sort(rest.begin(),rest.end(),[&](int a,int b){return eq[a].terms.size()<eq[b].terms.size();});
  vector<Eq> tmp;
  for(int j:rest)tmp.push_back(move(eq[j]));
  move(tmp.begin(),tmp.end(),eq.begin()+np);
 }
};
struct __attribute__((packed)) Coef {u64 v;int j;};
using Vec=vector<Coef>;
struct Pivot{
 int eq,var;
 u64 norm;
 Vec lo,up,lag;
};
struct Waiting{
 int eq;
 Vec k,lo;
};
// Bit set with two summary levels, ordered by the elimination index.
struct Active{
 vector<u64> b,c;
 u64 d=0;
 Active(int n):b((n+63)/64),c((b.size()+63)/64){if(c.size()>64)fail("bitset capacity");}
 void put(int x){
  int a=x>>6;
  if(!b[a]){
   if(!c[a>>6])d|=1ull<<(a>>6);
   c[a>>6]|=1ull<<(a&63);
  }
  b[a]|=1ull<<(x&63);
 }
 int pop(){
  int i=__builtin_ctzll(d),j=__builtin_ctzll(c[i])+i*64,k=__builtin_ctzll(b[j]);
  if(!(b[j]&=b[j]-1))if(!(c[i]&=c[i]-1))d&=d-1;
  return j*64+k;
 }
};
struct Sparse{
 vector<u64> val;
 vector<uint8_t> mark;
 vector<int> ix;
 Sparse(int n):val(n),mark(n){}
 inline void enter(int j,u64 f){
   if(!mark[j]){mark[j]=1;ix.push_back(j);}
   val[j]=add(val[j],f);
 }
 inline void mac(const Vec&v,u64 f){
   for(auto a:v)enter(a.j,mul(a.v,f));
 }
 Vec take(u64 scale=1){
   Vec v;v.reserve(ix.size());
   for(int j:ix){
    if(val[j])v.push_back({mul(val[j],scale),j});
    val[j]=0;mark[j]=0;
   }
   ix.clear();return v;
 }
};
struct Builder{
 const Input &a;
 int sec,loss=0,det=0;
 vector<int> at;
 vector<Pivot> piv;
 Active active;
 Sparse k,h;
 explicit Builder(const Input&in,int s):a(in),sec(s),at(a.n,-1),active(a.n),k(a.n),h(a.n){piv.reserve(a.n);}
 inline void put(int j,u64 v){
  if(!v)return;
  if(at[j]>=0 && !k.val[j])active.put(at[j]);
  k.enter(j,v);
 }
 void build(){
  vector<Waiting> waiting;
  auto process=[&](int e,Vec&& lo,int depth){
    while(active.d){
     int t=active.pop();const auto &p=piv[t];
     u64 f=k.val[p.var];if(!f)continue;
     k.val[p.var]=0;
     lo.push_back({f,t});
     for(Coef z:p.up)put(z.j,mul(z.v,f));
     h.mac(p.lag,f);
    }
    int j=a.n;
    for(int i:k.ix)if(k.val[i])j=min(j,i);
    if(e<a.np&&e!=j)fail("bad sparse pivot in sector %d eq %d got %d",sec,e,j);
    if(j<a.n){
     u64 scale=neg(inverse(k.val[j]));
     k.val[j]=0;
     at[j]=piv.size();
     piv.push_back({e,j,scale,move(lo),k.take(scale),h.take(scale)});
     loss=max(loss,depth);det+=depth;
    }else{
     k.take();
     Vec v=h.take();
     if(!v.empty()){
      lo.push_back({0,-1});
      waiting.push_back({e,move(v),move(lo)});
     }
    }
  };
  for(int e=0;e<a.eq.size()&&piv.size()<a.n;++e){
   for(auto t:a.eq[e].terms){
    put(t.var,t.k<0?P+t.k:t.k);
    if(t.h)h.enter(t.var,t.h<0?P+t.h:t.h);
   }
   process(e,{},0);
  }
  for(int d=1;piv.size()<a.n;d++){
   if(d>30||waiting.empty())fail("singular sector %d at depth %d, %zu / %d",sec,d,piv.size(),a.n);
   vector<Waiting> w;w.swap(waiting);
   for(auto&r:w){
    for(auto z:r.k)put(z.j,z.v);
    process(r.eq,move(r.lo),d);
    if(piv.size()==a.n)break;
   }
  }
 }
};
