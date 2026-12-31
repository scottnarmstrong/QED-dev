#pragma once
#include "factors.h"
#include "exact.h"

// Check the original integer equations directly, one unused prime at a
// time, without factoring any matrix or reading the lifted digits.
constexpr u64 CHECK_PRIMES[] = {(1ULL<<61)-31, (1ULL<<61)-45};

inline u64 power_mod(u64 a,u64 n,u64 p){
 u64 r=1;
 for(;n;n>>=1,a=u128(a)*a%p)if(n&1)r=u128(r)*a%p;
 return r;
}

inline bool verify_prime(const Paths&paths,int width,const string&table,u64 prime){
 using Residual=array<i128,WW>;
 unordered_map<i64,Residual,KeyHash> residual;
 unordered_set<i64,KeyHash> checked;
 paths.check_q();
 Mapped target(paths.target);
 for(auto p=target.b;p<target.end();){
  auto &r=residual[readnum(p,target.end())];
  for(int j=0;j<7;j++){
   i64 x=readnum(p,target.end());
   if(abs(x)>1000000000LL)fail("target coefficient range");
   if(paths.offset+j<width)r[paths.offset+j]+=x;
  }
  if(p>=target.end()||*p++!='\n')fail("invalid target line");
 }

 Mapped bin(paths.rows),sh(paths.order);
 auto spans=index_input(bin,sh);
 ifstream in(table);
 if(!in)fail("opening exact table %s",table.c_str());
 Line row;
 string line;
 long total=0,bad=0,equations=0;
 for(size_t sector=0;sector<spans.size();sector++){
  auto span=spans[sector];
  unordered_set<i64,KeyHash> owned;
  // The prescribed pivots also identify equations with no stored terms.
  auto order=span.sh;
  for(int j=0;j<span.n;j++){
   readnum(order,sh.end());
   i64 label=readnum(order,sh.end());
   if(label)owned.insert(label);
  }
  auto b=span.rows;
  for(int j=0;j<span.n;j++,total++){
   if(!getline(in,line))fail("short exact table at row %ld",total);
   row.parse(line,total,paths.offset,width);
   if(row.sector!=int(sector))fail("sector mismatch at row %ld",total);
   u64 den=mpz_fdiv_ui(row.den.get_mpz_t(),prime);
   if(!den)fail("denominator divisible by check prime %lu at row %ld",prime,total);
   u64 inv=den==1?1:power_mod(den,prime-2,prime);
   u64 y[WW];
   for(int k=0;k<width;k++){
    u64 num=mpz_fdiv_ui(row.num[k].get_mpz_t(),prime);
    y[k]=inv==1?num:u128(num)*inv%prime;
   }
   i64 n=*b++;
   for(;n--;b+=4){
    i64 label=b[0];
    if(checked.count(label))fail("contribution to an already checked equation %ld",label);
    if(b[3]==1)owned.insert(label);
    int k=decode(b[1]),h=decode(b[2]);
    auto &r=residual[label];
    // Keep integer sums of the modular representatives. Even on the
    // largest table all products and sums fit in signed 128 bits.
    if(k)for(int t=0;t<width;t++)r[t]+=i128(k)*y[t];
    if(h)for(int t=1;t<width;t++)r[t]+=i128(h)*y[t-1];
   }
  }
  // Every owned equation is tested, including redundant and zero rows.
  // An absent residual is identically zero.
  for(i64 label:owned){
   if(!checked.insert(label).second)fail("duplicate equation %ld",label);
   equations++;
   auto it=residual.find(label);
   if(it==residual.end())continue;
   for(int t=0;t<width;t++)if(it->second[t]%i128(prime)!=0){
    if(bad<5)fprintf(stderr,"equation mismatch prime %lu sector %zu label %ld order %d\n",prime,sector,label,t-paths.offset);
    bad++;
   }
   residual.erase(it);
  }
 }
 if(total!=paths.count||getline(in,line)||!in.eof()||in.bad())fail("wrong exact table length");
 // The remaining labels are the reduction remainder, with no equation
 // in this input. They are not required to vanish.
 long terminal_nonzero=0;
 for(auto&entry:residual){
  for(int t=0;t<width;t++)if(entry.second[t]%i128(prime)!=0){
   terminal_nonzero++;
   break;
  }
 }
 printf("VERIFY prime %lu rows %ld equations %ld coefficients %ld mismatches %ld nonzero terminal labels %ld\n",
        prime,total,equations,equations*width,bad,terminal_nonzero);
 return bad==0;
}

inline bool verify_table(const Paths&paths,int width,const string&table){
 if(width<1||width>WW)fail("invalid verification width");
 bool ok=true;
 double start=seconds(),c=cpu();
 for(u64 p:CHECK_PRIMES)if(!verify_prime(paths,width,table,p))ok=false;
 printf("VERIFY END %s wall %.3f cpu %.3f peak_KiB %ld\n",ok?"ok":"failed",seconds()-start,cpu()-c,rss());
 return ok;
}
