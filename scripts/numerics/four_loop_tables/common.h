#pragma once
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <omp.h>
#include <zstd.h>
using namespace std;
using i64=int64_t;
using u64=uint64_t;
using i128=__int128;
using u128=unsigned __int128;
constexpr u64 P=(1ULL<<61)-1;
constexpr int WW=30;
[[noreturn]] void fail(const char*fmt,...){
 va_list v; va_start(v,fmt); vfprintf(stderr,fmt,v);va_end(v);fprintf(stderr,"\n");exit(1);
}
double seconds(clockid_t c=CLOCK_MONOTONIC){
 timespec t;clock_gettime(c,&t);return t.tv_sec+1.e-9*t.tv_nsec;
}
double cpu(){return seconds(CLOCK_PROCESS_CPUTIME_ID);}
long rss(){struct rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss;}
struct Mapped{
 size_t size; const char*b;
 Mapped(const string&f){
   int fd=open(f.c_str(),O_RDONLY);
   if(fd<0)fail("open %s: %s",f.c_str(),strerror(errno));
   off_t length=lseek(fd,0,SEEK_END);
   if(length<=0)fail("empty or unreadable input %s",f.c_str());
   size=length;b=(const char*)mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
   close(fd);if(b==MAP_FAILED)fail("map %s",f.c_str());
 }
 ~Mapped(){munmap((void*)b,size);}
 const char*end()const{return b+size;}
};
// A settings file contains one key and value per line. Relative paths are
// resolved against the settings file, independently of the working directory.
struct Paths {
 string rows,order,q,target,dir,certificate;
 int offset=0, count=0;
 explicit Paths(const string&file){
  ifstream in(file);
  if(!in)fail("opening settings %s",file.c_str());
  map<string,string> values;
  string line;
  while(getline(in,line)){
   istringstream words(line);
   string key,value,extra;
   if(!(words>>key)||key[0]=='#')continue;
   if(!(words>>quoted(value))||words>>extra||!values.emplace(key,value).second)
    fail("invalid settings line: %s",line.c_str());
  }
  auto get=[&](const string&key,bool optional=false){
   auto it=values.find(key);
   if(it==values.end()){
    if(optional)return string();
    fail("missing setting %s",key.c_str());
   }
   string value=it->second;values.erase(it);return value;
  };
  auto path=[&](const string&key,bool optional=false){
   string value=get(key,optional);
   if(value.empty()&&optional)return value;
   return (filesystem::absolute(file).parent_path()/value).lexically_normal().string();
  };
  auto number=[&](const string&key){
   string value=get(key);
   int n;
   auto r=from_chars(value.data(),value.data()+value.size(),n);
   if(r.ec!=errc()||r.ptr!=value.data()+value.size())fail("invalid integer setting %s",key.c_str());
   return n;
  };
  rows=path("rows");order=path("order");q=path("q");target=path("target");
  dir=path("output");certificate=path("certificate",true);
  offset=number("offset");count=number("row-count");
  if(offset<0||offset>WW-7||count<=0||!values.empty())fail("invalid table settings");
 }
 void check_q()const{
  ifstream in(q);int k=0,n=0;
  while(in>>k){if(k!=(n==offset))fail("unexpected q");++n;}
  if(!in.eof()||n!=offset+1)fail("missing or invalid q");
 }
};
inline i64 readnum(const char*&p,const char*end){
 while(p<end && *p<=' ')++p;
 bool neg=p<end && *p=='-';if(neg)++p;
 i64 x=0;
 auto r=from_chars(p,end,x);
 if(r.ec!=errc())fail("invalid integer");
 p=r.ptr;return neg?-x:x;
}
inline u64 add(u64 a,u64 b){u64 c=a+b;return c>=P?c-P:c;}
inline u64 neg(u64 a){return a?P-a:0;}
inline u64 reduce(u128 a){
 u64 w=(u64(a)&P)+((u64)(a>>61)&P)+(a>>122);
 return add(w&P,w>>61);
}
inline u64 mul(u64 a,u64 b){
 u128 c=u128(a)*b;
 return add(u64(c)&P,u64(c>>61));
}
inline u64 inverse(u64 a){
 if(!a)fail("zero inversion");
 if(a==1||a==P-1)return a;
 u64 r=1;for(u64 n=P-2;n;n>>=1,a=mul(a,a))if(n&1)r=mul(r,a);
 return r;
}
inline size_t checkz(size_t x){
 if(ZSTD_isError(x))fail("zstd %s",ZSTD_getErrorName(x));
 return x;
}
struct Writer {
 FILE *f=nullptr;
 ZSTD_CCtx *z=ZSTD_createCCtx();
 vector<char> buf;
 string name;
 Writer(const string&file,int level):buf(ZSTD_CStreamOutSize()),name(file){
  f=fopen((name+".part").c_str(),"wb");
  if(!f||!z)fail("creating %s",name.c_str());
  checkz(ZSTD_CCtx_setParameter(z,ZSTD_c_compressionLevel,level));
  checkz(ZSTD_CCtx_setParameter(z,ZSTD_c_checksumFlag,1));
 }
 void write(const void *a,size_t bytes,bool last=false){
  ZSTD_inBuffer in{a,bytes,0};size_t w;
  do{
   ZSTD_outBuffer out{buf.data(),buf.size(),0};
   w=checkz(ZSTD_compressStream2(z,&out,&in,last?ZSTD_e_end:ZSTD_e_continue));
   if(out.pos && fwrite(buf.data(),1,out.pos,f)!=out.pos)fail("writing %s",name.c_str());
  }while(in.pos<in.size||(last&&w));
 }
 void finish(){
  write(nullptr,0,true);
  if(fflush(f)||fsync(fileno(f))||fclose(f))fail("closing %s",name.c_str());
  f=nullptr;
 }
 void publish(){
  if(rename((name+".part").c_str(),name.c_str()))fail("rename %s",name.c_str());
 }
 ~Writer(){if(f)fclose(f);ZSTD_freeCCtx(z);}
};
struct Reader {
 FILE *f;
 string name;
 ZSTD_DCtx *z=ZSTD_createDCtx();
 vector<char> buf;
 ZSTD_inBuffer in;
 size_t need=1;
 explicit Reader(const string&path):name(path),buf(ZSTD_DStreamInSize()),in{buf.data(),0,0}{
   f=fopen(name.c_str(),"rb");if(!f||!z)fail("opening %s",name.c_str());
 }
 size_t take(void *a,size_t bytes){
   ZSTD_outBuffer out{a,bytes,0};
   while(out.pos<bytes){
    if(in.pos==in.size){
     in.size=fread(buf.data(),1,buf.size(),f);in.pos=0;
     if(!in.size){
      if(need||ferror(f))fail("truncated %s",name.c_str());
      break;
     }
    }
    need=checkz(ZSTD_decompressStream(z,&out,&in));
   }
   return out.pos;
 }
 void read(void *a,size_t n){if(take(a,n)!=n)fail("short data %s",name.c_str());}
 void finish(){char x;if(take(&x,1))fail("trailing data %s",name.c_str());}
 ~Reader(){fclose(f);ZSTD_freeDCtx(z);}
};
inline string digitfile(const string&dir,int d){return dir+"/digit-"+to_string(d)+".zst";}
inline string carryfile(const string&dir,int d){return dir+"/carry-"+to_string(d)+".zst";}
