// rows2e ROWS.bin CERTIFICATE OUTDIR : input of part7 (one file for each sector; for each row u64: template, m, then m times label, coefficient times multiplier modulo 2^61-1)
// (and in OUTDIR.w for each entry |k|+|h| as u32) from the rows and the multipliers of the list, without exact numbers. Test: the sum over all rows at each label must be 0 except at the target and the final integrals.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 U; const u64 P=(1ULL<<61)-1;
static inline u64 mul(u64 a,u64 b){U x=(U)a*b;u64 r=(u64)(x&P)+(u64)(x>>61);return r>=P?r-P:r;}
static inline u64 mix(u64 h){h^=h>>33;h*=0xff51afd7ed558ccdULL;h^=h>>33;h*=0xc4ceb9fe1a85ec53ULL;h^=h>>33;return h;}
int main(int n,char**a){
  FILE*R=fopen(a[1],"rb"),*C=fopen(a[2],"r");setvbuf(R,0,_IOFBF,1<<24);setvbuf(C,0,_IOFBF,1<<24);
  map<pair<int,int>,vector<u64>> out;map<pair<int,int>,vector<uint32_t>> wt;long big=0;char*l=0;size_t cap=0;ssize_t len;u64 ev=0;int F=0,S=0;long left=0,rows=0,ent=0,zero=0,groups=0,dup=0;vector<int64_t> b;
  auto rd=[&](int64_t&x){return fread(&x,8,1,R)==1;};vector<pair<u64,u64>> tot;bool ok=n>4;
  while((len=getline(&l,&cap,C))>0){
    if(!strncmp(l,"LAYER",5)){u64 p,d;int k;if(sscanf(l,"LAYER %d prime %lu d %lu",&k,&p,&d)!=3||p!=P)return 2;ev=(d+P-4)%P;continue;}
    if(!strncmp(l,"REM",3)||l[0]=='L'||l[0]=='T'||l[0]=='\n')continue;
    if(l[0]=='S'){if(sscanf(l,"%*s %d %d",&F,&S)!=2)return 9;continue;}
    if(l[0]=='M'){if(sscanf(l,"%*s %*s %d %d",&F,&S)!=2)return 10;continue;}
    if(l[0]!='R'&&l[0]!='V'){fprintf(stderr,"line %s",l);return 3;}
    vector<long long> w;char*q=l+1;char*e;for(;;){long long x=strtoll(q,&e,10);if(e==q)break;w.push_back(x);q=e;}
    u64 v=((w.back()%(long long)P)+P)%P;w.pop_back();int ij=-1;size_t s0=0;if(l[0]=='R')ij=w[0],s0=1;if(w.size()-s0!=14){fprintf(stderr,"length %zu %s",w.size()-s0,l);return 4;}
    u64 T;if(ij>=0&&ij<100)T=mix(1000003ULL*(F*20+ij)+S*7919ULL+1);else{int mk=ij<0?0:ij-99;T=mix(((u64)F<<40)^((u64)S<<12)^mk^0x5bd1e995ULL<<20);for(int k=0;k<14;k++){long long x=w[s0+k];T=mix(T*31+(x<0?-x:0));}}
    while(left==0){int64_t x;if(!rd(x))return 5;left=x;groups++;}
    int64_t m;if(!rd(m))return 6;b.resize(4*m);if(fread(b.data(),32,m,R)!=(size_t)m)return 7;left--;rows++;ent+=m;if(!v)zero++;
    auto&o=out[{F,S}];auto&ow=wt[{F,S}];o.push_back(T);o.push_back(m);
    for(int64_t k=0;k<m;k++){auto ab=[](int64_t x){return x>(int64_t)(P/2)?(int64_t)P-x:x<0?-x:x;};int64_t q=ab(b[4*k+1])+ab(b[4*k+2]);if(q>65535)big++;ow.push_back(q);u64 c=((U)(((b[4*k+1]%(int64_t)P)+P)%P)+mul(((b[4*k+2]%(int64_t)P)+P)%P,ev))%P;u64 z=mul(c,v);o.push_back((u64)b[4*k]);o.push_back(z);if(ok)tot.push_back({(u64)b[4*k],z});}
  }
  int64_t x;while(left==0&&rd(x))left=x;if(left){fprintf(stderr,"rows left in rows.bin %ld\n",left);return 8;}
  printf("rows %ld entries %ld multiplier 0: %ld groups %ld sectors %zu\n",rows,ent,zero,groups,out.size());
  for(auto&g:out){string f=string(a[3])+"/"+to_string(g.first.first)+"_"+to_string(g.first.second)+".e";FILE*o=fopen(f.c_str(),"wb");fwrite(g.second.data(),8,g.second.size(),o);fclose(o);}
  for(auto&g:wt){string f=string(a[3])+".w/"+to_string(g.first.first)+"_"+to_string(g.first.second)+".e";FILE*o=fopen(f.c_str(),"wb");if(!o)return 11;fwrite(g.second.data(),4,g.second.size(),o);fclose(o);}printf("entries with |k|+|h| above 65535: %ld\n",big);
  if(ok){sort(tot.begin(),tot.end());long L=0,N=0;for(size_t i=0;i<tot.size();){size_t j=i;u64 s=0;while(j<tot.size()&&tot[j].first==tot[i].first)s=(s+tot[j++].second)%P;L++;N+=s!=0;i=j;}printf("labels %ld, sum not 0 at %ld\n",L,N);}
}
