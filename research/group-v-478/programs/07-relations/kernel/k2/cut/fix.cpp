// fix DIR CUT.blk OUT.blk LIMIT MAXPLACES MAXREC : in every file the sum of |k|+|h| at one label may be at most LIMIT (131071, test of the labels). Rows with a label above it go, the heaviest first, to the file
// that has most of their labels already and keeps the limits. Rows with a label of power -6 stay. Also prints the check of the result.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <map>
#include <set>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int main(int n,char**a){long LIM=atol(a[4]),MXP=atol(a[5]);vector<string> N;{FILE*p=popen(("ls "+string(a[1])+" | LC_ALL=C sort").c_str(),"r");char b[200];while(fgets(b,200,p)){string x(b);while(x.size()&&x.back()=='\n')x.pop_back();N.push_back(x);}pclose(p);}
 vector<u32> br;{FILE*f=fopen(a[2],"rb");fseek(f,0,SEEK_END);br.resize(ftell(f)/4);rewind(f);if(fread(br.data(),4,br.size(),f)!=br.size())return 1;fclose(f);}u32 nB=*max_element(br.begin(),br.end())+1;
 vector<u64> lab;vector<u32> w;vector<size_t> off{0};for(auto&x:N){auto rd=[&](string p,auto&v){FILE*f=fopen(p.c_str(),"rb");if(!f)exit(2);fseek(f,0,SEEK_END);v.resize(ftell(f)/sizeof(v[0]));rewind(f);if(v.size()&&fread(v.data(),sizeof(v[0]),v.size(),f)!=v.size())exit(2);fclose(f);};
  vector<u64> v;vector<u32> q;rd(string(a[1])+"/"+x,v);rd(string(a[1])+".w/"+x,q);size_t j=0;for(size_t i=0;i<v.size();){size_t m=v[i+1];i+=2;for(size_t k=0;k<m;k++,i+=2)lab.push_back(v[i]),w.push_back(q[j++]);off.push_back(lab.size());}if(j!=q.size())return 3;}
 u32 nR=off.size()-1;if(nR!=br.size())return 4;vector<vector<u32>> R(nB);vector<long> pl(nB,0);for(u32 r=0;r<nR;r++)R[br[r]].push_back(r),pl[br[r]]+=off[r+1]-off[r];
 auto low=[&](u32 r){for(size_t i=off[r];i<off[r+1];i++)for(int d=0;d<14;d++)if(!((lab[i]>>(4*d))&15))return true;return false;};
 for(int pass=0;pass<20;pass++){vector<pair<u32,u64>> bad;long mx=0;for(u32 b=0;b<nB;b++){vector<pair<u64,u32>> v;for(u32 r:R[b])for(size_t i=off[r];i<off[r+1];i++)v.push_back({lab[i],w[i]});sort(v.begin(),v.end());for(size_t i=0;i<v.size();){size_t j=i;long s=0;while(j<v.size()&&v[j].first==v[i].first)s+=v[j++].second;mx=max(mx,s);if(s>LIM)bad.push_back({b,v[i].first}),printf("file %u label %lu sum %ld in %zu entries\n",b,v[i].first,s,j-i);i=j;}}
  printf("pass %d: largest sum at a label of a file %ld, above the limit %zu\n",pass,mx,bad.size());fflush(stdout);if(bad.empty())break;
  for(auto&x:bad){u32 b=x.first;long s=0;vector<pair<long,u32>> c;for(u32 r:R[b]){long q=0;for(size_t i=off[r];i<off[r+1];i++)if(lab[i]==x.second)q+=w[i];s+=q;if(q&&!low(r))c.push_back({q,r});}sort(c.rbegin(),c.rend());set<u32> mv;for(auto&y:c){if(s<=LIM)break;s-=y.first;mv.insert(y.second);}
   if(s>LIM){printf("not possible\n");return 5;}
   // the file with most common labels, with room, and with enough room at every label
   unordered_map<u64,long> need;long e=0;for(u32 r:mv)for(size_t i=off[r];i<off[r+1];i++)need[lab[i]]+=w[i],e++;long best=-1;u32 B=0;for(u32 t=0;t<nB;t++)if(t!=b&&pl[t]+e<=MXP){unordered_map<u64,long> h;for(u32 r:R[t])for(size_t i=off[r];i<off[r+1];i++){auto it=need.find(lab[i]);if(it!=need.end())h[lab[i]]+=w[i];}bool ok=true;for(auto&y:h)ok&=y.second+need[y.first]<=LIM;if(ok&&(long)h.size()>best)best=h.size(),B=t;}
   if(best<0){printf("no file\n");return 6;}printf("  %zu rows with %ld entries from file %u to file %u (%ld of %zu labels there)\n",mv.size(),e,b,B,best,need.size());
   vector<u32> k;for(u32 r:R[b])if(!mv.count(r))k.push_back(r);R[b]=k;pl[b]-=e;for(u32 r:mv)R[B].push_back(r),br[r]=B;pl[B]+=e;}}
 FILE*f=fopen(a[3],"wb");fwrite(br.data(),4,nR,f);fclose(f);printf("largest file %ld entries\n",*max_element(pl.begin(),pl.end()));}
