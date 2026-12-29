// low DIR : labels with a power -6 (digit 0 in the number of a label, base 16): their number, the rows with them, their sums, and the groups of records that they tie together
#include <cstdio>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <numeric>
#include <algorithm>
using namespace std; typedef uint64_t u64; const u64 P=(1ULL<<61)-1;
int main(int n,char**a){vector<string> N;{FILE*p=popen(("ls "+string(a[1])+" | LC_ALL=C sort").c_str(),"r");char b[200];while(fgets(b,200,p)){string x(b);while(x.size()&&x.back()=='\n')x.pop_back();N.push_back(x);}pclose(p);}
 map<u64,u64> S;map<u64,vector<long>> R;map<long,int> rows;long r=0;vector<string> sec;
 for(auto&x:N){FILE*f=fopen((string(a[1])+"/"+x).c_str(),"rb");fseek(f,0,SEEK_END);size_t z=ftell(f)/8;rewind(f);vector<u64> v(z);if(z&&fread(v.data(),8,z,f)!=z)return 1;fclose(f);
  for(size_t i=0;i<z;r++){size_t m=v[i+1];i+=2;for(size_t k=0;k<m;k++,i+=2){u64 l=v[i];bool low=false;for(int d=0;d<14;d++)low|=((l>>(4*d))&15)==0;if(low){S[l]=(S[l]+v[i+1])%P;R[l].push_back(r);rows[r]=m;}}}}
 map<long,long> up;for(auto&x:rows)up[x.first]=x.first;auto root=[&](long x){while(up[x]!=x)x=up[x]=up[up[x]];return x;};for(auto&x:R)for(long y:x.second)up[root(y)]=root(x.second[0]);
 map<long,pair<long,long>> C;for(auto&x:rows){auto&c=C[root(x.first)];c.first++;c.second+=x.second;}long nz=0;for(auto&x:S)nz+=x.second!=0;long mr=0,me=0;for(auto&c:C)mr=max(mr,c.second.first),me=max(me,c.second.second);
 printf("rows %ld labels with -6: %zu, sum not 0 at %ld, in %zu rows; tied groups %zu, largest %ld rows %ld entries\n",r,S.size(),nz,rows.size(),C.size(),mr,me);int k=0;for(auto&x:S)if(k++<3)printf("label %lu host %lu\n",x.first,x.first>>56);}
