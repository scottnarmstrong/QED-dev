// tables DIR CUT.blk PLACES : which labels go into which closing table. Counts closing tables and pairs (file, table) if the labels are cut in their own order (as the library does today), and if they are cut
// so that a table needs few files: the set of labels is halved again and again, each time at the median of the first, the last or the middle file of a label in an order of the files by common labels
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <numeric>
#include <string>
#include <chrono>
#include <cstring>
#include <cmath>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; const u64 P=(1ULL<<61)-1;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
// labels in rows.bin have the power number a at the hexadecimal digit 13-a; in the library it is the digit a. From here on, and in the files that this program writes, the digits are as in the library, so that the order of the labels is the same
u64 lib(u64 y){u64 r=y>>56<<56;for(int a=0;a<14;a++)r|=(y>>(4*(13-a))&15)<<(4*a);return r;}
int main(int n,char**a){double t0=now();long CAP=atol(a[3]);vector<string> names;{FILE*p=popen(("ls "+string(a[1])+" | LC_ALL=C sort").c_str(),"r");char b[200];while(fgets(b,200,p)){string x(b);while(x.size()&&x.back()=='\n')x.pop_back();names.push_back(x);}pclose(p);}
  struct T{u32 b;u64 l,z;};vector<u32> br;{FILE*f=fopen(a[2],"rb");fseek(f,0,SEEK_END);br.resize(ftell(f)/4);rewind(f);if(fread(br.data(),4,br.size(),f)!=br.size())return 1;fclose(f);}u32 nB=*max_element(br.begin(),br.end())+1;
  vector<vector<pair<u64,u64>>> own(nB);{size_t r=0;for(auto&x:names){FILE*f=fopen((string(a[1])+"/"+x).c_str(),"rb");fseek(f,0,SEEK_END);size_t z=ftell(f)/8;rewind(f);vector<u64> v(z);if(z&&fread(v.data(),8,z,f)!=z)return 1;fclose(f);for(size_t i=0;i<z;){size_t m=v[i+1];i+=2;auto&o=own[br[r++]];for(size_t k=0;k<m;k++,i+=2)o.push_back({lib(v[i]),v[i+1]});}}if(r!=br.size())return 2;}
  // labels: only those that are left in a file; numbers 0, 1, ... in ascending order of the label
  vector<vector<pair<u64,u64>>> left(nB);vector<u64> id;
  for(u32 b=0;b<nB;b++){auto&o=own[b];sort(o.begin(),o.end());for(size_t i=0;i<o.size();){size_t j=i;u64 s=0;while(j<o.size()&&o[j].first==o[i].first)s=(s+o[j++].second)%P;if(s)left[b].push_back({o[i].first,s}),id.push_back(o[i].first);i=j;}vector<pair<u64,u64>>().swap(o);}
  sort(id.begin(),id.end());id.erase(unique(id.begin(),id.end()),id.end());u32 nL=id.size();vector<u64> tot(nL,0);vector<u32> cnt(nL+1,0);vector<vector<u32>> F(nB);
  for(u32 b=0;b<nB;b++)for(auto&x:left[b]){u32 l=lower_bound(id.begin(),id.end(),x.first)-id.begin();F[b].push_back(l);tot[l]=(tot[l]+x.second)%P;cnt[l+1]++;}
  for(u32 l=0;l<nL;l++)cnt[l+1]+=cnt[l];vector<u32> at(cnt.begin(),cnt.end()-1),fl(cnt[nL]);for(u32 b=0;b<nB;b++)for(u32 l:F[b])fl[at[l]++]=b;
  auto deg=[&](u32 l){return cnt[l+1]-cnt[l];};auto pl=[&](u32 l){return (long)deg(l)+(tot[l]!=0);};
  long C=cnt[nL],R=0;for(u32 l=0;l<nL;l++)R+=tot[l]!=0;printf("files %u closing rows %ld remaining %ld places in closing tables %ld, %.0f s\n",nB,C,R,C+R,now()-t0);
  vector<u32> S;for(u32 l=0;l<nL;l++)if(deg(l))S.push_back(l);
  // order of the files: common labels W[b][c], joined step by step (average linkage), then the order of the leaves
  vector<vector<double>> W(nB,vector<double>(nB,0));for(u32 l:S){u32 d=deg(l);if(d>40)continue;for(u32 i=cnt[l];i<cnt[l+1];i++)for(u32 j=i+1;j<cnt[l+1];j++){W[fl[i]][fl[j]]+=1.0/(d-1);W[fl[j]][fl[i]]+=1.0/(d-1);}}
  vector<vector<u32>> cl(nB);for(u32 b=0;b<nB;b++)cl[b]={b};vector<char> dead(nB,0);auto A=W;
  for(u32 k=1;k<nB;k++){double best=-1;u32 x=0,y=0;for(u32 i=0;i<nB;i++)if(!dead[i])for(u32 j=i+1;j<nB;j++)if(!dead[j]){double q=A[i][j]/((double)cl[i].size()*cl[j].size());if(q>best)best=q,x=i,y=j;}
    // orientation: join the ends that share most
    auto w=[&](u32 p,u32 q){double s=0;for(u32 i=0;i<cl[p].size()&&i<8;i++)for(u32 j=0;j<cl[q].size()&&j<8;j++)s+=W[cl[p][cl[p].size()-1-i]][cl[q][j]];return s;};
    double s[4];for(int o=0;o<4;o++){if(o&1)reverse(cl[x].begin(),cl[x].end());if(o&2)reverse(cl[y].begin(),cl[y].end());s[o]=w(x,y);if(o&1)reverse(cl[x].begin(),cl[x].end());if(o&2)reverse(cl[y].begin(),cl[y].end());}int o=max_element(s,s+4)-s;if(o&1)reverse(cl[x].begin(),cl[x].end());if(o&2)reverse(cl[y].begin(),cl[y].end());
    cl[x].insert(cl[x].end(),cl[y].begin(),cl[y].end());dead[y]=1;for(u32 i=0;i<nB;i++)A[x][i]+=A[y][i],A[i][x]=A[x][i];}
  vector<u32> pos(nB);for(u32 i=0;i<nB;i++)pos[cl[0][i]]=i;printf("order of the files, %.0f s\n",now()-t0);
  vector<char> seen(nB);auto nf=[&](vector<u32>::iterator b,vector<u32>::iterator e){fill(seen.begin(),seen.end(),0);u32 k=0;for(;b!=e;++b)for(u32 i=cnt[*b];i<cnt[*b+1];i++)if(!seen[fl[i]])seen[fl[i]]=1,k++;return k;};
  struct Tb{long p;u32 f;long rec;};vector<Tb> tb;
  auto stat=[&](const char*nm){long pr=0,p=0,rec=0,mx=0,mf=0;for(auto&t:tb)pr+=t.f,p+=t.p,rec+=t.rec,mx=max(mx,t.p),mf=max(mf,(long)t.f);printf("%s: closing tables %zu, places %ld (largest %ld), pairs file/table %ld (%.1f files for a table, at most %ld), closing records of the files %ld, full ones %ld\n",nm,tb.size(),p,mx,pr,(double)pr/tb.size(),mf,rec,C/32);fflush(stdout);};
  vector<u32> c2(nB);auto add=[&](vector<u32>::iterator b,vector<u32>::iterator e){fill(c2.begin(),c2.end(),0);Tb t{0,0,0};for(;b!=e;++b){t.p+=pl(*b);for(u32 i=cnt[*b];i<cnt[*b+1];i++)c2[fl[i]]++;}for(u32 x:c2)if(x)t.f++,t.rec+=(x+31)/32;tb.push_back(t);};
  {long p=0;auto b=S.begin();FILE*o=getenv("CUTS")?fopen(getenv("CUTS"),"w"):0;for(auto i=S.begin();i!=S.end();++i){if(p+pl(*i)>CAP){if(o)fprintf(o,"%lu\n",id[*i]);add(b,i);b=i;p=0;}p+=pl(*i);}add(b,S.end());stat("in the order of the labels (as today)");if(o){fclose(o);
    // CUTS=file: first label of each closing table from the second on; and for each closing table the files that have rows there
    string q=string(getenv("CUTS"))+".files";o=fopen(q.c_str(),"w");auto c=S.begin();for(size_t k=0;k<tb.size();k++){fill(c2.begin(),c2.end(),0);long z=0;while(z<tb[k].p){z+=pl(*c);for(u32 j=cnt[*c];j<cnt[*c+1];j++)c2[fl[j]]=1;++c;}for(u32 f=0;f<nB;f++)if(c2[f])fprintf(o,"%u ",f);fprintf(o,"\n");}fclose(o);
    // the labels with a closing row of each file, ascending, in the order and with the digits of the library
    if(getenv("CLOSE"))for(u32 b=0;b<nB;b++){vector<u64> v;for(u32 l:F[b])v.push_back(id[l]);string p=string(getenv("CLOSE"))+"/"+to_string(b)+".lab";FILE*f=fopen(p.c_str(),"wb");if(!f)return 4;fwrite(v.data(),8,v.size(),f);fclose(f);}
    return 0;}}
  // SPLIT=1: the labels that remain (the rows of the target) are cut in the order of the labels, in tables of their own; the others are free
  vector<Tb> tt;vector<u32> S0;if(getenv("SPLIT")){tb.clear();vector<u32> S1;for(u32 l:S)(tot[l]?S0:S1).push_back(l);long p=0;auto b=S0.begin();for(auto i=S0.begin();i!=S0.end();++i){if(p+pl(*i)>CAP){add(b,i);b=i;p=0;}p+=pl(*i);}add(b,S0.end());stat("labels of the target, in the order of the labels");tt=tb;S.swap(S1);}
  tb.clear();vector<u64> key(nL);long tp=0;for(u32 l:S)tp+=pl(l);
  auto rec=[&](auto&&self,size_t lo,size_t hi,long p,int parts)->void{if(parts<=1){add(S.begin()+lo,S.begin()+hi);return;}int q=parts/2;long goal=p*q/parts;double best=1e18;int bk=0;size_t bm=0;long bp=0;
    for(int k=0;k<7;k++){for(size_t i=lo;i<hi;i++){u32 l=S[i],mn=~0u,mx=0,sm=0,d=deg(l);for(u32 j=cnt[l];j<cnt[l+1];j++){u32 x=pos[fl[j]];mn=min(mn,x);mx=max(mx,x);sm+=x;}u64 y=k==0?(u64)mn<<32|mx:k==1?(u64)mx<<32|mn:k==2?(u64)(sm*16/d)<<32|mn:k==3?(u64)(mx-mn)<<32|mn:k==4?(u64)(mn+mx)<<32|(mx-mn):k==5?(u64)d<<32|mn:(u64)((mx-mn)/40)<<48|(u64)(mn+mx)<<20|mn;key[l]=y;}
      sort(S.begin()+lo,S.begin()+hi,[&](u32 x,u32 y){return key[x]<key[y]||(key[x]==key[y]&&x<y);});long s=0;size_t m=lo;while(m<hi&&s<goal)s+=pl(S[m++]);double c=(double)nf(S.begin()+lo,S.begin()+m)*q+(double)nf(S.begin()+m,S.begin()+hi)*(parts-q);if(c<best)best=c,bk=k,bm=m,bp=s;}
    {int k=bk;for(size_t i=lo;i<hi;i++){u32 l=S[i],mn=~0u,mx=0,sm=0,d=deg(l);for(u32 j=cnt[l];j<cnt[l+1];j++){u32 x=pos[fl[j]];mn=min(mn,x);mx=max(mx,x);sm+=x;}u64 y=k==0?(u64)mn<<32|mx:k==1?(u64)mx<<32|mn:k==2?(u64)(sm*16/d)<<32|mn:k==3?(u64)(mx-mn)<<32|mn:k==4?(u64)(mn+mx)<<32|(mx-mn):k==5?(u64)d<<32|mn:(u64)((mx-mn)/40)<<48|(u64)(mn+mx)<<20|mn;key[l]=y;}sort(S.begin()+lo,S.begin()+hi,[&](u32 x,u32 y){return key[x]<key[y]||(key[x]==key[y]&&x<y);});}
    self(self,lo,bm,bp,q);self(self,bm,hi,p-bp,parts-q);};
  int parts=tp*1.03/CAP+1;rec(rec,0,S.size(),tp,parts);stat("ordered by common files");if(tt.size()){auto q=tb;tb.insert(tb.begin(),tt.begin(),tt.end());stat("both kinds together");tb=q;}printf("%.0f s\n",now()-t0);
  if(!getenv("SPLIT")) // better: single labels move to the table where their files have many rows already; the cost of a pair with c rows is c/(c+s), s falls from 30 to 1
  {int T=parts,TT=(T+7)/8*8;vector<int> tab(nL,-1);{size_t i=0;for(int k=0;k<(int)tb.size();k++){long p=0;while(i<S.size()&&p<tb[k].p){tab[S[i]]=k;p+=pl(S[i]);i++;}}if(i!=S.size())return 3;}
   vector<int> c((size_t)nB*T,0);vector<long> w(T,0);for(u32 l:S){int k=tab[l];w[k]+=pl(l);for(u32 j=cnt[l];j<cnt[l+1];j++)c[(size_t)fl[j]*T+k]++;}
   vector<float> m((size_t)nB*TT,0),v(TT);vector<u32> o=S;u64 x=88172645463325252ULL;auto rnd=[&](){x^=x<<13;x^=x>>7;x^=x<<17;return x;};for(size_t i=o.size();i>1;i--)swap(o[i-1],o[rnd()%i]);
   vector<double> sc={30,10,3,1};for(size_t q=0;q<sc.size();q++)for(int pass=0;pass<3;pass++){double s=sc[q];vector<float> ex(400000);for(size_t i=0;i<ex.size();i++)ex[i]=s/((i+s)*(i+s+1));auto E=[&](int k){return k<(int)ex.size()?ex[k]:0.f;};
     for(u32 b=0;b<nB;b++)for(int k=0;k<T;k++)m[(size_t)b*TT+k]=E(c[(size_t)b*T+k]);long mv=0;
     for(u32 l:o){int k0=tab[l];long p=pl(l);u32 a0=cnt[l],a1=cnt[l+1];fill(v.begin(),v.end(),0.f);for(u32 j=a0;j<a1;j++){const float*r=&m[(size_t)fl[j]*TT];for(int k=0;k<TT;k++)v[k]+=r[k];}
       float cur=0;for(u32 j=a0;j<a1;j++)cur+=E(c[(size_t)fl[j]*T+k0]-1);int B=k0;float best=cur*0.9999f;for(int k=0;k<T;k++)if(v[k]<best&&k!=k0&&w[k]+p<=CAP)best=v[k],B=k;
       if(B!=k0){mv++;w[k0]-=p;w[B]+=p;tab[l]=B;for(u32 j=a0;j<a1;j++){size_t f=fl[j];m[f*TT+k0]=E(--c[f*T+k0]);m[f*TT+B]=E(++c[f*T+B]);}}}
     long pr=0;for(int z:c)pr+=z>0;if(pass==2)printf("  s %.0f moved %ld pairs %ld, %.0f s\n",s,mv,pr,now()-t0),fflush(stdout);}
   stable_sort(S.begin(),S.end(),[&](u32 x,u32 y){return tab[x]<tab[y]||(tab[x]==tab[y]&&x<y);});tb.clear();for(size_t i=0;i<S.size();){size_t j=i;while(j<S.size()&&tab[S[j]]==tab[S[i]])j++;add(S.begin()+i,S.begin()+j);i=j;}stat("after moves of single labels");
   vector<long> z;for(auto&t:tb)z.push_back(t.f);sort(z.begin(),z.end());printf("files for a table: ");for(int i=0;i<=10;i++)printf("%ld ",z[(z.size()-1)*i/10]);printf("\n");}
  if(n>4&&!getenv("SPLIT")){FILE*o=fopen(a[4],"wb");fwrite(S.data(),4,S.size(),o);fclose(o);}
}
