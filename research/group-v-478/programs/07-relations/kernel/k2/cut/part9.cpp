// part9: part8 with the labels of power -6 kept in one file; part8: part7 with the size of a file measured by entries and records together (environment RW: entries that count like one record), and with fitted prices
// part ROWS.bin MAXENT SEED OUT : cut of the rows of a certificate into files with few closing rows.
// rows.bin: for each group: number of rows, for each row: number of entries, for each entry: label, two coefficients, flag (all 8 bytes)
// weight of a row = its entries; cost = sum over the labels in more than one file of the number of files (closing rows)
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
#include <numeric>
#include <queue>
#include <unordered_map>
#include <chrono>
#include <string>
#include <cstring>
#include <map>
#include <set>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
vector<u32> rw;vector<size_t> low;vector<u32> off,pin; vector<u32> grp; // rows: entries off[r]..off[r+1]
u32 nR=0,nL=0,nG=0,nT=0;int WT=10; double t0; double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Cnt{ // files of a label with their numbers of rows: small sorted lists
  vector<vector<pair<u32,u32>>> a;
  u32 get(u32 l,u32 b){for(auto&x:a[l])if(x.first==b)return x.second;return 0;}
  void add(u32 l,u32 b,int d){auto&v=a[l];for(size_t i=0;i<v.size();i++)if(v[i].first==b){v[i].second+=d;if(!v[i].second){v[i]=v.back();v.pop_back();}return;}v.push_back({b,(u32)d});}
};
long cost(Cnt&c){long s=0;for(u32 l=0;l<c.a.size();l++){auto&v=c.a[l];if(l<nL?v.size()>1:true)s+=v.size()*(l<nL?1:WT);}return s;}
int main(int n,char**a){ t0=now(); long MX=atol(a[2]); mt19937_64 rng(atol(a[3]));
  // a[1]: folder with the sector files, a[7]: weight of a record (in closing rows), a[8]: file with a given cut (groups of sectors), only evaluated
  vector<u64> val;vector<string> names;vector<u32> tp;{vector<u64> lab,tt;off.push_back(0);
   {FILE*p=popen(("ls "+string(a[1])+" | LC_ALL=C sort").c_str(),"r");char b[200];while(fgets(b,200,p)){string x(b);while(x.size()&&x.back()=='\n')x.pop_back();names.push_back(x);}pclose(p);}
   for(auto&x:names){FILE*f=fopen((string(a[1])+"/"+x).c_str(),"rb");fseek(f,0,SEEK_END);size_t z=ftell(f)/8;rewind(f);vector<u64> v(z);if(z&&fread(v.data(),8,z,f)!=z)return 1;fclose(f);
     for(size_t i=0;i<z;){tt.push_back(v[i]);size_t m=v[i+1];i+=2;for(size_t k=0;k<m;k++,i+=2)lab.push_back(v[i]),val.push_back(v[i+1]);off.push_back(lab.size());grp.push_back(nG);}nG++;}
   nR=grp.size();vector<u64> s=lab;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());nL=s.size();pin.resize(lab.size());
   for(size_t i=0;i<lab.size();i++)pin[i]=lower_bound(s.begin(),s.end(),lab[i])-s.begin();
   s=tt;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());nT=s.size();low.clear();for(size_t i=0;i<lab.size();i++){bool q=false;for(int d=0;d<14;d++)q|=((lab[i]>>(4*d))&15)==0;if(q)low.push_back(i);}tp.resize(nR);for(u32 r=0;r<nR;r++)tp[r]=nL+(lower_bound(s.begin(),s.end(),tt[r])-s.begin());}
  WT=n>7?atoi(a[7]):10; printf("templates %u weight %d\n",nT,WT);
  vector<u32> given;u32 gB=0;
  auto eval=[&](vector<u32>&br,u32 nB,const char*nm){ // exact: closing rows by residues, records of 32 rows
    vector<vector<u32>> R(nB);for(u32 r=0;r<nR;r++)R[br[r]].push_back(r);const u64 P=(1ULL<<61)-1;vector<u64> z(nL,0);vector<char> on(nL,0);long C=0,Q=0,CQ=0,pl=0,mxp=0,mxq=0,ov=0;double mxt=0;unordered_map<u32,int> q;vector<u32> li;
    for(u32 b=0;b<nB;b++){li.clear();q.clear();long p=0,c=0,k=0;for(u32 r:R[b]){q[tp[r]]++;for(u32 i=off[r];i<off[r+1];i++){u32 l=pin[i];if(!on[l])on[l]=1,li.push_back(l),z[l]=0;z[l]=(z[l]+val[i])%P;p++;}}
      for(u32 l:li){on[l]=0;if(z[l])c++;}for(auto&x:q)k+=(x.second+31)/32;C+=c;Q+=k;CQ+=(c+31)/32;pl+=p;mxp=max(mxp,p+c);long rc=k+(c+31)/32;mxq=max(mxq,rc);ov+=rc>8192;mxt=max(mxt,14.5+0.154e-3*(p+c)+17.5e-3*rc);}
    double A=0.15e-3,B=15e-3;double T=A*(pl+C)+B*(Q+CQ),T2=A*C+B*CQ;
    printf("EVAL %s: files %u entries %ld closing rows %ld records %ld closing records %ld; largest file %ld places %ld records; model %.0f s files, %.0f s closing tables, sum %.0f\n",nm,nB,pl,C,Q,CQ,mxp,mxq,T,T2,T+T2);
    // prices fitted to 10 real files at load below 90: 14.5 s for each file, 0.154 ms for a place, 17.5 ms for a record; closing tables with 150000 places, without the rows that remain
    double t1=14.5*nB+0.154e-3*(pl+C)+17.5e-3*(Q+CQ),t2=14.5*C/150000+0.154e-3*C+17.5e-3*CQ;printf("  fitted prices: files %.0f s, closing tables %.0f s, sum %.0f s; files with more than 8192 records %ld; longest file %.0f s\n",t1,t2,t1+t2,ov,mxt);fflush(stdout);};
  if(n>8){FILE*f=fopen(a[8],"r");unordered_map<string,u32> ix;for(u32 i=0;i<names.size();i++)ix[names[i]]=i;vector<u32> gb(nG,0);u32 b=0;char*line=0;size_t cap=0;while(getline(&line,&cap,f)>0){char*q=strtok(line," \n");int k=0;while(q){if(k>=2)gb[ix[string(q)+".e"]]=b;k++;q=strtok(0," \n");}b++;}
    vector<u32> br(nR);for(u32 r=0;r<nR;r++)br[r]=gb[grp[r]];eval(br,b,"given");if(atoi(a[5])==0)return 0; given=br; gB=b;}
  printf("groups %u rows %u entries %zu labels %u, %.0f s\n",nG,nR,pin.size(),nL,now()-t0);fflush(stdout);
  // units of a level: a unit is a set of rows; levels: groups, then rows
  auto run=[&](vector<u32>&un,u32 nU,vector<u32>&blk,u32&nB,int passes,const char*name){ // un: unit of each row; blk: file of each unit
    vector<vector<u32>> ul(nU); vector<vector<u32>> um(nU); vector<long> w(nU,0); // labels of a unit with multiplicity
    {vector<vector<u32>> t(nU);for(u32 r=0;r<nR;r++){auto&v=t[un[r]];v.insert(v.end(),pin.begin()+off[r],pin.begin()+off[r+1]);v.push_back(tp[r]);w[un[r]]+=rw[r];}
     for(u32 u=0;u<nU;u++){auto&v=t[u];sort(v.begin(),v.end());for(size_t i=0;i<v.size();){size_t j=i;while(j<v.size()&&v[j]==v[i])j++;ul[u].push_back(v[i]);um[u].push_back(j-i);i=j;}vector<u32>().swap(v);}}
    Cnt c;c.a.resize(nL+nT);vector<long> bw(nB,0);for(u32 u=0;u<nU;u++){bw[blk[u]]+=w[u];for(size_t i=0;i<ul[u].size();i++)c.add(ul[u][i],blk[u],um[u][i]);}
    long C=cost(c);printf("%s: units %u files %u cost %ld, %.0f s\n",name,nU,nB,C,now()-t0);fflush(stdout);
    vector<u32> ord(nU);iota(ord.begin(),ord.end(),0);vector<long> g(nB,0);vector<u32> tl;
    for(int p=0;p<passes;p++){shuffle(ord.begin(),ord.end(),rng);long mv=0,tot=0;
      for(u32 u:ord){u32 A=blk[u];long base=0; // gain of taking u out of A, then into B
        tl.clear();long in=0; // cost of putting into a file without any of the labels
        for(size_t i=0;i<ul[u].size();i++){auto&v=c.a[ul[u][i]];int lam=v.size();bool alone=false;for(auto&x:v)if(x.first==A&&x.second==um[u][i])alone=true;
          int l0=lam-(alone?1:0); // files without u
          bool tl_=ul[u][i]>=nL;auto f=[tl_](int l){return tl_?l*WT:l>1?l:0;}; base+=f(lam)-f(l0); int up=f(l0+1)-f(l0); in+=up;
          for(auto&x:v){if(x.first==A&&alone)continue;if(!g[x.first])tl.push_back(x.first),g[x.first]=1;g[x.first]+=up;}}
        long best=0;u32 B=A;for(u32 b:tl){long s=g[b]-1;g[b]=0;if(b==A)continue;if(bw[b]+w[u]>MX)continue;long ga=base-in+s;if(ga>best||(ga==best&&B!=A&&bw[b]<bw[B])||(ga==0&&best==0&&B==A&&p%2==1&&bw[b]+w[u]<bw[A])){best=ga;B=b;}}
        if(B!=A){for(size_t i=0;i<ul[u].size();i++){c.add(ul[u][i],A,-(int)um[u][i]);c.add(ul[u][i],B,um[u][i]);}bw[A]-=w[u];bw[B]+=w[u];blk[u]=B;mv++;tot+=best;}}
      C-=tot;if(p==passes-1||tot<C/2000)printf("  pass %d cost %ld, %.0f s\n",p,C,now()-t0),fflush(stdout);if(tot<C/2000&&p%2==0)break;}
    printf("  test of the cost %ld\n",cost(c));};
  vector<u32> rec(nR);u32 nRec=0;{vector<pair<u32,int>> last(nT,{0,32});for(u32 r=0;r<nR;r++){auto&x=last[tp[r]-nL];if(x.second==32)x={nRec++,0};rec[r]=x.first;x.second++;}}
  {const char*q=getenv("RW");double RW=q?atof(q):114;vector<u32> nr(nRec,0);for(u32 r=0;r<nR;r++)nr[rec[r]]++;rw.resize(nR);for(u32 r=0;r<nR;r++)rw[r]=off[r+1]-off[r]+(u32)(RW/nr[rec[r]]+0.5);}
  // labels with a power -6 may not become closing rows: all records that have a row with the same label of this kind are one unit
  auto lowsplit=[&](vector<u32>&br){map<u32,set<u32>> m;for(size_t i:low){u32 r=upper_bound(off.begin(),off.end(),(u32)i)-off.begin()-1;m[pin[i]].insert(br[r]);}long k=0;for(auto&x:m)k+=x.second.size()>1;printf("labels with a power -6: %zu, in more than one file %ld\n",m.size(),k);fflush(stdout);};
  if(low.size()){vector<u32> up(nRec);iota(up.begin(),up.end(),0);auto root=[&](u32 x){while(up[x]!=x)x=up[x]=up[up[x]];return x;};unordered_map<u32,u32> f;for(size_t i:low){u32 r=upper_bound(off.begin(),off.end(),(u32)i)-off.begin()-1;auto it=f.find(pin[i]);if(it==f.end())f[pin[i]]=rec[r];else up[root(rec[r])]=root(it->second);}
    vector<u32> id(nRec,~0u);u32 k=0,k0=nRec;for(u32 r=0;r<nR;r++){u32 x=root(rec[r]);if(id[x]==~0u)id[x]=k++;}for(u32 r=0;r<nR;r++)rec[r]=id[root(rec[r])];nRec=k;printf("records %u, units after tying %u\n",k0,k);}
  // weight of a row in the size of a file: its entries, and RW divided by the number of rows in its record (a record costs as much time as about 114 entries)
  if(n>9&&n<=10){ // start from the given cut; move whole records, then single rows
    vector<u32> br=given,ur(nR);u32 nB=gB+atoi(a[9]);vector<pair<u32,int>> last(nT,{0,32});u32 nU=0;
    for(u32 r=0;r<nR;r++){auto&x=last[tp[r]-nL];if(x.second==32)x={nU++,0};ur[r]=x.first;x.second++;}
    vector<u32> rr(nR);iota(rr.begin(),rr.end(),0);int W0=WT;
    for(int k=0;k<2;k++){vector<u32> b(nU);for(u32 r=0;r<nR;r++)b[ur[r]]=br[r];WT=0;run(ur,nU,b,nB,60,"records");for(u32 r=0;r<nR;r++)br[r]=b[ur[r]];eval(br,nB,"records moved");lowsplit(br);
      if(k==1)break; WT=W0;b=br;run(rr,nR,b,nB,40,"rows");eval(b,nB,"rows moved");br=b;break;}
    FILE*o=fopen(a[4],"wb");fwrite(br.data(),4,nR,o);fclose(o);return 0;}
  { // sectors (the large ones in pieces of whole records) to files, then records
    WT=0; long W=0;for(u32 x:rw)W+=x; vector<u32> un(nR);u32 nU=0;{vector<u32> rl(nRec,~0u);vector<vector<u32>> gr(nG);for(u32 r=0;r<nR;r++)gr[grp[r]].push_back(r);long lim=MX/6;
      for(u32 g=0;g<nG;g++){vector<u32> rs;for(u32 r:gr[g])rs.push_back(rec[r]);sort(rs.begin(),rs.end());rs.erase(unique(rs.begin(),rs.end()),rs.end());unordered_map<u32,long> we;for(u32 r:gr[g])we[rec[r]]+=rw[r];long z=0;nU++;for(u32 x:rs){if(z+we[x]>lim&&z){nU++;z=0;}rl[x]=nU-1;z+=we[x];}}
      for(u32 r=0;r<nR;r++)un[r]=rl[rec[r]];}
  vector<u32> blk(nU);u32 nB;{ // clusters by joining along shared labels: units in random order go to the cluster with the largest shared cost per weight
    vector<vector<u32>> ul(nU);vector<long> w(nU,0);for(u32 r=0;r<nR;r++){w[un[r]]+=rw[r];ul[un[r]].insert(ul[un[r]].end(),pin.begin()+off[r],pin.begin()+off[r+1]);}
    for(auto&v:ul){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
    // open one by one : labels with one file
    nB=(u32)(W/(MX*0.92))+1;vector<long> bw(nB,0);vector<vector<u32>> own(nL);vector<long> s(nB,0);
    for(u32 u=0;u<nU;u++){fill(s.begin(),s.end(),0);for(u32 l:ul[u])for(u32 b:own[l])s[b]++;double bs=-1e18;u32 B=0;for(u32 b=0;b<nB;b++)if(bw[b]+w[u]<=MX){double q=s[b]-0.0-(double)bw[b]/MX*0.25*ul[u].size();if(q>bs)bs=q,B=b;}
      if(bs<=-1e17){B=min_element(bw.begin(),bw.end())-bw.begin();}blk[u]=B;bw[B]+=w[u];for(u32 l:ul[u]){auto&v=own[l];if(find(v.begin(),v.end(),B)==v.end())v.push_back(B);}}}
  run(un,nU,blk,nB,30,"groups");
    vector<u32> br(nR);for(u32 r=0;r<nR;r++)br[r]=blk[un[r]];eval(br,nB,"sectors");
    vector<u32> b(nRec);for(u32 r=0;r<nR;r++)b[rec[r]]=br[r];run(rec,nRec,b,nB,40,"records");for(u32 r=0;r<nR;r++)br[r]=b[rec[r]];eval(br,nB,"records moved");lowsplit(br);
    FILE*q=fopen(a[4],"wb");fwrite(br.data(),4,nR,q);fclose(q);return 0;}
  // levels: clusters of rows that share labels, larger and larger; then the cut from the coarsest level down
  long W=0;for(u32 x:rw)W+=x; u32 nB=(u32)(W/(MX*0.97))+1; int LV=5; double fac=8; int NC=n>5?atoi(a[5]):3; vector<u32> br(nR);
  for(int cyc=0;cyc<NC;cyc++){
  vector<vector<u32>> lev; vector<u32> cur=rec; u32 nU=nRec;WT=0; vector<u32> nus; 
  // the finest units: rows
  lev.push_back(cur); nus.push_back(nU);
  long lim=512;
  for(int L=1;L<=LV;L++,lim=(long)(lim*fac)){ if(lim>MX/6)lim=MX/6;
    vector<vector<u32>> ul(nU);vector<long> w(nU,0);
    for(u32 r=0;r<nR;r++){auto&v=ul[cur[r]];v.insert(v.end(),pin.begin()+off[r],pin.begin()+off[r+1]);v.push_back(tp[r]);w[cur[r]]+=rw[r];}
    for(auto&v:ul){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
    vector<u32> ob(nU);if(cyc)for(u32 r=0;r<nR;r++)ob[cur[r]]=br[r];
    Cnt c;c.a.resize(nL+nT);vector<u32> cl(nU);iota(cl.begin(),cl.end(),0);vector<long> cw=w;vector<u32> dg(nL+nT,0);for(auto&v:ul)for(u32 l:v)dg[l]++;for(auto&v:ul)v.erase(remove_if(v.begin(),v.end(),[&](u32 l){return dg[l]>200||dg[l]<2;}),v.end());for(u32 u=0;u<nU;u++)for(u32 l:ul[u])c.a[l].push_back({u,1});
    vector<u32> ord(nU);iota(ord.begin(),ord.end(),0);vector<double> g(nU,0);vector<u32> tl;
    for(int p=0;p<3;p++){shuffle(ord.begin(),ord.end(),rng);long mv=0;
      for(u32 u:ord){tl.clear();u32 A=cl[u];for(u32 l:ul[u]){auto&v=c.a[l];size_t k=v.size();if(k<2)continue;double q=(k==2?2.0:1.0/(k-1))*(l>=nL?WT:1);for(auto&x:v){if(x.first==A&&x.second==1)continue;if(g[x.first]==0)tl.push_back(x.first);g[x.first]+=q;}}
        double best=0;u32 B=A;for(u32 b:tl){double q=g[b];g[b]=0;if(b!=A&&(cw[b]+w[u]>lim||(cyc&&ob[b]!=ob[u])))continue;if(b!=A)q/=(1.0+ (double)cw[b]/lim);if(q>best||(q==best&&b==A)){best=q;B=b;}}
        if(B!=A){for(u32 l:ul[u]){c.add(l,A,-1);c.add(l,B,1);}cw[A]-=w[u];cw[B]+=w[u];cl[u]=B;mv++;}}
      if(mv<nU/50)break;}
    vector<u32> id(nU,~0u);u32 k=0;for(u32 u=0;u<nU;u++)if(id[cl[u]]==~0u)id[cl[u]]=k++;
    for(u32 r=0;r<nR;r++)cur[r]=id[cl[cur[r]]];nU=k;lev.push_back(cur);nus.push_back(nU);printf("level %d limit %ld: units %u, %.0f s\n",L,lim,nU,now()-t0);fflush(stdout);}
  if(!cyc){ // first cut: greedy
    auto&un=lev.back();vector<vector<u32>> ul(nU);vector<long> w(nU,0);for(u32 r=0;r<nR;r++){w[un[r]]+=rw[r];ul[un[r]].insert(ul[un[r]].end(),pin.begin()+off[r],pin.begin()+off[r+1]);}
    for(auto&v:ul){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
    vector<long> bw(nB,0);vector<vector<u32>> own(nL);vector<long> s(nB,0);vector<u32> blk(nU),o(nU);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](u32 x,u32 y){return w[x]>w[y];});
    for(u32 u:o){fill(s.begin(),s.end(),0);for(u32 l:ul[u])for(u32 b:own[l])s[b]++;double bs=-1e18;u32 B=0;for(u32 b=0;b<nB;b++)if(bw[b]+w[u]<=MX){double q=s[b]-(double)bw[b]/MX*0.25*ul[u].size();if(q>bs)bs=q,B=b;}
      if(bs<=-1e17){B=min_element(bw.begin(),bw.end())-bw.begin();}blk[u]=B;bw[B]+=w[u];for(u32 l:ul[u]){auto&v=own[l];if(find(v.begin(),v.end(),B)==v.end())v.push_back(B);}}
    for(u32 r=0;r<nR;r++)br[r]=blk[un[r]];}
  for(int L=LV;L>=0;L--){vector<u32> b(nus[L]);for(u32 r=0;r<nR;r++)b[lev[L][r]]=br[r];char nm[40];sprintf(nm,"level %d",L);run(lev[L],nus[L],b,nB,L?40:12,nm);for(u32 r=0;r<nR;r++)br[r]=b[lev[L][r]];}
  if(n>4){FILE*o=fopen(a[4],"wb");fwrite(br.data(),4,nR,o);fclose(o);} eval(br,nB,"cycle"); printf("CYCLE %d done, %.0f s\n",cyc,now()-t0);fflush(stdout);}
  if(n>4){FILE*o=fopen(a[4],"wb");fwrite(br.data(),4,nR,o);fclose(o);}
  vector<long> bw(nB,0),bn(nB,0);for(u32 r=0;r<nR;r++)bw[br[r]]+=rw[r],bn[br[r]]++;printf("entries of a file: %ld to %ld, rows %ld to %ld, %.0f s\n",*min_element(bw.begin(),bw.end()),*max_element(bw.begin(),bw.end()),*min_element(bn.begin(),bn.end()),*max_element(bn.begin(),bn.end()),now()-t0);}
