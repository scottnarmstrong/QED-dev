// Reduction with all smaller sectors kept, for the union of the given families: one representative per sector class, every
// integral of another member is carried to the representative by its momentum map (numerators expanded).
// Collects the relations in which the highest sector cancels and gives the rank of these relations on the surviving integrals.
// usage: full PRIME D PP classes.tsv out.tsv THREADS R S W KSYM MAXLINES fam1 ...   (classes.tsv must come from the same families)
#include "mi.hpp"
#include <thread>
#include <mutex>
#include <atomic>
#include <shared_mutex>
Field K;u64 Kd,Kpp;
struct IBP{int L,N;vector<array<vector<pair<int,u64>>,MX>>c;vector<array<u64,MX>>c0;vector<u64>dd;};
IBP makeIBP(const Fam&f){IBP R;int L=f.L,N=f.N;R.L=L;R.N=N;for(int i=0;i<L;i++)for(int q=0;q<=L;q++){array<vector<pair<int,u64>>,MX>co;array<u64,MX>c0{};for(int a=0;a<N;a++){if(!f.A[a][i])continue;vector<u64>s(N,0);u64 k=0;
      for(int j=0;j<L;j++)if(f.A[a][j]){int x=f.spi(j,q);s[x]=K.add(s[x],K.from(2*f.A[a][i]*f.A[a][j]));}
      if(f.B[a]){if(q<L){int x=f.spi(q,L);s[x]=K.add(s[x],K.from(2*f.A[a][i]*f.B[a]));}else k=K.add(k,K.mul(Kpp,K.from(2*f.A[a][i]*f.B[a])));}
      for(int b=0;b<N;b++){u64 y=0;for(int x=0;x<N;x++)y=K.add(y,K.mul(s[x],f.Inv[x][b]));if(y){co[a].push_back({b,y});k=K.sub(k,K.mul(y,f.c[b]));}}c0[a]=k;}
    R.c.push_back(co);R.c0.push_back(c0);R.dd.push_back(i==q?Kd:0);}return R;}
typedef array<int8_t,MX> Nu; typedef vector<pair<u64,u64>> Row;
vector<Fam>fs;vector<IBP>ib;int N;
struct Cls{int t,h,m;vector<pair<vector<int>,Map>>aut;};vector<Cls>cl;
struct Mem{int cls=-1;bool id=false;vector<int>pi;vector<vector<pair<int,u64>>>im;vector<u64>imc;};vector<vector<Mem>>mem; // [host][mask]
// global key: class(10) degree(4) dots(4) exponents(3 bits each)
u64 gkey(int c,const Nu&n){int m=cl[c].m,r=0,s=0;for(int a=0;a<N;a++)if(m>>a&1)r+=n[a]-1;else s-=n[a];if(r>7||s>7){fprintf(stderr,"exponent range\n");abort();}u64 k=((u64)c<<8)|((r+s)<<4)|r;for(int a=0;a<N;a++)k=k<<3|(u64)(m>>a&1?n[a]-1:-n[a]);return k;}
inline int kcls(u64 k){return k>>(3*N+8);} inline int kw(u64 k){return k>>(3*N+4)&15;}
Nu gun(u64 k){int m=cl[kcls(k)].m;Nu n{};for(int a=N-1;a>=0;a--){int x=k&7;k>>=3;n[a]=m>>a&1?x+1:-x;}return n;}
u64 pk(int h,const Nu&n){u64 k=h;for(int a=0;a<N;a++)k=k<<4|(u64)(n[a]+8);return k;}
Nu upk(u64 k){Nu n{};for(int a=N-1;a>=0;a--){n[a]=(int)(k&15)-8;k>>=4;}return n;}
int posmask(const Nu&n){int m=0;for(int a=0;a<N;a++)if(n[a]>0)m|=1<<a;return m;}
struct Mix{size_t operator()(u64 x)const{return mix(x);}};
typedef unordered_map<u64,Row,Mix> Memo;
void lin(const Fam&f,const Fam&g,const Map&T,int a,vector<pair<int,u64>>&im,u64&c){int L=f.L;vector<u64>q(L,0);u64 b=K.from(f.B[a]);for(int j=0;j<L;j++){u64 x=K.from(f.A[a][j]);for(int k=0;k<L;k++)q[k]=K.add(q[k],K.mul(x,T[j][k]));b=K.add(b,K.mul(x,T[j][L]));}
  u64 cst;auto s=Fam::quad(g,q,b,cst);cst=K.add(cst,K.from(f.m[a]));im.clear();for(int d=0;d<N;d++){u64 y=0;for(int x=0;x<N;x++)y=K.add(y,K.mul(s[x],g.Inv[x][d]));if(y){im.push_back({d,y});cst=K.sub(cst,K.mul(y,g.c[d]));}}c=cst;}
void tidy(Row&r){sort(r.begin(),r.end(),[](auto&a,auto&b){return a.first>b.first;});size_t j=0;for(size_t i=0;i<r.size();){u64 k=r[i].first,v=0;while(i<r.size()&&r[i].first==k)v=K.add(v,r[i++].second);if(v)r[j++]={k,v};}r.resize(j);}
// image of an integral under a map (pi on lines of mask, im on the others), as integrals of the target host
typedef unordered_map<u64,u64,Mix> PM;
PM image(const Nu&n,int mask,const vector<int>&pi,const vector<vector<pair<int,u64>>>&im,const vector<u64>&imc){Nu b{};for(int a=0;a<N;a++)if(mask>>a&1)b[pi[a]]=n[a];PM cur;cur[pk(0,b)]=K.one;
  for(int a=0;a<N;a++)if(!(mask>>a&1))for(int h=0;h<-n[a];h++){PM nx;for(auto&[k,v]:cur){if(imc[a]){u64&x=nx[k];x=K.add(x,K.mul(v,imc[a]));}for(auto&[d,y]:im[a]){u64&x=nx[k-(1ull<<(4*(N-1-d)))];x=K.add(x,K.mul(v,y));}}cur.swap(nx);}return cur;}
Row nf(int h,const Nu&n,Memo&memo){int m=posmask(n);if(m>>fs[h].nl){fprintf(stderr,"numerator in denominator\n");abort();}const Mem&M=mem[h][m];if(M.cls<0)return {};if(M.id)return {{gkey(M.cls,n),K.one}};
  u64 key=pk(h,n);auto it=memo.find(key);if(it!=memo.end())return it->second;int h0=cl[M.cls].h;PM im=image(n,m,M.pi,M.im,M.imc);Row r;for(auto&[k,v]:im)if(v){Row s=nf(h0,upk(k),memo);for(auto&t:s)r.push_back({t.first,K.mul(t.second,v)});}tidy(r);memo[key]=r;return r;}
struct Elim{size_t n;vector<vector<pair<uint32_t,u64>>>rows;vector<int>piv;vector<u64>acc;vector<char>in;vector<uint32_t>heap;Elim(size_t n):n(n),piv(n,-1),acc(n,0),in(n,0){}
  vector<pair<uint32_t,u64>> reduce(const vector<pair<uint32_t,u64>>&e){heap.clear();auto push=[&](uint32_t i){if(!in[i]){in[i]=1;heap.push_back(i);push_heap(heap.begin(),heap.end());}};for(auto&t:e){acc[t.first]=K.add(acc[t.first],t.second);push(t.first);}
    vector<pair<uint32_t,u64>>r;while(!heap.empty()){uint32_t i=heap[0];pop_heap(heap.begin(),heap.end());heap.pop_back();in[i]=0;u64 v=acc[i];acc[i]=0;if(!v)continue;if(piv[i]<0){r.push_back({i,v});continue;}auto&P=rows[piv[i]];u64 m=K.neg(v);for(size_t k=1;k<P.size();k++){acc[P[k].first]=K.add(acc[P[k].first],K.mul(m,P[k].second));push(P[k].first);}}return r;}
  int insert(const vector<pair<uint32_t,u64>>&e){auto r=reduce(e);if(r.empty())return -1;u64 iv=K.inv(r[0].second);for(auto&x:r)x.second=K.mul(x.second,iv);int l=r[0].first;piv[l]=rows.size();r.shrink_to_fit();rows.push_back(move(r));return l;}};
vector<unordered_map<u64,Row,Mix>>tab; // per class: resolved integrals as combinations of surviving integrals
vector<vector<u64>>mast; // per class
mutex mu;vector<pair<int,Row>>extra;
int R,S,W,KS;int SR[16],SS[16],SW[16]; // seed limits by number of lines; environment SEEDS="t1-t2:R,S,W t1-t2:R,S,W" overrides
map<array<int,3>,long>unres; // unresolved integrals of smaller sectors met: (lines, dots, numerators)
void doClass(int c,FILE*o){auto T0=chrono::steady_clock::now();const Cls&C=cl[c];int h=C.h,mask=C.m;Memo memo;vector<int>in,out;for(int a=0;a<N;a++)(mask>>a&1?in:out).push_back(a);
  int R=SR[C.t],S=SS[C.t],WW=SW[C.t];vector<Nu>seeds;{Nu n{};for(int a:in)n[a]=1;function<void(int,int)>nu=[&](int i,int left){if(i==(int)out.size()){seeds.push_back(n);return;}for(int x=0;x<=left;x++){n[out[i]]=-x;nu(i+1,left-x);}n[out[i]]=0;};
    function<void(int,int,int)>dt=[&](int i,int left,int used){if(i==(int)in.size()){nu(0,min(S,WW-used));return;}for(int x=0;x<=left;x++){n[in[i]]=1+x;dt(i+1,left-x,used+x);}n[in[i]]=1;};dt(0,min(R,WW),0);}
  auto subst=[&](Row&r){Row q;for(auto&t:r){int k=kcls(t.first);if(k==c){q.push_back(t);continue;}auto it=tab[k].find(t.first);if(it==tab[k].end())q.push_back(t);else for(auto&s:it->second)q.push_back({s.first,K.mul(s.second,t.second)});}tidy(q);r.swap(q);r.shrink_to_fit();};
  vector<Row>eq,sy;const IBP&I=ib[h];auto addnf=[&](Row&r,const Nu&z,u64 v){if(posmask(z)==mask)r.push_back({gkey(c,z),v});else for(auto&t:nf(h,z,memo))r.push_back({t.first,K.mul(t.second,v)});};
  for(auto&n:seeds)for(size_t q=0;q<I.c.size();q++){Row r;if(I.dd[q])r.push_back({gkey(c,n),I.dd[q]});for(int a=0;a<N;a++){if(!n[a]||(I.c[q][a].empty()&&!I.c0[q][a]))continue;u64 mna=K.from(-(int)n[a]);Nu m=n;m[a]++;if(I.c0[q][a])addnf(r,m,K.mul(mna,I.c0[q][a]));
        for(auto&[b,y]:I.c[q][a]){Nu z=m;z[b]--;addnf(r,z,K.mul(mna,y));}}tidy(r);subst(r);if(!r.empty())eq.push_back(move(r));}
  // symmetry maps of the representative on the box KS
  vector<Nu>low;{Nu n{};for(int a:in)n[a]=1;function<void(int,int)>all=[&](int i,int left){if(i==N){low.push_back(n);return;}Nu sv=n;for(int x=0;x<=left;x++){n[i]=(mask>>i&1)?1+x:-x;all(i+1,left-x);}n=sv;};all(0,max(KS,2));}
  for(auto&[pi,T]:C.aut){vector<vector<pair<int,u64>>>im(N);vector<u64>imc(N,0);for(int a:out)lin(fs[h],fs[h],T,a,im[a],imc[a]);for(auto&n:low){int w=0;for(int a=0;a<N;a++)w+=(mask>>a&1)?n[a]-1:-n[a];if(w>KS)continue;Row r;for(auto&[k,v]:image(n,mask,pi,im,imc))if(v)addnf(r,upk(k),v);r.push_back({gkey(c,n),K.neg(K.one)});tidy(r);subst(r);if(!r.empty())sy.push_back(move(r));}}
  memo.clear();
  // columns: surviving integrals of smaller sectors first (lowest), then other integrals of smaller sectors, then this sector
  vector<u64>keys;for(auto&n:low)keys.push_back(gkey(c,n));for(auto*v:{&eq,&sy})for(auto&r:*v)for(auto&t:r)keys.push_back(t.first);sort(keys.begin(),keys.end());keys.erase(unique(keys.begin(),keys.end()),keys.end());
  auto isM=[&](u64 k){int q=kcls(k);return q<c&&binary_search(mast[q].begin(),mast[q].end(),k);};vector<u64>ord;for(u64 k:keys)if(isM(k))ord.push_back(k);size_t nM=ord.size();for(u64 k:keys)if(!isM(k))ord.push_back(k);
  unordered_map<u64,uint32_t,Mix>ix;ix.reserve(ord.size()*2);for(size_t i=0;i<ord.size();i++)ix[ord[i]]=i;size_t nLow=nM;while(nLow<ord.size()&&kcls(ord[nLow])<c)nLow++;
  {lock_guard<mutex>l(mu);for(size_t i=nM;i<nLow;i++){int w=kw(ord[i]),r=ord[i]>>(3*N)&15;unres[{cl[kcls(ord[i])].t,r,w-r}]++;}}
  sort(eq.begin(),eq.end(),[](const Row&a,const Row&b){return a[0].first!=b[0].first?a[0].first<b[0].first:a.size()<b.size();});Elim E(ord.size());vector<pair<uint32_t,u64>>e;for(auto*v:{&eq,&sy})for(auto&r:*v){e.clear();for(auto&t:r)e.push_back({ix[t.first],t.second});E.insert(e);Row().swap(r);}
  // result: relations between surviving integrals of smaller sectors
  vector<Row>ex;for(size_t i=0;i<nM;i++)if(E.piv[i]>=0){Row r;for(auto&t:E.rows[E.piv[i]])r.push_back({ord[t.first],t.second});ex.push_back(r);}
  long cnt[4]={0,0,0,0};vector<u64>ms;for(size_t i=nLow;i<ord.size();i++)if(E.piv[i]<0){int w=kw(ord[i]);for(int k=w;k<4;k++)cnt[k]++;if(w<=2)ms.push_back(ord[i]);}
  // back substitution from below; keep only integrals that are resolved completely
  vector<char>good(ord.size(),0);for(size_t i=0;i<nM;i++)good[i]=1;for(size_t i=nLow;i<ord.size();i++)if(E.piv[i]<0&&kw(ord[i])<=2)good[i]=1;
  auto&TB=tab[c];long res=0;for(size_t i=nLow;i<ord.size();i++)if(E.piv[i]>=0){auto&P=E.rows[E.piv[i]];vector<pair<uint32_t,u64>>tail(P.begin()+1,P.end());auto r=E.reduce(tail);P.resize(1);P.insert(P.end(),r.begin(),r.end());bool g=true;for(auto&t:r)if(!good[t.first]){g=false;break;}if(g){res++;Row q;for(auto&t:r)q.push_back({ord[t.first],K.neg(t.second)});TB[ord[i]]=move(q);}}
  sort(ms.begin(),ms.end());{lock_guard<mutex>l(mu);mast[c]=ms;for(auto&r:ex)extra.push_back({c,r});}
  lock_guard<mutex>l(mu);fprintf(o,"%d\t%d\t%d:%d\t%ld,%ld,%ld,%ld\t%zu\t%ld\t%zu\t%zu\t%.1f\n",c,C.t,h,mask,cnt[0],cnt[1],cnt[2],cnt[3],ex.size(),res,ord.size()-nLow,nLow-nM,chrono::duration<double>(chrono::steady_clock::now()-T0).count());fflush(o);}
string show(u64 k){Nu n=gun(k);string s=to_string(kcls(k))+"["+to_string(cl[kcls(k)].t)+"]:";for(int a=0;a<N;a++)s+=to_string((int)n[a])+(a<N-1?",":"");return s;}
int main(int c,char**v){K.init(strtoull(v[1],0,10));Kd=K.fromu(strtoull(v[2],0,10));Kpp=v[3][0]=='-'?K.from(atoll(v[3])):K.fromu(strtoull(v[3],0,10));int th=atoi(v[6]);R=atoi(v[7]);S=atoi(v[8]);W=atoi(v[9]);KS=atoi(v[10]);int ML=atoi(v[11]);for(int t=0;t<16;t++)SR[t]=R,SS[t]=S,SW[t]=W;if(const char*q=getenv("SEEDS")){stringstream z(q);string x;while(z>>x){int a,b,r,s,w;if(sscanf(x.c_str(),"%d-%d:%d,%d,%d",&a,&b,&r,&s,&w)!=5){fprintf(stderr,"SEEDS\n");return 1;}for(int t=a;t<=b;t++)SR[t]=r,SS[t]=s,SW[t]=w;}}
  for(int a=12;a<c;a++){fs.push_back(readFam(v[a]));ib.push_back(makeIBP(fs.back()));}N=fs[0].N;mem.resize(fs.size());for(size_t h=0;h<fs.size();h++)mem[h].resize(1<<fs[h].nl);vector<pair<Poly,Poly>>uf(fs.size());for(size_t h=0;h<fs.size();h++)UF(fs[h],uf[h].first,uf[h].second);
  ifstream g(v[4]);string ln;while(getline(g,ln)){stringstream s(ln);int id,t,au,no;string ms;s>>id>>t>>au>>no>>ms;vector<pair<int,int>>mm;string x;stringstream q(ms);while(getline(q,x,','))mm.push_back({atoi(x.c_str()),atoi(x.substr(x.find(':')+1).c_str())});
    Cls C;C.t=t;C.h=mm[0].first;C.m=mm[0].second;const Fam&f0=fs[C.h];auto lines=[&](int m){vector<int>l;for(int i=0;i<MX;i++)if(m>>i&1)l.push_back(i);return l;};auto l0=lines(C.m);bool hu;Canon c0=canon(restrictTo(uf[C.h].first,uf[C.h].second,C.m,f0.nl,hu),t);
    {set<Map>grp;Map I(f0.L,vector<u64>(f0.L+1,0));for(int i=0;i<f0.L;i++)I[i][i]=K.one;grp.insert(I);auto comp=[&](const Map&A,const Map&B){int L=f0.L;Map r(L,vector<u64>(L+1,0));for(int i=0;i<L;i++){for(int j=0;j<L;j++)for(int k=0;k<=L;k++)r[i][k]=K.add(r[i][k],K.mul(A[i][j],B[j][k]));r[i][L]=K.add(r[i][L],A[i][L]);}return r;};
      for(auto&p:c0.perms){vector<int>a,b;for(int i=0;i<t;i++){a.push_back(l0[c0.perms[0][i]]);b.push_back(l0[p[i]]);}for(auto&M:momentumMaps(f0,a,f0,b)){if(grp.count(M))continue;vector<int>pi(N,-1);for(int i=0;i<t;i++)pi[a[i]]=b[i];C.aut.push_back({pi,M});vector<Map>qq(grp.begin(),grp.end());for(size_t i=0;i<qq.size();i++)for(auto&ge:C.aut){Map r=comp(qq[i],ge.second);if(grp.insert(r).second)qq.push_back(r);}}}}
    for(auto&[h,m]:mm){Mem&M=mem[h][m];M.cls=id;if(h==C.h&&m==C.m){M.id=true;continue;}auto l1=lines(m);Canon c1=canon(restrictTo(uf[h].first,uf[h].second,m,fs[h].nl,hu),t);bool ok=false;for(auto&p:c1.perms){vector<int>a,b;for(int i=0;i<t;i++){a.push_back(l1[p[i]]);b.push_back(l0[c0.perms[0][i]]);}auto mp=momentumMaps(fs[h],a,f0,b);if(mp.empty())continue;ok=true;M.pi.assign(N,-1);for(int i=0;i<t;i++)M.pi[a[i]]=b[i];M.im.resize(N);M.imc.assign(N,0);for(int q2=0;q2<N;q2++)if(!(m>>q2&1))lin(fs[h],f0,mp[0],q2,M.im[q2],M.imc[q2]);break;}if(!ok){fprintf(stderr,"no momentum map\n");return 1;}}
    if(id!=(int)cl.size()){fprintf(stderr,"class order\n");return 1;}cl.push_back(C);}
  tab.resize(cl.size());mast.resize(cl.size());FILE*o=fopen(v[5],"w");int tmax=0;for(auto&x:cl)tmax=max(tmax,x.t);
  for(int t=1;t<=min(tmax,ML);t++){vector<int>js;for(size_t i=0;i<cl.size();i++)if(cl[i].t==t)js.push_back(i);atomic<size_t>nx{0};vector<thread>T;for(int i=0;i<th;i++)T.emplace_back([&]{for(;;){size_t k=nx++;if(k>=js.size())return;doClass(js[k],o);}});for(auto&x:T)x.join();
    // rank of the collected relations
    set<u64>all;long tot=0;for(auto&m:mast)tot+=m.size();for(auto&e:extra)for(auto&x:e.second)all.insert(x.first);vector<u64>ks(all.begin(),all.end());Elim E(ks.size());vector<int>src;vector<int>rowOf;for(auto&e:extra){vector<pair<uint32_t,u64>>r;for(auto&x:e.second)r.push_back({(uint32_t)(lower_bound(ks.begin(),ks.end(),x.first)-ks.begin()),x.second});if(E.insert(r)>=0)src.push_back(e.first);}
    printf("lines <= %d: classes %zu, surviving (k<=2) %ld, relations between them from higher sectors: %zu, rank %zu -> %ld\n",t,js.size(),tot,extra.size(),E.rows.size(),tot-(long)E.rows.size());printf("   unresolved (lines,dots,num):");for(auto&u:unres)printf(" %d,%d,%d:%ld",u.first[0],u.first[1],u.first[2],u.second);printf("\n");unres.clear();fflush(stdout);
    if(t==min(tmax,ML))if(const char*rf=getenv("RELS")){FILE*u=fopen(rf,"w");for(size_t i=0;i<E.rows.size();i++){for(auto&x:E.rows[i]){Nu n=gun(ks[x.first]);fprintf(u,"%zu %d",i,cl[kcls(ks[x.first])].h);for(int a=0;a<N;a++)fprintf(u," %d",(int)n[a]);fprintf(u," %llu\n",(unsigned long long)K.to(x.second));}}fclose(u);}
    if(t==min(tmax,ML))for(size_t i=0;i<E.rows.size();i++){printf("  from class %d[%d lines]: %s in terms of %zu others:",src[i],cl[src[i]].t,show(ks[E.rows[i][0].first]).c_str(),E.rows[i].size()-1);for(size_t j=1;j<E.rows[i].size()&&j<12;j++)printf(" %s",show(ks[E.rows[i][j].first]).c_str());printf("\n");}}
  fclose(o);
  if(const char*df=getenv("DUMP")){FILE*u=fopen(df,"w");for(auto&T:tab)for(auto&e:T){fprintf(u,"%s =",show(e.first).c_str());for(auto&x:e.second)fprintf(u," %llu*%s",(unsigned long long)K.to(x.second),show(x.first).c_str());fprintf(u,"\n");}fclose(u);}}
