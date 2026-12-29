// Counts surviving integrals of each sector class, smaller sectors set to zero ("maximal cut"), from integration by parts relations.
// usage: ibp PRIME D PP classes.tsv out.tsv THREADS R S W KSYM FROM TO MEMBER ISP fam1 fam2 ...
//   seeds: dots <= R, numerators <= S, dots+numerators <= W.  KSYM: symmetry maps applied to all integrals with dots+numerators <= KSYM.
//   MEMBER: which member of the class is computed (0 first, -1 last).  ISP: 0/1 choice of the irreducible numerators.
// Output columns: class, lines, host:mask, n0(k) for k=0..4 without symmetries, n1(k) with symmetries, integrals, seconds, list of masters (with symmetry, w<=KSYM)
#include "mi.hpp"
#include <thread>
#include <mutex>
#include <atomic>
Field K;u64 Kd,Kpp;
struct IBP{int L,N;vector<array<vector<pair<int,u64>>,MX>>c;vector<array<u64,MX>>c0;vector<u64>dd;}; // relation r: dd*I - sum_a nu_a (c0_a a+ + sum_b c_ab a+ b-)
IBP makeIBP(const Fam&f){IBP R;int L=f.L,N=f.N;R.L=L;R.N=N;for(int i=0;i<L;i++)for(int q=0;q<=L;q++){array<vector<pair<int,u64>>,MX>co;array<u64,MX>c0{};for(int a=0;a<N;a++){if(!f.A[a][i])continue;vector<u64>s(N,0);u64 k=0;
      for(int j=0;j<L;j++)if(f.A[a][j]){int x=f.spi(j,q);s[x]=K.add(s[x],K.from(2*f.A[a][i]*f.A[a][j]));}
      if(f.B[a]){if(q<L){int x=f.spi(q,L);s[x]=K.add(s[x],K.from(2*f.A[a][i]*f.B[a]));}else k=K.add(k,K.mul(Kpp,K.from(2*f.A[a][i]*f.B[a])));}
      for(int b=0;b<N;b++){u64 y=0;for(int x=0;x<N;x++)y=K.add(y,K.mul(s[x],f.Inv[x][b]));if(y){co[a].push_back({b,y});k=K.sub(k,K.mul(y,f.c[b]));}}c0[a]=k;}
    R.c.push_back(co);R.c0.push_back(c0);R.dd.push_back(i==q?Kd:0);}return R;}
typedef array<int8_t,MX> Nu;
struct Sec{int N,mask,t;u64 key(const Nu&n)const{int r=0,s=0;for(int a=0;a<N;a++)if(mask>>a&1)r+=n[a]-1;else s-=n[a];u64 k=((u64)(r+s)<<4|r);for(int a=0;a<N;a++)k=k<<4|(u64)(mask>>a&1?n[a]-1:-n[a]);return k;} // order: total degree, dots, lexicographic
  Nu un(u64 k)const{Nu n{};for(int a=N-1;a>=0;a--){int x=k&15;k>>=4;n[a]=mask>>a&1?x+1:-x;}return n;} int w(u64 k)const{return k>>(4*N+4);}};
typedef vector<pair<u64,u64>> Row; // (key or index, coefficient)
struct Elim{size_t n;vector<vector<pair<uint32_t,u64>>>rows;vector<int>piv;vector<u64>acc;vector<char>in;vector<uint32_t>heap;u64 ops=0;Elim(size_t n):n(n),piv(n,-1),acc(n,0),in(n,0){}
  bool insert(const vector<pair<uint32_t,u64>>&e){heap.clear();auto push=[&](uint32_t i){if(!in[i]){in[i]=1;heap.push_back(i);push_heap(heap.begin(),heap.end());}};for(auto&t:e){acc[t.first]=K.add(acc[t.first],t.second);push(t.first);}
    vector<pair<uint32_t,u64>>r;while(!heap.empty()){uint32_t i=heap[0];pop_heap(heap.begin(),heap.end());heap.pop_back();in[i]=0;u64 v=acc[i];acc[i]=0;if(!v)continue;if(piv[i]<0){r.push_back({i,v});continue;}auto&P=rows[piv[i]];ops+=P.size();u64 m=K.neg(v);for(size_t k=1;k<P.size();k++){acc[P[k].first]=K.add(acc[P[k].first],K.mul(m,P[k].second));push(P[k].first);}}
    if(r.empty())return false;u64 iv=K.inv(r[0].second);for(auto&x:r)x.second=K.mul(x.second,iv);piv[r[0].first]=rows.size();r.shrink_to_fit();rows.push_back(move(r));return true;}};
struct Res{long n0[5],n1[5];size_t nint;double sec;string masters;int naut;};
Res runSector(const Fam&f,int mask,int R,int S,int W,int KS){auto T0=chrono::steady_clock::now();int N=f.N;Sec sc{N,mask,__builtin_popcount(mask)};IBP ib=makeIBP(f);vector<int>in,out;for(int a=0;a<N;a++)(a<f.nl&&(mask>>a&1)?in:out).push_back(a);
  vector<Nu>seeds;{Nu n{};for(int a:in)n[a]=1;function<void(int,int)>nu=[&](int i,int left){if(i==(int)out.size()){seeds.push_back(n);return;}for(int x=0;x<=left;x++){n[out[i]]=-x;nu(i+1,left-x);}n[out[i]]=0;};
    function<void(int,int,int)>dt=[&](int i,int left,int used){if(i==(int)in.size()){nu(0,min(S,W-used));return;}for(int x=0;x<=left;x++){n[in[i]]=1+x;dt(i+1,left-x,used+x);}n[in[i]]=1;};dt(0,min(R,W),0);}
  vector<Row>eq;eq.reserve(seeds.size()*ib.c.size());vector<u64>keys;
  auto finish=[&](Row&r){sort(r.begin(),r.end(),[](auto&a,auto&b){return a.first>b.first;});size_t j=0;for(size_t i=0;i<r.size();){u64 k=r[i].first,v=0;while(i<r.size()&&r[i].first==k)v=K.add(v,r[i++].second);if(v)r[j++]={k,v};}r.resize(j);};
  for(auto&n:seeds){u64 k0=sc.key(n);for(size_t q=0;q<ib.c.size();q++){Row r;if(ib.dd[q])r.push_back({k0,ib.dd[q]});for(int a=0;a<N;a++){if(!n[a]||(ib.c[q][a].empty()&&!ib.c0[q][a]))continue;u64 mna=K.from(-(int)n[a]);Nu m=n;m[a]++;if(ib.c0[q][a])r.push_back({sc.key(m),K.mul(mna,ib.c0[q][a])});
        for(auto&[b,y]:ib.c[q][a]){if((mask>>b&1)&&m[b]==1)continue;Nu z=m;z[b]--;r.push_back({sc.key(z),K.mul(mna,y)});}}
      finish(r);if(!r.empty()){r.shrink_to_fit();eq.push_back(move(r));}}}
  // all integrals with total degree <= 4 are listed, so that an integral that never occurs in a relation counts as surviving
  {Nu n{};for(int a:in)n[a]=1;function<void(int,int)>all=[&](int i,int left){if(i==N){keys.push_back(sc.key(n));return;}Nu sv=n;for(int x=0;x<=left;x++){n[i]=(mask>>i&1)?1+x:-x;all(i+1,left-x);}n=sv;};all(0,4);}
  for(auto&r:eq)for(auto&t:r)keys.push_back(t.first);sort(keys.begin(),keys.end());keys.erase(unique(keys.begin(),keys.end()),keys.end());auto ix=[&](u64 k){return (uint32_t)(lower_bound(keys.begin(),keys.end(),k)-keys.begin());};
  sort(eq.begin(),eq.end(),[](const Row&a,const Row&b){return a[0].first!=b[0].first?a[0].first<b[0].first:a.size()<b.size();});
  Elim E(keys.size());vector<pair<uint32_t,u64>>e;for(auto&r:eq){e.clear();for(auto&t:r)e.push_back({ix(t.first),t.second});E.insert(e);Row().swap(r);}
  Res z{};z.nint=keys.size();auto cnt=[&](long*o){for(int k=0;k<5;k++)o[k]=0;for(size_t i=0;i<keys.size();i++)if(E.piv[i]<0){int w=sc.w(keys[i]);for(int k=w;k<5;k++)o[k]++;}};cnt(z.n0);
  // symmetries of the sector: momentum maps that permute the lines
  Poly U,F;UF(f,U,F);bool hu;auto G=restrictTo(U,F,mask,f.nl,hu);int t=in.size();Canon C=canon(G,t);z.naut=C.perms.size();vector<pair<vector<int>,Map>>maps;for(auto&p:C.perms){vector<int>x,y;for(int i=0;i<t;i++){x.push_back(in[C.perms[0][i]]);y.push_back(in[p[i]]);}
    for(auto&M:momentumMaps(f,x,f,y)){vector<int>pi(N,-1);for(int i=0;i<t;i++)pi[x[i]]=y[i];maps.push_back({pi,M});}}
  if(z.n0[4]>0){set<Map>grp;Map I(f.L,vector<u64>(f.L+1,0));for(int i=0;i<f.L;i++)I[i][i]=K.one;grp.insert(I);vector<int>gen;auto comp=[&](const Map&A,const Map&B){int L=f.L;Map r(L,vector<u64>(L+1,0));for(int i=0;i<L;i++){for(int j=0;j<L;j++)for(int k=0;k<=L;k++)r[i][k]=K.add(r[i][k],K.mul(A[i][j],B[j][k]));r[i][L]=K.add(r[i][L],A[i][L]);}return r;};
    for(size_t g=0;g<maps.size();g++){if(grp.count(maps[g].second))continue;gen.push_back(g);vector<Map>q(grp.begin(),grp.end());for(size_t i=0;i<q.size();i++)for(int h:gen){Map r=comp(q[i],maps[h].second);if(grp.insert(r).second)q.push_back(r);}}
    vector<Nu>low;for(size_t i=0;i<keys.size();i++)if(sc.w(keys[i])<=KS)low.push_back(sc.un(keys[i]));
    for(int g:gen){auto&[pi,M]=maps[g];vector<vector<pair<int,u64>>>im(N);vector<u64>imc(N,0);for(int a:out){vector<u64>q(f.L,0);u64 b=K.from(f.B[a]);for(int j=0;j<f.L;j++){u64 x=K.from(f.A[a][j]);for(int k=0;k<f.L;k++)q[k]=K.add(q[k],K.mul(x,M[j][k]));b=K.add(b,K.mul(x,M[j][f.L]));}
        u64 cst;auto s=Fam::quad(f,q,b,cst);cst=K.add(cst,K.from(f.m[a]));for(int d=0;d<N;d++){u64 y=0;for(int x=0;x<N;x++)y=K.add(y,K.mul(s[x],f.Inv[x][d]));if(y){im[a].push_back({d,y});cst=K.sub(cst,K.mul(y,f.c[d]));}}imc[a]=cst;}
      for(auto&n:low){Nu b{};for(int a:in)b[pi[a]]=n[a];map<u64,u64>cur;cur[sc.key(b)]=K.one;for(int a:out)for(int h=0;h<-n[a];h++){map<u64,u64>nx;for(auto&[k,v]:cur){Nu m=sc.un(k);if(imc[a]){u64&x=nx[k];x=K.add(x,K.mul(v,imc[a]));}for(auto&[d,y]:im[a]){if((mask>>d&1)&&m[d]==1)continue;Nu q=m;q[d]--;u64&x=nx[sc.key(q)];x=K.add(x,K.mul(v,y));}}cur.swap(nx);}
        u64&x=cur[sc.key(n)];x=K.sub(x,K.one);e.clear();bool ok=true;for(auto&[k,v]:cur)if(v){uint32_t i=ix(k);if(i>=keys.size()||keys[i]!=k){ok=false;break;}e.push_back({i,v});}if(ok&&!e.empty())E.insert(e);}}}
  cnt(z.n1);for(size_t i=0;i<keys.size()&&sc.w(keys[i])<=KS;i++)if(E.piv[i]<0){Nu n=sc.un(keys[i]);z.masters+=z.masters.empty()?"":" ";for(int a=0;a<N;a++){z.masters+=to_string((int)n[a]);if(a<N-1)z.masters+=",";}}
  z.sec=chrono::duration<double>(chrono::steady_clock::now()-T0).count();return z;}
int main(int c,char**v){K.init(strtoull(v[1],0,10));Kd=K.fromu(strtoull(v[2],0,10));Kpp=v[3][0]=='-'?K.from(atoll(v[3])):K.fromu(strtoull(v[3],0,10));int th=atoi(v[6]),R=atoi(v[7]),S=atoi(v[8]),W=atoi(v[9]),KS=atoi(v[10]),from=atoi(v[11]),to=atoi(v[12]),mem=atoi(v[13]),isp=atoi(v[14]);
  vector<Fam>fs;for(int a=15;a<c;a++)fs.push_back(readFam(v[a],isp));struct J{int id,h,m;};vector<J>js;ifstream g(v[4]);string ln;while(getline(g,ln)){stringstream s(ln);int id,t,au,no;string ms;s>>id>>t>>au>>no>>ms;if(id<from||id>=to)continue;vector<string>mm;string x;stringstream q(ms);while(getline(q,x,','))mm.push_back(x);string y=mm[mem<0?mm.size()-1:min((size_t)mem,mm.size()-1)];js.push_back({id,atoi(y.c_str()),atoi(y.substr(y.find(':')+1).c_str())});}
  FILE*o=fopen(v[5],"a");mutex mu;atomic<size_t>nx{0};vector<thread>T;for(int i=0;i<th;i++)T.emplace_back([&]{for(;;){size_t k=nx++;if(k>=js.size())return;auto j=js[k];Res r=runSector(fs[j.h],j.m,R,S,W,KS);lock_guard<mutex>l(mu);fprintf(o,"%d\t%d\t%d:%d\t%ld,%ld,%ld,%ld,%ld\t%ld,%ld,%ld,%ld,%ld\t%zu\t%.2f\t%s\n",j.id,__builtin_popcount(j.m),j.h,j.m,r.n0[0],r.n0[1],r.n0[2],r.n0[3],r.n0[4],r.n1[0],r.n1[1],r.n1[2],r.n1[3],r.n1[4],r.nint,r.sec,r.masters.c_str());fflush(o);}});for(auto&t:T)t.join();fclose(o);}
