// grid.cpp: chosen rows (above the cut) and chosen labels (below) at many points (h,M), modulo 2^61-CC. Only the relations that are needed are kept.
// usage: grid n7.poly n7.lab CUT items points out threads ; items: lines "R row" or "L label(new index)" or "S k" (every k-th label below) ; points: lines "h M" ; env ORDER, NOHID as in cut.cpp
// out.ix: per item: type id n and the n columns (relation or basic integral) ; out: per point all values (int64)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <queue>
#include <set>
#include <map>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <functional>
using namespace std; typedef unsigned long long u; typedef long long ll;
#ifndef CC
#define CC 1
#endif
const u P=(1ULL<<61)-CC;
static inline u mul(u a,u b){unsigned __int128 z=(unsigned __int128)a*b;u lo=(u)z&((1ULL<<61)-1);u hi=(u)(z>>61);unsigned __int128 y=(unsigned __int128)hi*CC+lo;u r=((u)y&((1ULL<<61)-1))+(u)(y>>61)*CC;return r>=P?r-P:r;} static inline u add(u a,u b){u t=a+b;return t>=P?t-P:t;} static inline u neg(u a){return a?P-a:0;} static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
typedef vector<pair<int,u>> Row; struct T{unsigned char h,m;u c;}; struct Ent{int l;int a,b;};
int nl,ne,nr,CUT;vector<int> sec,lin;vector<vector<Ent>> E;vector<T> TT;bool noh;
map<pair<int,int>,vector<int>> rel;
struct Item{char t;int id;vector<int> col;};vector<Item> IT;size_t tot=0;
struct Work{vector<int> pv;vector<Row> R,O,val;vector<u> iv,w,y;vector<char> in,hv;
 Work():pv(nl,-1),R(ne),O(ne),val(nl),iv(ne),w(nl),y(ne,0),in(nl,0),hv(nl,0){}
 // first: record patterns and the needed relations
 void run(u h,u M,vector<u>*out,bool first,map<pair<int,int>,vector<int>>&need){u pm[6]={1};for(int i=1;i<6;i++)pm[i]=mul(pm[i-1],M);auto ev=[&](const Ent&x){u z=0;for(int i=x.a;i<x.b;i++){u t=mul(TT[i].c,pm[TT[i].m]);if(TT[i].h)t=mul(t,h);z=add(z,t);}return z;};
  auto&src=first?rel:need;vector<char> mk(first?ne:0,0);vector<int> touched;
  auto elim=[&](int e,int S,bool all){priority_queue<int> q;auto put=[&](int k,u z){if(!in[k]){in[k]=1;q.push(k);}w[k]=add(w[k],z);};R[e].clear();O[e].clear();for(auto&x:E[e])if(all||sec[x.l]==S)put(x.l,ev(x));int ld=-1;u li=0;while(!q.empty()){int k=q.top();q.pop();in[k]=0;u z=w[k];w[k]=0;if(!z)continue;if(pv[k]>=0){O[e].push_back({pv[k],z});for(auto&x:R[pv[k]])put(x.first,mul(z,x.second));}else if(ld<0){ld=k;iv[e]=pw(z,P-2);li=neg(iv[e]);}else R[e].push_back({k,mul(z,li)});}return ld;};
  vector<map<int,u>> Z;vector<int> ri;for(size_t i=0;i<IT.size();i++)if(IT[i].t=='R'){ri.push_back(i);Z.emplace_back();for(auto&x:E[ne+IT[i].id])Z.back()[x.l]=ev(x);}
  vector<map<int,u>> Y(ri.size());for(auto&l:pv)l=-1;
  if(ri.size())for(auto it=src.rbegin();it!=src.rend()&&it->first.first>=CUT;++it){int S=it->first.second;for(int e:it->second){int ld=elim(e,S,false);if(ld>=0)pv[ld]=e;}
   for(size_t i=0;i<ri.size();i++){auto&zz=Z[i];priority_queue<int> q;vector<int> tch;auto put=[&](int k,u z){if(!in[k]){in[k]=1;q.push(k);}w[k]=add(w[k],z);};for(auto&x:zz)if(sec[x.first]==S)put(x.first,x.second);
    while(!q.empty()){int k=q.top();q.pop();in[k]=0;u z=w[k];w[k]=0;if(!z)continue;if(pv[k]>=0){int r=pv[k];if(!y[r])tch.push_back(r);y[r]=add(y[r],z);for(auto&x:R[r])put(x.first,mul(z,x.second));}}
    set<int> pq(tch.begin(),tch.end());while(!pq.empty()){int e=*pq.rbegin();pq.erase(e);if(first)mk[e]=1;u m=mul(y[e],iv[e]);y[e]=0;for(auto&x:O[e]){pq.insert(x.first);y[x.first]=add(y[x.first],neg(mul(m,x.second)));}if(!m)continue;Y[i][e]=m;for(auto&t:E[e]){u&z=zz[t.l];z=add(z,neg(mul(m,ev(t))));if(!z)zz.erase(t.l);}}}}
  // below
  for(auto&l:pv)l=-1;vector<int> piv;for(auto it=src.begin();it!=src.end();++it)if(it->first.first<CUT)for(int e:it->second){int ld=elim(e,0,true);if(ld>=0){if(noh&&sec[ld]!=it->first.second)continue;pv[ld]=e;if(first)continue;piv.push_back(ld);}}
  if(first){vector<int> st;vector<char> sl(nl,0);for(auto&t:IT)if(t.t=='L')st.push_back(t.id);bool ab=getenv("ALLB");if(ab)for(auto&zz:Z)for(auto&x:zz)st.push_back(x.first);while(st.size()){int l=st.back();st.pop_back();if(sl[l])continue;sl[l]=1;if(pv[l]<0)continue;if(ab)IT.push_back({'L',l,{}});vector<int> s2={pv[l]};while(s2.size()){int e=s2.back();s2.pop_back();if(mk[e]==2)continue;mk[e]=2;if(ab)for(auto&x:E[e])st.push_back(x.l);for(auto&x:O[e])s2.push_back(x.first);}for(auto&x:R[pv[l]])st.push_back(x.first);}
   for(int l=0;l<nl;l++)if(pv[l]>=0&&mk[pv[l]]==2)piv.push_back(l);}
  sort(piv.begin(),piv.end());vector<char>&hvv=hv;for(int l:piv)hvv[l]=1;vector<int> tch;for(int l:piv){val[l].clear();tch.clear();auto ac=[&](int k,u z){if(!in[k]){in[k]=1;tch.push_back(k);}w[k]=add(w[k],z);};for(auto&x:R[pv[l]]){if(hvv[x.first]){for(auto&t:val[x.first])ac(t.first,mul(x.second,t.second));}else ac(x.first,x.second);}sort(tch.begin(),tch.end());for(int k:tch){if(w[k])val[l].push_back({k,w[k]});w[k]=0;in[k]=0;}}
  if(first){for(auto&x:rel)for(int e:x.second)if(mk[e])need[x.first].push_back(e);size_t j=0;for(size_t i=0;i<IT.size();i++){if(IT[i].t=='R'){for(auto&x:Y[j])IT[i].col.push_back(x.first);j++;}else for(auto&x:val[IT[i].id])IT[i].col.push_back(x.first);tot+=IT[i].col.size();}}
  static bool cmb=getenv("COMBO");auto rc=[](int k){k++;return ((u)k*0x9E3779B97F4A7C15ULL^((u)k<<17))%P;};if(out&&cmb){out->assign(IT.size(),0);size_t j=0;for(size_t i=0;i<IT.size();i++){u z=0;if(IT[i].t=='R'){for(auto&x:Y[j])z=add(z,mul(rc(x.first),x.second));j++;}else for(auto&x:val[IT[i].id])z=add(z,mul(rc(x.first),x.second));(*out)[i]=z;}}else if(out){out->assign(tot,0);size_t p=0,j=0;for(auto&t:IT){if(t.t=='R'){auto&a=Y[j++];for(int k:t.col){auto g=a.find(k);(*out)[p++]=g==a.end()?0:g->second;}}else {size_t q=0;auto&a=val[t.id];for(int k:t.col){while(q<a.size()&&a[q].first<k)q++;(*out)[p++]=q<a.size()&&a[q].first==k?a[q].second:0;}}}}
  for(int l:piv)hvv[l]=0;}
};
int main(int c,char**v){CUT=atoi(v[3]);int nt=atoi(v[7]);noh=getenv("NOHID");FILE*f=fopen(v[1],"r");if(fscanf(f,"%d %d %d",&nl,&ne,&nr)!=3)return 1;E.resize(ne+nr);for(auto&r:E){int n;if(fscanf(f,"%d",&n)!=1)return 1;for(int i=0;i<n;i++){int l,t;if(fscanf(f,"%d %d",&l,&t)!=2)return 1;Ent x;x.l=l;x.a=TT.size();while(t--){int a,b;ll q,d;if(fscanf(f,"%d %d %lld %lld",&a,&b,&q,&d)!=4)return 1;u y=q<0?neg((u)-q):(u)q;if(d!=1)y=mul(y,pw((u)d,P-2));TT.push_back({(unsigned char)a,(unsigned char)b,y});}x.b=TT.size();r.push_back(x);}}fclose(f);
 sec.assign(nl,-1);lin.assign(nl,0);f=fopen(v[2],"r");static char s[4096];while(fgets(s,sizeof s,f)){int i,k,a,m;if(sscanf(s,"%d %d %d:%d",&i,&k,&a,&m)==4){sec[i]=a<<12|m;lin[i]=k;}}fclose(f);
 if(getenv("ORDER")){vector<char> ch(nl,0);f=fopen(getenv("ORDER"),"r");int x;while(fscanf(f,"%d",&x)==1)ch[x]=1;fclose(f);vector<int> o(nl),nw(nl);for(int i=0;i<nl;i++)o[i]=i;stable_sort(o.begin(),o.end(),[&](int a,int b){return make_pair(lin[a],!ch[a])<make_pair(lin[b],!ch[b]);});for(int i=0;i<nl;i++)nw[o[i]]=i;vector<int> s2(nl),l2(nl);for(int i=0;i<nl;i++){s2[nw[i]]=sec[i];l2[nw[i]]=lin[i];}sec=s2;lin=l2;for(auto&r:E)for(auto&x:r)x.l=nw[x.l];}
 for(int e=0;e<ne;e++){pair<int,int> t={-1,0};for(auto&x:E[e])t=max(t,make_pair(lin[x.l],sec[x.l]));rel[t].push_back(e);}
 f=fopen(v[4],"r");char q[9];int id;while(fscanf(f,"%8s %d",q,&id)==2){if(q[0]=='S'){for(int l=id/2;l<nl;l+=id)if(lin[l]<CUT)IT.push_back({'L',l,{}});}else IT.push_back({q[0],id,{}});}fclose(f);
 map<pair<int,int>,vector<int>> need;vector<pair<int,int>> pat;{set<int> q;for(int i=0;i<nr;i++)for(auto&x:E[ne+i])q.insert(x.l);IT.clear();for(int l:q)IT.push_back({'L',l,{}});}
 {Work W;W.run(1234567890123457ULL%P,987654321,0,true,need);set<pair<int,int>> pp;for(int i=0;i<nr;i++)for(auto&x:E[ne+i]){if(W.pv[x.l]<0)pp.insert({i,x.l});else for(auto&t:W.val[x.l])pp.insert({i,t.first});}pat.assign(pp.begin(),pp.end());if(getenv("PIVOUT")){f=fopen(getenv("PIVOUT"),"w");for(int l=0;l<nl;l++)if(W.pv[l]>=0)fprintf(f,"%d %d\n",l,W.pv[l]);fclose(f);}}
 long n9=0;for(auto&x:need)n9+=x.second.size();f=fopen((string(v[6])+".ix").c_str(),"w");for(auto&x:pat)fprintf(f,"%d %d\n",x.first,x.second);fclose(f);vector<pair<u,u>> p9;f=fopen(v[5],"r");{u a,b;while(fscanf(f,"%llu %llu",&a,&b)==2)p9.push_back({a,b});}fclose(f);fprintf(stderr,"rows %d entries %zu relations needed %ld points %zu\n",nr,pat.size(),n9,p9.size());
 {vector<vector<u>> out(p9.size());atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){Work W;vector<u> acc(nl,0);for(;;){size_t i=nx++;if(i>=p9.size())break;W.run(p9[i].first,p9[i].second,0,false,need);u h=p9[i].first,M=p9[i].second,pm[6]={1};for(int k=1;k<6;k++)pm[k]=mul(pm[k-1],M);size_t p=0;for(int r=0;r<nr;r++){for(auto&x:E[ne+r]){u z=0;for(int k=x.a;k<x.b;k++){u t=mul(TT[k].c,pm[TT[k].m]);if(TT[k].h)t=mul(t,h);z=add(z,t);}if(W.pv[x.l]<0)acc[x.l]=add(acc[x.l],z);else for(auto&t:W.val[x.l])acc[t.first]=add(acc[t.first],mul(z,t.second));}for(;p<pat.size()&&pat[p].first==r;p++){out[i].push_back(acc[pat[p].second]);acc[pat[p].second]=0;}}}});for(auto&x:th)x.join();f=fopen(v[6],"wb");for(auto&o:out)fwrite(o.data(),8,o.size(),f);fclose(f);return 0;}
 {Work W;W.run(1234567890123457ULL%P,987654321,0,true,need);}long nn=0;for(auto&x:need)nn+=x.second.size();{vector<Item> J;for(auto&t:IT)if(t.col.size()&&!(t.t=='L'&&t.col.size()==1&&t.col[0]==t.id))J.push_back(t);IT=J;tot=0;for(auto&t:IT)tot+=t.col.size();}
 f=fopen((string(v[6])+".ix").c_str(),"w");for(auto&t:IT){fprintf(f,"%c %d %d:%d %d %zu",t.t,t.id,t.t=='L'?sec[t.id]>>12:0,t.t=='L'?sec[t.id]&4095:0,t.t=='L'?lin[t.id]:0,t.col.size());for(int x:t.col)fprintf(f," %d",x);fprintf(f,"\n");}fclose(f);
 vector<pair<u,u>> pt;f=fopen(v[5],"r");u a,b;while(fscanf(f,"%llu %llu",&a,&b)==2)pt.push_back({a,b});fclose(f);fprintf(stderr,"items %zu values %zu relations needed %ld points %zu\n",IT.size(),tot,nn,pt.size());
 vector<vector<u>> out(pt.size());atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){Work W;for(;;){size_t i=nx++;if(i>=pt.size())break;W.run(pt[i].first,pt[i].second,&out[i],false,need);}});for(auto&x:th)x.join();
 f=fopen(v[6],"wb");for(auto&o:out)fwrite(o.data(),8,o.size(),f);fclose(f);
}
