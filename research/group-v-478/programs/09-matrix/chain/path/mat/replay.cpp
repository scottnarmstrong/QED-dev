// replay.cpp: values of the rows of a system at many points (h_k, M) modulo a prime p < 2^50; same output as gridrow.
// The elimination is done once at a random point modulo 2^61-1; its pattern is recorded and then replayed for eight points at a time (doubles, FMA). Only labels that the rows need are inserted at the end.
// Points may be given as p:M ; then the file is OUT.p.M and p is only the default. QMAX=n: waits while n of its files are not yet removed by the reader.
// usage: replay SYS.poly SYS.lab OUT threads p NH M [M ..] ; h = 1000+379k, k=1..NH ; for each M a file OUT.M (uint64 [point][entry]) ; OUT.ix "row column" ; relations between usual integrals are left out as with NOHID
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <queue>
#include <map>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <chrono>
#include <immintrin.h>
#include <unistd.h>
using namespace std; typedef unsigned long long u; typedef long long ll;
const u P=(1ULL<<61)-1;
static inline u mul(u a,u b){unsigned __int128 z=(unsigned __int128)a*b;u r=((u)z&P)+(u)(z>>61);return r>=P?r-P:r;} static inline u add(u a,u b){u t=a+b;return t>=P?t-P:t;} static inline u neg(u a){return a?P-a:0;} static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
struct T{unsigned char h,m;ll q,d;}; struct Ent{int l;int a,b;}; typedef vector<pair<int,u>> Row;
int nl,ne,nr;vector<int> sec,lin;vector<vector<Ent>> E;vector<T> TT;
double p_,pi_; static inline ll md(ll a,ll p){a%=p;return a<0?a+p:a;} static ll mm(ll a,ll b,ll p){return (ll)((__int128)a*b%p);} static ll mpw(ll a,ll e,ll p){ll r=1;for(;e;e>>=1,a=mm(a,a,p))if(e&1)r=mm(r,a,p);return r;}
const int B=8; typedef __m256d V;
static inline V red(V x){V q=_mm256_round_pd(_mm256_mul_pd(x,_mm256_set1_pd(pi_)),_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);return _mm256_fnmadd_pd(q,_mm256_set1_pd(p_),x);}
static inline V mv(V a,V b){V h=_mm256_mul_pd(a,b),l=_mm256_fmsub_pd(a,b,h),q=_mm256_round_pd(_mm256_mul_pd(h,_mm256_set1_pd(pi_)),_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);return _mm256_add_pd(_mm256_fnmadd_pd(q,_mm256_set1_pd(p_),h),l);}
// w[idx] += z * s
static void axpy(double*w,const double*z,const double*s,const uint16_t*ix,int n){V z0=_mm256_load_pd(z),z1=_mm256_load_pd(z+4),pp=_mm256_set1_pd(p_),qq=_mm256_set1_pd(pi_);for(int t=0;t<n;t++,s+=8){double*o=w+8*(size_t)ix[t];V a=_mm256_load_pd(s),b=_mm256_load_pd(s+4);V h=_mm256_mul_pd(z0,a),g=_mm256_mul_pd(z1,b);V l=_mm256_fmsub_pd(z0,a,h),k=_mm256_fmsub_pd(z1,b,g);V q=_mm256_round_pd(_mm256_mul_pd(h,qq),8),r=_mm256_round_pd(_mm256_mul_pd(g,qq),8);h=_mm256_add_pd(_mm256_fnmadd_pd(q,pp,h),l);g=_mm256_add_pd(_mm256_fnmadd_pd(r,pp,g),k);_mm256_store_pd(o,_mm256_add_pd(_mm256_load_pd(o),h));_mm256_store_pd(o+4,_mm256_add_pd(_mm256_load_pd(o+4),g));}}
// tape: a job makes one stored row: loads of entries, then additions of multiples of stored rows
struct Job{size_t ld,op;int nld,nop,nw,ldslot,nout;size_t out,src;}; // out = first index in the store; src = list of the slots that are stored
struct Op{int slot;int len;size_t src,ix;};
vector<Job> J;vector<Op> OP;vector<uint16_t> IX,LS,SS;vector<int> LE;
int main(int c,char**v){auto t0=chrono::steady_clock::now();auto T_=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};string on=v[3];int nt=atoi(v[4]);ll p=atoll(v[5]);int NH=atoi(v[6]);p_=(double)p;pi_=1.0/p_;if(p>>50){puts("prime too large");return 1;}
 FILE*f=fopen(v[1],"r");if(fscanf(f,"%d %d %d",&nl,&ne,&nr)!=3)return 1;E.resize(ne+nr);for(auto&r:E){int n;if(fscanf(f,"%d",&n)!=1)return 1;for(int i=0;i<n;i++){int l,t;if(fscanf(f,"%d %d",&l,&t)!=2)return 1;Ent x;x.l=l;x.a=TT.size();while(t--){int a,b;ll q,d;if(fscanf(f,"%d %d %lld %lld",&a,&b,&q,&d)!=4)return 1;if(a>1||b>5){puts("degree of a coefficient");return 1;}TT.push_back({(unsigned char)a,(unsigned char)b,q,d});}x.b=TT.size();r.push_back(x);}}fclose(f);
 sec.assign(nl,-1);lin.assign(nl,0);f=fopen(v[2],"r");static char s[4096];while(fgets(s,sizeof s,f)){int i,k,a,m;if(sscanf(s,"%d %d %d:%d",&i,&k,&a,&m)==4){sec[i]=a<<12|m;lin[i]=k;}}fclose(f);printf("read %.1f s\n",T_());
 // elimination at a random point modulo 2^61-1, as in gridrow with NOHID and all labels from below
 vector<Row> R(ne);vector<vector<pair<int,u>>> O(ne);vector<int> pv(nl,-1);vector<u> w(nl,0);vector<char> in(nl,0);u h=getenv("HP")?strtoull(getenv("HP"),0,10):1234567890123457ULL,M=getenv("MP")?strtoull(getenv("MP"),0,10):987654321,pm[6]={1};for(int i=1;i<6;i++)pm[i]=mul(pm[i-1],M);
 auto ev=[&](const Ent&x){u z=0;for(int i=x.a;i<x.b;i++){const T&t=TT[i];u y=t.q<0?neg((u)-t.q%P):(u)t.q%P;if(t.d!=1)y=mul(y,pw((u)t.d,P-2));y=mul(y,pm[t.m]);if(t.h)y=mul(y,h);z=add(z,y);}return z;};
 map<pair<int,int>,vector<int>> rel;for(int e=0;e<ne;e++){pair<int,int> t={-1,0};for(auto&x:E[e])t=max(t,make_pair(lin[x.l],sec[x.l]));rel[t].push_back(e);}
 vector<int> order,lead(ne,-1);vector<pair<int,Row>> hidR; // relations whose remainder lies in a lower sector: relations between usual integrals
 for(auto&g:rel)for(int e:g.second){priority_queue<int> q;auto put=[&](int k,u z){if(!in[k]){in[k]=1;q.push(k);}w[k]=add(w[k],z);};for(auto&x:E[e])put(x.l,ev(x));int ld=-1;u li=0;while(!q.empty()){int k=q.top();q.pop();in[k]=0;u z=w[k];w[k]=0;if(!z)continue;if(pv[k]>=0){O[e].push_back({pv[k],z});for(auto&x:R[pv[k]])put(x.first,mul(z,x.second));}else if(ld<0){ld=k;li=neg(pw(z,P-2));}else R[e].push_back({k,mul(z,li)});}
  if(ld>=0&&sec[ld]!=g.first.second){Row x=R[e];u y=neg(pw(li,P-2));/* leading coefficient */ for(auto&t:x)t.second=mul(t.second,neg(y));x.insert(x.begin(),{ld,y});hidR.push_back({e,x});}if(ld<0||sec[ld]!=g.first.second){R[e].clear();Row().swap(R[e]);vector<pair<int,u>>().swap(O[e]);continue;}pv[ld]=e;lead[e]=ld;order.push_back(e);}
 {map<int,map<int,u>> bs;string l;int n=0;for(auto&z:hidR){map<int,u> x;for(auto&t:z.second)x[t.first]=t.second;for(auto&b:bs){auto g=x.find(b.first);if(g==x.end()||!g->second)continue;u y=neg(g->second);for(auto&t:b.second){u&q=x[t.first];q=add(q,mul(y,t.second));}}int j=-1;for(auto&t:x)if(t.second){j=t.first;break;}if(j<0)continue;u y=pw(x[j],P-2);for(auto&t:x)t.second=mul(t.second,y);bs[j]=x;n++;l+=" "+to_string(z.first);}printf("relations between usual integrals %zu, independent %d:%s\n",hidR.size(),n,l.c_str());if(getenv("HID")){f=fopen(getenv("HID"),"w");fprintf(f,"%s\n",l.c_str());fclose(f);}if(getenv("ONLYHID"))return 0;}
 // which labels need a value, which relations are needed
 vector<char> sl(nl,0),mk(ne,0);{vector<int> st;for(int i=0;i<nr;i++)for(auto&x:E[ne+i])st.push_back(x.l);while(st.size()){int l=st.back();st.pop_back();if(sl[l])continue;sl[l]=1;if(pv[l]<0)continue;vector<int> s2={pv[l]};while(s2.size()){int e=s2.back();s2.pop_back();if(mk[e])continue;mk[e]=1;for(auto&x:O[e])s2.push_back(x.first);}for(auto&x:R[pv[l]])st.push_back(x.first);}}
 long nn=0,ns=0;for(char x:mk)nn+=x;for(int l=0;l<nl;l++)ns+=sl[l]&&pv[l]>=0;printf("pattern %.1f s: relations needed %ld, labels with a value %ld\n",T_(),nn,ns);
 // tape
 size_t store=0,nops=0;vector<size_t> offR(ne,0),offV(nl,0);vector<int> slot(nl,-1),tch;vector<Row> val(nl);int nwm=0;
 auto sl_=[&](int k){if(slot[k]<0){slot[k]=tch.size();tch.push_back(k);}return slot[k];};
 auto begin=[&](Job&j){j.ld=LE.size();j.op=OP.size();tch.clear();};auto load=[&](int e){for(size_t i=0;i<E[e].size();i++){LS.push_back(sl_(E[e][i].l));LE.push_back(E[e][i].a);LE.push_back(E[e][i].b);}};
 auto addop=[&](int s0,const Row&r,size_t src){Op o;o.slot=s0;o.len=r.size();o.src=src;o.ix=IX.size();for(auto&x:r){int t=sl_(x.first);if(t>65535){puts("too many slots");exit(1);}IX.push_back(t);}OP.push_back(o);nops+=r.size();};
 auto fin=[&](Job&j,const Row&o,int ld){j.ldslot=ld<0?-1:slot[ld];j.nout=o.size();j.out=store;j.src=SS.size();for(auto&x:o)SS.push_back(sl_(x.first));store+=o.size();j.nw=tch.size();j.nld=(LE.size()-j.ld)/2;j.nop=OP.size()-j.op;nwm=max(nwm,j.nw);for(int k:tch)slot[k]=-1;J.push_back(j);};
 vector<size_t> ldpos; for(int e:order)if(mk[e]){Job j;begin(j);ldpos.push_back(LS.size());load(e);for(auto&x:O[e])addop(sl_(lead[x.first]),R[x.first],offR[x.first]);offR[e]=store;fin(j,R[e],lead[e]);}
 size_t nJ1=J.size();{ // values: only for the labels that are needed; own row plus the values of the labels in it
  vector<int> tt;for(int l=0;l<nl;l++)if(sl[l]&&pv[l]>=0){int e=pv[l];tt.clear();auto ac=[&](int k,u z){if(!in[k]){in[k]=1;tt.push_back(k);}w[k]=add(w[k],z);};bool any=false;for(auto&x:R[e])if(pv[x.first]>=0)any=true;if(!any){val[l]=R[e];offV[l]=offR[e];continue;}for(auto&x:R[e]){if(pv[x.first]>=0){for(auto&t:val[x.first])ac(t.first,mul(x.second,t.second));}else ac(x.first,x.second);}sort(tt.begin(),tt.end());for(int k:tt){if(w[k])val[l].push_back({k,w[k]});w[k]=0;in[k]=0;}
    Job j;begin(j);ldpos.push_back(LS.size());/* the row itself is the source of the multipliers: op with slot -1-i = entry i of the stored row */for(size_t i=0;i<R[e].size();i++){int m=R[e][i].first;if(pv[m]>=0){Op o;o.slot=-1;o.len=val[m].size();o.src=offV[m];o.ix=IX.size();for(auto&x:val[m]){int t=sl_(x.first);if(t>65535)exit(1);IX.push_back(t);}OP.push_back(o);OP.back().slot=-1-(int)i;nops+=o.len;}else{Op o;o.slot=-1-(int)i;o.len=0;o.src=0;o.ix=sl_(m);OP.push_back(o);}}offV[l]=store;fin(j,val[l],-1);J.back().ldslot=-2;J.back().ld=offR[e];}}
 size_t nJ2=J.size();vector<pair<int,int>> pat;for(int r=0;r<nr;r++){vector<int> tt;auto ac=[&](int k,u z){if(!in[k]){in[k]=1;tt.push_back(k);}w[k]=add(w[k],z);};for(auto&x:E[ne+r]){u z=ev(x);if(pv[x.l]>=0){for(auto&t:val[x.l])ac(t.first,mul(z,t.second));}else ac(x.l,z);}sort(tt.begin(),tt.end());Row o;for(int k:tt){if(w[k])o.push_back({k,w[k]});w[k]=0;in[k]=0;}for(auto&x:o)pat.push_back({r,x.first});Job j;begin(j);ldpos.push_back(LS.size());load(ne+r);for(auto&x:E[ne+r])if(pv[x.l]>=0)addop(sl_(x.l),val[x.l],offV[x.l]);fin(j,o,-1);}
 f=fopen((on+".ix").c_str(),"w");for(auto&x:pat)fprintf(f,"%d %d\n",x.first,x.second);fclose(f);size_t N=pat.size(),out0=J[nJ2].out;size_t v0=nJ1<nJ2?J[nJ1].out:out0;
 printf("tape %.1f s: jobs %zu %zu %zu, additions %.1f million, stored numbers %.1f million (rows %.1f, values %.1f), widest working row %d, entries %zu; a thread needs %.2f GB\n",T_(),nJ1,nJ2-nJ1,J.size()-nJ2,nops/1e6,store/1e6,v0/1e6,(out0-v0)/1e6,nwm,N,(store+nwm)*8.*B/1e9);fflush(stdout);
 vector<Row>().swap(R);vector<Row>().swap(val);vector<vector<pair<int,u>>>().swap(O);
 int NB=(NH+B-1)/B;const int QM=getenv("QMAX")?atoi(getenv("QMAX")):0;vector<string> made;
 for(int a=7;a<c;a++){string ar=v[a];size_t co=ar.find(':');if(co!=string::npos){p=atoll(ar.substr(0,co).c_str());ar=ar.substr(co+1);p_=(double)p;pi_=1.0/p_;}ll MM=atoll(ar.c_str());string of=co!=string::npos?on+"."+to_string(p)+"."+ar:on+"."+ar;if(QM){for(;;){int k=0;for(auto&x:made)if(!access(x.c_str(),F_OK))k++;if(k<QM)break;this_thread::sleep_for(chrono::seconds(1));}made.push_back(of);}ll pp[6]={1};for(int i=1;i<6;i++)pp[i]=mm(pp[i-1],md(MM,p),p);
  vector<double> C0(LS.size()),C1(LS.size());{map<ll,ll> iv;for(size_t i=0;i<LS.size();i++){ll x0=0,x1=0;for(int k=LE[2*i];k<LE[2*i+1];k++){const T&t=TT[k];ll y=mm(md(t.q,p),pp[t.m],p);if(t.d!=1){auto g=iv.find(t.d);if(g==iv.end())g=iv.insert({t.d,mpw(md(t.d,p),p-2,p)}).first;y=mm(y,g->second,p);}(t.h?x1:x0)=((t.h?x1:x0)+y)%p;}C0[i]=x0>p/2?x0-p:x0;C1[i]=x1>p/2?x1-p:x1;}}
  vector<u> out(N*NH);atomic<int> nx(0);atomic<long> bad(0);double t1=T_();vector<thread> th;for(int t=0;t<nt;t++)th.emplace_back([&](){size_t S=(store+64)*B;double*st=(double*)aligned_alloc(64,S*8),*wv=(double*)aligned_alloc(64,(size_t)(nwm+1)*B*8);for(;;){int b=nx++;if(b>=NB)break;alignas(32) double hh[B];for(int i=0;i<B;i++)hh[i]=(double)((1000+379LL*(b*B+i+1))%p);V H0=_mm256_load_pd(hh),H1=_mm256_load_pd(hh+4);
    for(size_t n=0;n<J.size();n++){const Job&j=J[n];memset(wv,0,(size_t)j.nw*B*8);const double*mr=j.ldslot==-2?st+j.ld*B:nullptr;int cnt=0;
     if(!mr){size_t q=ldpos[n];for(int i=0;i<j.nld;i++){double*o=wv+B*(size_t)LS[q+i];V a=_mm256_set1_pd(C0[q+i]),d=_mm256_set1_pd(C1[q+i]);_mm256_store_pd(o,red(_mm256_add_pd(_mm256_load_pd(o),_mm256_add_pd(a,mv(d,H0)))));_mm256_store_pd(o+4,red(_mm256_add_pd(_mm256_load_pd(o+4),_mm256_add_pd(a,mv(d,H1)))));}}
     auto rd=[&](){for(int i=0;i<j.nw*2;i++)_mm256_store_pd(wv+4*(size_t)i,red(_mm256_load_pd(wv+4*(size_t)i)));cnt=0;};
     for(int k=0;k<j.nop;k++){const Op&o=OP[j.op+k];const double*z;alignas(32) double zz[B];if(mr){z=mr+B*(size_t)(-1-o.slot);if(!o.len){double*y=wv+B*o.ix;for(int i=0;i<B;i++)y[i]+=z[i];if(++cnt>=12)rd();continue;}}else{double*y=wv+B*(size_t)o.slot;_mm256_store_pd(zz,red(_mm256_load_pd(y)));_mm256_store_pd(zz+4,red(_mm256_load_pd(y+4)));z=zz;}axpy(wv,z,st+o.src*B,&IX[o.ix],o.len);if(++cnt>=12)rd();}
     double*o=st+j.out*B;if(j.ldslot>=0){double*y=wv+B*(size_t)j.ldslot;alignas(32) double li[B];ll a[B],pr[B+1];pr[0]=1;for(int i=0;i<B;i++){ll x=(ll)fmod(y[i],p_);a[i]=md(x,p);if(!a[i]){a[i]=1;bad++;}pr[i+1]=mm(pr[i],a[i],p);}ll iv=mpw(pr[B],p-2,p);for(int i=B-1;i>=0;i--){ll x=mm(iv,pr[i],p);iv=mm(iv,a[i],p);x=x?p-x:0;li[i]=x>p/2?x-p:x;}V l0=_mm256_load_pd(li),l1=_mm256_load_pd(li+4);for(int i=0;i<j.nout;i++){double*x=wv+B*(size_t)SS[j.src+i];_mm256_store_pd(o+B*(size_t)i,mv(red(_mm256_load_pd(x)),l0));_mm256_store_pd(o+B*(size_t)i+4,mv(red(_mm256_load_pd(x+4)),l1));}}
     else for(int i=0;i<j.nout;i++){double*x=wv+B*(size_t)SS[j.src+i];_mm256_store_pd(o+B*(size_t)i,red(_mm256_load_pd(x)));_mm256_store_pd(o+B*(size_t)i+4,red(_mm256_load_pd(x+4)));}}
    for(int i=0;i<B&&b*B+i<NH;i++)for(size_t e=0;e<N;e++)out[(size_t)(b*B+i)*N+e]=md((ll)st[(out0+e)*B+i],p);}free(st);free(wv);});for(auto&x:th)x.join();if(bad){printf("ZERO PIVOTS %ld at %s\n",bad.load(),v[a]);}
  f=fopen((of+".tmp").c_str(),"wb");if(fwrite(out.data(),8,out.size(),f)!=out.size()){puts("write");return 1;}fclose(f);rename((of+".tmp").c_str(),of.c_str());printf("M %s: %d points %.2f s\n",v[a],NH,T_()-t1);fflush(stdout);}
}
