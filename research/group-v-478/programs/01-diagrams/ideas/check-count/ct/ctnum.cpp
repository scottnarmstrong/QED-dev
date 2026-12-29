// Counterterm products of set 3 as numbers with explicit gamma matrices, own derivation (check-count, 2026-12-28).
// Expansion: a = F2(M_in, M_out) with M = 1 + h on the lines before / behind the external vertex, h = -Sigma_shell(1+h), graded by photons before (x), behind (y), across (z).
// usage: ctnum MODE THREADS SEED ; MODE: proj | bare D rep word gap points | prod D points | fit K..
#include "../mi.hpp"
#include <thread>
#include <atomic>
#include <mutex>
Field K;u64 Kd,Kpp;
int D,m;typedef vector<u64> Mt;vector<Mt>ga;vector<int>gs; // gamma^mu, metric sign
u64 I4;u64 half;
Mt mul(const Mt&a,const Mt&b){static thread_local vector<int>nz,st;nz.clear();st.assign(m+1,0);for(int k=0;k<m;k++){for(int j=0;j<m;j++)if(b[k*m+j])nz.push_back(j);st[k+1]=nz.size();}Mt c(m*m,0);for(int i=0;i<m;i++)for(int k=0;k<m;k++){u64 x=a[i*m+k];if(!x)continue;for(int t=st[k];t<st[k+1];t++){int j=nz[t];c[i*m+j]=K.add(c[i*m+j],K.mul(x,b[k*m+j]));}}return c;}
Mt lc(const Mt&a,u64 x,const Mt&b,u64 y){Mt c(m*m);for(int i=0;i<m*m;i++)c[i]=K.add(K.mul(a[i],x),K.mul(b[i],y));return c;}
void acc(Mt&a,const Mt&b,u64 y){for(int i=0;i<m*m;i++)if(b[i])a[i]=K.add(a[i],K.mul(b[i],y));}
u64 tr2(const Mt&a,const Mt&b){u64 r=0;for(int i=0;i<m;i++)for(int k=0;k<m;k++)if(a[i*m+k]&&b[k*m+i])r=K.add(r,K.mul(a[i*m+k],b[k*m+i]));return r;}
Mt id(){Mt a(m*m,0);for(int i=0;i<m;i++)a[i*m+i]=K.one;return a;}
void setup(int d){D=d;int hf=(D+1)/2;m=1<<hf;ga.clear();gs.clear();u64 o=K.one,n=K.neg(o);typedef vector<vector<u64>> S2;S2 e={{o,0},{0,o}},x={{0,o},{o,0}},y={{0,K.neg(I4)},{I4,0}},z={{o,0},{0,n}};
  for(int j=0;j<D;j++){Mt g(1,o);int s=1;for(int f=0;f<hf;f++){const S2&q=f<j/2?z:f==j/2?(j%2?y:x):e;Mt h(4*s*s);for(int a=0;a<s;a++)for(int b=0;b<s;b++)for(int u=0;u<2;u++)for(int v=0;v<2;v++)h[(a*2+u)*2*s+b*2+v]=K.mul(g[a*s+b],q[u][v]);g=h;s*=2;}
    if(j)for(auto&t:g)t=K.mul(t,I4);ga.push_back(g);gs.push_back(j?-1:1);}
  for(int a=0;a<D;a++)for(int b=0;b<D;b++){Mt s=lc(mul(ga[a],ga[b]),o,mul(ga[b],ga[a]),o);for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(s[i*m+j]!=(i==j&&a==b?K.from(2*gs[a]):0)){fprintf(stderr,"clifford\n");exit(1);}}}
typedef vector<u64> Vec; // contravariant components
u64 dot(const Vec&a,const Vec&b){u64 r=0;for(int i=0;i<D;i++){u64 x=K.mul(a[i],b[i]);r=gs[i]>0?K.add(r,x):K.sub(r,x);}return r;}
Mt slash(const Vec&a){Mt r(m*m,0);for(int i=0;i<D;i++)acc(r,ga[i],gs[i]>0?a[i]:K.neg(a[i]));return r;}
Mt prop(const Vec&l){Mt s=lc(slash(l),K.one,id(),K.one);u64 q=K.inv(K.sub(dot(l,l),K.one));for(auto&x:s)x=K.mul(x,q);return s;} // 1/(slash l - 1)
struct El{int let;int line;int side;}; // vertex (let>=0) or propagator (line = set of open photons)
// a chain is a product of elements; external vertex at position ext
struct Chain{vector<El>e;int ext=-1;};
// readings
struct Pro{vector<Mt>A,G;vector<vector<Mt>>E,G2;};
Pro projector(){Pro p;Mt H=lc(id(),K.one,ga[0],K.one);for(int u=0;u<D;u++){Mt gu=ga[u];if(gs[u]<0)for(auto&x:gu)x=K.neg(x);p.A.push_back(mul(mul(H,gu),H));Mt G(m*m,0);vector<Mt>Ea(D),Ga(D);for(int a=1;a<D;a++){Mt B=lc(mul(gu,ga[a]),K.one,mul(ga[a],gu),K.neg(K.one));Ea[a]=mul(mul(H,B),H);Mt g(m*m,0);acc(g,mul(mul(H,B),ga[a]),half);acc(g,mul(mul(ga[a],B),H),K.neg(half));acc(G,g,K.one);Ga[a]=g;}p.G2.push_back(Ga);p.G.push_back(G);p.E.push_back(Ea);}return p;}
u64 nrm(){return K.mul(K.from(4),K.inv(K.from(m)));}
// value of Y-(D-1)^2 T for a vertex chain: photons n with momenta k[0..n-1]
u64 vertexValue(const Chain&c,int n,const vector<Vec>&k,const Pro&pr){Vec p(D,0);p[0]=K.one;map<int,Mt>S;vector<Mt>sg;for(auto&e:c.e)if(e.let<0&&!S.count(e.line)){Vec l=p;for(int j=0;j<n;j++)if(e.line>>j&1)for(int i=0;i<D;i++)l[i]=K.add(l[i],k[j][i]);S[e.line]=prop(l);}
  long tot=1;for(int j=0;j<n;j++)tot*=D;u64 T=0,Y=0;int N=c.e.size();vector<int>ix(n);
  for(long t=0;t<tot;t++){long z=t;int sg=1;for(int j=0;j<n;j++){ix[j]=z%D;z/=D;sg*=gs[ix[j]];}
    auto side=[&](int lo,int hi,Mt&P,vector<Mt>&dP,u64 sgn){vector<Mt>pre(hi-lo+1),suf(hi-lo+1);pre[0]=id();for(int i=lo;i<hi;i++)pre[i-lo+1]=mul(pre[i-lo],c.e[i].let>=0?ga[ix[c.e[i].let]]:S[c.e[i].line]);suf[hi-lo]=id();for(int i=hi-1;i>=lo;i--)suf[i-lo]=mul(c.e[i].let>=0?ga[ix[c.e[i].let]]:S[c.e[i].line],suf[i-lo+1]);P=pre[hi-lo];dP.assign(D,Mt(m*m,0));
      for(int i=lo;i<hi;i++)if(c.e[i].let<0)for(int a=1;a<D;a++)acc(dP[a],mul(mul(pre[i-lo+1],ga[a]),suf[i-lo]),K.neg(sgn));}; // d(1/(slash l -1))/dl^a = -S gamma_a S, gamma_a = -gamma^a
    Mt Lm,Rm;vector<Mt>dL,dR;side(0,c.ext,Lm,dL,K.neg(half));side(c.ext,N,Rm,dR,half); // out: +q/2, in: -q/2; gamma_a=-gamma^a gives another sign
    u64 T1=0,Y1=0;for(int u=0;u<D;u++){Mt gR=mul(ga[u],Rm),Lg=mul(Lm,ga[u]);Mt V=mul(Lm,gR);T1=K.add(T1,tr2(pr.A[u],V));Y1=K.sub(Y1,tr2(pr.G[u],V));for(int a=1;a<D;a++){Mt W=mul(dL[a],gR);acc(W,mul(Lg,dR[a]),K.one);Y1=K.add(Y1,tr2(pr.E[u][a],W));}}
    if(sg<0){T1=K.neg(T1);Y1=K.neg(Y1);}T=K.add(T,T1);Y=K.add(Y,Y1);}
  u64 r=K.mul(nrm(),K.sub(Y,K.mul(K.from((D-1)*(D-1)),T)));for(int j=0;j<n;j++)r=K.mul(r,K.inv(dot(k[j],k[j])));return r;}
u64 shellValue(const Chain&c,int n,const vector<Vec>&k){Vec p(D,0);p[0]=K.one;map<int,Mt>S;for(auto&e:c.e)if(e.let<0&&!S.count(e.line)){Vec l=p;for(int j=0;j<n;j++)if(e.line>>j&1)for(int i=0;i<D;i++)l[i]=K.add(l[i],k[j][i]);S[e.line]=prop(l);}
  long tot=1;for(int j=0;j<n;j++)tot*=D;Mt H=lc(id(),K.one,ga[0],K.one);u64 T=0;vector<int>ix(n);for(long t=0;t<tot;t++){long z=t;int sg=1;for(int j=0;j<n;j++){ix[j]=z%D;z/=D;sg*=gs[ix[j]];}Mt P=id();for(auto&e:c.e)P=mul(P,e.let>=0?ga[ix[e.let]]:S[e.line]);u64 x=tr2(H,P);T=sg>0?K.add(T,x):K.sub(T,x);}
  u64 r=K.mul(K.mul(nrm(),T),K.inv(K.from(4)));for(int j=0;j<n;j++)r=K.mul(r,K.inv(dot(k[j],k[j])));return r;}
bool GEN=false;u64 dG;struct Tp{vector<int>ix;int sg,k;u64 w;};
vector<Tp> tuples(int n){vector<Tp>o;vector<int>ix(n);function<void(int,int,int,u64)>rec=[&](int j,int sg,int k,u64 w){if(j==n){o.push_back({ix,sg,k,w});return;}for(int x=0;x<=min(D-1,4+k+1);x++){ix[j]=x;bool nw=x==5+k;rec(j+1,sg*gs[x],k+nw,nw?K.mul(w,K.sub(dG,K.from(5+k))):w);}if(5+k>=D){fprintf(stderr,"matrices too small\n");exit(1);}};rec(0,1,0,K.one);return o;}
map<int,Mt> props(const Chain&c,int n,const vector<Vec>&k){Vec p(D,0);p[0]=K.one;map<int,Mt>S;for(auto&e:c.e)if(e.let<0&&!S.count(e.line)){Vec l=p;for(int j=0;j<n;j++)if(e.line>>j&1)for(int i=0;i<D;i++)l[i]=K.add(l[i],k[j][i]);S[e.line]=prop(l);}return S;}
u64 vertexGen(const Chain&c,int n,const vector<Vec>&k,const Pro&pr){auto S=props(c,n,k);u64 T=0,Y=0;int N=c.e.size();
  for(auto&tp:tuples(n)){auto&ix=tp.ix;int na=min(D,5+tp.k+2);
    auto side=[&](int lo,int hi,Mt&P,vector<Mt>&dP,u64 sgn){vector<Mt>pre(hi-lo+1),suf(hi-lo+1);pre[0]=id();for(int i=lo;i<hi;i++)pre[i-lo+1]=mul(pre[i-lo],c.e[i].let>=0?ga[ix[c.e[i].let]]:S[c.e[i].line]);suf[hi-lo]=id();for(int i=hi-1;i>=lo;i--)suf[i-lo]=mul(c.e[i].let>=0?ga[ix[c.e[i].let]]:S[c.e[i].line],suf[i-lo+1]);P=pre[hi-lo];dP.assign(na,Mt(m*m,0));
      for(int i=lo;i<hi;i++)if(c.e[i].let<0)for(int a=1;a<na;a++)acc(dP[a],mul(mul(pre[i-lo+1],ga[a]),suf[i-lo]),K.neg(sgn));};
    Mt Lm,Rm;vector<Mt>dL,dR;side(0,c.ext,Lm,dL,K.neg(half));side(c.ext,N,Rm,dR,half);u64 T1=0,Y1=0;
    for(int u=0;u<=5+tp.k;u++){u64 wu=u==5+tp.k?K.sub(dG,K.from(5+tp.k)):K.one;int ku=tp.k+(u==5+tp.k);Mt gR=mul(ga[u],Rm),Lg=mul(Lm,ga[u]);T1=K.add(T1,K.mul(wu,tr2(mul(pr.A[u],Lm),gR)));
      // G[u] = sum over a of G2[u][a]
      for(int a=1;a<=5+ku;a++){u64 wa=a==5+ku?K.mul(wu,K.sub(dG,K.from(5+ku))):wu;if(a>=D||a>=na){fprintf(stderr,"range\n");exit(1);}u64 z=K.add(tr2(dL[a],mul(gR,pr.E[u][a])),tr2(mul(pr.E[u][a],Lg),dR[a]));z=K.sub(z,tr2(mul(pr.G2[u][a],Lm),gR));Y1=K.add(Y1,K.mul(wa,z));}}
    if(tp.sg<0){T1=K.neg(T1);Y1=K.neg(Y1);}T=K.add(T,K.mul(tp.w,T1));Y=K.add(Y,K.mul(tp.w,Y1));}
  u64 d1=K.sub(dG,K.one);u64 r=K.mul(nrm(),K.sub(Y,K.mul(K.mul(d1,d1),T)));for(int j=0;j<n;j++)r=K.mul(r,K.inv(dot(k[j],k[j])));return r;}
u64 shellGen(const Chain&c,int n,const vector<Vec>&k){auto S=props(c,n,k);Mt H=lc(id(),K.one,ga[0],K.one);u64 T=0;for(auto&tp:tuples(n)){Mt P=id();for(auto&e:c.e)P=mul(P,e.let>=0?ga[tp.ix[e.let]]:S[e.line]);u64 x=K.mul(tp.w,tr2(H,P));T=tp.sg>0?K.add(T,x):K.sub(T,x);}
  u64 r=K.mul(K.mul(nrm(),T),K.inv(K.from(4)));for(int j=0;j<n;j++)r=K.mul(r,K.inv(dot(k[j],k[j])));return r;}
// proper words: every gap crossed; letters in order of first occurrence
vector<vector<int>> words(int n){vector<vector<int>>o;vector<int>w;vector<int>c(n,0);function<void(int)>rec=[&](int nx){if((int)w.size()==2*n){o.push_back(w);return;}if(!w.empty()){bool open=false;for(int j=0;j<n;j++)if(c[j]==1)open=true;if(!open)return;}for(int x=0;x<=min(nx,n-1);x++)if(c[x]<2){c[x]++;w.push_back(x);rec(max(nx,x+1));w.pop_back();c[x]--;}};rec(0);return o;}
int openAfter(const vector<int>&w,int g){int s=0;for(int i=0;i<=g;i++)s^=1<<w[i];return s;}
void place(const vector<vector<int>>&slots,const vector<int>&cnt,function<void(const vector<int>&)>f){vector<int>e(slots.empty()?0:0);int N=0;for(auto&s:slots)for(int x:s)N=max(N,x+1);vector<int>ex(N,0);function<void(size_t,size_t,int)>rec=[&](size_t q,size_t i,int left){if(q==slots.size()){f(ex);return;}if(i==slots[q].size()){if(!left)rec(q+1,0,q+1<cnt.size()?cnt[q+1]:0);return;}for(int x=0;x<=left;x++){ex[slots[q][i]]=x;rec(q,i+1,left-x);}ex[slots[q][i]]=0;};rec(0,0,cnt.empty()?0:cnt[0]);}
struct VW{vector<int>w;int g;vector<Chain>ch;};
// vertex words with l photons before (matrix right = incoming), r behind, c across; a mass insertions before, b behind
vector<VW> vertexWords(int l,int r,int c,int a,int b){int n=l+r+c;vector<VW>o;for(auto&w:words(n))for(int g=0;g<2*n-1;g++){int cl=0,cr=0,cc=0;for(int j=0;j<n;j++){int f=-1,s=-1;for(int i=0;i<2*n;i++)if(w[i]==j){if(f<0)f=i;s=i;}if(s<=g)cr++;else if(f>g)cl++;else cc++;}if(cl!=l||cr!=r||cc!=c)continue; // matrix left = outgoing = behind the vertex
    VW v{w,g,{}};vector<int>beh,bef;for(int i=0;i<=g;i++)beh.push_back(i);for(int i=g;i<2*n-1;i++)bef.push_back(i+1);place({beh,bef},{b,a},[&](const vector<int>&ex){Chain ch;for(int i=0;i<2*n;i++){ch.e.push_back({w[i],0,0});if(i==2*n-1)break;int op=openAfter(w,i);if(i<g)for(int q=0;q<=ex[i];q++)ch.e.push_back({-1,op,0});else if(i>g)for(int q=0;q<=ex[i+1];q++)ch.e.push_back({-1,op,1});else{for(int q=0;q<=ex[i];q++)ch.e.push_back({-1,op,0});ch.ext=ch.e.size();for(int q=0;q<=ex[i+1];q++)ch.e.push_back({-1,op,1});}}v.ch.push_back(ch);});o.push_back(v);}return o;}
struct SW{vector<int>w;vector<Chain>ch;};
vector<SW> shellWords(int n,int b){vector<SW>o;for(auto&w:words(n)){SW s{w,{}};vector<int>sl;for(int i=0;i<2*n-1;i++)sl.push_back(i);place({sl},{b},[&](const vector<int>&ex){Chain c;for(int i=0;i<2*n;i++){c.e.push_back({w[i],0,0});if(i<2*n-1)for(int q=0;q<=ex[i];q++)c.e.push_back({-1,openAfter(w,i),0});}s.ch.push_back(c);});o.push_back(s);}return o;}
// ---- files
struct Lab{int h;array<int,14>e;vector<pair<int,u64>>c;};vector<vector<vector<int>>>HM;
void hosts(const char*fn){ifstream g(fn);int nf,l,n,n0;g>>nf>>l>>n>>n0;for(int h=0;h<nf;h++){vector<vector<int>>r(n,vector<int>(n));for(auto&a:r)for(auto&x:a)g>>x;string s;for(int a=0;a<n0;a++)g>>s;HM.push_back(r);}}
u64 numb(const string&s){size_t f=s.find('/');auto z=[&](const string&t){bool ng=t[0]=='-';u64 v=0;for(size_t i=ng;i<t.size();i++)v=(u64)(((u128)v*10+(t[i]-'0'))%K.p);u64 r=K.fromu(v);return ng?K.neg(r):r;};return f==string::npos?z(s):K.mul(z(s.substr(0,f)),K.inv(z(s.substr(f+1))));}
vector<Lab> rdFile(const string&fn){vector<Lab>o;ifstream g(fn);if(!g){fprintf(stderr,"no %s\n",fn.c_str());exit(1);}string ln;while(getline(g,ln)){stringstream s(ln);Lab l;string x;int n;s>>x>>l.h;for(auto&e:l.e)s>>e;s>>n;for(int i=0;i<n;i++){int a,b;s>>a>>b>>x;l.c.push_back({a,numb(x)});}o.push_back(l);}return o;}
u64 fileValue(const vector<Lab>&f,const vector<Vec>&k,int dd=0){u64 dF=GEN?dG:K.from(dd?dd:D);static const int SP[14][2]={{0,0},{0,1},{0,2},{0,3},{1,1},{1,2},{1,3},{2,2},{2,3},{3,3},{0,4},{1,4},{2,4},{3,4}};Vec p(D,0);p[0]=K.one;vector<u64>s(14);for(int i=0;i<14;i++)s[i]=K.neg(dot(k[SP[i][0]],SP[i][1]==4?p:k[SP[i][1]])); // Euclidean products
  vector<vector<vector<u64>>>pw(HM.size());vector<u64>dp(12);dp[0]=K.one;for(int i=1;i<12;i++)dp[i]=K.mul(dp[i-1],dF);u64 r=0;
  for(auto&l:f){auto&P=pw[l.h];if(P.empty()){P.assign(14,vector<u64>(32));for(int a=0;a<14;a++){u64 v=0;for(int i=0;i<14;i++)v=K.add(v,K.mul(K.from(HM[l.h][a][i]),s[i]));u64 iv=K.inv(v);P[a][16]=K.one;for(int e=1;e<16;e++){P[a][16+e]=K.mul(P[a][15+e],iv);P[a][16-e]=K.mul(P[a][17-e],v);}}}
    u64 c=0;for(auto&x:l.c)c=K.add(c,K.mul(dp[x.first],x.second));for(int a=0;a<14;a++)if(l.e[a])c=K.mul(c,P[a][16+l.e[a]]);r=K.add(r,c);}return r;}
mt19937_64 rng(1);vector<Vec> rndk(int n){vector<Vec>k(n,Vec(D,0));for(auto&v:k)for(int i=0;i<(GEN?5:D);i++)v[i]=K.fromu(rng());return k;}
template<class F>void par(int th,size_t n,F f){atomic<size_t>nx{0};vector<thread>T;for(int i=0;i<th;i++)T.emplace_back([&]{for(;;){size_t j=nx++;if(j>=n)return;f(j);}});for(auto&t:T)t.join();}
struct Prod{int num;int sgn;array<int,5>P;vector<array<int,2>>SL,SR;string name;};
string V=string(getenv("QED_WORK") && *getenv("QED_WORK") ? getenv("QED_WORK") : ".") + "/plans/v/";
int main(int ac,char**v){u64 q=(1ull<<62)-1;while(q%4!=1||!Field::prime(q))q--;K.init(q);for(u64 g=2;;g++){u64 x=K.pw(K.fromu(g),(q-1)/4);if(K.mul(x,x)==K.neg(K.one)){I4=x;break;}}half=K.inv(K.from(2));hosts((V+"fourloop/w/hosts.map").c_str());string mode=v[1];int th=atoi(v[2]);rng.seed(atoi(v[3]));
  if(mode=="proj"){for(int d:{4,6,8}){setup(d);Pro pr=projector();u64 F1=K.fromu(rng()),F2=K.fromu(rng()),T=0,Y=0;for(int u=0;u<D;u++){Mt Vm=ga[u];for(auto&x:Vm)x=K.mul(x,F1);T=K.add(T,tr2(pr.A[u],Vm));Y=K.sub(Y,tr2(pr.G[u],Vm));for(int a=1;a<D;a++){ // i sigma^{mu nu} q_nu/2 = -[gamma^mu, slash q]/4 ; slash q = - q^a gamma^a
            Mt W=lc(mul(ga[u],ga[a]),K.one,mul(ga[a],ga[u]),K.neg(K.one));u64 c=K.mul(F2,K.inv(K.from(4)));for(auto&x:W)x=K.mul(x,c);Y=K.add(Y,tr2(pr.E[u][a],W));}}
        u64 P=K.mul(K.mul(nrm(),K.sub(Y,K.mul(K.from((D-1)*(D-1)),T))),K.inv(K.from(8*(D-1)*(D-2))));printf("D=%d: Pauli reading of F1 gamma + F2 i sigma q/2: %s ; T/8 = F1: %s\n",D,P==F2?"F2":P==K.neg(F2)?"-F2":"WRONG",K.mul(K.mul(nrm(),T),K.inv(K.from(8)))==F1?"yes":"no");}return 0;}
  if(mode=="bare"){ // file with lines: representative word gap set weight ; bare THREADS SEED FILE SET [first last]
    struct J{string rep,w,set;int g;};vector<J>js;{ifstream g(v[4]);string rep,w,st;int gp,wt;while(g>>rep>>w>>gp>>st>>wt)if(st==v[5])js.push_back({rep,w,st,gp});}int a0=ac>6?atoi(v[6]):0,a1=ac>7?atoi(v[7]):js.size();a1=min<int>(a1,js.size());
    vector<string>msg(js.size());mutex mx;vector<array<int,4>>pm;array<int,4>p={0,1,2,3};do pm.push_back(p);while(next_permutation(p.begin(),p.end()));vector<Chain>chs;vector<vector<int>>per(js.size());vector<int>sg(js.size(),0);vector<vector<Lab>>F(js.size());
    for(auto&j:js){vector<int>W;map<char,int>id;for(char c:j.w){if(!id.count(c)){int z=id.size();id[c]=z;}W.push_back(id[c]);}Chain ch;for(int i=0;i<8;i++){ch.e.push_back({W[i],0,0});if(i<7){int op=openAfter(W,i);ch.e.push_back({-1,op,0});if(i==j.g){ch.ext=ch.e.size();ch.e.push_back({-1,op,1});}}}chs.push_back(ch);}
    setup(4);{Pro pr=projector();auto k=rndk(4);par(th,a1-a0,[&](size_t i){i+=a0;F[i]=rdFile(V+"fourloop/traces/"+js[i].rep+".d");u64 fv=fileValue(F[i],k);for(int t=0;t<24;t++){vector<Vec>kk(4);for(int j=0;j<4;j++)kk[j]=k[pm[t][j]];u64 z=K.mul(vertexValue(chs[i],4,kk,pr),K.from(16));if(z==fv||z==K.neg(fv)){per[i].push_back(t);sg[i]=z==fv?1:-1;}}});}
    setup(11);GEN=true;Pro pr=projector();dG=K.fromu(rng());auto k=rndk(4);int good=0,neg=0,ctl=0;vector<int>res(js.size(),0);par(th,a1-a0,[&](size_t i){i+=a0;if(per[i].empty())return;u64 fv=fileValue(F[i],k);vector<Vec>kk(4);for(int j=0;j<4;j++)kk[j]=k[pm[per[i][0]][j]];u64 z=K.mul(vertexGen(chs[i],4,kk,pr),K.from(16));res[i]=z==fv?1:z==K.neg(fv)?-1:0;auto&q=F[i][F[i].size()/2].c.back().second;q=K.add(q,K.one);if(z==fileValue(F[i],k)){lock_guard<mutex>l(mx);ctl++;}});
    for(int i=a0;i<a1;i++){good+=res[i]==1&&sg[i]==1;neg+=res[i]==-1;if(res[i]!=1)printf("%s %s gap %d: d=4 assignments %zu sign %d, arbitrary d: %d\n",js[i].rep.c_str(),js[i].w.c_str(),js[i].g,per[i].size(),sg[i],res[i]);}
    printf("set %s, files %d to %d: equal to +16 (Y-(d-1)^2 T) at d=4 and at arbitrary d: %d of %d; opposite sign %d; controls that pass %d\n",v[5],a0,a1,good,a1-a0,neg,ctl);return 0;}
  // products from the expansion
  vector<Prod>pl;{ifstream g("expansion.txt");string ln;while(getline(g,ln)){stringstream s(ln);Prod p;int nl,nr;s>>p.num>>p.sgn;for(auto&x:p.P)s>>x;s>>nl;for(int i=0;i<nl;i++){array<int,2>a;s>>a[0]>>a[1];p.SL.push_back(a);}s>>nr;for(int i=0;i<nr;i++){array<int,2>a;s>>a[0]>>a[1];p.SR.push_back(a);}pl.push_back(p);}}
  set<int>only;for(int i=6;i<ac;i++)only.insert(atoi(v[i]));int npt0=atoi(v[5]);vector<int>dims;{stringstream z(getenv("DIMS")?getenv("DIMS"):"4 6 8");int x;while(z>>x)dims.push_back(x);}string ctl=getenv("CTL")?getenv("CTL"):"";
  for(auto&P:pl){if(!only.empty()&&!only.count(P.num))continue;auto f=rdFile(V+"fourloop/w/prod/"+to_string(P.num)+".d");int n=P.P[0]+P.P[1]+P.P[2];auto vw=vertexWords(P.P[0],P.P[1],P.P[2],P.P[3],P.P[4]);vector<array<int,2>>SS=P.SL;SS.insert(SS.end(),P.SR.begin(),P.SR.end());vector<vector<SW>>sw;for(auto&s:SS)sw.push_back(shellWords(s[0],s[1]));
    struct Cfg{int a;vector<int>s;};vector<Cfg>cf;function<void(size_t,Cfg)>rec=[&](size_t i,Cfg c){if(i==sw.size()){cf.push_back(c);return;}for(size_t j=0;j<sw[i].size();j++){Cfg d=c;d.s.push_back(j);rec(i+1,d);}};for(size_t a=0;a<vw.size();a++)rec(0,{(int)a,{}});
    vector<array<int,4>>pm;array<int,4>p={0,1,2,3};do pm.push_back(p);while(next_permutation(p.begin(),p.end()));int nc=cf.size()*24;
    auto evalAll=[&](const vector<Vec>&k,const Pro&pr,const vector<char>*need){map<vector<int>,u64>cv,cs;vector<u64>r(nc,0);for(size_t c=0;c<cf.size();c++)for(int i=0;i<24;i++){if(need&&!(*need)[c*24+i])continue;vector<int>key={cf[c].a};for(int j=0;j<n;j++)key.push_back(pm[i][j]);auto it=cv.find(key);u64 x;if(it==cv.end()){vector<Vec>kk;for(int j=0;j<n;j++)kk.push_back(k[pm[i][j]]);x=0;for(auto&ch:vw[cf[c].a].ch)x=K.add(x,GEN?vertexGen(ch,n,kk,pr):vertexValue(ch,n,kk,pr));cv[key]=x;}else x=it->second;int at=n;for(size_t s=0;s<sw.size();s++){int ns=SS[s][0];vector<int>ks={(int)s,cf[c].s[s]};for(int j=0;j<ns;j++)ks.push_back(pm[i][at+j]);auto jt=cs.find(ks);u64 y;if(jt==cs.end()){vector<Vec>kk;for(int j=0;j<ns;j++)kk.push_back(k[pm[i][at+j]]);y=0;for(auto&ch:sw[s][cf[c].s[s]].ch)y=K.add(y,GEN?shellGen(ch,ns,kk):shellValue(ch,ns,kk));cs[ks]=y;}else y=jt->second;x=K.mul(x,y);at+=ns;}r[c*24+i]=P.sgn>0?x:K.neg(x);}return r;};
    // 1. dimension 4: which assignment of the momenta was used for every word (linear equations at random points)
    setup(4);Pro p4=projector();vector<vector<u64>>R;vector<int>col;{ // equal columns are merged
      auto k0=rndk(4);auto r0=evalAll(k0,p4,nullptr);map<u64,int>seen;for(int i=0;i<nc;i++){u64 key=mix(r0[i])+i/24;if(!seen.count(key)){seen[key]=i;col.push_back(i);}}}
    int nu=col.size();vector<char>need(nc,0);for(int i:col)need[i]=1;int np=nu+12;vector<vector<Vec>>ks;for(int i=0;i<np;i++)ks.push_back(rndk(4));R.assign(np,vector<u64>(nu+1));par(th,np,[&](size_t i){auto r=evalAll(ks[i],p4,&need);for(int j=0;j<nu;j++)R[i][j]=r[col[j]];R[i][nu]=fileValue(f,ks[i]);});
    int rk=0;vector<int>piv;for(int c=0;c<=nu&&rk<np;c++){int s=-1;for(int i=rk;i<np;i++)if(R[i][c]){s=i;break;}if(s<0)continue;swap(R[s],R[rk]);u64 iv=K.inv(R[rk][c]);for(auto&x:R[rk])x=K.mul(x,iv);for(int i=0;i<np;i++)if(i!=rk&&R[i][c]){u64 z=R[i][c];for(int j=c;j<=nu;j++)R[i][j]=K.sub(R[i][j],K.mul(z,R[rk][j]));}piv.push_back(c);rk++;}
    bool solv=piv.empty()||piv.back()!=nu;vector<pair<int,u64>>sol;for(size_t i=0;i<piv.size();i++)if(piv[i]<nu&&R[i][nu])sol.push_back({col[piv[i]],R[i][nu]});vector<u64>per(cf.size(),0);bool ones=true;for(auto&s:sol){per[s.first/24]=K.add(per[s.first/24],s.second);if(s.second!=K.one)ones=false;}bool each=true;for(u64 x:per)if(x!=K.one)each=false;
    printf("product %d: vertex words %zu, configurations %zu, candidates %d, rank %d of %d, solvable at d=4: %s, all weights 1: %s, every configuration exactly once: %s",P.num,vw.size(),cf.size(),nu,rk,nu,solv?"yes":"NO",ones?"yes":"no",each?"yes":"NO");
    // 2. fresh points in dimensions 4, 6, 8 with this assignment
    if(solv){auto fc=f;{auto&z=fc[fc.size()/2].c[0].second;z=K.add(z,K.one);}vector<char>nd(nc,0);for(auto&s:sol)nd[s.first]=1;for(int d:dims){setup(d);Pro pd=projector();int good=0;int npt=d>8?max(1,npt0/3):npt0;vector<vector<Vec>>kk;for(int i=0;i<npt;i++)kk.push_back(rndk(4));vector<char>ok(npt,0);par(th,npt,[&](size_t i){auto r=evalAll(kk[i],pd,&nd);u64 x=0;for(auto&s:sol)x=K.add(x,K.mul(s.second,r[s.first]));ok[i]=x==fileValue(ctl=="c"?fc:f,kk[i],ctl=="d"?D+1:D)&&x;});for(char o:ok)good+=o;printf(" | d=%d: %d of %d",d,good,npt);}}
    if(solv&&getenv("GENPT")){int ng=atoi(getenv("GENPT")),ns=1;for(auto&z:SS)ns=max(ns,z[0]);setup(5+max(n+2,ns));GEN=true;Pro pd=projector();int good=0,bad=0;for(int g=0;g<ng;g++){dG=K.fromu(rng());auto kk=rndk(4);vector<u64>val(sol.size());par(th,sol.size(),[&](size_t i){vector<char>one(nc,0);one[sol[i].first]=1;val[i]=K.mul(sol[i].second,evalAll(kk,pd,&one)[sol[i].first]);});u64 x=0;for(u64 z:val)x=K.add(x,z);u64 y=fileValue(f,kk);good+=x==y&&x;auto fc=f;{auto&z=fc[rng()%fc.size()].c.back().second;z=K.add(z,K.one);}bad+=x==fileValue(fc,kk);u64 sv=dG;dG=K.add(dG,K.one);bad+=x==fileValue(f,kk);dG=sv;}printf(" | arbitrary d (matrices of dimension %d): %d of %d, controls that pass: %d",D,good,ng,bad);GEN=false;}
    printf("\n");fflush(stdout);}
}
