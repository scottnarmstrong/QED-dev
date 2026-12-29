// polysys.cpp: coefficients of the relations and rows as polynomials in h and M with small rational coefficients, from dumps at 6 values of M (the 6th is the check).
// usage: polysys out M1 pre1 M2 pre2 ... M6 pre6 ; out (text): nl ne nr ; per relation/row: n, then per entry: label count (ih jM num den)*
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
using namespace std; typedef unsigned long long u; typedef long long ll; const u P=2305843009213693951ULL;
static u mul(u a,u b){return (unsigned __int128)a*b%P;} static u add(u a,u b){return (a+b)%P;} static u sub(u a,u b){return (a+P-b)%P;} static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
static bool rec(u x,ll&n,ll&d){ll r0=P,r1=x,t0=0,t1=1;while(r1>(1LL<<30)){ll q=r0/r1,r=r0-q*r1;r0=r1;r1=r;r=t0-q*t1;t0=t1;t1=r;}n=r1;d=t1;if(d<0){d=-d;n=-n;}return d<(1LL<<29)&&d>0;}
int main(int c,char**v){const int K=6;vector<u> X(K);vector<map<pair<int,int>,vector<u>>> T(1);vector<vector<map<int,vector<u>>>> dummy;int nl=0,ne=0,nr=0;vector<map<int,vector<u>>> R;
 for(int k=0;k<K;k++){X[k]=strtoull(v[2+2*k],0,10);string pre=v[3+2*k];FILE*f=fopen((pre+".sys").c_str(),"rb");fseek(f,0,SEEK_END);size_t n=ftell(f)/8;rewind(f);vector<ll> b(n);if(fread(b.data(),8,n,f)!=n)return 1;fclose(f);if(k==0){nl=b[0];ne=b[1];R.resize(ne);}else if(nl!=b[0]||ne!=b[1]){puts("shape");return 1;}
  size_t p=2;for(int e=0;e<ne;e++){int m=b[p++];for(int i=0;i<m;i++){int l=b[p++],q=b[p++];auto&z=R[e][l];if(z.empty())z.assign(2*K,0);for(;q>0;q--){ll hp=b[p];ll x=b[p+2];p+=3;z[2*k+hp]=x<0?(u)(x+(ll)P):(u)x;}}}
  f=fopen((pre+".req").c_str(),"r");char t[9];int r=0;while(fscanf(f,"%8s",t)==1){int m;if(fscanf(f,"%d",&m)!=1)return 1;if(k==0){R.emplace_back();nr++;}for(int i=0;i<m;i++){int l,q;u x;int a,d;if(fscanf(f,"%d %d %d %d %llu",&l,&q,&a,&d,&x)!=5)return 1;auto&z=R[ne+r][l];if(z.empty())z.assign(2*K,0);z[2*k]=x;}r++;}fclose(f);}
 FILE*o=fopen(v[1],"w");fprintf(o,"%d %d %d\n",nl,ne,nr);long bad=0,cnt=0;int md=0;map<int,long> dg;ll big=0;
 for(auto&r:R){fprintf(o,"%zu",r.size());for(auto&x:r){string s;int nt=0;for(int hp=0;hp<2;hp++){vector<u> a(K);for(int k=0;k<K;k++)a[k]=x.second[2*k+hp];for(int i=1;i<K;i++)for(int j=K-1;j>=i;j--)a[j]=mul(sub(a[j],a[j-1]),pw(sub(X[j],X[j-i]),P-2));if(a[K-1]){bad++;}
    vector<u> co(K,0);for(int i=K-1;i>=0;i--){for(int j=K-1;j>0;j--)co[j]=sub(co[j-1],mul(co[j],X[i]));co[0]=sub(0,mul(co[0],X[i]));co[0]=add(co[0],a[i]);}
    for(int j=0;j<K;j++)if(co[j]){ll n,d;if(!rec(co[j],n,d)){bad++;continue;}md=max(md,j);dg[j]++;big=max(big,max(llabs(n),d));char t[99];sprintf(t," %d %d %lld %lld",hp,j,n,d);s+=t;nt++;cnt++;}}fprintf(o," %d %d%s",x.first,nt,s.c_str());}fprintf(o,"\n");}
 fclose(o);printf("labels %d relations %d rows %d ; bad %ld ; terms %ld ; degree in M at most %d ; largest number %lld ;",nl,ne,nr,bad,cnt,md,big);for(auto&x:dg)printf(" M^%d:%ld",x.first,x.second);puts("");}
