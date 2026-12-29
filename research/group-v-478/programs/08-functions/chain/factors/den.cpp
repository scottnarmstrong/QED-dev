// den NAME N : COMBO file of grid1 with N points in h (M fixed) and N in M; writes NAME.dn: per item "type id lines sector ncol | degnum denid gap | degnum denid gap", NAME.dp: distinct denominators (monic coefficients, low first)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
using namespace std; typedef unsigned long long u; const u P=(1ULL<<61)-1;
static inline u mul(u a,u b){unsigned __int128 z=(unsigned __int128)a*b;u r=((u)z&P)+(u)(z>>61);return r>=P?r-P:r;} static inline u add(u a,u b){u t=a+b;return t>=P?t-P:t;} static inline u sub(u a,u b){return a>=b?a-b:a+P-b;} static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
typedef vector<u> Q; static void trim(Q&a){while(a.size()&&!a.back())a.pop_back();}
int main(int c,char**v){string nm=v[1];int N=atoi(v[2]);FILE*f=fopen((nm+".ix").c_str(),"r");char*ln=0;size_t cap=0;vector<string> hd;while(getline(&ln,&cap,f)>0){int k=0;char*p=ln;while(*p&&k<5){if(*p==' ')k++;if(k<5)p++;}hd.push_back(string(ln,p-ln));}fclose(f);size_t T=hd.size();
 vector<u> A(T*2*N);f=fopen(nm.c_str(),"rb");if(fread(A.data(),8,A.size(),f)!=A.size()){puts("short");return 1;}fclose(f);
 vector<Q> L[2];Q m[2];for(int w=0;w<2;w++){Q x;for(int k=1;k<=N;k++)x.push_back((w?1009:1000)+379*k);Q M={1};for(u t:x){Q q(M.size()+1,0);for(size_t i=0;i<M.size();i++){q[i+1]=add(q[i+1],M[i]);q[i]=sub(q[i],mul(M[i],t));}M=q;}m[w]=M;for(int k=0;k<N;k++){Q q(N);u r=0;for(int i=N;i>0;i--){r=add(mul(r,x[k]),M[i]);q[i-1]=r;}u d=0;for(int i=N-1;i>=0;i--)d=add(mul(d,x[k]),q[i]);d=pw(d,P-2);for(u&y:q)y=mul(y,d);L[w].push_back(q);}}
 map<Q,int> id;f=fopen((nm+".dn").c_str(),"w");
 for(size_t j=0;j<T;j++){fprintf(f,"%s",hd[j].c_str());for(int w=0;w<2;w++){vector<unsigned __int128> G(N,0);bool any=false;for(int k=0;k<N;k++){u y=A[(size_t)(w*N+k)*T+j];if(!y)continue;any=true;for(int i=0;i<N;i++)G[i]+=mul(y,L[w][k][i]);}Q g(N);for(int i=0;i<N;i++)g[i]=(u)(G[i]%P);trim(g);if(!any){fprintf(f," | -1 -1 0");continue;}
   Q r0=m[w],r1=g,t0,t1={1},bd;int best=0,bn=0;while(r1.size()){int d=(int)r0.size()-(int)r1.size();if(d>best){best=d;bn=r1.size()-1;bd=t1;}if(best>N/2)break;u iv=pw(r1.back(),P-2);Q t2=t0;t2.resize(max(t0.size(),t1.size()+d),0);while(r0.size()>=r1.size()){int sh=r0.size()-r1.size();u y=mul(r0.back(),iv);for(size_t i=0;i<r1.size();i++)r0[i+sh]=sub(r0[i+sh],mul(y,r1[i]));for(size_t i=0;i<t1.size();i++)t2[i+sh]=sub(t2[i+sh],mul(y,t1[i]));trim(r0);}trim(t2);swap(r0,r1);t0=t1;t1=t2;}
   u iv=pw(bd.back(),P-2);for(u&y:bd)y=mul(y,iv);int n=id.emplace(bd,(int)id.size()).first->second;fprintf(f," | %d %d %d",bn,n,best);}fprintf(f,"\n");}
 fclose(f);vector<const Q*> o(id.size());for(auto&x:id)o[x.second]=&x.first;f=fopen((nm+".dp").c_str(),"w");for(auto q:o){for(u y:*q)fprintf(f,"%llu ",y);fprintf(f,"\n");}fclose(f);printf("items %zu denominators %zu\n",T,id.size());}
