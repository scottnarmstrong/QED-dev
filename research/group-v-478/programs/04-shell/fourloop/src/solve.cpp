// solve.cpp : coordinates of target 1.. in exactly the given candidates (as many as functions after the relations). usage: solve file.bin q K ntargets order-file > lines "x target index valuation digits residue_mod_q"
// Gauss over Q_q with the pivot of lowest order among all remaining entries. The index is the place in the order file (basis number).
#include "qnum.hpp"
#include <vector>
#include <map>
#include <string>
using namespace std;
int main(int c,char**v){qinit(atoll(v[2]),atoi(v[3]));int ntg=atoi(v[4]);map<long,int> no;{FILE*g=fopen(v[5],"r");long x;int n=0;while(fscanf(g,"%ld",&x)==1)no[x]=++n;fclose(g);}
 FILE*f=fopen(v[1],"rb");auto rd=[&](){long x;if(fread(&x,8,1,f)!=1){puts("read");exit(1);}return x;};long nm=rd(),nt=rd(),w=rd();if(w!=WL){puts("limbs");return 1;}vector<long> ms(nm);for(auto&m:ms){m=rd();rd();}
 struct R{long id;vector<V> a;};vector<R> B(no.size()),T(ntg),H;
 for(long i=0;i<nt;i++){R r;r.id=rd();long n=rd();r.a.resize(nm);for(long k=0;k<n;k++){long j=rd(),vv=rd(),rr=rd();::B b;for(int l=0;l<WL;l++)b.a[l]=(u)rd();if(ms[j]<0){if(vv<rr+vv)r.a[j]=V();continue;}r.a[j]=mk(vv,rr,mm(b,R2));}
  if(r.id>900000000)H.push_back(r);else if(r.id<=ntg)T[r.id-1]=r;else if(no.count(r.id))B[no[r.id]-1]=r;}
 fclose(f);for(auto&b:B)if(b.a.empty()){puts("basis label missing");return 1;}
 // unknowns: basis coefficients x and multipliers y of the relations: sum x B + sum y H = T, one equation per function
 int nb=B.size(),nh=H.size(),n=nb+nh,m=nm;vector<vector<V>> A(m,vector<V>(n+ntg));for(int j=0;j<m;j++){for(int i=0;i<nb;i++)A[j][i]=B[i].a[j];for(int i=0;i<nh;i++)A[j][nb+i]=H[i].a[j];for(int i=0;i<ntg;i++)A[j][n+i]=T[i].a[j];}
 vector<int> pr(n,-1);vector<char> ur(m,0);
 for(int s=0;s<n;s++){int br=-1,bc=-1;for(int j=0;j<m;j++)if(!ur[j])for(int i=0;i<n;i++)if(pr[i]<0&&A[j][i]&&(br<0||A[j][i].v()<A[br][bc].v())){br=j;bc=i;}
  if(br<0)break;ur[br]=1;pr[bc]=br;V iv=inv(A[br][bc]);for(int i=0;i<n+ntg;i++)if(A[br][i]&&i!=bc)A[br][i]=mul(A[br][i],iv);A[br][bc]=num(1);
  for(int j=0;j<m;j++)if(j!=br&&A[j][bc]){V z=neg(A[j][bc]);for(int i=0;i<n+ntg;i++)if(A[br][i]&&i!=bc)A[j][i]=add(A[j][i],mul(z,A[br][i]));A[j][bc]=V();}}
 bool full=getenv("FULL");int fr=0;for(int i=0;i<nb;i++)fr+=pr[i]<0;int bad=0;for(int j=0;j<m;j++)if(!ur[j])for(int i=0;i<ntg;i++)if(A[j][n+i])bad++;printf("# q %s basis %d relations %d functions met %d free basis coefficients %d equations not satisfied %d\n",v[2],nb,nh,m,fr,bad);
 for(int i=0;i<ntg;i++)for(int k=0;k<nb;k++)if(pr[k]>=0){V z=A[pr[k]][n+i];if(!z){printf("x %d %d 999 0 0\n",i+1,k+1);continue;}::B b=plain(z);U x=0;for(int l=WL-1;l>=0;l--)x=((x<<64)|b.a[l])%Q;printf("x %d %d %d %d %llu",i+1,k+1,z.v(),z.r(),z.v()==0?(u)x:0ULL);if(full){printf(" ");for(int l=WL-1;l>=0;l--)printf("%016llx",b.a[l]);}printf("\n");}
 if(full)for(int j=0;j<m;j++)if(!ur[j])for(int i=0;i<ntg;i++)if(A[j][n+i]){V z=A[j][n+i];::B b=plain(z);printf("o %d %d %d %d 0 ",i+1,j,z.v(),z.r());for(int l=WL-1;l>=0;l--)printf("%016llx",b.a[l]);printf("\n");}/* rest in functions that the basis does not reach */
}
