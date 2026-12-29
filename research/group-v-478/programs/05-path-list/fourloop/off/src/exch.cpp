// exch.cpp: module of convergent labels by exchange. usage: exch q K start.ids out.res threads file.bin ...
// Starts from the labels in start.ids (first column), missing directions are filled with q^20 times a function (fake). Coordinates of all labels in the basis;
// as long as a coordinate has a pole, the label with the lowest order replaces the basis element. Output: basis, coordinates modulo q of all labels (binary: n m, basis ids, then id + m values).
#include "qnum.hpp"
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <thread>
#include <atomic>
using namespace std; int nth;
template<class F> void par(size_t n,F fn){atomic<size_t> nx(0);vector<thread> th;for(int t=0;t<nth;t++)th.emplace_back([&](){for(;;){size_t i=nx++;if(i>=n)break;fn(i);}});for(auto&x:th)x.join();}
struct R{long id;vector<V> a;};
int main(int c,char**v){qinit(atoll(v[1]),atoi(v[2]));nth=atoi(v[5]);map<pair<long,long>,int> mc;vector<pair<long,long>> cols;vector<R> A,Hd;vector<vector<pair<int,V>>> sp;vector<long> ids;vector<vector<pair<int,V>>> hs;long junk=0;
 for(int q=6;q<c;q++){FILE*f=fopen(v[q],"rb");if(!f){puts(v[q]);return 1;}auto rd=[&](){long x;if(fread(&x,8,1,f)!=1){puts("read");exit(1);}return x;};long nm=rd(),nt=rd(),w=rd();if(w!=WL){puts("limbs");return 1;}vector<int> col(nm,-1);for(int i=0;i<nm;i++){long a=rd(),b=rd();if(a<0)continue;auto r=mc.insert({{a,b},(int)cols.size()});if(r.second)cols.push_back({a,b});col[i]=r.first->second;}
  for(long i=0;i<nt;i++){long id=rd(),n=rd();vector<pair<int,V>> r;bool j0=false;for(long k=0;k<n;k++){long j=rd(),vv=rd(),rr=rd();B b;for(int l=0;l<WL;l++)b.a[l]=(u)rd();if(col[j]<0){j0=true;continue;}r.push_back({col[j],mk(vv,rr,mm(b,R2))});}if(j0){junk++;continue;}if(id>900000000){if(q==6)hs.push_back(r);}else if(r.size()){ids.push_back(id);sp.push_back(r);}}fclose(f);}
 int m=cols.size();A.resize(ids.size());for(size_t i=0;i<ids.size();i++){A[i].id=ids[i];A[i].a.resize(m);for(auto&x:sp[i])A[i].a[x.first]=x.second;}sp.clear();for(auto&h:hs){Hd.push_back({0,vector<V>(m)});for(auto&x:h)Hd.back().a[x.first]=x.second;}
 vector<char> dead(m,0);for(size_t h=0;h<Hd.size();h++){int j=-1;auto&p=Hd[h].a;for(int k=0;k<m;k++)if(p[k]&&(j<0||p[k].v()<p[j].v()))j=k;if(j<0)continue;V iv=inv(p[j]);auto el=[&](R&r){if(!r.a[j])return;V z=neg(mul(r.a[j],iv));for(int k=0;k<m;k++)if(p[k]&&k!=j)r.a[k]=add(r.a[k],mul(z,p[k]));r.a[j]=V();};for(size_t g=h+1;g<Hd.size();g++)el(Hd[g]);par(A.size(),[&](size_t i){el(A[i]);});dead[j]=1;}
 {vector<int> live;for(int j=0;j<m;j++)if(!dead[j])live.push_back(j);par(A.size(),[&](size_t i){vector<V> b;b.reserve(live.size());for(int j:live)b.push_back(A[i].a[j]);A[i].a.swap(b);});vector<pair<long,long>> cc;for(int j:live)cc.push_back(cols[j]);cols=cc;m=cols.size();}
 printf("functions %d labels %zu (left out because of other labels: %ld)\n",m,A.size(),junk);fflush(stdout);
 map<long,int> pos;for(size_t i=0;i<A.size();i++)pos[A[i].id]=i;
 vector<long> bid;vector<vector<V>> E,I;{FILE*f=fopen(v[3],"r");char ln[256];while(fgets(ln,sizeof ln,f)){long x=atol(ln);if(pos.count(x)){bid.push_back(x);E.push_back(A[pos[x]].a);}}fclose(f);}
 // echelon with the transformation: rows E = T * B ; solve for the inverse
 int n0=E.size();vector<char> uc(m,0);vector<int> pc_;vector<vector<V>> T(n0,vector<V>(m));for(int i=0;i<n0;i++)T[i][i]=num(1);vector<char> ur(n0,0);vector<int> prow,pcol;
 for(int s=0;s<n0;s++){int bi=-1,bj=-1,bv=999;for(int i=0;i<n0;i++)if(!ur[i])for(int j=0;j<m;j++)if(!uc[j]&&E[i][j]&&E[i][j].v()<bv){bv=E[i][j].v();bi=i;bj=j;}if(bi<0){puts("start labels dependent");break;}
  ur[bi]=1;uc[bj]=1;prow.push_back(bi);pcol.push_back(bj);V iv=inv(E[bi][bj]);for(auto&x:E[bi])if(x)x=mul(x,iv);for(auto&x:T[bi])if(x)x=mul(x,iv);
  par(n0,[&](size_t i){if((int)i==bi||!E[i][bj])return;V z=neg(E[i][bj]);for(int j=0;j<m;j++)if(E[bi][j]&&j!=bj)E[i][j]=add(E[i][j],mul(z,E[bi][j]));E[i][bj]=V();for(int j=0;j<m;j++)if(T[bi][j])T[i][j]=add(T[i][j],mul(z,T[bi][j]));});}
 // now E[prow[k]] = e_{pcol[k]} + sum over free columns. Basis: used start labels, fakes q^20 e_j for free columns
 vector<int> used=prow;map<int,int> bpos;vector<long> B2;vector<int> fcol;for(size_t k=0;k<prow.size();k++){bpos[prow[k]]=B2.size();B2.push_back(bid[prow[k]]);}for(int j=0;j<m;j++)if(!uc[j]){fcol.push_back(j);B2.push_back(-1-j);}
 V q20=num(1);for(int i=0;i<4;i++)q20=mul(q20,num((__int128)Q));V iq=inv(q20);
 // e_j for free j = iq * fake ; e_{pcol k} = sum_i T[prow k][i] b_i - sum_free E[prow k][f] e_f
 vector<vector<V>> Inv(m,vector<V>(m));for(size_t k=0;k<prow.size();k++){auto&r=Inv[pcol[k]];for(int i=0;i<n0;i++)if(T[prow[k]][i])r[bpos.at(i)]=T[prow[k]][i];for(size_t f=0;f<fcol.size();f++)if(E[prow[k]][fcol[f]])r[prow.size()+f]=neg(mul(E[prow[k]][fcol[f]],iq));}for(size_t f=0;f<fcol.size();f++)Inv[fcol[f]][prow.size()+f]=iq;
 par(A.size(),[&](size_t i){vector<V> r(m);auto&a=A[i].a;for(int j=0;j<m;j++)if(a[j])for(int k=0;k<m;k++)if(Inv[j][k])r[k]=add(r[k],mul(a[j],Inv[j][k]));a.swap(r);});
 vector<int> lv(A.size()),lj(A.size()),ld(A.size());auto low=[&](size_t i){int b=999,d=99;for(int j=0;j<m;j++)if(A[i].a[j]){int x=A[i].a[j].v();d=min(d,A[i].a[j].r()+min(0,x));if(x<b){b=x;lj[i]=j;}}lv[i]=b;ld[i]=d;};par(A.size(),low);
 long ind=0;int sw=0;for(;;){int bi=-1;for(size_t i=0;i<A.size();i++)if(lv[i]<0&&(bi<0||lv[i]<lv[bi]||(lv[i]==lv[bi]&&A[i].id<A[bi].id)))bi=i;if(bi<0)break;int j=lj[bi];ind+=lv[bi];sw++;if(sw%50==1){printf("swap %d: label %ld for %ld order %d\n",sw,A[bi].id,B2[j],lv[bi]);fflush(stdout);}
  B2[j]=A[bi].id;vector<V> r=A[bi].a;V iv=inv(r[j]);par(A.size(),[&](size_t i){auto&a=A[i].a;if(!a[j])return;V z=mul(a[j],iv);for(int k=0;k<m;k++)if(k!=j&&r[k])a[k]=add(a[k],neg(mul(z,r[k])));a[j]=z;low(i);});}
 int fk=0,md=99;for(long x:B2)fk+=x<0;for(int d:ld)md=min(md,d);printf("swaps %d change of the index %ld ; directions not reached %d ; fewest digits %d\n",sw,ind,fk,md);for(int j=0;j<m;j++)if(B2[j]<0)printf("  not reached near function %ld:%ld\n",cols[-1-B2[j]].first>>12,cols[-1-B2[j]].first&4095);
 FILE*o=fopen(v[4],"wb");auto wi=[&](long x){fwrite(&x,8,1,o);};wi(A.size());wi(m);for(long x:B2)wi(x);for(auto&r:A){wi(r.id);for(int j=0;j<m;j++)wi(r.a[j]&&r.a[j].v()==0?modq(plain(r.a[j])):0);}fclose(o);
}
