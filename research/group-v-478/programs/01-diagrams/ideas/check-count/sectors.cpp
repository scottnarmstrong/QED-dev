// Lists all nonzero sectors of the given families, grouped in classes with equal U+F up to a permutation of the lines.
// usage: sectors PRIME D PP out.tsv fam1 fam2 ...      (PP = p^2, "-1" = on shell)
#include "mi.hpp"
Field K;u64 Kd,Kpp;
int main(int c,char**v){K.init(strtoull(v[1],0,10));Kd=K.fromu(strtoull(v[2],0,10));Kpp=v[3][0]=='-'?K.from(atoll(v[3])):K.fromu(strtoull(v[3],0,10));
  struct Cl{int t;vector<pair<int,int>>mem;size_t aut;int nomap=0;};vector<Cl>cl;map<vector<pair<vector<uint8_t>,u64>>,int>id;vector<Canon>cn;vector<Fam>fs;long nz=0,noU=0,sl=0;
  for(int a=5;a<c;a++)fs.push_back(readFam(v[a]));
  for(int h=0;h<(int)fs.size();h++){Poly U,F;UF(fs[h],U,F);int nl=fs[h].nl;for(int mask=1;mask<(1<<nl);mask++){int t=__builtin_popcount(mask);bool hu;auto G=restrictTo(U,F,mask,nl,hu);if(!hu){noU++;continue;}if(scaleless(G,t)){sl++;continue;}nz++;
      Canon C=canon(G,t);auto it=id.find(C.form);int k;if(it==id.end()){k=cl.size();id[C.form]=k;cl.push_back({t,{},C.perms.size()});cn.push_back(C);}else k=it->second;
      cl[k].mem.push_back({h,mask});auto[h0,m0]=cl[k].mem[0];vector<int>l0,l1;for(int i=0;i<nl;i++)if(mask>>i&1)l1.push_back(i);for(int i=0;i<fs[h0].nl;i++)if(m0>>i&1)l0.push_back(i);
      bool ok=false;for(auto&p:C.perms){vector<int>x,y;for(int i=0;i<t;i++){x.push_back(l0[cn[k].perms[0][i]]);y.push_back(l1[p[i]]);}if(!momentumMaps(fs[h0],x,fs[h],y).empty()){ok=true;break;}}if(!ok)cl[k].nomap++;}}
  vector<int>o(cl.size());iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return cl[a].t<cl[b].t;});
  FILE*g=fopen(v[4],"w");int bad=0;map<int,int>byt;for(int k=0;k<(int)o.size();k++){auto&x=cl[o[k]];byt[x.t]++;if(x.nomap)bad++;fprintf(g,"%d\t%d\t%zu\t%d\t",k,x.t,x.aut,x.nomap);for(size_t i=0;i<x.mem.size();i++)fprintf(g,"%s%d:%d",i?",":"",x.mem[i].first,x.mem[i].second);fprintf(g,"\n");}fclose(g);
  printf("families %zu, sectors without full loop rank %ld, scaleless %ld, nonzero %ld, classes %zu, classes with a member not reached by a momentum map %d\n",fs.size(),noU,sl,nz,cl.size(),bad);for(auto&x:byt)printf("  lines %d: %d classes\n",x.first,x.second);}
