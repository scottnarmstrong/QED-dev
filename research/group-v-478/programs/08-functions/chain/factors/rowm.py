s=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/off/src/grid.cpp')).read()
a=s.index("  vector<map<int,u>> Z;"); b=s.index("  // below\n"); 
new=r'''  static const bool ryes=true;vector<int> ri;for(size_t i=0;i<IT.size();i++)if(IT[i].t=='R')ri.push_back(i);vector<map<int,u>> Y(first?ri.size():0);vector<u> CB(ri.size(),0);auto rc0=[](int k){k++;return ((u)k*0x9E3779B97F4A7C15ULL^((u)k<<17))%P;};for(auto&l:pv)l=-1;
  if(ri.size()){vector<pair<int,int>> so;map<pair<int,int>,int> sx;for(auto&x:src)if(x.first.first>=CUT){sx[x.first]=so.size();so.push_back(x.first);}static vector<int> srk;static bool have=false;if(first){srk.assign(nl,-1);for(int l=0;l<nl;l++){auto g=sx.find({lin[l],sec[l]});if(g!=sx.end())srk[l]=g->second;}}else{/* ranks of the needed sectors */}
   vector<int> rk(nl,-1);for(int l=0;l<nl;l++)if(lin[l]>=CUT){auto g=sx.find({lin[l],sec[l]});if(g!=sx.end())rk[l]=g->second;}
   for(auto&x:src)if(x.first.first>=CUT)for(int e:x.second){int ld=elim(e,x.first.second,false);if(ld>=0)pv[ld]=e;}
   vector<vector<pair<int,u>>> EV(ne);vector<u> zw(nl,0);vector<char> zi(nl,0);vector<vector<int>> bs(so.size());vector<char> iny(ne,0);
   for(size_t i=0;i<ri.size();i++){vector<int> tz;set<int> act;auto add0=[&](int l,u v){if(!zi[l]){zi[l]=1;tz.push_back(l);if(rk[l]>=0){bs[rk[l]].push_back(l);act.insert(rk[l]);}}zw[l]=add(zw[l],v);};for(auto&x:E[ne+IT[ri[i]].id])add0(x.l,ev(x));
    while(!act.empty()){int r=*act.rbegin();int S=so[r].second;(void)S;priority_queue<int> q,pq;auto put=[&](int k,u z){if(!in[k]){in[k]=1;q.push(k);}w[k]=add(w[k],z);};for(int l:bs[r])if(zw[l])put(l,zw[l]);
     while(!q.empty()){int k=q.top();q.pop();in[k]=0;u z=w[k];w[k]=0;if(!z||pv[k]<0)continue;int p=pv[k];if(!iny[p]){iny[p]=1;pq.push(p);}y[p]=add(y[p],z);for(auto&x:R[p])put(x.first,mul(z,x.second));}
     while(!pq.empty()){int e=pq.top();pq.pop();iny[e]=0;if(first)mk[e]=1;u m=mul(y[e],iv[e]);y[e]=0;for(auto&x:O[e]){if(!iny[x.first]){iny[x.first]=1;pq.push(x.first);}y[x.first]=add(y[x.first],neg(mul(m,x.second)));}if(!m)continue;CB[i]=add(CB[i],mul(rc0(e),m));if(first)Y[i][e]=m;if(EV[e].empty())for(auto&t:E[e])EV[e].push_back({t.l,ev(t)});u mm=neg(m);for(auto&t:EV[e])add0(t.first,mul(mm,t.second));}
     act.erase(r);bs[r].clear();}
    if(first&&getenv("CLOUT")){static FILE*cf=fopen(getenv("CLOUT"),"w");fprintf(cf,"%d",IT[ri[i]].id);for(int l:tz)if(zw[l]&&lin[l]<CUT)fprintf(cf," %d",l);fprintf(cf,"\n");fflush(cf);}
    for(int l:tz){zw[l]=0;zi[l]=0;}}}
'''
s=s[:a]+new+s[b:]
s=s.replace("if(IT[i].t=='R'){for(auto&x:Y[j])z=add(z,mul(rc(x.first),x.second));j++;}","if(IT[i].t=='R'){z=CB[j];j++;}")
s=s.replace('if(ab)for(auto&zz:Z)for(auto&x:zz)st.push_back(x.first);','')
open('rowm.cpp','w').write(s)
