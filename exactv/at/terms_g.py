from gauss import *
import time
F=FX('g'); N=toX(collect(F['f'])); NI=toX(collect(F['fI'])); t0=time.time(); T={}
def one0(X): return scal(stein(X,(0,),{0:{'p':-a_['n0']}},{(0,0):a_['r0']}))
def one1(X): return scal(stein(X,(1,),{1:{'p':-a_['n0']}},{(1,1):a_['r0']}))
def full(X): return scal(stein(X,(0,1,2),*FULL))
def two(X): return scal(stein(X,(0,1),{0:{'p':-a_['f0']},1:{'p':-a_['f1']}},{(0,0):a_['e00'],(0,1):a_['e01'],(1,1):a_['e11']}))
# A mean: k2 = -x (k0+k1-p) + xi, <xi xi> = q = 1/U_A
MA={2:{0:-a_['x'],1:-a_['x'],'p':a_['x']}}; CA={(2,2):a_['q']}
NA=stein(N,(2,),MA,CA); NAl,g=rmax(NA,['q']); print('A: q-degree of the lead',g,'momentum monomials',len(NAl))
T['1']=full(N)
L,m=sel(N,(0,1,1),max); print('P degree',m); T['P']=one0(stein(L,(1,2),{1:{},2:{}},{(1,1):a_['s11'],(1,2):a_['s12'],(2,2):a_['s22']}))
L,m=sel(N,(1,0,1),max); print('Q degree',m); T['Q']=one1(stein(L,(0,2),{0:{},2:{}},{(0,0):a_['s11'],(0,2):a_['s12'],(2,2):a_['s22']}))
T['A']=two(NAl)
L,m=sel(NAl,(0,1,0),max); print('P after A: degree in k1',m); T['PA']=one0(stein(L,(1,),{1:{}},{(1,1):a_['t11']}))
L,m=sel(NAl,(1,0,0),max); print('Q after A: degree in k0',m); T['QA']=one1(stein(L,(0,),{0:{}},{(0,0):a_['t11']}))
L,m=sel(NA,(1,1,0),min); print('D: soft degree',m,{k:str(v) for k,v in L.items()}); D_=L
L,m=sel(NAl,(1,1,0),min); print('AD: soft degree',m,{k:str(v) for k,v in L.items()}); AD_=L
T['Draw']=D_; T['ADraw']=AD_
# insertion: two-loop quotient, k0,k1
T['I']=two(NI); L,m=sel(NI,(0,1,0),max); print('I,P degree',m); T['IP']=one0(stein(L,(1,),{1:{}},{(1,1):a_['t11']}))
L,m=sel(NI,(1,0,0),max); print('I,Q degree',m); T['IQ']=one1(stein(L,(0,),{0:{}},{(0,0):a_['t11']}))
L,m=sel(NI,(1,1,0),min); print('I,D soft degree',m,{k:str(v) for k,v in L.items()}); T['IDraw']=L
def nm(P): return len({tuple(e[1:]) for e in P.to_dict()})
print({k:nm(v) for k,v in T.items() if not isinstance(v,dict)},round(time.time()-t0,1),'s')
pickle.dump({k:(v.to_dict() if not isinstance(v,dict) else {kk:vv.to_dict() for kk,vv in v.items()}) for k,v in T.items()} and {k:({tuple(map(int,e)):(int(c.p),int(c.q)) for e,c in v.to_dict().items()} if not isinstance(v,dict) else {kk:{tuple(map(int,e)):(int(c.p),int(c.q)) for e,c in vv.to_dict().items()} for kk,vv in v.items()}) for k,v in T.items()},open('terms_g.pkl','wb'))
