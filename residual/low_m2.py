"""Margins at d=4 of the lower-loop constants needed by the residual: F1 (t), self-energy S, F2 (p) of f2a, f2b, with the forests inherited from the three-loop faces."""
import sys
import two
from two import *
import forest
from tr import fit
import tr
def famx(c,kind):
    name=f'F2{c}'+{'t':'V0t','p':'V0p','S':'S0','q':'V1p','u':'V1t'}[kind]; k,ins=dict(t=('t',0),p=('p',0),S=('S',0),q=('p',1),u=('t',1))[kind]
    for pad in (0,1,2):
        ok,S,N,r=fit('2'+c,k,ins,4,name,pad=pad,fac=pow(2,-1,tr.p) if kind=='S' else 1)
        if ok: break
    print(name,'fit',ok,'pad',pad,len(S),flush=True)
    if not ok: raise SystemExit
    n='f2'+c; qd,cs,z=family(R+f'ThreeLoopE/SetECertF2{c}Family.lean',n); V=[]
    for q in qd:
        i=next(i for i in range(3) if q[i][i]); V.append([q[i][j] for j in range(3)])
    m2=[abs(x) for x in cs]; T=[(list(l),cc) for l,cc in tr.tgt(name)]
    T=[t for t in T if not any(all(t[0][i]<=0 for i in S_) for S_ in z)]
    up=lambda v:[v[0],v[1],0,v[2]]
    Ve=[up(V[0]),up(V[1]),[0,0,1,0],up(V[2]),up(V[3]),up(V[4]),[1,0,1,0],[0,1,1,0],[0,0,1,1]]; me=[0,0,1,1,1,m2[4],0,0,0]
    lab=lambda l:[l[0],l[1],3,l[2],l[3],l[4],0,0,0]
    return dict(name=name,quad=[[[v[i]*v[j] for j in range(4)] for i in range(4)] for v in Ve],const=me,zero=[],T=[(lab(l),cc) for l,cc in T],S=[(lab(l),[v]) for l,v in S.items()],sign=-1)
class F2x(Fam):
    def __init__(s,c,k):
        old=forest.setE; forest.setE=lambda x:famx(c,k); super().__init__('2'+c); forest.setE=old
c,k=sys.argv[1],sys.argv[2]; f=F2x(c,k); print('nu',f.nu,'lines',f.L)
if c=='b':
    A=UVel(f,(1,4)); P_=UVel(f,(0,1,3,4)); D=IRel(f,(0,),(3,)); E=IRel(f,(0,1),(3,4))
    uv=[(),(P_,),(A,),(P_,A)]; FO=[('bare',[()]),('UV',uv),('UV+D',uv+[(D,),(A,D)]),('UV+D+E',uv+[(D,),(A,D),(E,),(D,E)])]
else:
    A=UVel(f,(1,4,5)); B=UVel(f,(0,3,4)); P_=UVel(f,(0,1,3,4,5)); E=IRel(f,(0,1),(3,4,5))
    uv=[(),(P_,),(A,),(B,),(P_,A),(P_,B)]; FO=[('bare',[()]),('UV',uv),('UV+E',uv+[(E,)])]
    C0=IRel(f,(0,),(3,)); C1=IRel(f,(1,),(5,)); FO=[('UV+C',uv+[(C0,),(A,C0),(C1,),(B,C1)]),('UV+C+E',uv+[(C0,),(A,C0),(C1,),(B,C1),(E,),(C0,E),(C1,E)])]
for l,fo in FO:
    try: study(f,None,fo,l,rs=enumrays(fanpolys(f,fo),len(f.L),5 if c=='b' else 4))
    except AssertionError as x_: print(l,'power-divergent region inside the soft term, recipe not applicable',x_)
