"""f3b: vanishing forests, vanishing insertions, orders of the letters, read-off rule for term 1, symmetry, link to f3g"""
import sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from ident_b import *
n=lambda P:len(P.to_dict()); b=Blk(N); bd=Blk(DEL)
print('omitted forests: BD',n(opD(opB(b))),' ABD',n(opA(opD(opB(b)))),n(opD(opB(bd))),' BDE',n(opE(opD(opB(b)))),' ABDE',n(opA(opE(opD(opB(b))))),n(opE(opD(opB(bd)))),'terms')
print('insertion: weight 5 and weight 4 in c22,c23,c33 of bDel:',n(opP(DEL)),n(part(DEL,(6,7,8),4)),'max weight',max(sum(int(e[i]) for i in (6,7,8)) for e in DEL.to_dict()),'| D of bDel',n(opD(bd)),'| DE',n(opE(opD(bd))),'| BE',n(CD['be']),'| B',n(CD['b']),'| E of bDel',n(CD['e']))
print('max weight of the letters: P in bNum',max(sum(int(e[i]) for i in (6,7,8)) for e in N.to_dict()),'(uses 5); p in bBlk',max(int(e[2]) for e in b.to_dict()),'(uses 3); u',{S:max(int(e[5]) for e in P.to_dict()) for S,P in CO.items()},'(uses 1)')
at=lambda P,g:P.compose(*g,ctx=S_); s0=[S0,S0,p,q,y,u,x,D_]
print('E: value at z=w=0 of',{S:n(at(P,s0)) for S,P in (('one',CO['one']),('b',CO['b']),('d',CO['d']),('bDel',bd),('B of bDel',CD['b']))})
# D: scaling z,q,y ~ 1 , w,p ~ 2 : lowest order
def low(P):
    r={}
    for e,c in P.to_dict().items(): k=int(e[0])+int(e[3])+int(e[4])+2*int(e[1])+2*int(e[2]); r.setdefault(k,[]).append(e)
    return {k:len(v) for k,v in sorted(r.items())[:3]}
print('D: number of terms by soft order (z,q:1, w,p:2, y:1)',low(b),'| E[D3 D4 D5]',low(BE345))
print('order of D and E: E(D) = D(E) up to scale:',[k for k in (1,2,h,4,fmpq(1,4)) if opE(opD(b))==k*opD(opE(b))],'terms',n(opE(opD(b))),n(opD(opE(b))))
# read-off for term 1 : m,r symbols of the data basis k0,k1,k(line 6)
R=fmpq_mpoly_ctx.get(['m%d'%i for i in range(3)]+['r00','r01','r02','r11','r12','r22','d'],Ordering.degrevlex); g=R.gens(); s0_,s1_,s2_,r00,r01,r02,r11,r12,r22,dd=g   # s_i = means t6,t7,t8 ; r = t0,-t1,t2,t3,-t4,t5
phi=[s0_,s1_,1-s1_-s2_,r00*h,r01*h,-(r01+r02)*h,r11*h,-(r11+r12)*h,(r11+2*r12+r22)*h,dd]
at_=dict(t6=s0_,t7=s1_,t8=s2_,t0=r00,t1=-r01,t2=r02,t3=r11,t4=-r12,t5=r22); L=[]
for co,m in TD['1']['num']:
    t=sum((fmpq(c)*dd**i for i,c in enumerate(co)),R.constant(0))
    for i,k in m: t=t*at_[J['atomnames'][i]]**k
    L.append(t)
while len(L)>1: L=[L[i]+L[i+1] if i+1<len(L) else L[i] for i in range(0,len(L),2)]
print('data of term 1 = 4 bNum at the linear relations:',L[0]==4*N.compose(*phi,ctx=R),'terms',len(L[0]))
V,_,_=bpt('one',0); vv=dict(m0=AT['t6'],m1=AT['t7'],m2=AT['t8'],r00=AT['t0'],r01=-AT['t1'],r02=AT['t2'],r11=AT['t3'],r12=-AT['t4'],r22=AT['t5'])
def val2(P):
    t=Q(A0)
    for e,c in P.to_dict().items():
        v=Q(A.constant(c))
        for nm,k in zip(['m0','m1','m2','r00','r01','r02','r11','r12','r22'],e):
            for _ in range(int(k)): v=v*vv[nm]
        t=t+v
    return t
U,pt,F=point(bLine,bExt); print('relations = gPt (graph):',all(val2(P)==v for P,v in zip(phi,pt)),'| gPt = bPsi at bPt:',all(val(P,V)==v for P,v in zip(PSI,pt)))
# f3g link: hard row of D
GJ=json.load(open('../at/f3g.json')); gn=GJ['atomnames']; T={t['name']:t for t in GJ['terms']}
key=lambda names,mp,m:tuple(sorted((mp.get(names[i],names[i]),k) for i,k in m))
import itertools
for a_,b_ in (('D','D'),('AD','AD')):
    B_={key(J['atomnames'],dict(t9='e00',t10='e01',t11='e11',t12='f0',t13='f1',t14='y',t15='q'),m):co for co,m in TD[b_]['num']}; hit=[]
    for sw in ({},dict(e00='e11',e11='e00',f0='f1',f1='f0')):
        for nm,yy in (('y=t14',0),):
            G_={key(gn,sw,m):co for co,m in T[a_]['num']}; hit.append((len(G_),len(B_),G_.keys()==B_.keys(),sum(G_.get(k)==v for k,v in B_.items()),sum(G_.get(k)==[-c for c in v] for k,v in B_.items())))
    print('f3g',a_,'against f3b',b_,'(monomials g, b, same keys, equal coefficients, opposite coefficients); identity and swap 0<->1:',hit)
