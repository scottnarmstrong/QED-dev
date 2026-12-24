"""f3i: (a) mean of the integrand in Lean's own basis = iNum, coefficient by coefficient; (b) soft consistency in c11; (c) data term 1 is iNum read off; (d) cost of the small substitutions; (e) degrees and common factors per term"""
import cost; from cost import *; from lnum_i import *; from degd_f import info,fromP
T,S=labels(); N=load_i(); n0=fromP(N); D=[den(v,e) for v,e in zip(iLine,iExt)]
R=expand(T+S,iNuL,D,[5,4,6,3,7,8,1,2,0]); m=mean(R,[8,7,5,2,6,4,1,3,0])
for nm,f in (('sign +',1),('sign (-1)^(number of s)',-1)): print('(a) mean in the basis k1,k2,k3 = iNum,',nm,':',{k:v*f**(k[0]+k[1]+k[2]) for k,v in m.items()}==n0)
comp=lambda P,w,k:M.from_dict({e:c for e,c in P.to_dict().items() if sum(int(e[i]) for i in w)==k}); NP=comp(N,(6,7,8),4); tops=dict(one=N,a=comp(N,(8,),3),b=comp(N,(6,),3),p=NP,pa=comp(NP,(8,),3),pb=comp(NP,(6,),3))
sp=lambda P:P.compose(zero,X[1],X[2],zero,zero,zero,X[6],X[7],X[8],X[9],ctx=M)
for k,P in tops.items(): print('(b)',k,'coefficient of c11 at the soft point = d/2 times that of s1:',2*(sp(P.derivative(3))-X[1]*sp(P.derivative(4))-X[2]*sp(P.derivative(5)))==d*sp(P.derivative(0)))
J=json.load(open('../at/f3i.json')); ix={'t6':0,'t7':1,'t8':2,'t0':3,'t1':4,'t2':5,'t3':6,'t4':7,'t5':8}; an=J['atomnames']; L={}
for c,mo in J['terms'][0]['num']:
    e=[0]*9
    for a,k in mo: e[ix[an[a]]]=k
    for i,x in enumerate(c):
        if x: L[tuple(e)+(i,)]=int(x)
print('(c) data coefficient * 2^(number of c) = 2 (-1)^(c12+c13+c23) * iNum coefficient, for every monomial:',L.keys()==n0.keys() and all(v*2**sum(k[3:9])==2*(-1)**(k[4]+k[5]+k[7])*n0[k]*1 or v==0 for k,v in L.items()) , '| other power of 2:',all(v*2**sum(k[3:9])==2*(-1)**(k[4]+k[5]+k[7])*n0[k] for k,v in L.items()))
# (d) digits: s,Y2,Y3,g,-,-,q22,q23,q33,d ; factors 2 left out (steps do not depend on them)
E=lambda *i:tuple(sum(j==k for j in i) for k in range(10)); s,y2,y3,g=0,1,2,3
sh=[{E(s):1},{E(y2):1,E(y2,s):-1},{E(y3):1,E(y3,s):-1},{E(g):1},{E(y2,g):-1},{E(y3,g):-1},{E(6):1},{E(7):1},{E(8):1}]; ident=[{E(i):1} for i in range(9)]
def steps(f): CNT.clear(); r=f(); a=CNT['cell']+CNT['merge']; CNT.clear(); return r,a
for k in ('p','pa','pb'): r,a=steps(lambda:subst(fromP(tops[k]),sh,list(range(9)))); print('(d) shift',k,len(tops[k]),'->',len(r),'steps',a)
for k,P in tops.items():
    q=fromP(sp(P.derivative(0))); print('(d) soft row',k,'terms',len(q),'-> times E[D3]',3*len(q)); info('(e) soft row '+k,q)
for k,P in tops.items(): info('(e) top '+k,fromP(P))
