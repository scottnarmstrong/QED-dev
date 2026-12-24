from build2_g import *
from van import run
import random
PR=(1<<61)-1; iv=lambda a:pow(a%PR,PR-2,PR)
def fval(f,al,dd):   # value of the leftover at leading order
    w,names,k,rep,left,LA,LP,oA=f; ev=lambda p:sum(c*__import__('math').prod(pow(a,e,PR) for a,e in zip(al,m)) for m,c in p.items())%PR; t=0
    for m,co in left.items():
        v=sum(x.numerator*iv(x.denominator)*pow(dd,j,PR) for j,x in co.items())
        for a,e in m: v=v*pow(ev(LA[a][1])*iv(ev(LP[AT_[a][1]][1])),e,PR)%PR
        t+=v
    return t%PR
def go(label,TT):
    low,fails,stat,g,tb=run(P,AT_,TT,NU,RAYS,order,pmul,padd,psc); al=[random.randrange(1,PR) for _ in range(7)]; dd=random.randrange(PR)
    real=[f for f in fails if fval(f,al,dd)]; print(label.ljust(34),'orders<0:',len(low),'| failing classes',len(fails),'really nonzero',len(real),[(f[0],f[1]) for f in real[:2]],flush=True)
go('unchanged',TERMS)
for i,t in enumerate(TERMS): go('left out '+t[0],TERMS[:i]+TERMS[i+1:])
sc=lambda i,c:[(a,b,e,({m:{k:v*c for k,v in co.items()} for m,co in N_.items()} if j==i else N_),s) for j,(a,b,e,N_,s) in enumerate(TERMS)]
for nm in ('D','AD','A:os'): go('coefficient of %s times 2'%nm,sc([t[0] for t in TERMS].index(nm),2))
go('insertion part (os+fw) times 2',[(a,b,e,({m:{k:v*2 for k,v in co.items()} for m,co in N_.items()} if a.startswith('A:') else N_),s) for a,b,e,N_,s in TERMS])
go('os and fw left out',[t for t in TERMS if not t[0].startswith('A:')])
hits=0; crit=0
for m in random.sample(list(TERMS[0][3]),40):
    N2=dict(TERMS[0][3]); N2[m]={k:v+(k==0) for k,v in {0:0,**N2[m]}.items()}; low,fa,*_=run(P,AT_,[('1',)+TERMS[0][1:3]+(N2,1)]+TERMS[1:],NU,RAYS,order,pmul,padd,psc); hits+=bool(fa)
print('one numerator coefficient of the full term +1: seen in',hits,'of 40 random monomials')
cm=set()
for w in RAYS:
    if order(P['FG'],w)<order(P['UG'],w): continue
    oA={z:order(a,w)-order(P[u],w) for z,(a,u) in AT_.items()}; b=sum(a*c for a,c in zip(NU,w))-2*order(P['UG'],w); cm|={m for m in TERMS[0][3] if b+sum(k*oA[a] for a,k in m)==0}
print('monomials of the full term that are of order 0 on some ray:',len(cm),'of',len(TERMS[0][3]))
