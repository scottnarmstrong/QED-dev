"""H3 check of the laptop's soft letters (run in a copy of sharp/): h3_scan.py fam d
For S = [UV letters] + [soft letters], R_S := (leading coefficient of the completed family table along S) / (leading part of the plain label that the scan attaches).
The letter is R_S x (exact lift of the label). It is  hard x [label]  for one label iff R_S does not depend on the soft parameters. Tested by scaling every soft parameter alone.
Also: R_{S+D+C} = R_{S+D} (nested letter = T_C of the exact D letter, once the labels satisfy T_C[D label] = C label).  Control: wrong label."""
import sys,os; sys.path.insert(0,'.'); x,d=sys.argv[1:3]; os.environ['DIMD']=d; sys.argv=['scan.py',x,'0','0/1']
import scan as Z
from scan import *
el=Z.e; f=Z.f; one=(1,)*9
al0=f.eng([0]*9,1)[3]
def R(names,mu,seed=1,swap=None):
    t=tuple(el[c] for c in names); mu=tuple(mu)
    rr,al,_=forest.raw(f,t,[0]*9,seed,2+2*len(t),mu)
    if rr is None: return None
    a=[z*m%P for z,m in zip(al0,mu)]; v=rr[1][0]; o=rr[0]
    for q in f.tads: v=v*pow(a[q],2,P)%P
    for b in blocks(f,t):
        if any(z.kind=='IR' and b<=z.set for z in t) and not shb(b,t):
            q=SB[tuple(sorted(b))]; w0=[0]*9
            l=pser(q['lN'],q['ln'],w0,a)[1][0]; u=pser(q['lU'],q['ln'],w0,a)[1][0]
            if swap: l=l*a[q['ln'][swap[0]]]%P*inv(a[q['ln'][swap[1]]])%P
            v=v*inv(l)%P*pow(u,q['m'],P)%P*npow([u],HD)[0]%P if False else v*inv(l)%P*pow(u,q['m'],P)%P
    return o,v
FOR=[n for n in Z.names if any(el[c].kind=='IR' for c in n if c!='1')]
print('f3'+x,'d',d,'lines',f.L,'nu',f.pr[2],{k:(v.kind,tuple(sorted(v.set))) for k,v in el.items()},'labels on',list(SB))
import itertools
for n in FOR:
    sb=set().union(*[b for b in blocks(f,tuple(el[c] for c in n)) if any(el[c].kind=='IR' and b<=el[c].set for c in n) and not shb(b,tuple(el[c] for c in n))] or [set()])
    r0=R(n,one)
    if r0 is None: print('  ',n,'leading coefficient zero'); continue
    res={}
    for l in f.L:
        v=[]
        for m in (2,3):
            mu=[1]*9; mu[l]=m; r=R(n,mu); v.append(None if r is None else r[1]*inv(r0[1])%P)
        nu=f.pr[2][l]; res[l]=[next((k for k in range(-6,7) if y==pow(m,k%(P-1),P)),'x') if y is not None else None for y,m in zip(v,(2,3))]
    print('  ',n,'order',r0[0],'soft lines',sorted(sb),'power of each parameter in R_S (x = no pure power):',res)
