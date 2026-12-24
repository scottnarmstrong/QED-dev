"""H3 checks K1, K3 on the laptop's scan letters (run inside a copy of sharp/ at 422fb2d): h3_scan2.py fam d
R_S := lead_S(rho_f) / lead_S(Lambda_S): leading coefficient of the lifted family density along the forest S, divided by the leading part of the
exact label lift Lambda_S that scan.py attaches (SB of nsd2.py). Tadpole factors as in scan.tseries.
K1: R_S does not depend on the soft parameters (random values of ALL soft parameters at once, 4 draws); control: a hard parameter changed.
K3: R_{S+C} = R_S for every nested forest (the nested letter is then c_S times Lambda_C x Lambda_rest, i.e. T_C of the exact D letter
    whenever T_C(L_D) = L_C L_rest holds as labels)."""
import sys,os,random; sys.path.insert(0,'.'); x,d=sys.argv[1:3]; os.environ['DIMD']=d; sys.argv=['scan.py',x,'0','0/1']
import scan as Z
from scan import *
el=Z.e; f=Z.f; al0=f.eng([0]*9,1)[3]
def softlines(t): 
    s=set()
    for b in blocks(f,t):
        if any(z.kind=='IR' and b<=z.set for z in t) and not shb(b,t): s|=set(b)
    return s
def R(names,mu):
    t=tuple(el[c] for c in names); mu=tuple(mu)
    rr,al,_=forest.raw(f,t,[0]*9,1,2+2*len(t),mu)
    if rr is None: return None
    a=[z*m%P for z,m in zip(al0,mu)]; v=rr[1][0]
    for q in f.tads: v=v*pow(a[q],2,P)%P
    for b in blocks(f,t):
        if any(z.kind=='IR' and b<=z.set for z in t) and not shb(b,t):
            q=SB[tuple(sorted(b))]; w0=[0]*9
            l=pser(q['lN'],q['ln'],w0,a)[1][0]; u=pser(q['lU'],q['ln'],w0,a)[1][0]; v=v*inv(l)%P*pow(u,q['m'],P)%P
    return rr[0],v
FOR=[n for n in Z.names if any(el[c].kind=='IR' for c in n if c!='1')]
print('f3'+x,'d',d,{k:(v.kind,tuple(sorted(v.set))) for k,v in el.items()})
rg=random.Random(7); Rv={}
for n in FOR:
    t=tuple(el[c] for c in n); sl=softlines(t); hard=[l for l in f.L if l not in sl]
    base=[rg.randrange(2,50) for _ in range(9)]
    r0=R(n,base)
    if r0 is None: print('  %-5s leading coefficient zero'%n); continue
    ok=[]
    for _ in range(4):
        mu=list(base)
        for l in sl: mu[l]=rg.randrange(2,10**6)
        ok.append(R(n,mu)[1]==r0[1])
    mu=list(base); mu[hard[0]]+=1; ctrl=R(n,mu)[1]!=r0[1]
    Rv[n]=(r0[1],base); print('  %-5s order %d soft lines %s  K1 (R_S free of soft parameters): %s   control (hard line %d changed -> differs): %s'%(n,r0[0],sorted(sl),all(ok),hard[0],ctrl))
for n in FOR:
    for m in FOR:
        if len(m)==len(n)+1 and set(n)<=set(m) and n in Rv and m in Rv:
            c=(set(m)-set(n)).pop()
            if el[c].kind!='IR': continue
            v=R(m,Rv[n][1]); print('  K3: R_%s = R_%s : %s'%(m,n,v is not None and v[1]==Rv[n][0]))
