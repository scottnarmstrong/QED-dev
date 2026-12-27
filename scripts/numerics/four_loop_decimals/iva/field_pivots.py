"""Chooses the pivot unknowns of a certificate with the smallest denominators and degrees.

usage: field_pivots.py KIND TRIES, KIND one of S, T, R. Writes pivots_KIND.json. No Lean file."""
from field_system import *
import json,random,sys
from flint import nmod_poly
random.seed(5)
NP=90
line=[(random.randrange(p),random.randrange(p)) for _ in range(3)]
def pt(t): return tuple((u+v*t)%p for u,v in line)
def lp(t,which):
    a,b,c=pt(t); De=(4*a*b-(c-a-b)**2)%p; U=(De+a*b*c)%p
    return {'a':a,'b':b,'c':c,'D':De,'U':U}[which]
lin1=lambda i: nmod_poly([line[i][0],line[i][1]],p)
Pa,Pb,Pc=lin1(0),lin1(1),lin1(2); PD=4*Pa*Pb-(Pc-Pa-Pb)*(Pc-Pa-Pb); PU=PD+Pa*Pb*Pc
fac=[('a',Pa),('b',Pb),('c',Pc),('D',PD),('U',PU)]
def interp(ts,vs):
    # Newton
    n=len(ts); co=list(vs)
    for j in range(1,n):
        for i in range(n-1,j-1,-1): co[i]=(co[i]-co[i-1])/N(ts[i]-ts[i-j])
    r=nmod_poly([0],p)
    for i in range(n-1,-1,-1): r=r*nmod_poly([-ts[i],1],p)+nmod_poly([int(co[i])],p)
    return r
def ratrec(f,M):
    r0,r1=M,f; s0,s1=nmod_poly([0],p),nmod_poly([1],p)
    while r1.degree()*2>=M.degree()-1+0 and r1.degree()>=0:
        q=r0//r1; r0,r1=r1,r0-q*r1; s0,s1=s1,s0-q*s1
    return r1,s1
def denfac(s):
    o={}
    for nm,f in fac:
        while s.degree()>=f.degree() and (s%f).degree()<0: s=s//f; o[nm]=o.get(nm,0)+1
    return o,s.degree()
if __name__=='__main__':
    kind=sys.argv[1]; ntry=int(sys.argv[2])
    ts=list(range(1,NP+1));
    SY=[system(kind,pt(t),5) for t in ts]; names=SY[0][1]; print('systems built',flush=True)
    M=nmod_poly([1],p)
    for t in ts: M=M*nmod_poly([-t,1],p)
    best=None
    nV=len(names)-5
    for tr in range(ntry):
        order=list(range(nV))
        if tr: random.shuffle(order)
        if tr%2==0: order.sort(key=lambda j:names[j][1]+names[j][2])   # low degrees first
        order=order+list(range(nV,nV+5))
        # masters must be pivots: put them first
        order=order[-5:]+order[:-5]
        vals=None
        sols=[]
        for t,(cols,_,rhs) in zip(ts,SY):
            R,rk,piv,_=solve([cols[j] for j in order],rhs); sols.append([int(R[i,len(cols)]) for i in range(rk)])
        piv0=piv; tot=0; dens={}; bad=0; info=[]
        for i in range(len(piv0)):
            f=interp(ts,[N(s[i]) for s in sols]); nu,de=ratrec(f,M)
            if nu.degree()<0: continue
            o,rest=denfac(de); bad+=max(rest,0); info.append((names[order[piv0[i]]],nu.degree(),o,rest))
            for k,v in o.items(): dens[k]=max(dens.get(k,0),v)
            tot+=nu.degree()
        key=(bad,tot)
        if best is None or key<best[0]:
            best=(key,dens,[names[order[j]] for j in piv0],info); print(tr,key,dens,len(info),flush=True)
    json.dump(best,open('pivots_%s.json'%kind,'w'))
