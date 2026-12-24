"""g_e(a0,a1,a2) = g_b(a2,a0,a1): photon b0=e2, b1=e0, b2=e1. Integrands from the trace tables, at random invariants mod p, plus the maps of blocks and soft sets."""
import random,sys
from objs import *; from uv import UVS,IRS
P=(1<<61)-1; inv=lambda a:pow(a%P,P-2,P); rg=random.Random(7)
def val(x,perm,d,Gr):          # Gr: Gram matrix of (k0,k1,k2 of e, p); perm[i] = index of the e photon that is k_i of family x
    V,m2=geo(x); N=numer('p',tokens(x),V,m2); D=[]
    for i in range(9):
        v=[0]*4
        for j in range(3): v[perm[j]]+=V[i][j]
        v[3]=V[i][3]; D.append((sum(v[a]*v[b]*Gr[a][b] for a in range(4) for b in range(4))-m2[i])%P)
    s=0
    for l,c in N:
        t=sum(z*pow(d,i,P) for i,z in enumerate(c))%P
        for i in range(9): t=t*pow(inv(D[i]) if l[i]>0 else D[i],abs(l[i]),P)%P
        s=(s+t)%P
    return s
for d in (4,rg.randrange(P)):
    for t in range(3):
        Gr=[[0]*4 for _ in range(4)]
        for a in range(4):
            for b in range(a,4): Gr[a][b]=Gr[b][a]=rg.randrange(P)
        Gr[3][3]=1; e=val('e',(0,1,2),d,Gr)
        print('d',d,'claimed (2,0,1):',e==val('b',(2,0,1),d,Gr),'| other orders:',[pm for pm in ((0,1,2),(1,0,2),(0,2,1),(1,2,0),(2,1,0)) if e==val('b',pm,d,Gr)],flush=True)
ph={0:2,1:0,2:1}; m=lambda s:sorted(ph[i] for i in s if i<3)
print('blocks', {b:(m(UVS['b'][b]),sorted(i for i in UVS['e'][c] if i<3)) for b,c in dict(A='B',B='A',P='P').items()},'soft',{q:(m(IRS['b'][q][0]),sorted(IRS['e'][q][0])) for q in 'DE'})
