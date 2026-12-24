"""DR at random d: D faces from target labels alone (labels with scaleless hard part vanish): coefficient of each soft label times F2_1(d)."""
from fac import *
from softC2 import ibp_reduce as red2
from eik import rr
from two_k import merged as mg2,dS
import sympy as sp
T1=mg2('1a','F1aV0p',{})
def cls(v,soft):   # hard loop index h; returns 'm2','D', 'softe', 'softph'
    h=[i for i in range(3) if i not in soft][0]; m=v[h]
    if m==0: return 'se' if v[3] else 'sp'
    return 'ph' if v[3]==0 else 'el'
def face(x,soft,sel,smax):
    D_=setE(x); V=geom(D_)[0]; h=[i for i in range(3) if i not in soft][0]; C=[cls(v,soft) for v in V]; sl=[i for i in range(9) if C[i] in('se','sp')]; out=[]
    tops={}
    for l,c in D_['T']:
        l=tuple(l)+(0,)*(9-len(l))
        wt=2*sum(l[i] for i in sl if C[i]=='sp')+sum(l[i] for i in sl if C[i]=='se'); tops.setdefault(wt,[]).append((l,c))
    print('f3'+x,'soft',soft,'classes',C,'soft degrees',{k:len(v) for k,v in tops.items()},'log = 8')
    for dv in (987654321987,55555555557):
        ex={l:(int(sum(int(c)*pow(dv,int(m[0]),PP) for m,c in sp.Poly(q,dS).terms()))*(-1)**(sum(l)%2))%PP for l,q in T1.items()}; B,_=red2('1a',ex,dv); G={}
        for l,c in tops.get(8,[]):
            k=(sum(l[i] for i in range(9) if C[i]=='ph'),sum(l[i] for i in range(9) if C[i]=='el')); g=G.setdefault(tuple((i,l[i]) for i in sl if l[i]),{}); g[k]=(g.get(k,0)+sum(v*pow(dv,i,PP) for i,v in enumerate(c))*(-1)**(sum(l)%2))%PP
        r={}
        for sf,g in G.items():
            g={k:v for k,v in g.items() if v}
            if not g: continue
            A,_=red2('1a',g,dv)
            if A: r[sf]=[A.get(k,0)*iv(B[k])%PP for k in B]+(['extra'] if [k for k in A if k not in B] else [])
        q=[]
        for (u,w) in ((12345,678901),(555,98765432),(7,1000003)):
            val=lambda i:(u if (V[i][soft[0]] and not V[i][soft[1]]) else w if (V[i][soft[1]] and not V[i][soft[0]]) else u+w)
            z=0; lb=1
            for sf,c in r.items():
                assert len(c)==1; t=c[0]
                for i,p_ in sf:
                    if C[i]=='se': t=t*pow(iv(val(i)),p_%(PP-1),PP)%PP
                    else: assert p_==1 and i in soft,(i,p_)
                z+=t
            for i,p_ in sel.items(): lb=lb*pow(iv(val(i)),p_,PP)%PP
            q.append(rr(z*iv(lb)%PP))
        print('  d',dv,'soft labels',len(r),'total / (label',sel,'* F2_1):',q,flush=True)
face('j',(0,1),{3:2,4:2},0); face('g',(0,1),{3:1,4:2,6:1},0); face('b',(0,1),{3:1,4:1,5:2},0); face('e',(0,2),{3:2,5:1,6:1},0); face('h',(0,1),{3:3,4:1},0); face('h',(0,2),{3:3,5:1},0)
