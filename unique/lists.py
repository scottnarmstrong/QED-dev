# regenerates the per-graph ray lists of UNIQUE.md section 9 in place; h stored as a number per ray
import re
from ana import *
P='../../UNIQUE.md'; t=open(P).read(); out=''
for x in PH:
    n,L,U,F,_=fam(x); Ul=list(U);Fl=list(F); rd=lambda k:[tuple(map(int,l.split())) for l in open(f'{x}_{k}.rays') if l.strip()]
    H=lambda R:sorted(((v,mn(Ul,v)) for v in R if mn(Fl,v)>=mn(Ul,v)),reverse=True)
    u=H(rd('unc')); c=[q for q in H(rd('cut')) if q not in u]
    assert all(sum(v)==1 and min(v)==0 for v,h in u+c if h==0)
    for k,h in((2,None),):  # cross-check with independent formula for h: r>=0 / r<=0 via all monomials
        assert all(h_==min(sum(a*b for a,b in zip(e,v)) for e in U) for v,h_ in u+c)
    un=lambda R:' '.join(map(str,sorted(v.index(1)+1 for v,h in R if h==0))) or 'none'; ot=lambda R:' '.join(f"({','.join(map(str,v))})[{h}]" for v,h in R if h) or 'none'
    nm=('f3' if len(x)==1 else 'f')+x
    out+=f"**{nm}.** Unit vectors, S: positions {un(u)}; added by the cut: {un(c)}.\n- S, h != 0: {ot(u)}\n- added by the cut, h != 0: {ot(c)}\n\n"
i=t.index('**f2a.** Unit'); j=t.index('**Completeness.**'); open(P,'w').write(t[:i]+out+t[j:])
