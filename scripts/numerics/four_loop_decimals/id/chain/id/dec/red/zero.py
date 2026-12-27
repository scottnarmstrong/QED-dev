"""Writes Num/RedZero.lean from the tables of the words and the template zero.tmpl."""
import re
from partgen import *
sh=lambda f:open('@W@/repo/QED/FourLoop/SetOneD/Num/'+f).read()+'\n\n'
def defs(t): return {m.group(1):m.group(2).replace('\n',' ') for m in re.finditer(r'def (\w+)\s*:\s*List[^:=]*:=\s*(.*?)(?=\n\n)',t,re.S)}
Mw=defs(sh('StartMastersWord.lean')+sh('StartMastersWordA.lean')); mD=eval(defs(sh('StartMastersRows.lean'))['masterDen'])
mk=[int(x) for x in re.search(r'def masterKey \(a : ℕ\) : ℕ := \[(.*?)\]',sh('StartMastersExist.lean'),re.S).group(1).split(',')]
wd=eval(Mw['wordDen']); wr=eval(re.sub(r'wC(\d+)',r'"wC\1"',Mw['wordRow'])); wt=[eval(Mw[f'wordTab{v}'])[1] for v in range(3)]
def cv(C,n):
    return sum((one*(c*(-1)**i*2**(n-i))*t**i*s**j for j,r in enumerate(C) for i,c in enumerate(r)),0*one)
def dg(C): return max(len(r) for r in C)-1
def reduced(v):
    N=cv([wt[v]],dg([wt[v]])); Dn=cv([mD[0]],dg([mD[0]]))*cv([mD[1]],dg([mD[1]])); e=dg([mD[0]])+dg([mD[1]])-dg([wt[v]]); assert e<=0; Dn=Dn*2**-e
    g=N.gcd(Dn); a,_=divmod(N,g); b,_=divmod(Dn,g); return a,fz(b)
if __name__=='__main__':
    c,x=fz(cv(wd,17)); sf=(48*32*c,[x[0],x[1]+4]+x[2:]); FT=[reduced(v) for v in range(3)]
    its=[(1,sf,one,cv([[]]*v+eval(Mw[C]),22),0,[(mk[a],one)]) for a,v,C in wr]
    idx=[mk[0],OFF+mk[4],OFF+mk[5]]; its+=[(-1,(48*b[0],b[1]),a,one,0,[(idx[v],one)]) for v,(a,b) in enumerate(FT)]
    q,W,D,ks,bad=row(0,its); print(q,'W',W,'D',D,'bad',bad,len(ks))
    from textwrap import wrap as tw
    pol_=lambda p:'['+', '.join(f'({a}, {b}, {int(c)})' for (a,b),c in sorted(p.to_dict().items()))+']'; li=lambda l:'['+', '.join(map(str,l))+']'; fc=lambda q:f'({q[0]}, {li(strip(q[1]))})'
    t=open('zero.tmpl').read()
    for k,z in dict(WD=fc((c,x)),FT='['+', '.join(f'({pol_(a)}, {fc(b)})' for a,b in FT)+']',Q=fc(q),TREE=tree(ks),W=str(W),D=str(D)).items(): t=t.replace('@'+k+'@',z)
    t=re.sub(r'^(def (?:firstTab|zeroDen|zeroTree) .*)$',lambda m:'\n'.join(tw(m[1],98,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False)),t,flags=re.M)
    open('@W@/repo/QED/FourLoop/SetOneD/Num/RedZero.lean','w').write(t)
