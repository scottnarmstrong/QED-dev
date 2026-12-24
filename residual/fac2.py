from fac import *
import fac
from res2 import SC1S
_o=fac.labs
def labs(nm):
    if nm=='1a_t': T=mg('1a','F1aV0t',SC1t_)
    elif nm=='1a_S': T=mg('1a','F1aS0',SC1S)
    else: return _o(nm)
    return [(l,int(f.subs(dS,4)) if hasattr(f,'subs') else int(f)) for l,f in T.items()]
from two_k import SC1t as SC1t_
fac.labs=labs
if __name__=='__main__':
    test('j','D',(2,5),['1a_all','1a_t'],(2,5),(1,2),inner=True)
    test('j','D',(2,5),['1a_all','1a_S'],(2,5),(1,2),inner=True)
    test('j','D',(2,5),['1a_all','1a_t','1a_S'],(2,5),(1,2),inner=True)
    # same for the two-loop rainbow soft face, from the exact density
    from two_k import load,lead
    b=load('2b','F2bV0p',SC2b); q=lead(b.N,[{0:-2,2:-1}]); q4={}
    for e,c in q.items(): q4[e[1:]]=q4.get(e[1:],0)+c*4**e[0]
    print('f2b D lead numerator at d=4:',{k:int(v) for k,v in q4.items() if v},'U^-',b.mm+2)
    q=lead(b.N,[{1:1,3:1}]); q4={}
    for e,c in q.items(): q4[e[1:]]=q4.get(e[1:],0)+c*4**e[0]
    import sympy as sp
    s=sp.symbols('d a0:5'); print('f2b A lead:',sp.factor(sum(int(v)*sp.prod([x**k for x,k in zip(s[1:],e)]) for e,v in q4.items())))
