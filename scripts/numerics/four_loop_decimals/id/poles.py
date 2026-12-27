"""Writes QED/FourLoop/SetOneD/Num/Rel/Poles.lean: the orders of the poles of the 38 labels. The head
of the file is the text template poles_head.lean.txt."""
import re,textwrap,pathlib
from paths import OUT
out=OUT+'Num/Rel/Poles.lean'
import pole_rows as R, pole_orders as O
def wrap(t,ind='  '): return '\n'.join(textwrap.wrap(t,98,initial_indent=ind,subsequent_indent=ind,break_long_words=False))
def famArgs(k):
    i=R.src.index('Prob.famsOn_of_ok (τ := tab%d)'%k) if 'famsOn_of_ok' in R.src else R.src.index('Prob.fams_of_ok (τ := tab%d)'%k)
    j=R.src.index('(by decide',i); return R.src[i:j].replace('fams_of_ok','famsOn_of_ok').rstrip()
H=(pathlib.Path(__file__).parent/'poles_head.lean.txt').read_text(encoding='utf-8'); o=[H]
E=lambda k:'((tab%d.polyU ++ tab%d.polyΦ).map Prod.fst)'%(k,k)
for k in (2,7):
    o.append('/-- The sector %d at external square `0`. -/\ntheorem famsRest%d : probRest.FamsOn %d %s rows%d :=\n  %s\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    fun _ _ => (probRest_sq).ge\n'%(k,k,k,E(k),k,famArgs(k)))
for a,key in enumerate(O.keys):
    q,den,num=O.decode(key); p,T,v0,D=R.table(q,den); rest=a>=36; assert p==(O.sc[a] if a<36 else 3)
    F='famsRest%d'%q if rest else 'famsOn%d'%q; same='same_rest' if rest else 'same_sectors'; sq='fun _ _ => probRest_sq' if rest else 'fun _ _ => prob_sq'
    if p==0:
        assert len(T)==1
        o.append('theorem order%d : HasOrder %d false 0 :=\n  hasOrder_zero %s (by decide +kernel) (by decide +kernel)\n'%(a,key,F))
    else:
        ent=', '.join('(['+', '.join(map(str,v))+'], %d, %d)'%T[v] for v in T)
        o.append('/-- The orders for the point %d. -/\ndef poles%d : List (List ℤ × ℕ × ℕ) := [\n%s]\n'%(a,a,wrap(ent)))
        o.append('theorem order%d : HasOrder %d %s %d :=\n  hasOrder %s (%s) %s (T := poles%d) (by decide +kernel)\n    (by decide +kernel)\n'%(a,key,str(rest).lower(),p,same,sq,F,a))
o.append('end QED.FourLoop.QuenchedLoop.Num.Rel\n'); open(out,'w').write('\n'.join(o))
