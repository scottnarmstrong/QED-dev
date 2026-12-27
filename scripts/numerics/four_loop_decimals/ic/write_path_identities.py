"""Writes NumPathFirst, NumPathStart, NumPathCoef, NumPathSecond (.lean).  Usage: write_path_identities.py OUTDIR."""
import sys,textwrap,tempfile
out=sys.argv[1]; sys.argv=[sys.argv[0],tempfile.mkdtemp(dir='.')]   # the import below writes NumPathData.lean again, to a spare folder
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from write_path_data import *
def wr(s,ind,ind2=None):
    ind2=ind+2 if ind2 is None else ind2
    return '\n'.join(textwrap.wrap(s,98,initial_indent=' '*ind,subsequent_indent=' '*ind2,break_long_words=False,break_on_hyphens=False)).replace('~',' ')
def dt(e): return tx(sp.factor(e))
def file(mod,imports,doc,body):
    t=HEAD+imports+f'''
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
{doc}
-/

public section

open Real QED.Polylog QED.TwoLoop.UnitVPLink QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Path

'''+body+'\nend QED.FourLoop.DressedLoop.Num.Path\n\nend\n'
    open(f'{out}/{mod}.lean','w').write(t); print(mod,t.count('\n'),'long',[i+1 for i,l in enumerate(t.split('\n')) if len(l)>100])
AT='''/-- The point `x` of the interval, the momentum `k` and the value `d` of a denominator. -/
structure At (den : List ℤ) (x k d : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1
  arg : k = x ^ 2 / (1 - x)
  den : ev den x = d

namespace At
variable {den : List ℤ} {x k d : ℝ}

theorem ne (h : At den x k d) : x ≠ 0 ∧ 1 - x ≠ 0 ∧ x - 1 ≠ 0 ∧ 2 - x ≠ 0 ∧ x - 2 ≠ 0 ∧
    x ^ 2 - 16 * x + 16 ≠ 0 := by
  have h0 := h.pos
  have h1 := h.lt
  exact ⟨h0.ne', by linarith, by linarith, by linarith, by linarith, by nlinarith⟩

theorem four (h : At den x k d) : k + 4 = (2 - x) ^ 2 / (1 - x) := by
  have := h.ne.2.1
  rw [h.arg]; field_simp; ring

theorem sixteen (h : At den x k d) : k + 16 = (x ^ 2 - 16 * x + 16) / (1 - x) := by
  have := h.ne.2.1
  rw [h.arg]; field_simp; ring

theorem split (h : At den x k d) : ∃ s, s = x ^ 2 - 16 * x + 16 ∧ s ≠ 0 ∧ x ≠ 0 ∧ 1 - x ≠ 0 ∧
    x - 1 ≠ 0 ∧ 2 - x ≠ 0 ∧ x - 2 ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.ne
  exact ⟨_, rfl, h5, h0, h1, h2, h3, h4⟩

end At

'''
def denlem(nm,fac): return f'theorem {nm}_eq (x : ℝ) : ev {nm} x =\n    {dt(fac)} := by\n  simp only [{nm}, ev_cons, ev_nil]\n  push_cast\n  ring\n\n'
def sm(t):
    a=[n for n,k in (('h.four','(k + 4)'),('h.sixteen, ← hs','(k + 16)')) if k in t]
    return f'  simp only [{", ".join(a)}]\n' if a else ''
def lems(S,den,fac):
    o=''
    for l,_ in S:
        for nm,L,Rr in l:
            Rr=re.sub(r' / d \* 1(?= \+|$)',' / d',Rr); Rr=Rr
            o+=wr(f'theorem {nm} {{x k d : ℝ}} (h : At~{den} x k d) : {L} = {Rr} := by',0,4)+f'''
  obtain ⟨s, hs, h5, h0, h1, h2, h3, h4⟩ := h.split
  have hd := h.den
  rw [{den}_eq{'' if den=='startDen' else ', ← hs'}] at hd
{sm(L+Rr)}  rw [{"h.arg, " if "k" in re.sub("[(]k [+] (4|16)[)]","",L+Rr) else ""}← hd]
  field_simp
  subst hs
  ring

'''
    return o
def rowthm(tag,S,den,num,vals,hdr,LH):
    o=''
    for i,(l,comb) in enumerate(S):
        M={'first':N0,'second':N1,'start':U0}[tag][i]
        while M and not M[-1]: M=M[:-1]
        o+=wr(f'theorem {tag}_row_{i} {{x k d : ℝ}} (h : At~{den} x k d) {hdr}: {LH(i)} = dot ({num}.getD {i} []) ({vals}) x / ev {den} x := by',0,4)+'\n'
        o+='  rw [h.den,\n'+wr(f'show {num}.getD {i} [] = '+lsts(N0[i] if tag=="first" else N1[i] if tag=="second" else U0[i])+' from rfl]',4,4)+'\n'
        o+=f'  simp only [{({0:'polRow',1:'polPi'} if tag=='start' else {15:'polRow',16:'polPi'}).get(i,'sysRow') if tag!='first' else 'sysRow'}{'' if tag=='start' or (tag=='second' and i>=15) else ', Matrix.cons_val'}, {vals.split()[0]}, dot, ev_cons, ev_nil]\n  push_cast\n'+wr('linear_combination '+' + '.join(comb),2,4)+'\n\n'
    return o
KP='(x * (2 - x) / (1 - x) ^ 2)'
def LH0(i):
    f=Fn[i]; S_=f'sysRow k y {i} * {KP}'
    if f=='e': return f'{S_} * (1 / k) + (y 1 - log 2) * (-({KP} / k ^ 2))'
    return f'{S_} * (1 / k) + y {i} * (-({KP} / k ^ 2))' if G0[f] else S_
def LH2(i):
    f=FF[i]
    if f=='V': return '(1 - x) * polRow k y'
    if f=='W': return '(1 - x) * polPi k y'
    S_=f'sysRow k y {i} * {KP}'
    if f=='n2': return f'{S_} - 2 * (sysRow k y 1 * {KP})'
    if f=='f': return f'(-1) * y 9 + (1 - x) * ({S_}) + sysRow k y 8 * {KP}'
    if f=='q0': return f'{S_} * (1 / (1 - x)) + y 12 * (1 / (1 - x) ^ 2)'
    return f'(-1) * y {i} + (1 - x) * ({S_})' if f in('n1','nl','v0','b0','s') else S_
imp='public import QED.FourLoop.SetOneC.NumPathData'
file('NumPathFirst',imp,'# Group I(c), decimals: the coefficients of the first form\n\nOne identity between rational functions of `x` for each function in each equation, and the\nequations themselves as identities in the values of the functions. The text is written by a script.',
  AT+denlem('firstDen',d0)+lems(S0,'firstDen',d0)+rowthm('first',S0,'firstDen','firstNum','firstVals k y','(y : Fin~15~→~ℝ) ',LH0))
file('NumPathStart','public import QED.FourLoop.SetOneC.NumPathFirst','# Group I(c), decimals: the two integrands in the functions of the first form\n\nThe text is written by a script.',
  denlem('startDen',e0)+lems(SU,'startDen',e0)+rowthm('start',SU,'startDen','startNum','firstVals k y','(y : Fin~15~→~ℝ) ',lambda i:['polRow','polPi'][i]+' k y * (1 - x)'))
def second(mod,imports,what,L): file(mod,imports,'# Group I(c), decimals: '+what+'\n\nThe text is written by a script.',L)
second('NumPathCoef','public import QED.FourLoop.SetOneC.NumPathFirst','the coefficients of the second form',denlem('secondDen',d1)+lems(S2,'secondDen',d1))
second('NumPathSecond','public import QED.FourLoop.SetOneC.NumPathCoef','the equations of the second form',rowthm('second',S2,'secondDen','secondNum','secondVals x y v w','(y : Fin~15~→~ℝ) (v w : ℝ) ',LH2))
