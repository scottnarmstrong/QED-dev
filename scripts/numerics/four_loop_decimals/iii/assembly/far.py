"""FarSectors.lean, FarTables.lean and FarLabels.lean: the integrals for a large photon mass."""
import sys; sys.dont_write_bytecode=True
from place import *
sys.path.insert(1,str(pathlib.Path(__file__).resolve().parents[1]/'start'))
from exist import data,li,wrap,sectors,dot
import itertools
PR=sectors()
vec=lambda x:(x[0],x[1],list(x[2]))
e=lambda *u:(1,0,list(u)); g=lambda *u:(0,1,list(u))
def sub(k,ls): return [vec(PR[k][2][i]) for i in ls]
FAR=[[e(1,0,0,0),g(0,1,0,0),e(0,0,1,0)],[e(1,0,0,0),e(0,1,0,0),e(0,0,1,0)],
 [e(1,0,0,0),g(0,1,0,0),e(0,0,1,0),e(0,1,1,0)],
 sub(1,(0,1,2,4,6)),sub(0,(0,1,2,4,6)),sub(6,(0,1,4,5,7)),sub(0,(0,1,2,3,4,6)),sub(26,(1,2,3,5)),sub(26,(1,3,4,5,6)),sub(25,(0,3,4,6)),sub(25,(1,2,3,5))]
SECS=[(len(v),0,[(a,b,u,u) for a,b,u in v]) for v in FAR]
import perm as PM
from perm import key0
OFF=len(SECS); PM.JO=[[(a,b,tuple(u)) for a,b,u,_ in S[2]] for S in SECS]+[[(x[0],x[1],tuple(x[2])) for x in S[2]] for S in PR]
def key(k,n): n=tuple(n)+(0,)*(9-len(n)); return k*16**9+sum((x+6)*16**i for i,x in enumerate(n))
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
v=lambda x:f'⟨{x[0]}, {x[1]}, {li(x[2])}, {li(x[3])}⟩'
NS='open QED.DimReg.GaussCert\n%s\nnamespace QED.FourLoop.SetThree.Num\n\n'
END='\n\nend QED.FourLoop.SetThree.Num\n\nend\n'
DOC=['one line of an electron, the massive photon and an electron, each with its own momentum','three electrons, each with its own momentum','an electron, and the vacuum integral of the massive photon and two electrons','the lines of `b16`, `b23`, `b25`','the lines of `b19`, `b24`','the lines of `b18`, `b27`','the lines of `b41`','the lines of `S212`','the lines of `M8`','the lines of `Bt`','an electron, and two photons without mass and an electron']
def sectors_file():
    s=',\n'.join(f'  -- {k}: {DOC[k]}\n'+wrap(f'⟨{N}, {M}, '+li(map(v,vs))+'⟩') for k,(N,M,vs) in enumerate(SECS))
    open(OUT+'FarSectors.lean','w').write(H+'''public import QED.FourLoop.SetThree.Num.Sectors

/-!
# Sectors for a large photon mass

The masters in the start row for a large squared photon mass `T` are labels without numerators. Each
sector of `far` contains exactly the lines of some of them, so that the powers of all lines are
positive. The sectors 0, 1 and 2 are for the relation between the vacuum integrals, and
the sectors 1 and 10 do not contain the massive photon.
-/

@[expose] public section

'''+NS%''+'/-- **The sectors for a large photon mass.** -/\ndef far : Prob := ⟨3, -1, 0, [\n'+s+']⟩\n\ntheorem far_sq (t : ℝ) : far.sq t = -1 := by simp [Prob.sq, far]'+END)
def tables_file():
    o=[]
    for k,X in enumerate(SECS):
        U,Ph,UU,st,w,D,A=data(X)
        o.append(f'/-- The polynomials of the sector {k} of `far`. -/\n'+wrap(f'def farTab{k} : Tab := ⟨'+li(f'({li(e)}, {U[e]})' for e in sorted(U))+', '+li(f'({li(e)}, {a}, {b})' for e,(a,b) in Ph.items())+'⟩'))
        o.append(f'/-- The rows of the sector {k} of `far`. -/\n'+wrap(f'def farRows{k} : List (List ℤ) := {li(map(li,UU))}'))
        o.append(f'theorem farOk{k} : CheckedOn far {k} farTab{k} farRows{k} :=\n  '+wrap(f'⟨{li(w[:-1])}, {w[-1]}, '+li(f'({li(q)}, {li(map(li,Z))})' for q,Z in st)+f', {D}, {li(map(li,A))}, '+', '.join(['by~decide~+kernel']*4)+'⟩').replace('\n','\n  ').replace('~',' '))
    open(OUT+'FarTables.lean','w').write(H+'''public import QED.FourLoop.SetThree.Num.FarSectors
public import QED.FourLoop.SetThree.Num.StartChecked

/-!
# The sectors for a large photon mass: every label has a value

For each sector the file contains the two polynomials of the lines, the rows of the cone of their
exponents, a direction in which the integrals converge, and a certificate that the rows are
complete.
-/

@[expose] public section

'''+NS%''+'\n\n'.join(o)+END)
# labels of prob: name, sector, powers, far sector, far powers, raisings
PL=[('b16',1,(1,1,1,0,2,0,2),3,(1,1,1,2,2),0),('b25',1,(1,2,1,0,2,0,2),3,(1,2,1,2,2),1),('b23',1,(1,1,1,0,2,0,3),3,(1,1,1,2,3),1),
 ('b24',0,(1,1,1,0,3,0,2),4,(1,1,1,3,2),1),('b19',0,(2,1,1,0,1,0,2),4,(2,1,1,1,2),0),('b27',6,(2,1,0,0,1,1,0,3),5,(2,1,1,1,3),1),
 ('b18',6,(2,1,0,0,1,1,0,2),5,(2,1,1,1,2),0),('b41',0,(1,1,1,1,1,0,3),6,(1,1,1,1,1,3),1),('S212',26,(0,2,1,3,0,2,0),7,(2,1,3,2),1),
 ('M8',26,(0,1,0,3,1,2,1),8,(1,3,1,2,1),1),('Bt',25,(1,0,0,2,3,0,3),9,(1,2,3,3),2),('V',26,(0,2,0,3,0,2,1),2,(3,2,2,1),None),
 ('lu',25,(3,0,0,0,3,0,3),0,(3,3,3),2),('oneu',25,(0,0,0,3,3,0,3),1,(3,3,3),None),('oneo',25,(0,1,1,3,0,1,0),10,(1,1,3,1),None)]
import textwrap
def permt(r): return '\n    '.join(textwrap.wrap('  '+r,78,initial_indent='',break_long_words=False,break_on_hyphens=False)).strip()
def labels():
    o=[]
    for m,k,n,k2,n2,r in PL:
        n9=tuple(n)+(0,)*(9-len(n)); kk=key(k,n); k0=key0(k2,n2)
        o.append(f'''/-- Label `{li(n9)}` of the sector {k} of `prob`. -/
theorem value_far_{m} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    prob.value d t {kk} = far.value d t {k0} :=
  value_far (r := {permt(PM.perm(k+OFF,n9,k2,n2))})
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)''')
        if r is not None: o.append(f'''theorem tame_{m} : Tame fun d t => prob.value d t {kk} :=
  (farOk{k2}.famsOn.tame (r := {r}) (κ := {k0}) (by decide +kernel)).congr
    fun _ _ hd h0 ht => value_far_{m} hd h0 ht''')
    return o
KEY=open(W+'System/Key.lean').read()
for m,k,n,*_ in PL: assert str(key(k,n)) in KEY,m
if __name__=='__main__':
    sectors_file(); tables_file()
    head=r'''public import QED.DimReg.GaussCert.Decay
public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.Prod
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.FarTables

/-!
# The masters for a large photon mass

`value_far`: a label of `prob` without numerators is a label of a sector of `far` that contains only
its lines. Then the check of decay applies: the values of the masters in the start row for `T → ∞`
are positive, decrease in `T` and tend to zero, uniformly for `d` close to `4` (`Tame`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-- The sectors of `far`, and after them the sectors of `prob`. -/
def farJoined : Prob := ⟨3, -1, 0, far.secs ++ prob.secs⟩

theorem farJoined_sq (t : ℝ) : farJoined.sq t = -1 := by simp [Prob.sq, farJoined]

theorem length_far : far.secs.length = 11 := rfl

theorem farJoined_sec_far {k : ℕ} (hk : k < 11) : farJoined.sec k = far.sec k := by
  rw [Prob.sec, Prob.sec, farJoined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rwa [length_far])]

theorem farJoined_sec_prob (k : ℕ) : farJoined.sec (k + 11) = prob.sec k := by
  rw [Prob.sec, Prob.sec, farJoined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_far]; omega), length_far, Nat.add_sub_cancel]

theorem far_le (k : ℕ) : (far.sec k).N + (far.sec k).M ≤ 9 := by
  by_cases hk : k < 11
  · have h : ∀ k < 11, (far.sec k).N + (far.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_far]; omega)]
    simp

theorem value_farJoined_far {κ : ℕ} (hκ : κ / 16 ^ 9 < 11) :
    farJoined.value d t κ = far.value d t κ := by
  have h := Prob.value_shift (P := farJoined) (P₁ := far) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (farJoined_sec_far hκ) (far_le _)
  rwa [zero_mul, add_zero] at h

theorem value_farJoined_prob (κ : ℕ) :
    farJoined.value d t (κ + 11 * 16 ^ 9) = prob.value d t κ :=
  Prob.value_shift rfl rfl rfl (farJoined_sec_prob _) (prob_le _)

theorem far_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 11) : far.Fine d t k := by
  interval_cases k
  exacts [farOk0.fine hd ht, farOk1.fine hd ht, farOk2.fine hd ht, farOk3.fine hd ht,
    farOk4.fine hd ht, farOk5.fine hd ht, farOk6.fine hd ht, farOk7.fine hd ht,
    farOk8.fine hd ht, farOk9.fine hd ht, farOk10.fine hd ht]

theorem far_good (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : far.Good d t where
  pos := h0
  irr := hd
  nonneg := ht.le
  le := far_le
  fine _ hk := far_fine hd ht hk

theorem sec_fine_congr {P P₁ : Prob} {k k₁ : ℕ} (hL : P.L = P₁.L) (hsq : P.sq t = P₁.sq t)
    (hs : P.sec k = P₁.sec k₁) (h : P₁.Fine d t k₁) : P.Fine d t k := by
  have key (S : Sec) (L : ℕ) (hS : S = P₁.sec k₁) (hL : L = P₁.L) :
      (S.form L t).Lines S.lines (P₁.sq t) ∧ (S.form L t).Valued S.lines d (P₁.sq t) := by
    subst hS hL
    exact h
  rw [Prob.Fine, hsq]
  exact key _ _ hs hL

theorem farJoined_fine_far (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 11) :
    farJoined.Fine d t k :=
  sec_fine_congr (P₁ := far) rfl (by rw [farJoined_sq, far_sq]) (farJoined_sec_far hk)
    (far_fine hd ht hk)

theorem farJoined_fine_prob (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 31) :
    farJoined.Fine d t (k + 11) :=
  sec_fine_congr (P₁ := prob) rfl (by rw [farJoined_sq, prob_sq]) (farJoined_sec_prob k)
    ((fams k hk).fine hd ht)

/-- **A label of `prob` as a label of `far`.** -/
theorem value_far {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok farJoined = true) (hf : r.fits farJoined (κ + 11 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 11 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 11) :
    prob.value d t κ = far.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_farJoined_prob, ← value_farJoined_far (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (h2 ▸ farJoined_fine_prob hd ht h1) (farJoined_fine_far hd ht h4)
    ((Nat.add_mul_div_right _ _ (by positivity)).trans h2) h3 hf

/-! ### The labels -/

'''
    open(OUT+'FarLabels.lean','w').write(H+head+'\n\n'.join(labels())+END)
