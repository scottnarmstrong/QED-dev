"""StartLabels.lean: labels that are products of one and two loops."""
import sys
from perm import *
from exist import wrap
X={'one':(0,3),'l':(3,0),'b':(1,2)}; Y={'o':(1,1,0,1,0),'s':(0,0,2,2,1),'u':(0,0,3,0,3)}
SX={'b':0,'l':1,'one':2}; SY={'o':0,'s':1,'u':2}
PX={'b':(1,2),'l':(3,),'one':(3,)}; PY={'o':(1,1,1),'s':(2,2,1),'u':(3,3)}
NX={'one':'the electron line','l':'the massive photon','b':'the massive photon and the electron'}
NY={'o':'two photons without mass and an electron','s':'three electrons','u':'two independent electrons'}
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussCert.Prod
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.StartTables
public import QED.FourLoop.SetThree.Num.StartTablesLow

/-!
# Labels that are products of one and two loops

`value_split`: a label of `prob` corresponds, after a change of the momenta, to a label of a sector
of `shell` whose lines split, so its value is the product of a value of `oneLoop` and a value of
`twoLoop`. Only the first factor depends on the squared photon mass. The file lists nine such
labels of the sector 0, and three masters on the mass shell.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

/-! ### All sectors together -/

/-- The sectors of `shell`, and after them the sectors of `prob`. -/
def joined : Prob := ⟨3, -1, 0, shell.secs ++ prob.secs⟩

theorem joined_sq (t : ℝ) : joined.sq t = -1 := by simp [Prob.sq, joined]

theorem length_shell : shell.secs.length = 21 := rfl

theorem joined_sec_shell {k : ℕ} (hk : k < 21) : joined.sec k = shell.sec k := by
  rw [Prob.sec, Prob.sec, joined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rwa [length_shell])]

theorem joined_sec_prob (k : ℕ) : joined.sec (k + 21) = prob.sec k := by
  rw [Prob.sec, Prob.sec, joined, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_shell]; omega), length_shell, Nat.add_sub_cancel]

theorem shell_le {k : ℕ} (hk : k < 21) : (shell.sec k).N + (shell.sec k).M ≤ 9 := by
  have h : ∀ k < 21, (shell.sec k).N + (shell.sec k).M ≤ 9 := by decide +kernel
  exact h k hk

theorem value_joined_shell {κ : ℕ} (hκ : κ / 16 ^ 9 < 21) :
    joined.value d t κ = shell.value d t κ := by
  have h := Prob.value_shift (P := joined) (P₁ := shell) (d := d) (t := t) (κ := κ) (c := 0)
    rfl rfl rfl (joined_sec_shell hκ) (shell_le hκ)
  rwa [zero_mul, add_zero] at h

theorem value_joined_prob (κ : ℕ) :
    joined.value d t (κ + 21 * 16 ^ 9) = prob.value d t κ :=
  Prob.value_shift rfl rfl rfl (joined_sec_prob _) (prob_le _)

/-! ### All labels have values -/

theorem fine_congr {P P₁ : Prob} {k k₁ : ℕ} (hL : P.L = P₁.L) (hsq : P.sq t = P₁.sq t)
    (hs : P.sec k = P₁.sec k₁) (h : P₁.Fine d t k₁) : P.Fine d t k := by
  have key (S : Sec) (L : ℕ) (hS : S = P₁.sec k₁) (hL : L = P₁.L) :
      (S.form L t).Lines S.lines (P₁.sq t) ∧ (S.form L t).Valued S.lines d (P₁.sq t) := by
    subst hS hL
    exact h
  rw [Prob.Fine, hsq]
  exact key _ _ hs hL

theorem shell_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 21) : shell.Fine d t k := by
  interval_cases k
  exacts [shellOk0.fine hd ht, shellOk1.fine hd ht, shellOk2.fine hd ht, shellOk3.fine hd ht,
    shellOk4.fine hd ht, shellOk5.fine hd ht, shellOk6.fine hd ht, shellOk7.fine hd ht,
    shellOk8.fine hd ht, shellOk9.fine hd ht, shellOk10.fine hd ht, shellOk11.fine hd ht,
    shellOk12.fine hd ht, shellOk13.fine hd ht, shellOk14.fine hd ht, shellOk15.fine hd ht,
    shellOk16.fine hd ht, shellOk17.fine hd ht, shellOk18.fine hd ht, shellOk19.fine hd ht,
    shellOk20.fine hd ht]

theorem oneLoop_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 3) : oneLoop.Fine d t k := by
  interval_cases k
  exacts [oneOk0.fine hd ht, oneOk1.fine hd ht, oneOk2.fine hd ht]

theorem twoLoop_fine (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 4) : twoLoop.Fine d t k := by
  interval_cases k
  exacts [twoOk0.fine hd ht, twoOk1.fine hd ht, twoOk2.fine hd ht, twoOk3.fine hd ht]

theorem joined_fine_shell (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 21) : joined.Fine d t k :=
  fine_congr (P₁ := shell) rfl (by rw [joined_sq, shell_sq]) (joined_sec_shell hk)
    (shell_fine hd ht hk)

theorem joined_fine_prob (hd : Irr d) (ht : 0 < t) {k : ℕ} (hk : k < 31) :
    joined.Fine d t (k + 21) :=
  fine_congr (P₁ := prob) rfl (by rw [joined_sq, prob_sq]) (joined_sec_prob k)
    ((fams k hk).fine hd ht)

/-! ### Changes of the momenta -/

/-- **A label of `prob` as a label of `shell`.** -/
theorem value_perm {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined (κ + 21 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 21 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21) :
    prob.value d t κ = shell.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_joined_prob, ← value_joined_shell (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (h2 ▸ joined_fine_prob hd ht h1) (joined_fine_shell hd ht h4)
    ((Nat.add_mul_div_right _ _ (by positivity)).trans h2) h3 hf

/-- Two labels of `shell` which correspond. -/
theorem value_perm_shell {r : Perm} {κ κ' : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined κ κ' = true)
    (hk : κ / 16 ^ 9 = r.k ∧ r.k < 21 ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21) :
    shell.value d t κ = shell.value d t κ' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [← value_joined_shell (h1 ▸ h2), ← value_joined_shell (h3 ▸ h4)]
  exact Perm.value_eq hr h0 ht.le (joined_fine_shell hd ht h2) (joined_fine_shell hd ht h4)
    h1 h3 hf

/-- The value of a label of `shell` whose lines split. -/
theorem value_shell_prod {κ κ₁ κ₂ : ℕ} (hd : Irr d) (ht : 0 < t)
    (h : prodOk shell oneLoop twoLoop κ κ₁ κ₂ = true)
    (hk : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    shell.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  Prob.value_prod h (oneLoop_fine hd ht hk.1) (twoLoop_fine hd ht hk.2)
    (by rw [oneLoop_sq, shell_sq]) (by rw [twoLoop_sq, shell_sq])

/-- **A label of `prob` as a product.** -/
theorem value_split {r : Perm} {κ κ' κ₁ κ₂ : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined (κ + 21 * 16 ^ 9) κ' = true)
    (hk : κ / 16 ^ 9 < 31 ∧ κ / 16 ^ 9 + 21 = r.k ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21)
    (h : prodOk shell oneLoop twoLoop κ' κ₁ κ₂ = true)
    (hk' : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    prob.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  (value_perm hd h0 ht hr hf hk).trans (value_shell_prod hd ht h hk')

/-- A label of `shell` as a product. -/
theorem value_split_shell {r : Perm} {κ κ' κ₁ κ₂ : ℕ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hr : r.ok joined = true) (hf : r.fits joined κ κ' = true)
    (hk : κ / 16 ^ 9 = r.k ∧ r.k < 21 ∧ κ' / 16 ^ 9 = r.k' ∧ r.k' < 21)
    (h : prodOk shell oneLoop twoLoop κ' κ₁ κ₂ = true)
    (hk' : κ₁ / 16 ^ 9 < 3 ∧ κ₂ / 16 ^ 9 < 4) :
    shell.value d t κ = oneLoop.value d t κ₁ * twoLoop.value d t κ₂ :=
  (value_perm_shell hd h0 ht hr hf hk).trans (value_shell_prod hd ht h hk')

/-! ### The labels -/

'''
o=[]
def thm(name,doc,prob,k,n,k2,m,x,y,c=1):
    kk=key(k-OFF,n) if prob=='prob' else key0(k,n)
    big=kk+(OFF*16**9 if prob=='prob' else 0)
    lem='value_split' if prob=='prob' else 'value_split_shell'
    o.append(f"/-- {doc} -/\ntheorem {name} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) : {prob}.value d t {kk} =\n    oneLoop.value d t {x} * twoLoop.value d t {y} :=\n  {lem} (r := "+wrap(perm(k,n,k2,m)).replace('\n','\n    ')+f")\n    (κ' := {key0(k2,m)}) hd h0 ht (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel)")
for x in ('one','l','b'):
    for y in 'osu':
        n=(X[x][0],Y[y][0],Y[y][1],X[x][1],0)+Y[y][2:]+(0,)
        thm(f"value_{x}_{y}",f"Label `{list(n)}` of the sector 0: {NX[x]}, and {NY[y]}.",'prob',OFF,n,12+3*SX[x]+SY[y],PX[x]+PY[y],key0(SX[x],PX[x]),key0(SY[y],PY[y]))
for c,k2,I in ((1,20,18),(4,19,15),(5,18,16)):
    N=len(JO[c]); y={20:2,19:1,18:0}[k2]
    thm(f'value_I{I}',f'The master `I{I}` is a tadpole times a two-loop integral.','shell',c,(1,)*N,k2,(1,)*N,key0(2,(1,)),key0(y,(1,)*(N-1)))
(paths.OUT/'StartLabels.lean').write_text(HEAD+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n\nend\n')
