/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint

/-! # Exact evaluation at the regular cut of a finite or infinite end chart -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- The powers giving the common integer scale of the leading polynomials at the cut. -/
def endPowers (X Y D : ℕ) : List ℕ :=
  (List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k)

/-- The product of the normalization scales of the stored endpoint evaluation. -/
def endScale (P X Y M D : ℕ) : ℕ := 2 ^ P * (Y ^ D * X ^ M)

/-- The signed endpoint digits agree with the evaluations on all the indicated columns. -/
noncomputable def endDigitsTest (S : List Col) (es : List (Side × Block)) (P X Y M D N q : ℕ)
    (digit : ℕ → ℤ) : Bool :=
  withEnds P X Y es fun gs => (List.range N).all fun j =>
    let ps := ((S.getD j default).e.map fun l => dot l (endPowers X Y D))
    (gs.all fun g => !g.far || (g.V.get j).q ≤ M) &&
      digit j * endScale P X Y M D == q * (gs.map (EndVal.term X Y M 0 ps j)).sum

private theorem endValues_eq {S : List Col} {P X Y M D j : ℕ}
    {es : List (Side × Block)} {gs : List EndVal}
    (h : List.Forall₂ (EndVal.Ok P X Y) es gs) (hX : 0 < X) (hY : 0 < Y)
    (hm : ∀ g ∈ gs, g.far = true → (g.V.get j).q ≤ M)
    (hd : ∀ l ∈ (S.getD j default).e, l.length ≤ D + 1) :
    let ps := (S.getD j default).e.map fun l => dot l (endPowers X Y D)
    ((gs.map (EndVal.term X Y M 0 ps j)).sum : ℝ) =
      (endScale P X Y M D : ℝ) *
        (es.map fun e => e.1.sgn * rowE S (endMu e (X / Y)) (X / Y) j 0).sum := by
  induction h with
  | nil => simp
  | cons hg _ ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    have hg' := hg.term_eq (b := 0) hX hY (hm _ List.mem_cons_self) hd
    change _ = _ at hg'
    unfold endPowers at ih ⊢
    rw [hg', ih (fun g hg' => hm g (List.mem_cons_of_mem _ hg'))]
    push_cast [endScale]
    ring

/-- Passing the digit test identifies each signed normalized value at the cut. -/
theorem endDigits_sound {S : List Col} {es : List (Side × Block)} {P X Y M D N q : ℕ}
    {digit : ℕ → ℤ} (h : endDigitsTest S es P X Y M D N q digit = true)
    (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (hd : ∀ j : Fin N, ∀ l ∈ (S.getD j default).e, l.length ≤ D + 1) (j : Fin N) :
    (es.map fun e => e.1.sgn * rowE S (endMu e (X / Y)) (X / Y) j 0).sum =
      (digit j : ℝ) / q := by
  obtain ⟨gs, hg, h⟩ := withEnds_sound h
  have htest := List.all_eq_true.mp h j (List.mem_range.mpr j.isLt)
  obtain ⟨hm, hj⟩ := (Bool.and_eq_true _ _).mp htest
  have hm' (g : EndVal) (hmem : g ∈ gs) (hf : g.far = true) : (g.V.get j).q ≤ M := by
    have hi := List.all_eq_true.mp hm g hmem
    simpa [hf] using hi
  have hval := endValues_eq hg hX hY hm' (hd j)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx' : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hy' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hs : (endScale P X Y M D : ℝ) ≠ 0 := by
    unfold endScale
    push_cast
    positivity
  have he := congrArg (fun a : ℤ => (a : ℝ)) (beq_iff_eq.mp hj)
  simp only [Int.cast_mul, Int.cast_natCast] at he
  rw [hval] at he
  apply (eq_div_iff hq').mpr
  apply mul_left_cancel₀ hs
  linear_combination -he

end QED.FourLoop.GroupV.LegsGraded.Feed478
