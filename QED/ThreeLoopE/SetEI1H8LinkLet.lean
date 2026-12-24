/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordBivariate
public import QED.ThreeLoopE.SetEI1H8LinkWord

/-!
# The numbers of the letters of the `u` step

`letChk L V n`: the letter with the number `n.1` (a difference of two entries of `V` or a quotient
of two such differences) is the letter `n.2` of the list `L`, both given by quotients of polynomials.
`letChk_ok`: if all pairs of a tree pass, the tree satisfies `NTree.Ok`.
-/

@[expose] public section

open QED.Polylog

namespace QED.ThreeLoopE.H8

/-- All coefficients have one sign, and not all vanish. -/
def sgnd (p : BPoly) : Bool := p.isPos || (BPoly.smul [-1] p).isPos

/-- Numerator of the difference of two quotients. -/
def subN (a b : BPoly × BPoly) : BPoly :=
  BPoly.add (BPoly.mul a.1 b.2) (BPoly.smul [-1] (BPoly.mul b.1 a.2))

/-- The letter `n.1` is the entry `n.2` of `L`. -/
def letChk (L V : List (BPoly × BPoly)) (n : ℕ × ℕ) : Bool :=
  let v (i : ℕ) := V.getD i ([], [])
  let c := L.getD n.2 ([], [])
  let i := n.1 % 16
  c.2.isPos && (v i).2.isPos && Nat.blt n.2 512 && Nat.ble 1024 n.1 &&
  bif Nat.blt n.1 4096 then
    let o := (n.1 - 1024) / 16
    (v o).2.isPos &&
      BPoly.eqv (BPoly.mul (subN (v i) (v o)) c.2) (BPoly.mul c.1 (BPoly.mul (v i).2 (v o).2))
  else
    let o := n.1 / 16 % 16
    let a := (n.1 - 4096) / 256
    (v o).2.isPos && (v a).2.isPos && sgnd (subN (v i) (v a)) &&
      BPoly.eqv (BPoly.mul (BPoly.mul (subN (v i) (v o)) (v a).2) c.2)
        (BPoly.mul c.1 (BPoly.mul (subN (v i) (v a)) (v o).2))

/-- Value of a quotient. -/
noncomputable def qv (a : BPoly × BPoly) (y x : ℝ) : ℝ := a.1.ev y x / a.2.ev y x

variable {L V : List (BPoly × BPoly)} {Λ U : ℕ → ℝ} {x y : ℝ}

theorem sgnd_ne (hx : 0 < x) (hy : 0 < y) {p : BPoly} (h : sgnd p = true) : p.ev y x ≠ 0 := by
  rw [sgnd, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (BPoly.ev_pos hx hy h).ne'
  · intro e
    have h1 := BPoly.ev_pos hx hy h
    rw [BPoly.ev_smul, e, mul_zero] at h1
    exact lt_irrefl _ h1

theorem subN_ev (a b : BPoly × BPoly) : (subN a b).ev y x =
    a.1.ev y x * b.2.ev y x - b.1.ev y x * a.2.ev y x := by
  rw [subN, BPoly.ev_add, BPoly.ev_smul, BPoly.ev_mul, BPoly.ev_mul]
  simp only [IPoly.ev]
  push_cast
  ring

theorem sub_qv {a b : BPoly × BPoly} (ha : a.2.ev y x ≠ 0) (hb : b.2.ev y x ≠ 0) :
    qv a y x - qv b y x = (subN a b).ev y x / (a.2.ev y x * b.2.ev y x) := by
  rw [subN_ev, qv, qv]
  field_simp

theorem letChk_ext (hx : 0 < x) (hy : 0 < y) (hΛ : ∀ n, Λ n = qv (L.getD n ([], [])) y x)
    (hU : ∀ i, (V.getD i ([], [])).2.isPos = true → U i = qv (V.getD i ([], [])) y x) {n : ℕ × ℕ}
    (h : letChk L V n = true) : ext Λ U n.2 = ext Λ U n.1 := by
  simp only [letChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hi⟩, h5⟩, hk⟩, h⟩ := h
  have h5 : n.2 < 512 := by simpa using h5
  have hk : 1024 ≤ n.1 := Nat.le_of_ble_eq_true hk
  have hc' := (BPoly.ev_pos hx hy hc).ne'
  have hi' := (BPoly.ev_pos hx hy hi).ne'
  rw [ext, ite_eq_left h5, hΛ, qv, ext, ite_eq_right (by omega), ite_eq_right (by omega)]
  cases h4 : Nat.blt n.1 4096 with
  | true =>
    rw [h4, Bool.cond_true, Bool.and_eq_true] at h
    have h4 : n.1 < 4096 := by simpa using h4
    have ho' := (BPoly.ev_pos hx hy h.1).ne'
    have e := BPoly.ev_eqv (y := y) (x := x) h.2
    simp only [BPoly.ev_mul] at e
    rw [ite_eq_left h4, hU _ hi, hU _ h.1, sub_qv hi' ho', div_eq_div_iff hc' (mul_ne_zero hi' ho')]
    exact e.symm
  | false =>
    rw [h4, Bool.cond_false] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨ho, ha⟩, hs⟩, h⟩ := h
    have h4 : ¬ n.1 < 4096 := fun e => by
      rw [Nat.blt_eq.mpr e] at h4; exact absurd h4 (by decide)
    have ho' := (BPoly.ev_pos hx hy ho).ne'
    have ha' := (BPoly.ev_pos hx hy ha).ne'
    have hs' := sgnd_ne hx hy hs
    have e := BPoly.ev_eqv (y := y) (x := x) h
    simp only [BPoly.ev_mul] at e
    rw [ite_eq_right h4, hU _ hi, hU _ ho, hU _ ha, sub_qv hi' ho', sub_qv hi' ha',
      div_div_eq_mul_div,
      div_mul_eq_mul_div, div_div, div_eq_div_iff hc' (by positivity)]
    linear_combination (-(BPoly.ev (V.getD (n.1 % 16) ([], [])).2 y x)) * e

theorem letChk_ok (hx : 0 < x) (hy : 0 < y) (hΛ : ∀ n, Λ n = qv (L.getD n ([], [])) y x)
    (hU : ∀ i, (V.getD i ([], [])).2.isPos = true → U i = qv (V.getD i ([], [])) y x) {N : NTree}
    (h : N.toList.all (letChk L V) = true) : N.Ok Λ U := fun p hp =>
  letChk_ext hx hy hΛ hU (List.all_eq_true.1 h p hp)

end QED.ThreeLoopE.H8

end
