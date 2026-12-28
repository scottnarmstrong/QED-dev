/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Number

/-!
# Relations between labels that hold only at the mass `1`

A combination `b` of labels can vanish at `x = 1` by a change of the loop momenta that is possible
only there. The labels need not belong to the functions of the system. One certificate expresses
`b` by the functions, and a second one, without functions, says that `b` vanishes.

* `tendsto_zero_of_cert`: the second certificate gives the field `small` of `Rel.Passed`;
* `relAt`, `relAt_passed`: the relation between the values of the functions at `d = 4` and `x = 1`,
  if the coefficients of the first certificate are finite at `d = 4`;
* `relAt_eq_zero`: the relation in plain form, when only the values at `d = 4` are used.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.LoopB.Families (OpOne)
open QED.FourLoop.SetThree.Num (toFour)

variable {N : ℕ}

/-- A certificate without functions: the combination `b` vanishes at `x = 1` for `d → 4`. -/
theorem tendsto_zero_of_cert {C : Cert 0} {S : Fin 0 → Side} {b : Side} {κ : ℕ}
    (h : C.Ok S b κ) (hA : C.tab.All (OpOne C.P))
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0) :
    Tendsto (fun d : ℝ => (d - 4) ^ 0 *
      ((sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re / (d - 4) ^ κ)) toFour (𝓝 0) := by
  refine (h.tendsto_one hA h0 fun _ => 0).congr fun d => ?_
  rw [dotProduct_of_isEmpty, sub_zero, pow_zero, one_mul]

/-- The relation at `x = 1` between the values at `d = 4`: the combination `b` of labels, the
certificate `C` that expresses it by the functions, and the row `τ` of its coefficients. -/
def relAt (C : Cert N) (b : Side) (τ : Fin N → ℝ) : Rel N where
  C := C
  b := b
  κ := 0
  z := 0
  P := 0
  τ _ := τ
  n := 0

/-- **The checks of a relation from two certificates.** The first one expresses `b` by the
functions and has the limit `τ` of its coefficients, the second one says that `b` vanishes. No order
in `d - 4` above the lowest one is needed. -/
theorem relAt_passed {C : Cert N} {b : Side} {τ : Fin N → ℝ} {D : Red N} {o : Fin N → ℕ} {K : ℕ}
    (h : C.Ok D.S b 0) (hA : C.tab.All (OpOne C.P))
    (h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0)
    (hτ : ∀ i, Tendsto (fun d => C.coeff D.k 0 d 1 i) toFour (𝓝 (τ i)))
    (hb : Tendsto (fun d : ℝ => (d - 4) ^ 0 *
      ((sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re / (d - 4) ^ 0)) toFour (𝓝 0)) :
    (relAt C b τ).Passed D o K where
  ok := h
  tab := hA
  lead := h0
  small := hb
  pole := Nat.zero_le _
  le := le_rfl
  row i n hn := by
    obtain rfl := Nat.le_zero.1 hn
    refine (hτ i).congr fun d => ?_
    simp [relAt, expRem]
  closed _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- The relation in plain form, for the functions at `d = 4`. -/
theorem relAt_eq_zero {C : Cert N} {b : Side} {τ : Fin N → ℝ} {D : Red N} {K : ℕ}
    {g : ℕ → ℝ → Fin N → ℝ} (h : (relAt C b τ).Passed D (fun _ => 0) K)
    (hg : Expansion (fam D.S D.k) K g) : ∑ i, τ i * g 0 1 i = 0 := by
  have h1 := h.eq_zero hg
  rw [dotProduct, Fintype.sum_sigma] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Fin.sum_univ_one fun y : Fin (0 + 1) =>
    (relAt C b τ).row (fun _ => 0) ⟨i, y⟩ * coefs (fun _ => 0) g 1 ⟨i, y⟩).symm
  simp [Rel.row, ordRow, relAt, coefs]

end QED.FourLoop.LoopB.Passage
