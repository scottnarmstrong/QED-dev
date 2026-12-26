/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKSecond.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKSecond
public import QED.FourLoop.SetOne.CubicLowFirst
public import QED.FourLoop.SetOne.CubicLowPin

/-!
# The second Ward contraction for every positive auxiliary mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex MeasureTheory Set
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM
open QED.TwoLoop.Enumeration
section Values

variable {R : Params} {p p' : Fin 4 → ℝ} {t x : ℝ}
  (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
  (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
  (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1)
include hm hγ hγΛ hp hp' hq ht hx

/-- **A class with the Ward identities at both ends**: `K_i = -kCst (Z_i - Q(i, 0, 3))`. -/
theorem kkLimX_kkH_ext_ZPos {i : Fin 12} (hW : kWardD i = 4) (hs : kSgnW i * kSgnO i = -1)
    (μ a b : Fin 4) :
    kkLimX (kkH i R p p' t μ a b) x =
      -kCst R * (kkZ i R p p' t μ a b x - kkQ i R p p' t 0 3 μ a b x) := by
  rw [kkLimX_kkH_extPos (w := fun _ => 1) hm hγ hγΛ hp hp' hq ht (integrableOn_const (by simp)) hx
    hW μ a b, kkQ, qι_zero_three, erase_erase_comm 0 3, kkZ]
  have e : (((kSgnW i : ℤ) : ℝ) : ℂ) * (((kSgnO i : ℤ) : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul, ← Int.cast_mul, hs]
    simp
  rw [e]
  ring

/-- **The ten survivors of the first step in doubly pinched values and end terms.** -/
theorem kkSurv_eqPos (μ a b : Fin 4) :
    kkSurv R p p' t μ a b x =
      kkQ 1 R p p' t 0 3 μ a b x - kkQ 1 R p p' t 0 2 μ a b x - kkQ 2 R p p' t 0 3 μ a b x -
        kkQ 3 R p p' t 3 0 μ a b x + kkQ 4 R p p' t 1 3 μ a b x - kkQ 4 R p p' t 0 3 μ a b x +
        kkQ 5 R p p' t 1 0 μ a b x - kkQ 7 R p p' t 2 1 μ a b x + kkQ 7 R p p' t 2 0 μ a b x +
        kkQ 8 R p p' t 2 3 μ a b x - kkQ 9 R p p' t 3 0 μ a b x + kkQ 9 R p p' t 2 0 μ a b x +
        kkEndSum R p p' t μ a b x := by
  have hw : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo 0 1) := integrableOn_const (by simp)
  have i₁ := kkPin_eq_intPos hm hγ hγΛ hp hp' hq ht hw hx (i := 1) (d := 0) 2 rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have i₇ := kkPin_eq_intPos hm hγ hγΛ hp hp' hq ht hw hx (i := 7) (d := 2) 0 rfl (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have o₂ := kkPin_eq_outPos hm hγ hγΛ hp hp' hq ht hw hx (i := 2) (d := 0) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have o₄₁ := kkPin_eq_outPos hm hγ hγΛ hp hp' hq ht hw hx (i := 4) (d := 1) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have o₄₀ := kkPin_eq_outPos hm hγ hγΛ hp hp' hq ht hw hx (i := 4) (d := 0) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have o₈ := kkPin_eq_outPos hm hγ hγΛ hp hp' hq ht hw hx (i := 8) (d := 2) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have n₃ := kkPin_eq_inPos hm hγ hγΛ hp hp' hq ht hw hx (i := 3) (d := 3) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have n₅ := kkPin_eq_inPos hm hγ hγΛ hp hp' hq ht hw hx (i := 5) (d := 1) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have n₉₃ := kkPin_eq_inPos hm hγ hγΛ hp hp' hq ht hw hx (i := 9) (d := 3) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  have n₉₂ := kkPin_eq_inPos hm hγ hγΛ hp hp' hq ht hw hx (i := 9) (d := 2) rfl (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) μ a b
  rw [kkSurv, i₁, i₇, o₂, o₄₁, o₄₀, o₈, n₃, n₅, n₉₃, n₉₂, kkEndSum]
  simp only [kSgnO]
  push_cast
  ring

/-- **The second Ward step summed over the twelve main classes**: of the doubly pinched values
only `Q(5, 1, 0)`, `Q(4, 1, 3)`, `Q(9, 2, 0)` survive, besides the end terms. -/
theorem kkLimX_sum_secondPos (μ a b : Fin 4) :
    ∑ i, kkLimX (kkH i R p p' t μ a b) x =
      kCst R * (kkQ 5 R p p' t 1 0 μ a b x + kkQ 4 R p p' t 1 3 μ a b x +
          kkQ 9 R p p' t 2 0 μ a b x + kkEndSum R p p' t μ a b x) -
        kCst R * (kkZ 0 R p p' t μ a b x + kkZ 6 R p p' t μ a b x +
          kkZ 10 R p p' t μ a b x) := by
  rw [kkLimX_sum_firstPos hm hγ hγΛ hp hp' hq ht hx μ a b,
    kkLimX_kkH_ext_ZPos hm hγ hγΛ hp hp' hq ht hx (i := 0) rfl (by decide) μ a b,
    kkLimX_kkH_ext_ZPos hm hγ hγΛ hp hp' hq ht hx (i := 6) rfl (by decide) μ a b,
    kkLimX_kkH_ext_ZPos hm hγ hγΛ hp hp' hq ht hx (i := 10) rfl (by decide) μ a b,
    kkSurv_eqPos hm hγ hγΛ hp hp' hq ht hx μ a b, kkQ_zero_three, kkQ_one_two, kkQ_ten_nine,
    kkQ_one_seven, kkQ_seven_eight, kkQ_six_four]
  ring

end Values

end QED.ChainPilot.Cubic.Long
end
