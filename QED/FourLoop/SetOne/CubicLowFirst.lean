/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKPinch.lean,
QED/ChainProof/SetCRegKKFirst.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKPinch
public import QED.ChainProof.SetCRegKKFirst
public import QED.FourLoop.SetOne.CubicLowCov

/-!
# The first Ward contraction for every positive auxiliary mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex MeasureTheory Set
open QED.WickModel (Params)
open QED.Dirac (gamma slash)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain QED.ChainProof.SetCUnitM
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
/-- **The pointwise limit at an internal Ward vertex** in pinched values. -/
theorem kkLimX_kkH_pinPos {i : Fin 12} {R : Params} {p p' : Fin 4 → ℝ} {t x : ℝ}
    (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) (j : Fin 3) (hj : kWardD i = j.succ.castSucc)
    (μ a b : Fin 4) :
    kkLimX (kkH i R p p' t μ a b) x = kCst R * (((kSgnW i : ℤ) : ℝ) : ℂ) *
      (kkPin i R p p' t j.succ μ a b x - kkPin i R p p' t j.castSucc μ a b x) := by
  rw [kkLimX_kkH_intPos (w := fun _ => 1) hm hγ hγΛ hp hp' hq ht (integrableOn_const (by simp))
    hx j hj μ a b, kkPin, kkPin]
  rw [show ∀ u v : ℂ, u + -1 * v = u - v from fun u v => by ring]
  rfl



open Complex Set
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain
theorem kkLimX_sum_firstPos {R : Params} {p p' : Fin 4 → ℝ} {t x : ℝ}
    (hm : 0 < R.m) (hγ : 0 < R.mγ) (hγΛ : R.mγ ≤ R.Λ) (hp : Minkowski.dot p p = -R.m ^ 2)
    (hp' : Minkowski.dot p' p' = -R.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) (μ a b : Fin 4) :
    ∑ i, kkLimX (kkH i R p p' t μ a b) x =
      kkLimX (kkH 0 R p p' t μ a b) x + kkLimX (kkH 6 R p p' t μ a b) x +
        kkLimX (kkH 10 R p p' t μ a b) x + kCst R * kkSurv R p p' t μ a b x := by
  have e := fun (i : Fin 12) (j : Fin 3) (hj : kWardD i = j.succ.castSucc) =>
    kkLimX_kkH_pinPos hm hγ hγΛ hp hp' hq ht hx (i := i) j hj μ a b
  rw [sum_fin_twelve, e 1 0 rfl, e 2 0 rfl, e 3 2 rfl, e 4 0 rfl, e 5 1 rfl, e 7 1 rfl,
    e 8 1 rfl, e 9 2 rfl, e 11 1 rfl]
  have h₁ := kkPin_one_eleven R p p' t μ a b x
  have h₂ := kkPin_two_eight R p p' t μ a b x
  have h₃ := kkPin_three_five R p p' t μ a b x
  have h₄ := kkPin_eleven_two R p p' t μ a b x
  have h₅ := kkPin_seven_one R p p' t μ a b x
  simp only [kSgnW, kkSurv]
  change _ + kCst R * ((-1 : ℤ) : ℝ) * (kkPin 1 R p p' t 1 μ a b x - kkPin 1 R p p' t 0 μ a b x)
    + kCst R * ((-1 : ℤ) : ℝ) * (kkPin 2 R p p' t 1 μ a b x - kkPin 2 R p p' t 0 μ a b x)
    + kCst R * ((1 : ℤ) : ℝ) * (kkPin 3 R p p' t 3 μ a b x - kkPin 3 R p p' t 2 μ a b x)
    + kCst R * ((-1 : ℤ) : ℝ) * (kkPin 4 R p p' t 1 μ a b x - kkPin 4 R p p' t 0 μ a b x)
    + kCst R * ((1 : ℤ) : ℝ) * (kkPin 5 R p p' t 2 μ a b x - kkPin 5 R p p' t 1 μ a b x)
    + _ + kCst R * ((1 : ℤ) : ℝ) * (kkPin 7 R p p' t 2 μ a b x - kkPin 7 R p p' t 1 μ a b x)
    + kCst R * ((-1 : ℤ) : ℝ) * (kkPin 8 R p p' t 2 μ a b x - kkPin 8 R p p' t 1 μ a b x)
    + kCst R * ((1 : ℤ) : ℝ) * (kkPin 9 R p p' t 3 μ a b x - kkPin 9 R p p' t 2 μ a b x)
    + _ + kCst R * ((-1 : ℤ) : ℝ) * (kkPin 11 R p p' t 2 μ a b x -
      kkPin 11 R p p' t 1 μ a b x) = _
  rw [h₁, h₂, h₃, h₄, h₅]
  push_cast
  ring

end QED.ChainPilot.Cubic.Long
end
