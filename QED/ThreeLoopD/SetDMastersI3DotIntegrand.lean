/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3DotPairs
public import QED.ThreeLoopD.SetDMastersI3FAnalytic
import QED.ThreeLoopD.SetDMastersI3FactoredPoly
import QED.DimReg.TwoLoopBridgeLP

/-!
# The dotted integrand in pair and radial coordinates

After taking the three pair fractions, the remaining scale of the two
outside pairs integrates by the beta-prime identity. The resulting
weight is the integrand in `QED/ThreeLoopD/SetDMastersI3F.lean`.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.ThreeLoop
open QED.DimReg.LPChange (cpow_ofReal_pos)

namespace QED.ThreeLoopD

/-- Product of the two barycentric fractions. -/
def i3RatioProduct (z : ℝ) : ℝ := z * (1 - z)

theorem i3RatioProduct_pos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < i3RatioProduct z :=
  mul_pos hz.1 (sub_pos.mpr hz.2)

/-- LP integrand in its original six active parameters. -/
noncomputable def i3DotLPIntegrand (ε : ℂ) : (Fin 6 → ℝ) → ℂ :=
  lpIntegrand (fun x => i3ActivePoly.eval x) (i3PhysNu true ε) (i3PhysDim ε)

theorem measurable_i3DotLPIntegrand (ε : ℂ) : Measurable (i3DotLPIntegrand ε) :=
  measurable_lpIntegrand (continuous_npolyEval _).measurable _ _

/-- LP polynomial after division by the sum of the bubble parameters. -/
def i3DotPairPoly (x u v D E S : ℝ) : ℝ :=
  let a := i3RatioProduct x * S
  (D * E + a * (D + E)) * (1 + S) +
    a * (D * u + E * v) ^ 2 + (D * u) ^ 2 * E + (E * v) ^ 2 * D

/-- The integrand in the six variables after the three pair substitutions. -/
noncomputable def i3DotPairIntegrand (ε : ℂ) (x u v D E S : ℝ) : ℂ :=
  (x : ℂ) * ((D * E : ℝ) : ℂ) * (S : ℂ) ^ ε *
    (i3DotPairPoly x u v D E S : ℂ) ^ (-(2 - ε))

private theorem i3DotPairPoly_pos {x u v D E S : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hD : 0 < D) (hE : 0 < E) (hS : 0 < S) :
    0 < i3DotPairPoly x u v D E S := by
  have hc := i3RatioProduct_pos hx
  unfold i3DotPairPoly
  positivity

theorem i3PairPull_dot (ε : ℂ) (z : Fin 3 → ℝ × ℝ)
    (hr : ∀ j, 0 < (z j).1) (ha : ∀ j, (z j).2 ∈ Ioo (0 : ℝ) 1) :
    i3PairPull (i3DotLPIntegrand ε) z =
      i3DotPairIntegrand ε (z 2).2 (z 0).2 (z 1).2 (z 0).1 (z 1).1 (z 2).1 := by
  let D := (z 0).1
  let E := (z 1).1
  let S := (z 2).1
  let x := (z 2).2
  let u := (z 0).2
  let v := (z 1).2
  let y := i3Unpair fun j => ((z j).1 * (z j).2, (z j).1 * (1 - (z j).2))
  have hr' : 0 < S := hr 2
  have hp := i3DotPairPoly_pos (u := u) (v := v) (ha 2) (hr 0) (hr 1) (hr 2)
  have he : i3ActivePoly.eval y = S * i3DotPairPoly x u v D E S := by
    rw [i3ActivePoly_factored]
    norm_num [y, i3Unpair, i3DotPairPoly, i3RatioProduct, x, u, v, D, E, S]
    ring
  have hν (i : Fin 6) : i3PhysNu true ε i - 1 = if i = 5 then 1 else 0 := by
    rw [i3PhysNu_true]
    split_ifs <;> ring
  have hw : (∏ i : Fin 6, (y i : ℂ) ^ (i3PhysNu true ε i - 1)) = (S : ℂ) * x := by
    have H (i : Fin 6) : (y i : ℂ) ^ (i3PhysNu true ε i - 1) =
        if i = 5 then (y i : ℂ) else 1 := by
      rw [hν]
      split_ifs <;> simp
    simp only [H, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [← ofReal_mul]
    rfl
  change (D : ℂ) * E * S * lpIntegrand (fun x => i3ActivePoly.eval x) _ _ y = _
  unfold lpIntegrand i3DotPairIntegrand
  dsimp only
  rw [hw, he, cpow_ofReal_mul hr'.le hp.le, ofReal_mul,
    show i3PhysDim ε / 2 = 2 - ε by unfold i3PhysDim; ring]
  have hs : (S : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr'.ne'
  have hS : (S : ℂ) ^ 2 * (S : ℂ) ^ (-(2 - ε)) = (S : ℂ) ^ ε := by
    rw [← cpow_natCast, ← cpow_add _ _ hs]
    congr 1
    norm_num
  rw [← hS]
  ring

/-- The coefficient of the outer common scale in the radial LP polynomial. -/
noncomputable def i3DotRadialScale (x s u v t : ℝ) : ℝ :=
  i3FPoly x s u v t / (i3RatioProduct x * (1 + t))

/-- The scale-free weight before performing the radial beta-prime integral. -/
noncomputable def i3DotRadialWeight (ε : ℂ) (x s t : ℝ) : ℂ :=
  let c := i3RatioProduct x
  let σ := i3RatioProduct s
  (x : ℂ) * ((σ ^ 2 / c : ℝ) : ℂ) * ((σ * t / c : ℝ) : ℂ) ^ ε *
    ((σ * (1 + t) : ℝ) : ℂ) ^ (-(2 - ε))

theorem i3DotRadialScale_pos {x s u v t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) : 0 < i3DotRadialScale x s u v t :=
  div_pos (i3FPoly_pos hx hs ht) (mul_pos (i3RatioProduct_pos hx) (by positivity))

private theorem i3DotPairPoly_radial {x s u v t ρ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) :
    i3DotPairPoly x u v (ρ * s) (ρ * (1 - s)) (ρ * (i3RatioProduct s / i3RatioProduct x) * t) =
      ρ ^ 2 * (i3RatioProduct s * (1 + t)) * (1 + i3DotRadialScale x s u v t * ρ) := by
  have hc := (i3RatioProduct_pos hx).ne'
  have ht' : 1 + t ≠ 0 := by positivity
  unfold i3DotPairPoly i3DotRadialScale
  field_simp [hc, ht']
  unfold i3RatioProduct i3FPoly at *
  ring

/-- The radial pullback, including the scale Jacobian and the outside-pair Jacobian. -/
theorem i3DotPairIntegrand_radial (ε : ℂ) {x s u v t ρ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) (hρ : 0 < ρ) :
    ((ρ * (ρ * (i3RatioProduct s / i3RatioProduct x)) : ℝ) : ℂ) *
        i3DotPairIntegrand ε x u v (ρ * s) (ρ * (1 - s))
          (ρ * (i3RatioProduct s / i3RatioProduct x) * t) =
      i3DotRadialWeight ε x s t *
        betaPrimeIntegrand (1 + 3 * ε) (1 - 4 * ε) (i3DotRadialScale x s u v t) ρ := by
  let c := i3RatioProduct x
  let σ := i3RatioProduct s
  have hc : 0 < c := i3RatioProduct_pos hx
  have hσ : 0 < σ := i3RatioProduct_pos hs
  have h₀ : 0 < σ * t / c := div_pos (mul_pos hσ ht) hc
  have h₁ : 0 < σ * (1 + t) := by positivity
  have h₂ : 0 < i3DotRadialScale x s u v t := i3DotRadialScale_pos hx hs ht
  have hp : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  unfold i3DotPairIntegrand
  rw [i3DotPairPoly_radial hx ht]
  have h₃ : ρ * (σ / c) * t = ρ * (σ * t / c) := by ring
  have h₄ : (ρ * s) * (ρ * (1 - s)) = ρ ^ 2 * σ := by unfold σ i3RatioProduct; ring
  rw [h₃, h₄, cpow_ofReal_mul hρ.le h₀.le,
    cpow_ofReal_mul (mul_pos (sq_pos_of_pos hρ) h₁).le (by positivity),
    cpow_ofReal_mul (sq_pos_of_pos hρ).le h₁.le]
  unfold i3DotRadialWeight betaPrimeIntegrand
  have he : 1 + 3 * ε + (1 - 4 * ε) = 2 - ε := by ring
  rw [he, show 1 + 3 * ε - 1 = 3 * ε by ring]
  simp only [ofReal_mul, ofReal_pow, ofReal_div]
  have hpow : (ρ : ℂ) ^ 4 * (ρ : ℂ) ^ ε * ((ρ : ℂ) ^ 2) ^ (-(2 - ε)) =
      (ρ : ℂ) ^ (3 * ε) := by
    have hP : ((ρ : ℂ) ^ 2) ^ (-(2 - ε)) =
        (ρ : ℂ) ^ (-(2 - ε)) * (ρ : ℂ) ^ (-(2 - ε)) := by
      rw [pow_two, ← ofReal_mul, cpow_ofReal_mul hρ.le hρ.le]
    rw [hP, ← mul_assoc, ← cpow_ofNat (ρ : ℂ) 4,
      ← cpow_add _ _ hp, ← cpow_add _ _ hp, ← cpow_add _ _ hp]
    congr 1
    ring
  rw [← hpow]
  ring

/-- The beta-prime coefficient gives the five-variable source integrand
times the fraction on the dotted line. -/
theorem i3DotRadialWeight_eq (ε : ℂ) {x s u v t : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    i3DotRadialWeight ε x s t * (i3DotRadialScale x s u v t : ℂ) ^ (-(1 + 3 * ε)) =
      (x : ℂ) * i3FIntegrand ε (x,s,u,v,t) := by
  let c := i3RatioProduct x
  let σ := i3RatioProduct s
  let n := i3FPoly x s u v t
  have hc : 0 < c := i3RatioProduct_pos hx
  have hσ : 0 < σ := i3RatioProduct_pos hs
  have hn : 0 < n := i3FPoly_pos hx hs ht
  have h₁ : 0 < 1 + t := by positivity
  have hcp (r : ℝ) (hr : 0 < r) : (r : ℂ) = exp (Real.log r : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hr]
  change ((x : ℂ) * ((σ ^ 2 / c : ℝ) : ℂ) * ((σ * t / c : ℝ) : ℂ) ^ ε *
      ((σ * (1 + t) : ℝ) : ℂ) ^ (-(2 - ε))) *
      ((n / (c * (1 + t)) : ℝ) : ℂ) ^ (-(1 + 3 * ε)) =
      (x : ℂ) * (((c * σ : ℝ) : ℂ) ^ (2 * ε) * (t : ℂ) ^ ε *
        ((1 + t : ℝ) : ℂ) ^ (4 * ε - 1) * (n : ℂ) ^ (-1 - 3 * ε))
  rw [hcp _ (div_pos (sq_pos_of_pos hσ) hc),
    cpow_ofReal_pos (div_pos (mul_pos hσ ht) hc), cpow_ofReal_pos (mul_pos hσ h₁),
    cpow_ofReal_pos (div_pos hn (mul_pos hc h₁)),
    cpow_ofReal_pos (mul_pos hc hσ), cpow_ofReal_pos ht, cpow_ofReal_pos h₁,
    cpow_ofReal_pos hn]
  simp only [Real.log_div (sq_pos_of_pos hσ).ne' hc.ne',
    Real.log_div (mul_pos hσ ht).ne' hc.ne', Real.log_div hn.ne' (mul_pos hc h₁).ne',
    Real.log_mul hσ.ne' ht.ne', Real.log_mul hσ.ne' h₁.ne',
    Real.log_mul hc.ne' h₁.ne', Real.log_mul hc.ne' hσ.ne', Real.log_pow,
    ofReal_add, ofReal_sub, ofReal_mul, Nat.cast_ofNat,
    mul_assoc, ← Complex.exp_add]
  congr 2
  norm_num
  ring

end QED.ThreeLoopD
