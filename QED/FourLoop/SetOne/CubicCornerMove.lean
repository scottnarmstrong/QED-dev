/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndCornerRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSite
import all QED.ChainProof.SetCRegBndCornerRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four corner placements as divided differences
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph

theorem corner_site {o y z a b μ : ℝ} (ho : 0 < o) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 ≤ μ) (outer : Bool) :
    Sample.Site fun R => cornerTermDressed R outer μ o y z a b := by
  let W := if outer then a else b
  let H := if outer then b else a
  let s := (gCE o y z a b + μ * H) / W
  have hs : 0 < s := div_pos (add_pos_of_pos_of_nonneg (gCE_pos ho hy hz ha hb)
    (mul_nonneg hμ (by unfold H; split <;> positivity))) (by unfold W; split <;> positivity)
  refine ⟨s,o * (-(gCW o y z b * gCM1 o (o / 2) y z a b /
    (2 * gCU o y z a b ^ 6) / W ^ 2)),
    -(o * (gCM2 o (o / 2) y z a b / (2 * gCU o y z a b ^ 5) / W)),hs,?_⟩
  intro R
  dsimp only [cornerTermDressed,s,W,H]
  ring

/-- Both radial integrability and the exact divided-difference identity.
The integrability proof is independent of the new spectral estimate. -/
theorem corner_pullback (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    let g := fun (y : ℝ × ℝ) x r =>
      cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
        cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r
    let l := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
    (∀ᵐ y ∂volume.restrict innerTriangle,
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, l y x) innerTriangle ∧
    Sample.extra (a^2) (b^2) T (Sample.single P i p q) =
      ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, l y x := by
  intro i a b R g l
  let F := fun R : ℝ → ℝ => fun w : Fin 4 → ℝ =>
    cornerTermDressed R outer (a ^ 2) (w 0) (w 1) (w 2) (w 3) (1 - (w 1 + w 2)) -
      cornerTermDressed R outer (b ^ 2) (w 0) (w 1) (w 2) (w 3) (1 - (w 1 + w 2))
  have hs : ∀ᵐ w ∂volume.restrict (cwSet innerSet), Sample.Pair fun r => F r w := by
    filter_upwards [ae_restrict_mem (measurableSet_cwSet innerSet)] with w hw
    rw [mem_cwSet] at hw
    have h := hw.1
    have h' : 0 < 1 - (w 1 + w 2) := sub_pos.mpr (by rw [← sum_innerSet]; exact hw.2)
    exact (corner_site (h 0) (h 1) (h 2) (h 3) h' (sq_nonneg a) outer).diff
      (corner_site (h 0) (h 1) (h 2) (h 3) h' (sq_nonneg b) outer)
  have hR : Measurable R := (measurable_line3 1 a b).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hEq⟩ := Sample.vertex P i hm hp hpq hT hpT hqT (F := F) hs
    (fun _ ht h₁ h₂ => uBDT_corner_eq_integral_cornerDressedFrame P he hm mirror outer hp hpq
      ht h₁ h₂)
  obtain ⟨hsl, hout, hrad⟩ := cornerDressedRadial_transport hi hR outer (a ^ 2) (b ^ 2)
    (fun _ _ _ _ => rfl)
  exact ⟨hsl, hout, hEq.trans hrad⟩

theorem main3_corner_radial_integrable (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 0 < T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    let g := fun (y : ℝ × ℝ) x r =>
      cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
        cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r
    let l := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
    (∀ᵐ y ∂volume.restrict innerTriangle,
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, l y x) innerTriangle ∧
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P i p q T).re =
      ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, l y x := by
  have h := corner_pullback P he hm mirror outer hp hpq hT hpT hqT
  exact ⟨h.1,h.2.1,main3_corner_eq_integral_cornerDressedRadial P he hm mirror outer hp hpq hT
    hpT hqT⟩

end
end QED.ChainPilot.Cubic
end
