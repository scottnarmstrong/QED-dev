/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegXApply.lean,
SetCRegXEngine.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSite
public import QED.FourLoop.SetOne.CubicCross
import all QED.ChainProof.SetCRegXApply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A divided-difference formula for the exchanged crossed pair
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit
open QED.ChainProof.SetCRegBubble

/-- For the divided differences the pole mass can be below the original
spectral threshold. Positivity suffices in the partial fractions. -/
private theorem crossPF_integral {lam Lam T : ℝ}
    (ha : 0 < lam ^ 2) (hb : 0 < Lam ^ 2) (hT : 0 < T)
    (μ : ℝ) (hμ : 0 ≤ μ) :
      IntegrableOn (fun y => crossPFAt μ (lam ^ 2) (Lam ^ 2) T (simplexPoint y))
        (simplexSet 4) ∧
      crossPF μ (lam ^ 2) (Lam ^ 2) T =
        ∫ y in simplexSet 4, crossPFAt μ (lam ^ 2) (Lam ^ 2) T (simplexPoint y) := by
  let fC := fun y => bubCoefC (lam ^ 2) (Lam ^ 2) T * crossedAt μ T (simplexPoint y)
  let fA := fun y => bubCoefA (lam ^ 2) (Lam ^ 2) T * crossedAt μ (lam ^ 2) (simplexPoint y)
  let fB := fun y => bubCoefB (lam ^ 2) (Lam ^ 2) T * crossedAt μ (Lam ^ 2) (simplexPoint y)
  let fD := fun y => bubCoefA2 (lam ^ 2) T * crossDerivAt μ (lam ^ 2) (simplexPoint y)
  let fE := fun y => bubCoefB2 (Lam ^ 2) T * crossDerivAt μ (Lam ^ 2) (simplexPoint y)
  have hC : IntegrableOn fC (simplexSet 4) :=
    (integrableOn_crossedAt hμ (show 0 ≤ T by linarith)).const_mul _
  have hA : IntegrableOn fA (simplexSet 4) := (integrableOn_crossedAt hμ ha.le).const_mul _
  have hB : IntegrableOn fB (simplexSet 4) := (integrableOn_crossedAt hμ hb.le).const_mul _
  have hD : IntegrableOn fD (simplexSet 4) := (integrableOn_crossDerivAt hμ ha).const_mul _
  have hE : IntegrableOn fE (simplexSet 4) := (integrableOn_crossDerivAt hμ hb).const_mul _
  refine ⟨(((hC.add hA).add hB).sub hD).sub hE, ?_⟩
  rw [crossPF, (hasDerivAt_crossUnit_right hμ ha).deriv, (hasDerivAt_crossUnit_right hμ hb).deriv]
  simp only [crossUnit, ← integral_const_mul]
  change (∫ y in simplexSet 4, fC y) + (∫ y in simplexSet 4, fA y) +
      (∫ y in simplexSet 4, fB y) - (∫ y in simplexSet 4, fD y) -
      (∫ y in simplexSet 4, fE y) =
    ∫ y in simplexSet 4, (((fC + fA) + fB) - fD) y - fE y
  rw [integral_sub (((hC.add hA).add hB).sub hD) hE]
  simp only [Pi.sub_apply]
  rw [integral_sub ((hC.add hA).add hB) hD]
  simp only [Pi.add_apply]
  have hCA : IntegrableOn (fun y => fC y + fA y) (simplexSet 4) := hC.add hA
  rw [integral_add hCA hB, integral_add hC hA]

theorem cross_site {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i) {μ : ℝ} (hμ : 0 ≤ μ) :
    Sample.Site fun R => crossAt R μ z := by
  have hE := gXE_pos (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
  let U := gXU (z 0) (z 1) (z 2) (z 3) (z 4)
  let F := z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 6)
  let G := z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 5)
  refine ⟨_, -(F/z 4^2), -(G/z 4), div_pos (add_pos_of_pos_of_nonneg hE
    (mul_nonneg hμ (hz 3).le)) (hz 4), ?_⟩
  intro R
  rw [neg_mul (G / z 4),← sub_eq_add_neg]
  rfl

theorem cross_integral {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t)
    (h₁ : a^2 ≠ t) (h₂ : b^2 ≠ t) (μ : ℝ) (hμ : 0 ≤ μ) :
    let f := fun y => crossAt (vpPhotonT 1 a b t) μ (simplexPoint y)
    IntegrableOn f (simplexSet 4) ∧ crossPF μ (a^2) (b^2) t = ∫ y in simplexSet 4, f y := by
  intro f
  have hb := ha.trans hab
  have e : (fun y => crossPFAt μ (a ^ 2) (b ^ 2) t (simplexPoint y))
      =ᵐ[volume.restrict (simplexSet 4)] f := by
    filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
      (by decide : 0 < 4)] with y hy
    rw [crossPFAt_eq_dressedPhoton hμ (sq_nonneg _) (sq_nonneg _) ht.le
      (pow_lt_pow_left₀ hab ha.le two_ne_zero).ne h₁ h₂ hy,
      crossedDressedPhoton_eq_vpPhotonT]
    rfl
  have h := crossPF_integral (sq_pos_of_pos ha) (sq_pos_of_pos hb) ht μ hμ
  exact ⟨h.1.congr e,h.2.trans (integral_congr_ae e)⟩

theorem crossed_pullback (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (h₁ : (p/P.m)^2 ≠ T) (h₂ : (q/P.m)^2 ≠ T) :
    Sample.extra ((p/P.m)^2) ((q/P.m)^2) T (xKer P p q) = crossed3 P p q T := by
  let a := p/P.m
  let b := q/P.m
  have ha := div_pos hp hm
  have hab := div_lt_div_of_pos_right hpq hm
  let F := fun R : ℝ → ℝ => fun y => crossAt R (a^2) (simplexPoint y) -
    crossAt R (b^2) (simplexPoint (m := 4) y)
  let g := fun t => xKer P p q t / 2
  have hg (t : ℝ) (h : 0 < t) : ContinuousAt g t := by
    have H (i : Fin 12) := continuousAt_uBDT P i hm hp (hp.trans hpq) h
    exact (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul ((H 2).add (H 3))))).div_const _
  have hs : ∀ᵐ y ∂volume.restrict (simplexSet 4), Sample.Pair fun R => F R y := by
    filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos
      (by decide : 0 < 4)] with y hy
    exact (cross_site hy (sq_nonneg a)).diff (cross_site hy (sq_nonneg b))
  have hx {t : ℝ} (h : 0 < t) (u : a^2 ≠ t) (v : b^2 ≠ t) :
      IntegrableOn (F (vpPhotonT 1 a b t)) (simplexSet 4) ∧
      g t = ∫ y in simplexSet 4, F (vpPhotonT 1 a b t) y := by
    obtain ⟨i₁,e₁⟩ := cross_integral ha hab h u v _ (sq_nonneg a)
    obtain ⟨i₂,e₂⟩ := cross_integral ha hab h u v _ (sq_nonneg b)
    refine ⟨i₁.sub i₂,?_⟩
    change (64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (uBDT P 2 p q t +
      uBDT P 3 p q t)).re) / 2 = _
    rw [uBDT_crossed_pair_eq_xExact P he hm hp hpq h u v,xExact,e₁,e₂]
    dsimp only [F]
    rw [integral_sub i₁ i₂]
    ring
  have h := (Sample.transfer ha hab ht h₁ h₂ hg (F := F) hs (fun _ => hx)).2
  rw [crossed_eq P he]
  change _ = 2 * ∫ y in simplexSet 4, F (line3 1 a b T) y
  rw [← h]
  dsimp only [Sample.extra,g]
  ring

end
end QED.ChainPilot.Cubic
end
