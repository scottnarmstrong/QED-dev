/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateValue
public import QED.FourLoop.SetThree.ValueTables
public import QED.FourLoop.SetThree.PhotonDressed
public import QED.FourLoop.SetThree.GroupValue
import Mathlib.Tactic.FieldSimp

/-!
# The three-loop open line with one dressed photon: the value and its constant

`metricLine X D i` are the photon functions of the graphs without counterterm: the metric part of
the renormalized photon on the photon `i`, the regulated propagator on the two others.

* `unitOpen_eq`: on the shifted contour the integrand of a family at `ε = 0` is
  `e² / (4 π²) / m⁶` times `famIntegrand` with the photon functions of the weights `lineWeight X i`.
* `bare_value`: the Pauli projections of the limits of the five graphs of a family add up to
  `i³ e² / (4 π²) π⁶ / 48` times the integral of the weights against the density of the family.
* `bare_constant`: with the factors of the graphs and of the observable `256 π⁸ F₂ / e⁸`
  the constant in front of the integral is `1 / 3072`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.WickModel (Params)
open QED.OrderNine
open QED.Algebra.DiracTrace
open QED.DimReg.DilVal (orth)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetEThree QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetECrossDom (bareRho)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-- The photon functions of a graph without counterterm: the photon `i` has the metric part of the
renormalized photon, the others are regulated propagators. -/
noncomputable def metricLine (X : Params) (D : Ct) (i c : Fin 3) (ε : ℝ) (s : ℂ) : ℂ :=
  if c = i then photC X ε s * gainC X D ε s else photC X ε s

theorem fast_metricLine (h : Physical X) (D : Ct) (i c : Fin 3) :
    Fast 2 ((X.mγ / 2) ^ 2) (metricLine X D i c) := by
  by_cases hc : c = i
  · have e : metricLine X D i c = fun ε s => photC X ε s * gainC X D ε s := by
      funext ε s; simp only [metricLine, hc, ite_true]
    exact e ▸ fast_gain h D
  · have e : metricLine X D i c = photC X := by
      funext ε s; simp only [metricLine, hc, ite_false]
    exact e ▸ fast_photC h

theorem famIntegrand_eq_unitOpen (f : Fin 10) (φ : Fin 3 → ℂ → ℂ) (k : Fin 3 → Fin 4 → ℂ) :
    famIntegrand f φ k = unitOpen f φ k := rfl

theorem photonWeight_lineWeight (h : Physical X) {κ : ℝ} (hκ : Rate X κ) (i c : Fin 3) :
    PhotonWeight κ (lineWeight X i c) := by
  by_cases hc : c = i
  · subst hc
    simpa only [lineWeight, Function.update_self, metricWeight] using photonWeight_metric h hκ
  · simpa only [lineWeight, Function.update_of_ne hc] using photonWeight_plain h hκ

/-- The photon functions at `ε = 0` in units of the electron mass. -/
theorem metricLine_unit (h : Physical X) (hd : lower X D) {κ : ℝ} (hκ : Rate X κ) (i c : Fin 3)
    {z : ℂ} (hz : -κ < z.re) : metricLine X D i c 0 ((X.m : ℂ) ^ 2 * z) =
      (if c = i then ((X.e ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) else 1) *
        (1 / (X.m : ℂ) ^ 2 * photonOf (lineWeight X i c) z) := by
  by_cases hc : c = i
  · subst hc
    simp only [metricLine, lineWeight, ite_true, Function.update_self]
    rw [photC_gainC_unit h h.he hd hκ hz, metricWeight]
    push_cast
    ring
  · simp only [metricLine, lineWeight, hc, ite_false, Function.update_of_ne hc, one_mul]
    exact photC_unit h hκ hz

/-- The integrand of a family at a point where the photon functions are given by their weights. -/
theorem unitOpen_eq (h : Physical X) (hd : lower X D) {κ : ℝ} (hκ : Rate X κ) (f : Fin 10)
    (i : Fin 3) {k : Fin 3 → Fin 4 → ℂ} (hk : ∀ c, -κ < (dotV (k c) (k c)).re) :
    unitOpen f (fun c s => metricLine X D i c 0 ((X.m : ℂ) ^ 2 * s)) k =
      ((X.e ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((X.m : ℂ) ^ 6)⁻¹ *
        famIntegrand f (fun c => photonOf (lineWeight X i c)) k := by
  simp only [unitOpen, famIntegrand, metricLine_unit h hd hκ i _ (hk _), Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  field_simp

/-- **The value of the five graphs of a family**, with the metric part of the renormalized photon
on the photon `i`. -/
theorem bare_value (h : Physical X) (hd : lower X D) {f : Fin 10} {σ : Equiv.Perm (Fin 3)}
    (H : FamilyValue f σ) (i : Fin 3) {V : Fin 5 → VertexFun}
    (hV : ∀ j, ∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (openAmp f j X.m fun c => .scalar (metricLine X D i c)) x.1 x.2 (V j x.1 x.2)) :
    IntegrableOn (fun a => (photonRegulator Finset.univ (lineWeight X i ∘ σ) a : ℂ) *
        bareRho 4 f a) (orth (Fin 3)) ∧
      ∑ j, linkProj X.m (V j) = I ^ 3 * ((X.e ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ((Real.pi : ℂ) ^ 6 / 48 * ∫ a in orth (Fin 3),
          (photonRegulator Finset.univ (lineWeight X i ∘ σ) a : ℂ) * bareRho 4 f a) := by
  have hG : 0 < X.mγ / 2 := half_pos h.hγ
  have hl : 0 < X.mγ / 2 / X.m := div_pos hG h.hm
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  obtain ⟨κ, hκ, hκl⟩ := exists_rate_gt h
  obtain ⟨β, hβ⟩ := exists_shiftThree hl
  have hs : X.mγ / 2 / X.m ≤ √κ := Real.le_sqrt_of_sq_le hκl.le
  have hβ' : ShiftThree (√κ) β := ⟨fun c => ⟨(hβ.1 c).1, (hβ.1 c).2.trans_le hs⟩, hβ.2⟩
  obtain ⟨h1, h2, h3⟩ := H κ (lineWeight X i) β (photonWeight_lineWeight h hκ i) hβ'
    (integrable_double f hl hκl hβ)
  refine ⟨h2, ?_⟩
  rw [(value_open h.hm hG (fast_metricLine h D i) hβ hV).2]
  obtain ⟨C, hC⟩ := exists_famBound f hκ.1 hβ'
  have e (ℓ : Fin 3 → Fin 4 → ℝ) := unitOpen_eq h hd hκ f i (k := shiftPt I β ℓ) fun c => by
    have := ((hC ℓ).2 (c.castLE (by decide)) c.2).1
    rw [denW_photon, add_re, ofReal_re] at this
    linarith
  rw [integral_congr_ae (.of_forall e), integral_const_mul, h3]
  field_simp

/-- **The constant of the graphs without counterterm.** The factor `1/i` of the vertex, the factor
`openK` of a graph, the factor `1/e` of the Pauli projection and the normalization `256 π⁸ / e⁸` of
the observable turn the value `bare_value` into `1 / 3072` times the integral. -/
theorem bare_constant (he : X.e ≠ 0) (x : ℂ) :
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * ((X.e : ℂ)⁻¹ * (1 / I * (openK X *
      (I ^ 3 * ((X.e ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 6 / 48 * x))))) =
      1 / 3072 * x := by
  have h1 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h3 : (1 / I) * ((1 / I) ^ 9 * (I * (X.e : ℂ)) ^ 7) * I ^ 3 = (X.e : ℂ) ^ 7 := by
    have e : (1 / I : ℂ) = -I := by simp
    rw [e, mul_pow, neg_pow]
    have h4 : I ^ 2 = -1 := I_sq
    linear_combination (X.e : ℂ) ^ 7 * (I ^ 18 - I ^ 16 + I ^ 14 - I ^ 12 + I ^ 10 - I ^ 8 + I ^ 6 -
      I ^ 4 + I ^ 2 - 1) * h4
  unfold openK
  push_cast
  calc _ = 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * ((X.e : ℂ)⁻¹ *
        (((2 * (Real.pi : ℂ)) ^ (4 * 3))⁻¹ * ((X.e : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) *
          ((Real.pi : ℂ) ^ 6 / 48 * x))) *
        ((1 / I) * ((1 / I) ^ 9 * (I * (X.e : ℂ)) ^ 7) * I ^ 3) := by ring
    _ = _ := by
      rw [h3]
      field_simp
      ring

end QED.FourLoop.SetThree

end
