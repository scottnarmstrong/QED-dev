/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyRegion
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wick rotation in the region of the on-shell renormalization conditions
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {P : Params} {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ} {D : Ct}

private theorem scale_dot (p : Vec) (t : ℝ) :
    Minkowski.dot (t • p) (t • p) = t^2 * Minkowski.dot p p := by
  simp only [Minkowski.dot_eq, Pi.smul_apply, smul_eq_mul]
  ring

private theorem scale_threshold (p : Vec) {s t : ℝ} (hs : 0 < s) (ht : t ∈ Set.Icc 0 1)
    (hp : -s^2 < Minkowski.dot p p) : -s^2 < Minkowski.dot (t • p) (t • p) := by
  rw [scale_dot]
  have h := mul_le_mul_of_nonneg_right hp.le (sq_nonneg t)
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  by_cases h₀ : t = 0
  · simpa [h₀] using sq_pos_of_pos hs
  · have hm := mul_lt_mul_of_pos_left hp (sq_pos_of_ne_zero h₀)
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg s)]

/-- Scaling all external momenta continuously down to zero stays within the subthreshold region. -/
theorem region_scale (hp : Regulated P) {p : ExternalMomenta ℝ nf na}
    (h : p ∈ momentumRegion P nf na) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t • p ∈ momentumRegion P nf na := by
  obtain ⟨hm, ho, hi, hq⟩ := h
  have hr := radius_pos hp
  refine ⟨?_, fun i => scale_threshold _ (add_pos hp.hm hr) ht (ho i),
    fun i => scale_threshold _ (add_pos hp.hm hr) ht (hi i), ?_⟩
  · change (∑ i, t • p.1 i) = (∑ i, t • p.2.1 i) + (∑ i, t • p.2.2 i)
    simp only [← Finset.smul_sum, hm, smul_add]
  · intro i
    apply scale_threshold _ _ ht (hq i)
    split_ifs <;> positivity

/-- The subthreshold momentum region is connected by the paths that scale momenta to zero. -/
theorem region_preconnected (hp : Regulated P) : IsPreconnected (momentumRegion P nf na) := by
  have hz : (0 : ExternalMomenta ℝ nf na) ∈ momentumRegion P nf na := by
    have hr := radius_pos hp
    have hm := add_pos hp.hm hr
    refine ⟨by simp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    all_goals simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Minkowski.dot_eq]
    · norm_num
      positivity
    · norm_num
      positivity
    · split_ifs <;> norm_num <;> positivity
  have hs : StarConvex ℝ 0 (momentumRegion P nf na) := by
    intro p hp' a b ha hb hab
    rw [smul_zero, zero_add]
    exact region_scale hp hp' ⟨hb, by linarith⟩
  exact (hs.isPathConnected hz).isConnected.isPreconnected

/-- The frozen real density includes the usual loop normalization and is integrated first
over the real loop energies at positive prescription. -/
def realDensity (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (p : ExternalMomenta ℝ nf na) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (ℓ : Loops (n C)) : ℂ :=
  OrderNine.VertexReduction.density P (electronFlavors P) D C g p.1 p.2.1 p.2.2 a b μ ℓ

/-- The rational continuation of the graph density at prescription zero,
with loop energies displaced by the shift and turned to the imaginary axis. -/
def imaginaryDensity (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (p : ExternalMomenta ℝ nf na) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (θ : EnergyOffsets (loopCount C)) (ℓ : Loops (n C)) : ℂ :=
  (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    amplitude P (electronFlavors P) D g p.2.1 p.2.2 a b μ
      (imaginaryLines p.1 p.2.1 p.2.2 C θ ℓ) 0

/-- The limit of a graph at zero prescription. On the subthreshold region this is its
imaginary-energy integral with the Wick Jacobian for any pole-clearing displacement. -/
def energyLimit (P : Params) (D : Ct) (C : Contraction nf na κ) (g : Grading κ)
    (p : ExternalMomenta ℝ nf na) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  limitValue P (electronFlavors P) D C g p.1 p.2.1 p.2.2 a b μ

variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- With a pole-clearing displacement the limit has an absolutely integrable imaginary
density and equals its integral times the Wick Jacobian. -/
theorem energyLimit_eq (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : 0 < nf + na)
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6)
    {p : ExternalMomenta ℝ nf na} {θ : EnergyOffsets (n C)}
    (ht : energyOffsetsOK P C p θ) :
    (∀ ε > 0, jointEnergyFirstIntegrable (n C) (realDensity {P with ε} D C g p a b μ)) ∧
    Integrable (imaginaryDensity P D C g p a b μ θ) ∧
    Tendsto (fun ε => Graded.contractionValue {P with ε} (electronFlavors P) D C g
      p.1 p.2.1 p.2.2 a b μ) (𝓝[>] 0) (𝓝 (energyLimit P D C g p a b μ)) ∧
    energyLimit P D C g p a b μ = I ^ n C * ∫ ℓ, imaginaryDensity P D C g p a b μ θ ℓ := by
  have hB := (admissible_one hp).toBlocks
  have hb := electron_blocked hD hc horder
  have he := External.of_one hc hlegs
  have hθ := (energyOffsetsOK_iff hp).1 ht
  have h := wick_contraction P p.1 p.2.1 p.2.2 a b μ hB hb he hθ
  have hv : energyLimit P D C g p a b μ =
      imaginaryValue P (electronFlavors P) D g p.1 p.2.1 p.2.2 a b μ C θ :=
    limitValue_imaginary P p.1 p.2.1 p.2.2 a b μ hB hb he hθ
  refine ⟨h.1, h.2.1.const_mul _, hv ▸ ?_, ?_⟩
  · rw [← hv]
    exact hv ▸ h.2.2
  · rw [hv]
    unfold imaginaryDensity imaginaryValue
    rw [integral_const_mul, mul_assoc]

/-- Translating the real parameter of an entire-lift momentum path preserves the entire lift. -/
theorem curve_translate {f : ℝ → Vec} (h : Curve f) (s : ℝ) :
    Curve (fun t => f (s+t)) := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨fun z => F ((s : ℂ)+z), hF.comp (differentiable_id.const_add _), fun t => by
    change F ((s:ℂ)+(t:ℂ)) = cv (f (s+t))
    rw [← Complex.ofReal_add, he]⟩

/-- Every four-momentum whose components are real polynomials in a real parameter
has an entire complex lift. -/
theorem polynomial_curve (p : Fin 4 → Polynomial ℝ) :
    Curve (fun t => fun j => (p j).eval t) := by
  refine ⟨fun z j => ((p j).map Complex.ofRealHom).eval z, differentiable_pi.mpr
    (fun j => Polynomial.differentiable _), fun t => ?_⟩
  funext j
  exact Polynomial.eval_map_apply Complex.ofRealHom t


/-- The graph limit is analytic along polynomial paths at every point of the subthreshold region.
The entire-lift condition includes polynomial paths of real external momenta. -/
theorem energyLimit_curve (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6)
    {p : ℝ → ExternalMomenta ℝ nf na} (hu : ExternalCurve (fun t => (p t).1)
      (fun t => (p t).2.1) (fun t => (p t).2.2)) {s : ℝ}
    (hs : p s ∈ momentumRegion P nf na) :
    AnalyticAt ℝ (fun t => energyLimit P D C g (p t) a b μ) s := by
  have h₀ : 0 < nf + na := by
    rcases hlegs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨θ, hθ⟩ := region_offsets hp hc hlegs hs
  apply Plane.from_zero
  exact limitValue_analytic a b μ (admissible_one hp).toBlocks
    (electron_blocked hD hc horder) (External.of_one hc h₀)
    (by rw [add_zero]; exact ⟨θ, (energyOffsetsOK_iff hp).1 hθ⟩)
    ⟨fun i => curve_translate (hu.outgoing i) s, fun i => curve_translate (hu.incoming i) s,
      fun i => curve_translate (hu.probes i) s⟩

/-- The value of a graph along scaling from zero to any subthreshold momentum is an analytic
continuation of the ordinary, unshifted Euclidean integral at small momentum. -/
theorem energyLimit_ray (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) (hc : IsOnePI C)
    (hlegs : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2))
    (horder : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6)
    {p : ExternalMomenta ℝ nf na} (h : p ∈ momentumRegion P nf na) :
    AnalyticOnNhd ℝ (fun t : ℝ => energyLimit P D C g (t • p) a b μ) (Set.Icc 0 1) ∧
    ∀ᶠ t : ℝ in 𝓝 0,
      energyLimit P D C g (t • p) a b μ =
        I ^ n C * ∫ ℓ, imaginaryDensity P D C g (t • p) a b μ 0 ℓ := by
  refine ⟨fun t ht => ?_, ?_⟩
  · exact energyLimit_curve hp hD hc hlegs horder
      (Plane.scaling p.1 p.2.1 p.2.2) (region_scale hp h ht)
  · have hz : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    have h₀ : 0 < nf + na := by
      rcases hlegs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hz.tendsto 0
    filter_upwards [ht.eventually (small_offsets (C := C) hp)] with t ht
    exact (energyLimit_eq hp hD hc h₀ horder ht).2.2.2

end

end QED.GradedProof.Bridge

end
