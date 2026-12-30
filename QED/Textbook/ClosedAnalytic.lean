/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBridge
public import QED.FourLoop.PowerCounting.PolarShear

/-!
# Absolute convergence and integration of a closed-loop derivative
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.PowerCounting QED.LeptonFamilies
open QED.GradedProof.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct} {N nf na k : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}

/-- At zero external momentum, the Pauli–Villars summed density of any irreducible
graph with external legs is absolutely integrable on the undisplaced imaginary-energy
contour. Its prescription limit equals this integral with the Wick rotation Jacobian. -/
theorem closed_zero_density (hp : Regulated P) (hD : BlockedBelow D leptonRep k)
    (hc : IsOnePI C) (hlegs : 0 < nf + na)
    (hg : gradedOrder κ g < 2 * (k+1))
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Integrable (imaginaryDensity P D C g 0 a b μ 0) ∧
      energyLimit P D C g 0 a b μ =
        I ^ loopCount C * ∫ x, imaginaryDensity P D C g 0 a b μ 0 x := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hb := hD.blocked (C := C) (Φ := electronFlavors P) hg
  have he := External.of_one hc hlegs
  have ht : energyOffsetsOK P C 0 0 :=
    spatial_offsets hp (by simp) (by simp) (by simp)
  have hθ := (energyOffsetsOK_iff hp).mp ht
  have hw := wick_contraction P _ _ _ a b μ hA.toBlocks hb he hθ
  have hv := limitValue_imaginary P _ _ _ a b μ hA.toBlocks hb he hθ
  refine ⟨hw.2.1.const_mul _, ?_⟩
  unfold energyLimit imaginaryDensity
  rw [hv, imaginaryValue, integral_const_mul, mul_assoc]

/-- At zero external momenta no energy displacement is required for any graph. -/
theorem closed_lineClear (hp : Regulated P) :
    LineClear P (electronFlavors P) (0 : Fin nf → Vec) (0 : Fin nf → Vec)
      (0 : Fin na → Vec) C 0 := by
  have h : energyOffsetsOK P C 0 0 :=
    spatial_offsets hp (by simp) (by simp) (by simp)
  exact (energyOffsetsOK_iff hp).mp h

/-- The one-photon density at zero momentum, with the Pauli–Villars sum
inside, is absolutely integrable at every grading with shared coefficients. -/
theorem closed_onePhoton_integrable {C : Contraction 0 1 κ}
    (hp : Regulated P) (hD : BlockedBelow D leptonRep k) (hc : IsOnePI C)
    (hg : gradedOrder κ g < 2*(k+1)) (μ : Fin 1 → Fin 4) :
    Integrable (fun x => amplitude P (electronFlavors P) D g 0 0
      ![] ![] μ (imaginaryLines 0 0 0 C 0 x) 0) := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hb := hD.blocked (C := C) (Φ := electronFlavors P) hg
  exact (amplitude_turn P _ _ _ _ _ μ hA.toBlocks hb
    (External.of_one hc (by decide)) (closed_lineClear hp)).imaginary

/-- Every fermion line of a closed diagram at zero external momentum is off
the poles of every regulated fermion propagator on the imaginary-energy contour. -/
theorem closed_fermion_no_pole {C : Contraction 0 na κ} (hp : Regulated P)
    (x : Loops (n C)) (f : FermionLine C) (a : Fields) :
    denC ((electronFlavors P).mass a) 0 (imaginaryLines 0 0 0 C 0 x (.inl f)) ≠ 0 := by
  have hc : cycleOf f ≠ none := by
    unfold cycleOf tag classify
    split <;> simp_all
  have hθ := closed_lineClear (C := C) hp
  obtain ⟨m, δ, hg, hm⟩ := hθ.allowance (.inl f)
  exact hg.energy_ne (hm _ ⟨a, fun h => (hc h).elim, rfl⟩) energySlope_I (times x) (spaces x)

/-- A finite combination of absolutely integrable insertion densities is integrable also
after changes of loop coordinates that preserve volume. -/
theorem closed_insertions_integrable {E : Type*} [MeasurableSpace E]
    {ι : Type*} [Fintype ι] {μ : Measure E} {F : ι → Type*}
    [∀ i, MeasurableSpace (F i)] {ν : ∀ i, Measure (F i)}
    (e : ∀ i, E ≃ᵐ F i) (h : ∀ i, MeasurePreserving (e i) μ (ν i))
    (f : ∀ i, F i → ℂ) (hf : ∀ i, Integrable (f i) (ν i)) (c : ι → ℂ) :
    Integrable (fun x => ∑ i, c i * f i (e i x)) μ :=
  integrable_finsetSum _ fun i _ =>
    (((h i).integrable_comp_emb (e i).measurableEmbedding).mpr (hf i)).const_mul (c i)

/-- A local sum of marked insertions on a reduced graph is absolutely integrable
when each term has the density of an irreducible two-photon graph after a
measure-preserving routing change, up to its scalar weight. The Pauli–Villars
sum must already be included in each density. -/
theorem closed_marked_integrable {L : ℕ} {ι : Type*} [Fintype ι]
    (hp : Regulated P) (hD : BlockedBelow D leptonRep k)
    (M : ι → ℕ) (kind : ∀ i, Fin (M i) → Wick.VertexKind)
    (B : ∀ i, Contraction 0 2 (kind i)) (grade : ∀ i, Grading (kind i))
    (hB : ∀ i, IsOnePI (B i))
    (hgrade : ∀ i, gradedOrder (kind i) (grade i) < 2*(k+1))
    (e : ∀ i, Loops L ≃ᵐ Loops (n (B i))) (he : ∀ i, MeasurePreserving (e i))
    (c : ι → ℂ) (μ : Fin 2 → Fin 4) (H : Loops L → ℂ)
    (h : ∀ x, H x = ∑ i, c i * imaginaryDensity P D (B i) (grade i) 0
      ![] ![] μ 0 (e i x)) :
    Integrable H := by
  have hi := closed_insertions_integrable e he
    (fun i => imaginaryDensity P D (B i) (grade i) 0 ![] ![] μ 0)
    (fun i => (closed_zero_density hp hD (hB i) (by decide) (hgrade i) ![] ![] μ).1) c
  exact hi.congr (Filter.Eventually.of_forall fun x => (h x).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [SFinite ν]
  [ν.IsAddRightInvariant]

/-- The integral of a directional derivative is zero when both the function and the
derivative are absolutely integrable over all loop coordinates. The direction may be
any translation having a scalar coordinate that increases by the shift parameter. -/
theorem closed_derivative_integral (d : E) (p : E → ℝ) (hm : Measurable p)
    (ht : ∀ x z, p (x + z • d) = p x + z)
    {F G : E → ℂ} (hF : Integrable F ν) (hG : Integrable G ν)
    (hd : ∀ x z, HasDerivAt (fun u : ℝ => F (x + u • d)) (G (x + z • d)) z) :
    (∫ x, G x ∂ν) = 0 := by
  obtain ⟨hiF, _⟩ := Polarization.sheared_integral d p hm ht hF
  obtain ⟨hiG, he⟩ := Polarization.sheared_integral d p hm ht hG
  rw [← he, integral_prod _ hiG]
  apply integral_eq_zero_of_ae (μ := ν)
  filter_upwards [hiF.prod_right_ae, hiG.prod_right_ae] with x hxF hxG
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun z => (hd x z).mul_const (Polarization.window (-p x))) hxG hxF

/-- For every translation of the real coordinates of the imaginary-energy contour,
the integral of its absolutely integrable derivative is zero if the primitive is
also absolutely integrable. -/
theorem closed_loop_derivative {L : ℕ} (d : Loops L) {F G : Loops L → ℂ}
    (hF : Integrable F) (hG : Integrable G)
    (hd : ∀ x z, HasDerivAt (fun u : ℝ => F (x + u • d)) (G (x + z • d)) z) :
    (∫ x, G x) = 0 := by
  by_cases h : d = 0
  · have hz (x) : G x = 0 := by
      have hh := hd x 0
      simp only [h, smul_zero, add_zero] at hh
      exact hh.unique (hasDerivAt_const 0 (F x))
    simp [hz]
  · obtain ⟨i, j, hij⟩ : ∃ i j, d i j ≠ 0 := by
      by_contra! hn
      exact h (by ext i j; exact hn i j)
    let p : Loops L → ℝ := fun x => x i j / d i j
    have hm : Measurable p := by
      change Measurable (fun x : Loops L => x i j / d i j)
      have h₁ : Continuous (fun x : Loops L => x i) := continuous_apply i
      have h₂ : Continuous (fun v : Vec => v j) := continuous_apply j
      exact ((h₂.comp h₁).div_const (d i j)).measurable
    refine closed_derivative_integral d p hm (fun x z => ?_) hF hG hd
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_div, mul_div_cancel_right₀ _ hij]

end

end QED.Textbook

end
