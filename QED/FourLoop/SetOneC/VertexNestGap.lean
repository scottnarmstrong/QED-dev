/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestMeet
public import QED.FourLoop.SetOneC.VertexNestSpectral

/-!
# The outer loop around a spectral tensor, at complex momenta

The tensor of a spectral pair extends to complex photon momenta. Its extension to the strip of
tilted energies is the only one. Contracted with the vertex chain it decays like the sixth inverse
power of the photon momentum, for every number of inner insertions.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open Complex (I)
open QED.ChainPilot.Spectral QED.ChainPilot.Dispersion
open QED.ChainProof.RepsIntBB QED.WickModel QED.Integration.ThreeLoop
open QED.TwoLoop.Insertion (vertexChain photonScalar)

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

variable (P : Params) (ε : ℝ) (n : ℕ) (f g : ℂ → ℂ)

/-- The regulated photon propagator without its metric, at complex momentum. -/
def lightC (w : Fin 4 → ℂ) : ℂ := (denC P.mγ ε w)⁻¹ - (denC P.Λ ε w)⁻¹

/-- The tensor of `n` insertions with metric scalar `f` and longitudinal scalar `g`, at complex
momentum. -/
def gapC (w : Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  lightC P ε w ^ (n - 1) *
    (f (dotC w w) * (Minkowski.metric a b : ℂ) - g (dotC w w) * w a * w b)

/-- The integrand of the outer loop at complex momentum. -/
def loopC (p' p : Vec) (μ i j : Fin 4) (w : Fin 4 → ℂ) : ℂ :=
  ∑ a, ∑ b, outerC P ε p' p μ i j w a b * gapC P ε n f g w a b

variable {P ε n f g}

/-! ### Real momenta -/

theorem dotC_neg (w : Fin 4 → ℂ) : dotC (-w) (-w) = dotC w w := by simp [dotC]

theorem lightC_neg (w : Fin 4 → ℂ) : lightC P ε (-w) = lightC P ε w := by
  simp only [lightC, denC, dotC_neg]

theorem lightC_cv (k : Vec) : lightC P ε (cv k) = photonScalar P.mγ P.Λ ε k := by
  rw [lightC, denC_cv, denC_cv, photonScalar]

theorem gapC_cv (U : Pair (ChainPilot.Dispersion.floor P) n) (hf : ∀ s : ℝ, f s = U.F ε s)
    (hg : ∀ s : ℝ, g s = U.G ε s) (k : Vec) (a b : Fin 4) :
    gapC P ε n f g (cv k) a b = gap P n U ε k a b := by
  rw [gapC, gap, lightC_cv, dotC_cv, hf, hg, Pair.tensor_apply]
  rfl

theorem gapC_symm (w : Fin 4 → ℂ) (a b : Fin 4) :
    gapC P ε n f g w a b = gapC P ε n f g w b a := by
  rw [gapC, gapC, Minkowski.metric_symm a b]
  ring

theorem loopC_cv {T : Current} (p' p : Vec) (μ i j : Fin 4) (k : Vec)
    (h : ∀ a b, gapC P ε n f g (cv k) a b = T ε k a b) :
    loopC P ε n f g p' p μ i j (cv k) =
      ChainPilot.Dispersion.integrand P (dressed P T) p' p ε k μ i j := by
  have hs (a b : Fin 4) : T ε k a b = T ε k b a := by rw [← h, ← h, gapC_symm]
  simp only [loopC, h, outerC, ChainPilot.Dispersion.integrand, ← cv_add,
    ← cv_neg, epC_cv, phC_cv, vertexChain,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, dressed, sandwich, prop,
    TwoLoop.Insertion.photonPropagator_neg', Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (⟨fun t => (t.2.2.1, t.2.2.2, t.2.1, t.1), fun t => (t.2.2.2, t.2.2.1, t.1, t.2.1),
      fun _ => rfl, fun _ => rfl⟩ : Fin 4 × Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4)
    _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  rw [hs t.1 t.2.1]
  ring

/-! ### Holomorphy -/

section Holomorphic

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem differentiableAt_lightC {w : Fin 4 → ℂ} (hw : NZ ε w) :
    DifferentiableAt ℂ (lightC P ε) w :=
  (differentiableAt_inv_denC _ ε differentiableAt_id (hw _)).sub
    (differentiableAt_inv_denC _ ε differentiableAt_id (hw _))

theorem differentiableAt_gapC (hf : DifferentiableOn ℂ f (below ε))
    (hg : DifferentiableOn ℂ g (below ε)) {w : Fin 4 → ℂ} (hw : NZ ε w)
    (hS : dotC w w ∈ below ε) (a b : Fin 4) :
    DifferentiableAt ℂ (fun w => gapC P ε n f g w a b) w := by
  have hd := differentiable_dotC w
  have h1 : DifferentiableAt ℂ (fun w => f (dotC w w)) w :=
    DifferentiableAt.comp (f := fun w => dotC w w) w
      (hf.differentiableAt ((isOpen_below ε).mem_nhds hS)) hd
  have h2 : DifferentiableAt ℂ (fun w => g (dotC w w)) w :=
    DifferentiableAt.comp (f := fun w => dotC w w) w
      (hg.differentiableAt ((isOpen_below ε).mem_nhds hS)) hd
  exact ((differentiableAt_lightC hw).pow _).mul ((h1.mul_const _).sub
    ((h2.mul (differentiableAt_apply a w)).mul (differentiableAt_apply b w)))

theorem differentiableAt_outerC (p' p : Vec) (μ i j : Fin 4) {w : Fin 4 → ℂ} (hw : NZ ε w)
    (h' : NZ ε (cv p' + w)) (h : NZ ε (cv p + w)) (a b : Fin 4) :
    DifferentiableAt ℂ (fun w => outerC P ε p' p μ i j w a b) w := by
  have hn : NZ ε (-w) := fun M => by
    rw [denC, dotC_neg]
    exact hw M
  have e' := differentiableAt_epC P.m ε (differentiableAt_id.const_add (cv p')) (h' P.m)
  have e := differentiableAt_epC P.m ε (differentiableAt_id.const_add (cv p)) (h P.m)
  have hD (ν ρ : Fin 4) : DifferentiableAt ℂ
      (fun w => phC P.mγ P.Λ ε w ρ a * phC P.mγ P.Λ ε (-w) ν b) w :=
    (differentiableAt_phC _ _ ε differentiableAt_id hw _ _).mul
      (differentiableAt_phC _ _ ε differentiableAt_id.neg hn _ _)
  have hM (ν ρ : Fin 4) : DifferentiableAt ℂ (fun w => Dirac.gamma ρ * epC P.m ε (cv p' + w) *
      Dirac.gamma μ * epC P.m ε (cv p + w) * Dirac.gamma ν) w :=
    ((((differentiableAt_const _).mul e').mul (differentiableAt_const _)).mul e).mul
      (differentiableAt_const _)
  have hs : DifferentiableAt ℂ (fun w => ∑ ν, ∑ ρ,
      (phC P.mγ P.Λ ε w ρ a * phC P.mγ P.Λ ε (-w) ν b) •
        (Dirac.gamma ρ * epC P.m ε (cv p' + w) * Dirac.gamma μ * epC P.m ε (cv p + w) *
          Dirac.gamma ν)) w :=
    DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ => (hD ν ρ).smul (hM ν ρ)
  unfold outerC vertexChain
  exact differentiableAt_entry (hs.const_smul
    ((I * P.e) ^ 3 * (1 / I) ^ 3 * (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹)) i j

theorem differentiableAt_loopC (hf : DifferentiableOn ℂ f (below ε))
    (hg : DifferentiableOn ℂ g (below ε)) (p' p : Vec) (μ i j : Fin 4) {w : Fin 4 → ℂ}
    (hw : NZ ε w) (h' : NZ ε (cv p' + w)) (h : NZ ε (cv p + w)) (hS : dotC w w ∈ below ε) :
    DifferentiableAt ℂ (loopC P ε n f g p' p μ i j) w :=
  DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (differentiableAt_outerC p' p μ i j hw h' h a b).mul (differentiableAt_gapC hf hg hw hS a b)

/-! ### Decay -/

theorem norm_metric_le (a b : Fin 4) : ‖(Minkowski.metric a b : ℂ)‖ ≤ 1 := by
  unfold Minkowski.metric
  split_ifs <;> simp

theorem norm_dotC_le {w : Fin 4 → ℂ} {Q : ℝ} (hw : ∀ ν, ‖w ν‖ ≤ Q) :
    ‖dotC w w‖ ≤ 16 * Q ^ 2 := by
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (hw 0)
  unfold dotC
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => Q ^ 2) fun b _ => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, sq, ← one_mul (Q * Q), ← mul_assoc]
    exact mul_le_mul (mul_le_mul (norm_metric_le a b) (hw a) (norm_nonneg _) zero_le_one) (hw b)
      (norm_nonneg _) (by positivity)
  · simp
    ring

theorem norm_lightC {w : Fin 4 → ℂ} (h1 : denC P.mγ ε w ≠ 0) (h2 : denC P.Λ ε w ≠ 0) {B : ℝ}
    (b1 : ‖(denC P.mγ ε w)⁻¹‖ ≤ B) (b2 : ‖(denC P.Λ ε w)⁻¹‖ ≤ B) :
    ‖lightC P ε w‖ ≤ |P.Λ ^ 2 - P.mγ ^ 2| * B ^ 2 := by
  have e : lightC P ε w =
      ((P.Λ ^ 2 - P.mγ ^ 2 : ℝ) : ℂ) * ((denC P.mγ ε w)⁻¹ * (denC P.Λ ε w)⁻¹) := by
    rw [lightC, inv_sub_inv h1 h2, div_eq_mul_inv, mul_inv]
    congr 1
    unfold denC
    push_cast
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1))
    (abs_nonneg _)

/-- The constant of the vertex chain. -/
def chainBound (P : Params) : ℝ :=
  ‖(I * P.e) ^ 3 * (1 / I) ^ 3 * (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹‖ * (16 * gammaBound ^ 3)

theorem chainBound_nonneg (P : Params) : 0 ≤ chainBound P := by
  have := gammaBound_nonneg
  unfold chainBound
  positivity

theorem norm_outerC_le (p' p : Vec) (μ i j : Fin 4) (w : Fin 4 → ℂ) (a b : Fin 4) :
    ‖outerC P ε p' p μ i j w a b‖ ≤ chainBound P * (‖epC P.m ε (cv p' + w)‖ *
      ‖epC P.m ε (cv p + w)‖ * ‖lightC P ε w‖ ^ 2) := by
  have hG := gammaBound_nonneg
  set A := epC P.m ε (cv p' + w)
  set B := epC P.m ε (cv p + w)
  have hph (a b : Fin 4) (v : Fin 4 → ℂ) : ‖phC P.mγ P.Λ ε v a b‖ ≤ ‖lightC P ε v‖ := by
    rw [phC, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_metric_le a b)
  have hm (ν ρ : Fin 4) : ‖Dirac.gamma ρ * A * Dirac.gamma μ * B * Dirac.gamma ν‖ ≤
      gammaBound ^ 3 * (‖A‖ * ‖B‖) := by
    calc _ ≤ ‖Dirac.gamma ρ‖ * ‖A‖ * ‖Dirac.gamma μ‖ * ‖B‖ * ‖Dirac.gamma ν‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ gammaBound * ‖A‖ * gammaBound * ‖B‖ * gammaBound := by
          have h1 := norm_gamma_le ρ
          have h2 := norm_gamma_le μ
          have h3 := norm_gamma_le ν
          gcongr
      _ = _ := by ring
  refine (norm_entry_le _ i j).trans ?_
  rw [vertexChain]
  refine (norm_smul_le _ _).trans ?_
  have ht (ν ρ : Fin 4) : ‖(phC P.mγ P.Λ ε w ρ a * phC P.mγ P.Λ ε (-w) ν b) •
      (Dirac.gamma ρ * A * Dirac.gamma μ * B * Dirac.gamma ν)‖ ≤
      ‖lightC P ε w‖ ^ 2 * (gammaBound ^ 3 * (‖A‖ * ‖B‖)) := by
    refine (norm_smul_le _ _).trans (mul_le_mul ?_ (hm ν ρ) (norm_nonneg _) (by positivity))
    rw [norm_mul, sq]
    refine mul_le_mul (hph _ _ _) ?_ (norm_nonneg _) (norm_nonneg _)
    exact (hph _ _ _).trans_eq (by rw [lightC_neg])
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le Finset.univ fun ν _ =>
    norm_sum_le_of_le Finset.univ fun ρ _ => ht ν ρ) (norm_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, chainBound]
  push_cast
  ring

/-- **The integrand of the outer loop decays like `R⁻⁶`** at a momentum of size `R` at which the
propagators have their natural size. The constant depends on the comparison constant `K` only. -/
theorem exists_loopC_le (hn : 1 ≤ n) {F G : ℝ → ℂ} (hf : Extends ε (2 * n) F f)
    (hg : Extends ε (2 * n - 1) G g) (p' p : Vec) (μ i j : Fin 4) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 0 ≤ C ∧ ∀ (w : Fin 4 → ℂ) (R : ℝ), 1 ≤ R → NZ ε w → dotC w w ∈ below ε →
      (∀ ν, ‖w ν‖ ≤ K * R) → ‖(denC P.mγ ε w)⁻¹‖ ≤ K * R⁻¹ ^ 2 →
      ‖(denC P.Λ ε w)⁻¹‖ ≤ K * R⁻¹ ^ 2 → ‖epC P.m ε (cv p' + w)‖ ≤ K * R⁻¹ →
      ‖epC P.m ε (cv p + w)‖ ≤ K * R⁻¹ →
      ‖loopC P ε n f g p' p μ i j w‖ ≤ C * R⁻¹ ^ 6 := by
  obtain ⟨A, hA, ha⟩ := hf.bound
  obtain ⟨B, hB, hb⟩ := hg.bound
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set L := |P.Λ ^ 2 - P.mγ ^ 2| * K ^ 2
  set Q := 1 + 16 * K ^ 2
  have hL : 0 ≤ L := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hc := chainBound_nonneg P
  set E := L ^ d * (A * Q ^ (2 * d + 2) + B * Q ^ (2 * d + 1) * K ^ 2)
  have hE : 0 ≤ E := by positivity
  refine ⟨16 * (chainBound P * (K * K * L ^ 2) * E), by positivity, ?_⟩
  intro w R hR hw hS hv d1 d2 e' e
  have hR0 : 0 < R := one_pos.trans_le hR
  have hx : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0.ne'
  set x := R⁻¹
  have hx0 : 0 ≤ x := inv_nonneg.2 hR0.le
  have hl : ‖lightC P ε w‖ ≤ L * x ^ 4 := by
    refine (norm_lightC (hw _) (hw _) d1 d2).trans_eq ?_
    simp only [L]
    ring
  have hs : 1 + ‖dotC w w‖ ≤ Q * R ^ 2 := by
    have h1 := norm_dotC_le hv
    have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    simp only [Q]
    nlinarith
  have hs0 : 0 ≤ 1 + ‖dotC w w‖ := by positivity
  have hF : ‖f (dotC w w)‖ ≤ A * (Q * R ^ 2) ^ (2 * d + 2) :=
    (ha _ hS).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs _) hA)
  have hG : ‖g (dotC w w)‖ ≤ B * (Q * R ^ 2) ^ (2 * d + 1) :=
    (hb _ hS).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs _) hB)
  have hgap (a b : Fin 4) : ‖gapC P ε (d + 1) f g w a b‖ ≤ E * R ^ 4 := by
    have h1 : ‖f (dotC w w) * (Minkowski.metric a b : ℂ) - g (dotC w w) * w a * w b‖ ≤
        A * (Q * R ^ 2) ^ (2 * d + 2) * 1 +
          B * (Q * R ^ 2) ^ (2 * d + 1) * (K * R) * (K * R) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul hF (norm_metric_le a b) (norm_nonneg _) (by positivity)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hG (hv a) (norm_nonneg _) (by positivity)) (hv b)
          (norm_nonneg _) (by positivity)
    rw [gapC, norm_mul, norm_pow, Nat.add_sub_cancel]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl d) h1 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    have h2 : (x ^ 4) ^ d * (R ^ 4) ^ d = 1 := by
      rw [← mul_pow, ← mul_pow, mul_comm x R, hx, one_pow, one_pow]
    have h3 : (R ^ 2) ^ (2 * d + 1) = (R ^ 4) ^ d * R ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h4 : (R ^ 2) ^ (2 * d + 2) = (R ^ 4) ^ d * R ^ 4 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    simp only [mul_pow Q, mul_pow L, h3, h4, E]
    linear_combination (L ^ d * (A * Q ^ (2 * d + 2) + B * Q ^ (2 * d + 1) * K ^ 2) * R ^ 4) * h2
  have hout (a b : Fin 4) : ‖outerC P ε p' p μ i j w a b‖ ≤
      chainBound P * (K * K * L ^ 2) * x ^ 10 := by
    refine (norm_outerC_le p' p μ i j w a b).trans ?_
    rw [mul_assoc (chainBound P) (K * K * L ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (mul_le_mul (mul_le_mul e' e (norm_nonneg _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) (by positivity) (by positivity)).trans_eq ?_
    ring
  unfold loopC
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => chainBound P * (K * K * L ^ 2) * x ^ 10 * (E * R ^ 4))
      fun b _ => ?_)).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul (hout a b) (hgap a b) (norm_nonneg _) (by positivity)
  · have h4 : x ^ 10 * R ^ 4 = x ^ 6 := by
      calc x ^ 10 * R ^ 4 = x ^ 6 * (R * x) ^ 4 := by ring
        _ = x ^ 6 := by rw [hx, one_pow, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination (16 * (chainBound P * (K * K * L ^ 2) * E)) * h4

end Holomorphic

end

end QED.FourLoop.DressedLoop.Nest

end
