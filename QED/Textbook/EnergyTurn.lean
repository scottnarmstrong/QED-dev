/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning a translated contour, with its complex Jacobian
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical

namespace QED.PowerCounting

noncomputable section

variable {L : ℕ}

/-- The two absolutely integrable densities give equal values with their contour Jacobians. -/
structure EnergyTurn (f g : Loops L → ℂ) : Prop where
  tilted : Integrable f
  imaginary : Integrable g
  equal : zeta^L * (∫ x, f x) = I^L * (∫ x, g x)

namespace EnergyTurn

variable {f g u v : Loops L → ℂ}

/-- The contour identity is preserved by pointwise equality of both densities. -/
theorem congr (h : EnergyTurn f g) (hf : ∀ x, u x = f x) (hg : ∀ x, v x = g x) :
    EnergyTurn u v := by
  rw [funext hf, funext hg]
  exact h

/-- The zero amplitude is integrable and has zero contour integral. -/
theorem zero : EnergyTurn (L := L) (fun _ => 0) (fun _ => 0) := by
  refine ⟨integrable_zero _ _ _, integrable_zero _ _ _, ?_⟩
  simp

/-- Multiplication of the amplitude by a constant preserves the contour identity. -/
theorem scale (c : ℂ) (h : EnergyTurn f g) :
    EnergyTurn (fun x => c * f x) (fun x => c * g x) := by
  refine ⟨h.tilted.const_mul _, h.imaginary.const_mul _, ?_⟩
  simp only [integral_const_mul, mul_left_comm _ c, h.equal]

/-- Addition preserves the contour identity and absolute integrability. -/
theorem add (h : EnergyTurn f g) (k : EnergyTurn u v) :
    EnergyTurn (fun x => f x + u x) (fun x => g x + v x) := by
  refine ⟨h.tilted.add k.tilted, h.imaginary.add k.imaginary, ?_⟩
  rw [integral_add h.tilted k.tilted, integral_add h.imaginary k.imaginary,
    mul_add, mul_add, h.equal, k.equal]

/-- A finite sum of amplitudes satisfying the contour identity satisfies it as well. -/
theorem sum {ι : Type*} (s : Finset ι) (f g : ι → Loops L → ℂ)
    (h : ∀ i ∈ s, EnergyTurn (f i) (g i)) :
    EnergyTurn (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (L := L)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).congr (fun _ => Finset.sum_insert hi)
      (fun _ => Finset.sum_insert hi)

end EnergyTurn

private theorem move_join (θ : Shift L) (z : ℂ) (τ : Times L) (v : Spaces L) :
    move θ z (times (joinMomenta τ v)) (spaces (joinMomenta τ v)) = move θ z τ v := by
  have ht : times (joinMomenta τ v) = τ := by funext i; simp [times, joinMomenta]
  have hv : spaces (joinMomenta τ v) = v := by
    funext i j
    simp [spaces, joinMomenta, Fin.tail]
  rw [ht, hv]

/-- A pole-free translated contour can be turned on each spatial fiber and then integrated
over the spatial momenta, provided both endpoints have absolutely integrable densities. -/
theorem energy_turn (θ : Shift L) (G : CLoops L → ℂ)
    (hd : ∀ v τ z, EnergySlope z → DifferentiableAt ℂ G (move θ z τ v))
    {g : Times L → ℝ} (hg : Integrable g)
    (hb : ∀ v, ∃ K, ∀ z, EnergySlope z → ∀ τ, ‖G (move θ z τ v)‖ ≤ K * g τ)
    (ht : Integrable (fun x => G (bent θ x)))
    (hi : Integrable (fun x => G (move θ I (times x) (spaces x)))) :
    EnergyTurn (fun x => G (bent θ x)) (fun x => G (move θ I (times x) (spaces x))) := by
  have hr (v : Spaces L) :
      zeta^L * (∫ τ : Times L, G (move θ zeta τ v)) =
        I^L * (∫ τ : Times L, G (move θ I τ v)) := by
    obtain ⟨K, hK⟩ := hb v
    have hrot := integral_eq_rotate (f := fun z τ => G (move θ (zeta*z) τ v))
      (fun z τ r _ => by rw [move_dilate, mul_left_comm (r : ℂ)]) (h := 3) (by norm_num)
      (hg.const_mul K) (fun z hz τ => hK _ (energySlope_rect hz) τ)
      (fun τ z hz => DifferentiableAt.comp (g := G) (f := fun w => move θ (zeta*w) τ v)
        z (hd v τ _ (energySlope_rect hz))
        ((move_diff θ τ v (zeta*z)).comp z (differentiableAt_id.const_mul _)))
      (fun z hz => (continuous_iff_continuousAt.mpr fun τ => ContinuousAt.comp
        (f := fun τ => move θ (zeta*z) τ v)
        (hd v τ _ (energySlope_rect hz)).continuousAt
        (move_cont θ (zeta*z) v).continuousAt).aestronglyMeasurable)
      (s := 2) (by norm_num) (by norm_num)
    have he : zeta * (1 + ((2 : ℝ) : ℂ) * I) = ((5/2 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> norm_num [zeta, Complex.mul_re, Complex.mul_im]
    rw [mul_one] at hrot
    calc
      _ = zeta^L * ((1 + ((2 : ℝ) : ℂ)*I)^L *
          ∫ τ : Times L, G (move θ (zeta * (1 + ((2 : ℝ) : ℂ)*I)) τ v)) :=
        congrArg (zeta^L * ·) hrot
      _ = (((5/2 : ℝ) : ℂ)*I)^L * ∫ τ : Times L, G (move θ I ((5/2 : ℝ) • τ) v) := by
        simp only [← mul_assoc, ← mul_pow, he, move_dilate]
      _ = _ := by
        rw [Measure.integral_comp_smul_of_nonneg volume (fun τ => G (move θ I τ v))
          (5/2 : ℝ) (hR := by norm_num), Module.finrank_fin_fun, Complex.real_smul,
          Complex.ofReal_inv, Complex.ofReal_pow, mul_pow]
        have hn : (((5/2 : ℝ) : ℂ)^L) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [mul_comm ((((5/2 : ℝ) : ℂ))^L) (I^L), ← mul_assoc,
          mul_assoc (I^L), mul_inv_cancel₀ hn, mul_one]
  refine ⟨ht, hi, ?_⟩
  rw [← (QED.PowerCounting.join ht).2, ← (QED.PowerCounting.join hi).2,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by
    simp only [bent, move_join]
    exact hr v

variable {ι : Type} [Fintype ι] {a : ι → Row L} {q : ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

/-- The translated contour turn for a product of affine line factors, with integrability
provided by power counting. -/
theorem energy_product (hθ : Continuous θ) (hl : ∀ i, ∀ M ∈ ms i, (m i)^2 ≤ M^2)
    (hg : ∀ i, Gap (a i) (q i) θ (m i) (δ i)) (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₁ : Integrable (factorBound (E:=ℝ) a (fun i => 2*(ms i).length - d i)))
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ) :
    EnergyTurn (fun x => lineG N a q ms 0 c (bent θ x))
      (fun x => lineG N a q ms 0 c (move θ I (times x) (spaces x))) := by
  choose C hC hNc using hp
  let A (i : ι) := prices (C i) (14+|m i|+3*‖Fin.tail (q i)‖)
    (d i) (ms i) (fun _ => 3840/δ i)
  let e (i : ι) := 2*(ms i).length - d i
  have hA (i : ι) : 0 ≤ A i := by
    have hδ := (hg i).positive
    unfold A prices
    exact mul_nonneg (mul_nonneg (hC i) (by positivity)) (List.prod_nonneg (by
      simp only [List.mem_map]
      rintro y ⟨_, _, rfl⟩
      positivity))
  have hb (z : ℂ) (hz : EnergySlope z) (τ : Times L) (v : Spaces L) (i : ι) :=
    (hg i).energy_bound (hC i) (hNc i) (hd i) (hl i) hz τ v
  have hdiff (v : Spaces L) (τ : Times L) (z : ℂ) (hz : EnergySlope z) :
      DifferentiableAt ℂ (lineG N a q ms 0 c) (move θ z τ v) :=
    diff_product hN c (fun i M hM => (hg i).energy_ne (hl i M hM) hz τ v)
  have hintegrable (z : ℂ) (hz : EnergySlope z) :
      Integrable (fun x => lineG N a q ms 0 c (move θ z (times x) (spaces x))) := by
    have hc : Continuous (fun x => lineG N a q ms 0 c (move θ z (times x) (spaces x))) :=
      continuous_iff_continuousAt.mpr fun x => ContinuousAt.comp
        (f := fun x => move θ z (times x) (spaces x))
        (hdiff _ _ z hz).continuousAt (energy_move_cont hθ z).continuousAt
    refine (h₄.const_mul (‖c‖ * ∏ i, A i)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    exact norm_lineG_le a q ms 0 c _ A (fun i => (nu (reading (a i) x)^e i)⁻¹)
      (fun i => by simpa only [time_space, nu] using hb z hz (times x) (spaces x) i)
  refine energy_turn θ _ hdiff h₁ (fun v => ?_) ?_ (hintegrable I energySlope_I)
  · refine ⟨‖c‖ * ∏ i, A i, fun z hz τ => ?_⟩
    exact norm_lineG_le a q ms 0 c _ A (fun i => (nu (reading (a i) τ)^e i)⁻¹)
      (fun i => (hb z hz τ v i).trans (mul_le_mul_of_nonneg_left
        (by
          unfold nu
          apply inv_anti₀ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          rw [Real.norm_eq_abs]
          exact add_le_add le_rfl (components (reading (a i) τ) (reading (a i) v)).1)
        (hA i)))
  · apply hintegrable
    rw [← mul_one zeta]
    exact energySlope_rect (one_mem_rotRect (by norm_num))

end

end QED.PowerCounting

end
