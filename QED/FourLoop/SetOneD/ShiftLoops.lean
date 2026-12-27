/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftMajorant
public import QED.FourLoop.SetOneD.ValueTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with photons at small external momentum

The loops with two photons (`two_photon_jet`), and those with one photon and one mass insertion
(`one_photon_jet`), are twice differentiable in the external momentum at zero for almost all photon
parameters, and the second derivative can be taken under the integral over these parameters.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.FourLoop.Nested
open QED.FourLoop.QuenchedLoop.Euclid (softPhoton pairWeight photonWeight_nonneg
  continuous_photonWeight one_photon two_photons quadrant_prod)
open QED.ChainPilot.KS (Physical)
open Metric

namespace QED.FourLoop.QuenchedLoop

noncomputable section

variable {n r : ℕ} {X : Params}

/-! ### The sum over flavours and words -/

/-- The sum over the flavours and the words of the traces, at the external momentum
`(0, z, 0, 0)`. -/
def loopZ (a : Fin 4) (X : Params) (n r : ℕ) (z : ℂ) (p : Vec × (Fin n → Vec)) : ℂ :=
  ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
    ∑ l ∈ loopWords n r, traceZ a (relMass X f) p.1 z p.2 l

theorem loopIntegrand_eq (a : Fin 4) (X : Params) (t : Fin n → ℝ) (κ : ℝ)
    (p : Vec × (Fin n → Vec)) : loopIntegrandAt a X n r t κ p =
      ((Real.exp (-∑ i, t i * ∑ j, p.2 i j ^ 2) : ℝ) : ℂ) * loopZ a X n r κ p := by
  simp only [loopIntegrandAt, loopZ, traceZ_real]

theorem relMass_ge (hX : Regulated X) (f : Fields) : 1 ≤ relMass X f := by
  rw [relMass, one_le_div hX.hm]
  exact DressedLoop.Flavour.mass_ge hX f

theorem loopZ_diff (hX : Regulated X) (a : Fin 4) (p : Vec × (Fin n → Vec)) :
    DifferentiableOn ℂ (fun z => loopZ a X n r z p) (ball 0 (1 / 4)) := by
  unfold loopZ
  exact DifferentiableOn.fun_sum fun f _ => (differentiableOn_const _).mul
    (DifferentiableOn.fun_sum fun l _ => trace_diff a (relMass_ge hX f) _ _ l)

theorem loopZ_cont (hX : Regulated X) (a : Fin 4) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Continuous fun p : Vec × (Fin n → Vec) => loopZ a X n r z p := by
  unfold loopZ
  exact continuous_finsetSum _ fun f _ => continuous_const.mul
    (continuous_finsetSum _ fun l _ => trace_cont a (relMass_ge hX f) hz l)

/-- The bound of the sum over the flavours and the words. -/
def loopMajor (X : Params) (n r : ℕ) (p : Vec × (Fin n → Vec)) : ℝ :=
  ∑ f, |(flavors X).coeff f| * relMass X f ^ r *
    ∑ l ∈ loopWords n r, traceBound n (relMass X f) l * wordDecay p.1 p.2 l

theorem loopZ_family (hX : Regulated X) (a : Fin 4) :
    Family volume (fun (p : Vec × (Fin n → Vec)) z => loopZ a X n r z p) (loopMajor X n r)
      (1 / 4) where
  pos := by norm_num
  meas _ hz := (loopZ_cont hX a (mem_ball_zero_iff.mp hz).le).aestronglyMeasurable
  diff := loopZ_diff hX a
  bound p z hz := by
    refine norm_sum_le_of_le _ fun f _ => ?_
    have hM := relMass_ge hX f
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hM)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans hM) _))
    exact norm_sum_le_of_le _ fun l _ => trace_le a hM (mem_ball_zero_iff.mp hz).le _ _ l

theorem loopMajor_cont (X : Params) (n r : ℕ) : Continuous (loopMajor X n r) := by
  unfold loopMajor
  exact continuous_finsetSum _ fun f _ => continuous_const.mul
    (continuous_finsetSum _ fun l _ => continuous_const.mul (wordDecay_cont l))

/-- The bound is integrable against the regulated photons. -/
theorem loopMajor_integrable (hX : Physical X)
    (h : ∀ l ∈ loopWords n r, (∀ i, Opens l i) ∧
      4 < ((l.length : ℝ) + 1) * (1 - (n : ℝ) / 8)) (hn : (n : ℝ) ≤ 8) :
    Integrable fun p : Vec × (Fin n → Vec) =>
      (∏ i, softPhoton X (∑ j, p.2 i j ^ 2)) * loopMajor X n r p := by
  obtain ⟨C, hC, hs⟩ := soft_le hX.hm hX.hγ hX.hL
  have h1 : Integrable fun p : Vec × (Fin n → Vec) =>
      C ^ n * ((∏ i, decay (p.2 i) ^ 4) * loopMajor X n r p) := by
    refine Integrable.const_mul ?_ _
    simp only [loopMajor, Finset.mul_sum]
    refine integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun l hl => ?_
    refine ((majorant (h l hl).1 (h l hl).2 hn).const_mul
      (|(flavors X).coeff f| * relMass X f ^ r * traceBound n (relMass X f) l)).congr
        (ae_of_all _ fun p => ?_)
    ring
  have h0 (p : Vec × (Fin n → Vec)) : 0 ≤ loopMajor X n r p :=
    (loopZ_family (r := r) hX.toRegulated 0).nonneg p
  have hc : Continuous fun p : Vec × (Fin n → Vec) => ∏ i, softPhoton X (∑ j, p.2 i j ^ 2) := by
    refine continuous_finsetProd _ fun i _ => ?_
    have hs' : Continuous fun p : Vec × (Fin n → Vec) => ∑ j, p.2 i j ^ 2 := by fun_prop
    have hp (p : Vec × (Fin n → Vec)) : 0 ≤ ∑ j, p.2 i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm := hX.hm
    have hγ := hX.hγ
    have hΛ := hX.hΛ
    refine ((hs'.add continuous_const).inv₀ fun p => ?_).sub
      ((hs'.add continuous_const).inv₀ fun p => ?_)
    · exact (add_pos_of_nonneg_of_pos (hp p) (by positivity)).ne'
    · exact (add_pos_of_nonneg_of_pos (hp p) (by positivity)).ne'
  refine h1.mono' (hc.mul (loopMajor_cont X n r)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have p0 : 0 ≤ ∏ i, softPhoton X (∑ j, p.2 i j ^ 2) :=
    Finset.prod_nonneg fun i _ => (hs (p.2 i)).1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p0 (h0 p)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 p)
  calc ∏ i, softPhoton X (∑ j, p.2 i j ^ 2) ≤ ∏ i, C * decay (p.2 i) ^ 4 :=
        Finset.prod_le_prod₀ (fun i _ => (hs (p.2 i)).1) fun i _ => (hs (p.2 i)).2
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

theorem words_two : ∀ l ∈ loopWords 2 0, (∀ i, Opens l i) ∧
    4 < ((l.length : ℝ) + 1) * (1 - ((2 : ℕ) : ℝ) / 8) := by
  have h : ∀ l ∈ loopWords 2 0, l.length = 5 := by decide +kernel
  intro l hl
  refine ⟨opens_two l hl, ?_⟩
  rw [h l hl]
  norm_num

theorem words_one : ∀ l ∈ loopWords 1 1, (∀ i, Opens l i) ∧
    4 < ((l.length : ℝ) + 1) * (1 - ((1 : ℕ) : ℝ) / 8) := by
  have h : ∀ l ∈ loopWords 1 1, l.length = 4 := by decide +kernel
  intro l hl
  refine ⟨opens_one l hl, ?_⟩
  rw [h l hl]
  norm_num

/-! ### The jets -/

theorem weight_pos (hX : Physical X) {a : ℝ} (ha : 0 < a) : 0 < photonWeight X a := by
  have hm := hX.hm
  have hγ := hX.hγ
  have hL := hX.hL
  have h1 : X.mγ ^ 2 / X.m ^ 2 < X.Λ ^ 2 / X.m ^ 2 := by gcongr
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))

/-- **The loops with two photons.** -/
theorem two_photon_jet (hX : Physical X) (a : Fin 4) :
    (∀ᵐ t ∂(volume.restrict quadrant), ∀ κ : ℝ, |κ| < 1 / 4 →
      Integrable (loopIntegrandAt a X 2 0 ![t.1, t.2] κ)) ∧
    (∀ᵐ t ∂(volume.restrict quadrant), Jet (loopTensorAt a X 2 0 ![t.1, t.2])
      (iteratedDeriv 2 (loopTensorAt a X 2 0 ![t.1, t.2]) 0)) ∧
    IntegrableOn (fun t => pairWeight X t *
      iteratedDeriv 2 (loopTensorAt a X 2 0 ![t.1, t.2]) 0) quadrant ∧
    Jet (fun κ => ∫ t in quadrant, pairWeight X t * loopTensorAt a X 2 0 ![t.1, t.2] κ)
      (∫ t in quadrant, pairWeight X t *
        iteratedDeriv 2 (loopTensorAt a X 2 0 ![t.1, t.2]) 0) := by
  have hw := (continuous_photonWeight X).measurable
  have hi := loopMajor_integrable (n := 2) (r := 0) hX words_two (by norm_num)
  have h2 := (two_photons (X := X) (ν := (volume : Measure (Vec × (Fin 2 → Vec))))
    (F := fun p => (loopMajor X 2 0 p : ℂ)) (c := fun p => ∑ j, p.2 0 j ^ 2)
    (d := fun p => ∑ j, p.2 1 j ^ 2) hX.hm hX.hγ hX.hL (by fun_prop) (by fun_prop)
    (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Complex.continuous_ofReal.comp (loopMajor_cont X 2 0)).aestronglyMeasurable (by
      refine (Complex.ofRealCLM.integrable_comp hi).congr (ae_of_all _ fun p => ?_)
      simp [Fin.prod_univ_two])).1
  have key := exchange_weight (loopZ_family (n := 2) (r := 0) hX.toRegulated a)
    (W := pairWeight X) (by unfold pairWeight; fun_prop) (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with t ht
      exact mul_pos (weight_pos hX ht.1) (weight_pos hX ht.2))
    (e := fun t p => Real.exp (-(t.1 * ∑ j, p.2 0 j ^ 2 + t.2 * ∑ j, p.2 1 j ^ 2)))
    (by fun_prop) (fun _ _ => (Real.exp_pos _).le) h2
    (-((Nat.factorial 2 : ℝ) * (4 * Real.pi ^ 2) ^ (2 + 1))⁻¹)
  have e1 (t : ℝ × ℝ) (κ : ℝ) : loopIntegrandAt a X 2 0 ![t.1, t.2] κ = fun p =>
      ((Real.exp (-(t.1 * ∑ j, p.2 0 j ^ 2 + t.2 * ∑ j, p.2 1 j ^ 2)) : ℝ) : ℂ) *
        loopZ a X 2 0 κ p := by
    funext p
    rw [loopIntegrand_eq, Fin.sum_univ_two]
    rfl
  have e2 (t : ℝ × ℝ) : loopTensorAt a X 2 0 ![t.1, t.2] = fun κ : ℝ =>
      -((Nat.factorial 2 : ℝ) * (4 * Real.pi ^ 2) ^ (2 + 1))⁻¹ * (∫ p,
        ((Real.exp (-(t.1 * ∑ j, p.2 0 j ^ 2 + t.2 * ∑ j, p.2 1 j ^ 2)) : ℝ) : ℂ) *
          loopZ a X 2 0 κ p).re := by
    funext κ
    rw [loopTensorAt, e1]
  simp only [e1, e2]
  exact key

/-- **The loops with one photon and one mass insertion.** -/
theorem one_photon_jet (hX : Physical X) (a : Fin 4) :
    (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ κ : ℝ, |κ| < 1 / 4 →
      Integrable (loopIntegrandAt a X 1 1 ![t] κ)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi 0)), Jet (loopTensorAt a X 1 1 ![t])
      (iteratedDeriv 2 (loopTensorAt a X 1 1 ![t]) 0)) ∧
    IntegrableOn (fun t => photonWeight X t *
      iteratedDeriv 2 (loopTensorAt a X 1 1 ![t]) 0) (Ioi 0) ∧
    Jet (fun κ => ∫ t in Ioi 0, photonWeight X t * loopTensorAt a X 1 1 ![t] κ)
      (∫ t in Ioi 0, photonWeight X t * iteratedDeriv 2 (loopTensorAt a X 1 1 ![t]) 0) := by
  have hw := (continuous_photonWeight X).measurable
  have hi := loopMajor_integrable (n := 1) (r := 1) hX words_one (by norm_num)
  have h2 := (one_photon (X := X) (ν := (volume : Measure (Vec × (Fin 1 → Vec))))
    (F := fun p => (loopMajor X 1 1 p : ℂ)) (c := fun p => ∑ j, p.2 0 j ^ 2)
    hX.hm hX.hγ hX.hL (by fun_prop) (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Complex.continuous_ofReal.comp (loopMajor_cont X 1 1)).aestronglyMeasurable (by
      refine (Complex.ofRealCLM.integrable_comp hi).congr (ae_of_all _ fun p => ?_)
      simp)).1
  have key := exchange_weight (loopZ_family (n := 1) (r := 1) hX.toRegulated a)
    (W := photonWeight X) hw (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using weight_pos hX ht)
    (e := fun t p => Real.exp (-(t * ∑ j, p.2 0 j ^ 2)))
    (by fun_prop) (fun _ _ => (Real.exp_pos _).le) h2
    (-((Nat.factorial 1 : ℝ) * (4 * Real.pi ^ 2) ^ (1 + 1))⁻¹)
  have e1 (t κ : ℝ) : loopIntegrandAt a X 1 1 ![t] κ = fun p =>
      ((Real.exp (-(t * ∑ j, p.2 0 j ^ 2)) : ℝ) : ℂ) * loopZ a X 1 1 κ p := by
    funext p
    rw [loopIntegrand_eq, Fin.sum_univ_one]
    rfl
  have e2 (t : ℝ) : loopTensorAt a X 1 1 ![t] = fun κ : ℝ =>
      -((Nat.factorial 1 : ℝ) * (4 * Real.pi ^ 2) ^ (1 + 1))⁻¹ * (∫ p,
        ((Real.exp (-(t * ∑ j, p.2 0 j ^ 2)) : ℝ) : ℂ) * loopZ a X 1 1 κ p).re := by
    funext κ
    rw [loopTensorAt, e1]
  simp only [e1, e2]
  exact key

end

end QED.FourLoop.QuenchedLoop
end
