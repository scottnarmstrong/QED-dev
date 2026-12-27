/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RepsIntBBComplex
public import QED.ChainProof.SetECtProjContour
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# The electron propagator on the rotated contour

`turn b x` is the four-momentum with the energy `i x⁰ + b` and the spatial part of `x`. The loop
momenta of the rotated integrals (`shiftPt`) and all external momenta have this form.

* `epC_decay`: for `|b| ≤ b₀ < m` every entry of the propagator at `ε = 0` is at most
  `C / (1 + ‖x‖)`, with one constant for all `b` and `x`;
* `Tame`: an integrable function which stays integrable, with a uniform bound, after multiplication
  with a propagator at any shifted momentum; `tame_of_decay`: the decay `(1 + ‖x‖)⁻⁴` suffices;
* `matInt`: the integral of a function with values in the Dirac matrices, entry by entry.
-/

@[expose] public section

open Complex MeasureTheory QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- Real coordinates of a loop momentum. -/
abbrev Pt := Fin 4 → ℝ

/-! ### Momenta on the contour -/

/-- The momentum with the energy `i x⁰ + b`. -/
noncomputable def turn (b : ℝ) (x : Pt) : Fin 4 → ℂ :=
  Fin.cons (I * x 0 + b) fun j => (x j.succ : ℂ)

theorem shiftPt_eq_turn {L : ℕ} (b : Fin L → ℝ) (ℓ : Fin L → Pt) (s : Fin L) :
    QED.ChainProof.SetECtProj.shiftPt I b ℓ s = turn (b s) (ℓ s) := rfl

theorem turn_add (b b' : ℝ) (x x' : Pt) : turn b x + turn b' x' = turn (b + b') (x + x') := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [turn, Pi.add_apply, Fin.cons_zero]; push_cast; ring
  · simp [turn]

theorem continuous_turn (b : ℝ) : Continuous (turn b) := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp only [turn, Fin.cons_zero, Fin.cons_succ] <;>
    fun_prop

theorem dotC_turn (b : ℝ) (x : Pt) : dotC (turn b x) (turn b x) =
    ((x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - b ^ 2 : ℝ) : ℂ) - 2 * b * x 0 * I := by
  have e1 : turn b x 1 = x 1 := rfl
  have e2 : turn b x 2 = x 2 := rfl
  have e3 : turn b x 3 = x 3 := rfl
  have e0 : turn b x 0 = I * x 0 + b := rfl
  simp only [dotC, Fin.sum_univ_four, e0, e1, e2, e3, Minkowski.metric]
  simp
  ring_nf
  simp only [I_sq]
  ring

theorem norm_sq_le (x : Pt) : ‖x‖ ^ 2 ≤ x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
  have h : ‖x‖ ≤ √(x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 3)]
  calc ‖x‖ ^ 2 ≤ √(x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) h 2
    _ = _ := Real.sq_sqrt (by positivity)

section Decay
variable {m b₀ : ℝ}

theorem den_turn_re (m b : ℝ) (x : Pt) : (denC m 0 (turn b x)).re =
    x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - b ^ 2 + m ^ 2 := by
  rw [denC, dotC_turn]
  simp [← ofReal_pow]

/-- The denominator is bounded below, and does not vanish. -/
theorem den_turn_le {b : ℝ} (hb : |b| ≤ b₀) (x : Pt) :
    ‖x‖ ^ 2 + (m ^ 2 - b₀ ^ 2) ≤ ‖denC m 0 (turn b x)‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
  rw [den_turn_re]
  have h1 := norm_sq_le x
  have h2 : b ^ 2 ≤ b₀ ^ 2 := sq_le_sq' (by linarith [neg_abs_le b]) ((le_abs_self b).trans hb)
  linarith

theorem gap_pos (h0 : 0 ≤ b₀) (hm : b₀ < m) : 0 < m ^ 2 - b₀ ^ 2 := by nlinarith

theorem den_turn_ne (h0 : 0 ≤ b₀) (hm : b₀ < m) {b : ℝ} (hb : |b| ≤ b₀) (x : Pt) :
    denC m 0 (turn b x) ≠ 0 := by
  have h := den_turn_le (m := m) hb x
  have := gap_pos h0 hm
  exact norm_pos_iff.mp (by nlinarith [sq_nonneg ‖x‖])

theorem numC_turn_le (m b₀ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ b, |b| ≤ b₀ → ∀ (x : Pt) (i j : Fin 4),
    ‖numC m (turn b x) i j‖ ≤ C * (1 + ‖x‖) := by
  let G := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    ‖(Minkowski.metric μ ν : ℂ)‖ * ‖Dirac.gamma μ i j‖
  have hG : 0 ≤ G := by positivity
  refine ⟨|m| + G * (1 + |b₀|), by positivity, fun b hb x i j => ?_⟩
  have hn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have ht (ν : Fin 4) : ‖turn b x ν‖ ≤ (1 + |b₀|) * (1 + ‖x‖) := by
    have hx (μ : Fin 4) : ‖(x μ : ℂ)‖ ≤ ‖x‖ := by
      rw [norm_real]; exact norm_le_pi_norm x μ
    have hb' : |b| ≤ |b₀| := hb.trans (le_abs_self b₀)
    refine Fin.cases ?_ (fun j => ?_) ν
    · simp only [turn, Fin.cons_zero]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real b, Real.norm_eq_abs]
      nlinarith [hx 0, abs_nonneg b₀]
    · simp only [turn, Fin.cons_succ]
      refine (hx _).trans ?_
      nlinarith [abs_nonneg b₀]
  have hs : ‖slashC (turn b x) i j‖ ≤ G * ((1 + |b₀|) * (1 + ‖x‖)) := by
    rw [slashC, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [G, Finset.sum_mul]
    refine Finset.sum_le_sum fun μ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    refine le_trans ?_ (Finset.single_le_sum (fun i' _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j' _ => by positivity) (Finset.mem_univ j))
    rw [norm_mul, norm_mul]
    nlinarith [ht ν, mul_nonneg (norm_nonneg (Minkowski.metric μ ν : ℂ))
      (norm_nonneg (Dirac.gamma μ i j)), mul_le_mul_of_nonneg_left (ht ν)
        (mul_nonneg (norm_nonneg (Minkowski.metric μ ν : ℂ)) (norm_nonneg (Dirac.gamma μ i j)))]
  have h1 : ‖((m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j‖ ≤ |m| := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_eq_abs]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.one_apply_ne hij]
  rw [numC, Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  nlinarith [abs_nonneg m, mul_nonneg (abs_nonneg m) hn]

/-- **The decay of the propagator**, uniformly in the energy offset. -/
theorem epC_decay (h0 : 0 ≤ b₀) (hm : b₀ < m) : ∃ C, 0 ≤ C ∧ ∀ b, |b| ≤ b₀ →
    ∀ (x : Pt) (i j : Fin 4), ‖epC m 0 (turn b x) i j‖ ≤ C * (1 + ‖x‖)⁻¹ := by
  obtain ⟨C, hC, h⟩ := numC_turn_le m b₀
  have hg := gap_pos h0 hm
  set g := m ^ 2 - b₀ ^ 2
  refine ⟨C * (2 * (1 + g⁻¹)), by positivity, fun b hb x i j => ?_⟩
  have hd := den_turn_le (m := m) hb x
  have hx : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hp : 0 < ‖x‖ ^ 2 + g := by positivity
  have hq : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + g⁻¹) * (‖x‖ ^ 2 + g) := by
    have : g⁻¹ * g = 1 := inv_mul_cancel₀ hg.ne'
    have h3 : 0 ≤ g⁻¹ * ‖x‖ ^ 2 := by positivity
    nlinarith [sq_nonneg (1 - ‖x‖)]
  rw [epC, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  calc ‖denC m 0 (turn b x)‖⁻¹ * ‖numC m (turn b x) i j‖
      ≤ (‖x‖ ^ 2 + g)⁻¹ * (C * (1 + ‖x‖)) :=
        mul_le_mul (inv_anti₀ hp hd) (h b hb x i j) (norm_nonneg _) (by positivity)
    _ ≤ C * (2 * (1 + g⁻¹)) * (1 + ‖x‖)⁻¹ := by
        have h1 : 0 < 1 + ‖x‖ := by positivity
        rw [inv_mul_le_iff₀ hp, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ h1]
        nlinarith [mul_le_mul_of_nonneg_left hq hC]

theorem continuous_epC_turn (h0 : 0 ≤ b₀) (hm : b₀ < m) {b : ℝ} (hb : |b| ≤ b₀) :
    Continuous fun x => epC m 0 (turn b x) := by
  have h1 : Continuous fun x => denC m 0 (turn b x) := by
    unfold denC dotC
    have := fun μ => (continuous_apply μ).comp (continuous_turn b)
    simp only [Function.comp_def] at this
    fun_prop
  have h2 : Continuous fun x => numC m (turn b x) := by
    unfold numC slashC
    have := fun μ => (continuous_apply μ).comp (continuous_turn b)
    simp only [Function.comp_def] at this
    fun_prop
  exact (h1.inv₀ fun x => den_turn_ne h0 hm hb x).smul h2

end Decay

/-! ### Photon functions -/

/-- A photon function on the contour: integrable, and integrable with a uniform bound after division
by `1 + ‖x + v‖`. -/
structure Tame (D : Pt → ℂ) : Prop where
  meas : AEStronglyMeasurable D
  shifted : ∃ K, ∀ v : Pt, Integrable (fun x => ‖D x‖ * (1 + ‖x + v‖)⁻¹) ∧
    ∫ x, ‖D x‖ * (1 + ‖x + v‖)⁻¹ ≤ K

theorem integrable_five : Integrable fun x : Pt => ((1 + ‖x‖)⁻¹) ^ 5 := by
  have h := integrable_one_add_norm (E := Pt) (μ := volume) (r := 5) (by simp; norm_num)
  refine h.congr (.of_forall fun x => ?_)
  have hx : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  beta_reduce
  rw [Real.rpow_neg hx, inv_pow]
  norm_cast

/-- **The decay of a regulated photon suffices.** -/
theorem tame_of_decay {D : Pt → ℂ} (hD : AEStronglyMeasurable D) {C : ℝ}
    (h : ∀ x, ‖D x‖ ≤ C * ((1 + ‖x‖)⁻¹) ^ 4) : Tame D := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have hb (v x : Pt) : ‖D x‖ * (1 + ‖x + v‖)⁻¹ ≤
      C * (((1 + ‖x‖)⁻¹) ^ 5 + ((1 + ‖x + v‖)⁻¹) ^ 5) := by
    set a := (1 + ‖x‖)⁻¹
    set b := (1 + ‖x + v‖)⁻¹
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have : a ^ 4 * b ≤ a ^ 5 + b ^ 5 := by
      rcases le_total a b with hab | hab
      · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 4) hb, pow_nonneg ha 5]
      · nlinarith [mul_le_mul_of_nonneg_left hab (pow_nonneg ha 4), pow_nonneg hb 5]
    calc ‖D x‖ * b ≤ C * a ^ 4 * b := mul_le_mul_of_nonneg_right (h x) hb
      _ = C * (a ^ 4 * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hC
  have hi (v : Pt) : Integrable fun x : Pt =>
      C * (((1 + ‖x‖)⁻¹) ^ 5 + ((1 + ‖x + v‖)⁻¹) ^ 5) :=
    (integrable_five.add (integrable_five.comp_add_right v)).const_mul C
  have hm (v : Pt) : Integrable fun x => ‖D x‖ * (1 + ‖x + v‖)⁻¹ := by
    refine (hi v).mono' (hD.norm.mul ?_) (.of_forall fun x => ?_)
    · refine (Continuous.inv₀ (by fun_prop) fun x => ?_).aestronglyMeasurable
      positivity
    · rw [Real.norm_of_nonneg (by positivity)]; exact hb v x
  refine ⟨hD, C * (2 * ∫ x : Pt, ((1 + ‖x‖)⁻¹) ^ 5), fun v => ⟨hm v, ?_⟩⟩
  refine (integral_mono (hm v) (hi v) (hb v)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add integrable_five (integrable_five.comp_add_right v),
    integral_add_right_eq_self fun x : Pt => ((1 + ‖x‖)⁻¹) ^ 5]
  ring

/-! ### Integrals of matrices -/

section MatInt
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The integral of a matrix, entry by entry. -/
noncomputable def matInt (μ : Measure X) (F : X → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => ∫ x, F x i j ∂μ

/-- Every entry is integrable. -/
def MatIntegrable (μ : Measure X) (F : X → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j, Integrable (fun x => F x i j) μ

variable {F G : X → Matrix (Fin 4) (Fin 4) ℂ}

theorem MatIntegrable.add (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    MatIntegrable μ fun x => F x + G x := fun i j => (hF i j).add (hG i j)

theorem MatIntegrable.sub (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    MatIntegrable μ fun x => F x - G x := fun i j => (hF i j).sub (hG i j)

theorem MatIntegrable.sum {ι : Type*} {s : Finset ι} {F : ι → X → Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i ∈ s, MatIntegrable μ (F i)) : MatIntegrable μ fun x => ∑ i ∈ s, F i x := by
  intro a b
  simp only [Matrix.sum_apply]
  exact integrable_finsetSum _ fun i hi => h i hi a b

theorem MatIntegrable.mul (hF : MatIntegrable μ F) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    MatIntegrable μ fun x => A * F x * B := by
  intro i j
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    ((hF b a).const_mul _).mul_const _

theorem matInt_add (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    matInt μ (fun x => F x + G x) = matInt μ F + matInt μ G :=
  Matrix.ext fun i j => integral_add (hF i j) (hG i j)

theorem matInt_sub (hF : MatIntegrable μ F) (hG : MatIntegrable μ G) :
    matInt μ (fun x => F x - G x) = matInt μ F - matInt μ G :=
  Matrix.ext fun i j => integral_sub (hF i j) (hG i j)

theorem matInt_mul (hF : MatIntegrable μ F) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    matInt μ (fun x => A * F x * B) = A * matInt μ F * B := by
  refine Matrix.ext fun i j => ?_
  simp only [matInt, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    ((hF b a).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => ((hF b a).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, integral_const_mul]

theorem MatIntegrable.mul_left (hF : MatIntegrable μ F) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    MatIntegrable μ fun x => A * F x := by simpa using hF.mul A 1

theorem MatIntegrable.mul_right (hF : MatIntegrable μ F) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    MatIntegrable μ fun x => F x * B := by simpa using hF.mul 1 B

theorem matInt_mul_left (hF : MatIntegrable μ F) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    matInt μ (fun x => A * F x) = A * matInt μ F := by simpa using matInt_mul hF A 1

theorem matInt_mul_right (hF : MatIntegrable μ F) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    matInt μ (fun x => F x * B) = matInt μ F * B := by simpa using matInt_mul hF 1 B

/-- A scalar function times a constant matrix. -/
theorem matInt_smul_const (f : X → ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    matInt μ (fun x => f x • A) = (∫ x, f x ∂μ) • A :=
  Matrix.ext fun i j => integral_mul_const (A i j) f

theorem MatIntegrable.smul_const {f : X → ℂ} (hf : Integrable f μ)
    (A : Matrix (Fin 4) (Fin 4) ℂ) : MatIntegrable μ fun x => f x • A :=
  fun i j => hf.mul_const (A i j)

end MatInt

end QED.FourLoop.SetThree.Ward
end
