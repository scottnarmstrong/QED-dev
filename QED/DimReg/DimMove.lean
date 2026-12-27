/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMeasure
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear changes of four loop momenta in `d` dimensions

* `exists_factor`: a positive definite matrix is `Tᵀ * T`, where the column `j` of `T` has only its
  diagonal entry;
* `move T j`: such a matrix acts on the momenta, and the component `t` of the momentum `j` is
  multiplied by `T j j`;
* `map_move`: this multiplies the measure `dimMeasure d j` by the power `-d` of the determinant;
* `sizeSq`: the sum of the squares of all components; `integrable_decay`: the Gaussian functions of
  it are integrable for `d > 4`, and `integral_gauss_one`: the integral of `exp (-sizeSq x)` is `1`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QED.DimReg

/-! ### The factors of a positive definite matrix -/

/-- **A positive definite matrix is `Tᵀ * T`**, where the column `j` of `T` has only its diagonal
entry. -/
theorem exists_factor {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef)
    (j : Fin (n + 1)) : ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, A = Tᵀ * T ∧
      (∀ a, a ≠ j → T a j = 0) ∧ 0 < T j j ∧ T.det ≠ 0 := by
  have hr : 0 < A j j := hA.diag_pos
  have hsym (a b) : A a b = A b a := by simpa using (hA.isHermitian.apply a b).symm
  set r := √(A j j) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hrr : r * r = A j j := Real.mul_self_sqrt hr.le
  let S : Matrix (Fin n) (Fin n) ℝ :=
    of fun a b => A (j.succAbove a) (j.succAbove b) -
      A j (j.succAbove a) * A j (j.succAbove b) / A j j
  have hS : S.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · ext a b
      simp only [S, conjTranspose_apply, of_apply, star_trivial, hsym (j.succAbove b)]
      ring
    · let z := ∑ a, A j (j.succAbove a) * x a
      let y : Fin (n + 1) → ℝ := j.insertNth (-(z / A j j)) x
      have h := hA.posSemidef.dotProduct_mulVec_nonneg y
      refine h.trans_eq ?_
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, y,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, S, of_apply, sub_mul,
        Finset.sum_sub_distrib, mul_sub, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ a, x a * (A (j.succAbove a) j * -(z / A j j)) = -(z * z / A j j) := by
        have : z * z / A j j = ∑ a, A j (j.succAbove a) * x a * (z / A j j) := by
          rw [← Finset.sum_mul]
          ring
        rw [this, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [hsym (j.succAbove a)]; ring
      have h2 : ∑ a, x a * ∑ b, A j (j.succAbove a) * A j (j.succAbove b) / A j j * x b =
          z * z / A j j := by
        have : z * z / A j j = ∑ a, A j (j.succAbove a) * x a * (z / A j j) := by
          rw [← Finset.sum_mul]
          ring
        rw [this]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : ∑ b, A j (j.succAbove a) * A j (j.succAbove b) / A j j * x b =
            A j (j.succAbove a) / A j j * z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [this]
        ring
      rw [h1, h2]
      change _ + -(z / A j j) * z + _ = _
      field_simp
      ring
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, S = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hS.nonneg
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of (j.insertNth (fun b => A j b / r) fun a => j.insertNth 0 (B a))
  have t1 (b) : T j b = A j b / r := by simp [T]
  have t2 (a) : T (j.succAbove a) j = 0 := by simp [T]
  have t3 (a b) : T (j.succAbove a) (j.succAbove b) = B a b := by simp [T]
  have hT : A = Tᵀ * T := by
    ext a b
    rw [mul_apply, Fin.sum_univ_succAbove _ j]
    simp only [transpose_apply, t1]
    have h1 : A j a / r * (A j b / r) = A j a * A j b / A j j := by rw [← hrr]; field_simp
    rw [h1]
    refine Fin.succAboveCases j ?_ (fun a => ?_) a
    · simp only [t2, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · refine Fin.succAboveCases j ?_ (fun b => ?_) b
      · simp only [t2, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hsym (j.succAbove a)]
        field_simp
      · have h2 := congrFun (congrFun hB a) b
        simp only [S, of_apply, mul_apply, conjTranspose_apply, star_trivial] at h2
        simp only [t3, ← h2]
        ring
  refine ⟨T, hT, fun a ha => ?_, ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
    exact t2 a
  · rw [t1]
    positivity
  · have := hA.det_pos
    rw [hT, det_mul, h, mul_zero] at this
    exact lt_irrefl _ this

/-- The determinant of a matrix whose column `j` has only its diagonal entry. -/
theorem det_factor {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {j : Fin (n + 1)}
    (h : ∀ a, a ≠ j → T a j = 0) :
    T.det = T j j * (T.submatrix j.succAbove j.succAbove).det := by
  rw [det_succ_column T j, Finset.sum_eq_single j (fun a _ ha => by rw [h a ha]; ring) (by simp),
    Even.neg_one_pow ⟨(j : ℕ), rfl⟩, one_mul]

/-! ### The change of the momenta -/

/-- A matrix acts on the numbers of the momenta. -/
def moveLin (T : Matrix (Fin 4) (Fin 4) ℝ) : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) where
  toFun k i μ := ∑ a, T i a * k a μ
  map_add' k k' := by
    ext i μ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c k := by
    ext i μ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem moveLin_apply (T : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → Fin 4 → ℝ) (i μ : Fin 4) :
    moveLin T k i μ = ∑ a, T i a * k a μ := rfl

theorem det_moveLin (T : Matrix (Fin 4) (Fin 4) ℝ) : LinearMap.det (moveLin T) = T.det ^ 4 := by
  let e : (Fin 4 → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ
  have h := LinearMap.det_conj (moveLin T) e
  have h1 : (e : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ)) ∘ₗ moveLin T ∘ₗ
      (e.symm : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ)) =
        LinearMap.pi fun i : Fin 4 => (toLin' T).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun k => ?_
    ext μ i
    rfl
  rw [← h, h1, LinearMap.det_pi]
  simp [LinearMap.det_toLin']

/-- **The change of the momenta by the matrix `T`.** The component `t` of the momentum `j` is
multiplied by `T j j`. -/
def move (T : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) : Point → Point :=
  Prod.map (moveLin T) (T j j * ·)

theorem measurable_moveLin (T : Matrix (Fin 4) (Fin 4) ℝ) : Measurable (moveLin T) :=
  (moveLin T).continuous_of_finiteDimensional.measurable

theorem measurable_move (T : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) : Measurable (move T j) :=
  (measurable_moveLin T).prodMap (measurable_const_mul _)

theorem measurable_density (d : ℝ) (j : Fin 4) : Measurable (density d j) := by
  have h : Measurable fun x : Point =>
      (of fun a : Fin 3 => spatial x.1 (j.succAbove a)).det := by
    simp only [det_fin_three, of_apply, spatial]
    fun_prop
  exact ((continuous_abs.measurable.comp h).pow_const _).mul (measurable_snd.pow_const _)

variable {T : Matrix (Fin 4) (Fin 4) ℝ} {j : Fin 4} {d : ℝ}

theorem map_move_halfSpace (hT : T.det ≠ 0) (hj : 0 < T j j) :
    halfSpace.map (move T j) = ENNReal.ofReal (|T.det| ^ 4 * T j j)⁻¹ • halfSpace := by
  have h1 : (volume : Measure (Fin 4 → Fin 4 → ℝ)).map (moveLin T) =
      ENNReal.ofReal (|T.det| ^ 4)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [det_moveLin]; positivity),
      det_moveLin, abs_inv, abs_pow]
  have h2 : (volume.restrict (Ioi (0 : ℝ))).map (T j j * ·) =
      ENNReal.ofReal (T j j)⁻¹ • volume.restrict (Ioi 0) := by
    have h3 : (T j j * ·) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
      ext t
      simp [hj]
    rw [← Measure.restrict_smul, ← abs_of_pos (inv_pos.2 hj), ← Real.map_volume_mul_left hj.ne',
      Measure.restrict_map (measurable_const_mul _) measurableSet_Ioi, h3]
  rw [halfSpace, move, ← Measure.map_prod_map _ _ (measurable_moveLin T) (measurable_const_mul _),
    h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), mul_inv]

theorem density_move (h : ∀ a, a ≠ j → T a j = 0) (hj : 0 < T j j) {x : Point} (hx : 0 < x.2) :
    density d j (move T j x) =
      |T.det| ^ (d - 4) * (T j j)⁻¹ * density d j x := by
  have h1 : (of fun a : Fin 3 => spatial (move T j x).1 (j.succAbove a)) =
      T.submatrix j.succAbove j.succAbove * of fun a : Fin 3 => spatial x.1 (j.succAbove a) := by
    ext a b
    simp [mul_apply, spatial, move, moveLin_apply, Fin.sum_univ_succAbove _ j,
      h _ (Fin.succAbove_ne j a)]
  have h2 : (move T j x).2 = T j j * x.2 := rfl
  rw [density, density, h1, det_mul, h2, det_factor h, abs_mul, abs_mul, abs_of_pos hj,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.mul_rpow hj.le (abs_nonneg _),
    Real.mul_rpow hj.le hx.le, show d - 5 = d - 4 - 1 by ring, Real.rpow_sub_one hj.ne']
  ring

theorem density_nonneg {x : Point} (hx : 0 < x.2) : 0 ≤ density d j x := by
  unfold density
  positivity

theorem ae_pos_halfSpace : ∀ᵐ x ∂halfSpace, 0 < x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

/-- **The change of the momenta** multiplies the measure by the power `-d` of the determinant. -/
theorem map_move (h : ∀ a, a ≠ j → T a j = 0) (hj : 0 < T j j) (hT : T.det ≠ 0) :
    (dimMeasure d j).map (move T j) = ENNReal.ofReal (|T.det| ^ (-d)) • dimMeasure d j := by
  have hm : Measurable fun x => ENNReal.ofReal (norming d j * density d j x) :=
    ((measurable_density d j).const_mul _).ennreal_ofReal
  have h0 : 0 < |T.det| := abs_pos.2 hT
  set c := |T.det| ^ (d - 4) * (T j j)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_move T j), lintegral_smul_measure, dimMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm (g := f) hf,
    lintegral_withDensity_eq_lintegral_mul _ hm (g := fun a => f (move T j a))
      (hf.comp (measurable_move T j))]
  have h1 : ∫⁻ x, ((fun x => ENNReal.ofReal (norming d j * density d j x)) *
      fun a => f (move T j a)) x ∂halfSpace = ENNReal.ofReal c⁻¹ * ∫⁻ x,
        ((fun x => ENNReal.ofReal (norming d j * density d j x)) * f) (move T j x)
          ∂halfSpace := by
    refine Eq.trans ?_ (lintegral_const_mul _ ((hm.mul hf).comp (measurable_move T j)))
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_halfSpace] with x hx
    simp only [Pi.mul_apply]
    rw [density_move h hj hx, ← hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  rw [h1, ← lintegral_map (hm.mul hf) (measurable_move T j), map_move_halfSpace hT hj,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hc, Real.rpow_neg h0.le, ← mul_inv, show d = d - 4 + (4 : ℕ) by push_cast; ring,
    Real.rpow_add h0, Real.rpow_natCast]
  field_simp
  ring_nf

/-! ### Gaussian functions -/

/-- The sum of the squares of all components. -/
def sizeSq (x : Point) : ℝ := ∑ i, ∑ μ, x.1 i μ ^ 2 + x.2 ^ 2

theorem sizeSq_nonneg (x : Point) : 0 ≤ sizeSq x := by
  unfold sizeSq
  positivity

theorem measurable_sizeSq : Measurable sizeSq := by
  unfold sizeSq
  fun_prop

/-- A power is at most a multiple of an exponential function. -/
theorem exists_rpow_le_exp (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ s, 0 ≤ s → (1 + s) ^ r ≤ C * Real.exp (c * s) := by
  set p := max r 1 with hp
  have hp0 : 0 < p := one_pos.trans_le (le_max_right _ _)
  refine ⟨(c / p) ^ (-p) * Real.exp c, by positivity, fun s hs => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + s := by linarith
  have h2 : c / p * (1 + s) ≤ Real.exp (c / p * (1 + s)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc (1 + s) ^ r ≤ (1 + s) ^ p := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    _ = (c / p) ^ (-p) * (c / p * (1 + s)) ^ p := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
          ← Real.rpow_add (by positivity)]
        simp
    _ ≤ (c / p) ^ (-p) * Real.exp (c / p * (1 + s)) ^ p := by gcongr
    _ = _ := by
        rw [← Real.exp_mul, mul_assoc (_ ^ _), ← Real.exp_add]
        congr 2
        field_simp

theorem abs_det_spatial_le (k : Fin 4 → Fin 4 → ℝ) (j : Fin 4) :
    |(of fun a : Fin 3 => spatial k (j.succAbove a)).det| ≤
      6 * (1 + ∑ i, ∑ μ, k i μ ^ 2) ^ 3 := by
  have h (i μ : Fin 4) : |k i μ| ≤ 1 + ∑ i, ∑ μ, k i μ ^ 2 := by
    have h1 : k i μ ^ 2 ≤ ∑ i, ∑ μ, k i μ ^ 2 :=
      (Finset.single_le_sum (f := fun μ => k i μ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ μ)).trans (Finset.single_le_sum (f := fun i => ∑ μ, k i μ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 := sq_abs (k i μ)
    nlinarith [sq_nonneg (|k i μ| - 1), abs_nonneg (k i μ)]
  have h1 := det_le (A := of fun a : Fin 3 => spatial k (j.succAbove a))
    (abv := AbsoluteValue.abs) (x := 1 + ∑ i, ∑ μ, k i μ ^ 2) fun a b => h _ _
  simpa [Nat.factorial] using h1

theorem integrable_exp_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun k : Fin 4 → Fin 4 → ℝ => Real.exp (-c * ∑ i, ∑ μ, k i μ ^ 2) := by
  have h : Integrable fun k : Fin 4 → Fin 4 → ℝ => ∏ i, ∏ μ, Real.exp (-c * k i μ ^ 2) :=
    Integrable.fintype_prod (f := fun _ (v : Fin 4 → ℝ) => ∏ μ, Real.exp (-c * v μ ^ 2))
      fun _ => Integrable.fintype_prod (f := fun _ (r : ℝ) => Real.exp (-c * r ^ 2))
        fun _ => integrable_exp_neg_mul_sq hc
  refine h.congr (.of_forall fun k => ?_)
  simp only [← Real.exp_sum, Finset.mul_sum]

theorem integrable_density_exp (hd : 4 < d) (j : Fin 4) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => density d j x * Real.exp (-c * sizeSq x)) halfSpace := by
  obtain ⟨C, hC, h1⟩ := exists_rpow_le_exp (3 * (d - 4)) (half_pos hc)
  have h2 := (integrable_exp_sq (half_pos hc)).mul_prod
    (integrableOn_rpow_mul_exp_neg_mul_sq hc (s := d - 5) (by linarith))
  refine (h2.const_mul (6 ^ (d - 4) * C)).mono'
    ((measurable_density d j).mul (measurable_sizeSq.const_mul _).exp).aestronglyMeasurable ?_
  filter_upwards [ae_pos_halfSpace] with x hx
  set s := ∑ i, ∑ μ, x.1 i μ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hd0 : 0 ≤ d - 4 := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg hx) (Real.exp_pos _).le), density]
  have h3 : |(of fun a : Fin 3 => spatial x.1 (j.succAbove a)).det| ^ (d - 4) ≤
      6 ^ (d - 4) * (C * Real.exp (c / 2 * s)) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) (abs_det_spatial_le x.1 j) hd0).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (by positivity)]
    exact mul_le_mul_of_nonneg_left (h1 s hs0) (by positivity)
  have h4 : Real.exp (-c * sizeSq x) = Real.exp (-c * s) * Real.exp (-c * x.2 ^ 2) := by
    rw [← Real.exp_add, sizeSq, ← hs]
    ring_nf
  have h5 : Real.exp (c / 2 * s) * Real.exp (-c * s) = Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ 6 ^ (d - 4) * (C * Real.exp (c / 2 * s)) * x.2 ^ (d - 5) *
        (Real.exp (-c * s) * Real.exp (-c * x.2 ^ 2)) := by rw [h4]; gcongr
    _ = 6 ^ (d - 4) * C * (Real.exp (c / 2 * s) * Real.exp (-c * s)) *
        (x.2 ^ (d - 5) * Real.exp (-c * x.2 ^ 2)) := by ring
    _ = _ := by rw [h5]; ring

theorem norming_pos (hd : 4 < d) (j : Fin 4) : 0 < norming d j := by
  have h1 := integrable_density_exp hd j one_pos
  simp only [neg_mul, one_mul] at h1
  refine inv_pos.2 ((integral_pos_iff_support_of_nonneg_ae ?_ h1).2 ?_)
  · filter_upwards [ae_pos_halfSpace] with x hx
    exact mul_nonneg (density_nonneg hx) (Real.exp_pos _).le
  · let D : (Fin 4 → Fin 4 → ℝ) → ℝ := fun k =>
      (of fun a : Fin 3 => spatial k (j.succAbove a)).det
    have hD : Continuous D := by
      simp only [D, det_fin_three, of_apply, spatial]
      fun_prop
    have hU : IsOpen {k | D k ≠ 0} := isOpen_ne_fun hD continuous_const
    have hne : {k | D k ≠ 0}.Nonempty := by
      refine ⟨j.insertNth 0 fun a => Fin.cons 0 (Pi.single a 1), ?_⟩
      have : (of fun a : Fin 3 => spatial (j.insertNth (α := fun _ => Fin 4 → ℝ) 0
          fun a => Fin.cons 0 (Pi.single a 1)) (j.succAbove a)) = 1 := by
        ext a b
        simp [spatial, one_apply, Pi.single_apply, eq_comm]
      simp only [D, mem_ofPred_eq, this, det_one]
      exact one_ne_zero
    have h2 : {k | D k ≠ 0} ×ˢ Ioi (0 : ℝ) ⊆ Function.support fun x : Point =>
        density d j x * Real.exp (-sizeSq x) := by
      rintro x ⟨h3, h4⟩
      have h5 : 0 < |D x.1| := abs_pos.2 h3
      have h6 : (0 : ℝ) < x.2 := h4
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos h5 _) (Real.rpow_pos_of_pos h6 _))
        (Real.exp_pos _)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono h2)
    rw [halfSpace, Measure.prod_prod, Measure.restrict_apply_self, Real.volume_Ioi]
    exact ENNReal.mul_pos (hU.measure_pos _ hne).ne' ENNReal.top_ne_zero

/-- An integral over the momenta with the density written out. -/
theorem integrable_dimMeasure_iff (hd : 4 < d) {F : Point → ℂ} :
    Integrable F (dimMeasure d j) ↔
      Integrable (fun x => ((density d j x : ℝ) : ℂ) * F x) halfSpace := by
  have hm : Measurable fun x => ENNReal.ofReal (norming d j * density d j x) :=
    ((measurable_density d j).const_mul _).ennreal_ofReal
  rw [dimMeasure, integrable_withDensity_iff_integrable_smul' hm (by simp)]
  refine (integrable_congr ?_).trans (integrable_const_mul_iff (c := ((norming d j : ℝ) : ℂ))
    (isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 (norming_pos hd j).ne')) _)
  filter_upwards [ae_pos_halfSpace] with x hx
  rw [ENNReal.toReal_ofReal (mul_nonneg (norming_pos hd j).le (density_nonneg hx)),
    Complex.real_smul]
  push_cast
  ring

/-- **The Gaussian functions are integrable** for `d > 4`. -/
theorem integrable_decay (hd : 4 < d) (j : Fin 4) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun x => (1 + sizeSq x) ^ m * Real.exp (-c * sizeSq x)) (dimMeasure d j) := by
  have h0 : Integrable (fun x => Real.exp (-(c / 2) * sizeSq x)) (dimMeasure d j) := by
    have h := (integrable_dimMeasure_iff (j := j) hd
      (F := fun x => (Real.exp (-(c / 2) * sizeSq x) : ℂ))).2 (by
        simpa using (integrable_density_exp hd j (half_pos hc)).ofReal (𝕜 := ℂ))
    exact h.re
  obtain ⟨C, hC, h1⟩ := exists_rpow_le_exp m (half_pos hc)
  refine (h0.const_mul C).mono' (((measurable_const.add measurable_sizeSq).pow_const m).mul
    (measurable_sizeSq.const_mul _).exp).aestronglyMeasurable (.of_forall fun x => ?_)
  have h2 := h1 _ (sizeSq_nonneg x)
  rw [Real.rpow_natCast] at h2
  have h3 := sizeSq_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- The integral of the Gaussian function is `1`. -/
theorem integral_gauss_one (hd : 4 < d) (j : Fin 4) :
    ∫ x, Real.exp (-sizeSq x) ∂dimMeasure d j = 1 := by
  have hm : Measurable fun x => ENNReal.ofReal (norming d j * density d j x) :=
    ((measurable_density d j).const_mul _).ennreal_ofReal
  rw [dimMeasure, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  have h : ∫ x, (ENNReal.ofReal (norming d j * density d j x)).toReal • Real.exp (-sizeSq x)
      ∂halfSpace = norming d j * ∫ x, density d j x * Real.exp (-sizeSq x) ∂halfSpace := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_halfSpace] with x hx
    rw [ENNReal.toReal_ofReal (mul_nonneg (norming_pos hd j).le (density_nonneg hx)),
      smul_eq_mul, mul_assoc]
  rw [h]
  have h1 := norming_pos hd j
  exact inv_mul_cancel₀ (inv_pos.1 h1).ne'

end QED.DimReg

end
