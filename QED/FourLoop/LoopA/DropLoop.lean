/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.ExplicitMass
import QED.DimReg.GaussCert.NumIntegral
import QED.DimReg.GaussNumeratorLine
import QED.FourLoop.LoopA.InfinityLimit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds of two functions by an integral with three loops

If the first loop momentum is the momentum of the line with the constant `T`, the integrand is at
most `x ^ (-2)` times the integrand with three loops, in which this momentum is `0`; here `x` is
the parameter of the line. So a label with the power `p + 2` of this line, multiplied by `T ^ p`,
is bounded for all `T`.

* `mul_det_le`: the determinants of a positive definite matrix and of the matrix without the first
  row and column;
* `dens_cons_le`: the estimate of the integrand;
* `abs_le_of_dropOk`: **the bound of a function**.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm QED.DimReg.LineBound
open QED.Algebra.CompactCert (dgt)
open scoped ENNReal

namespace QED.FourLoop.LoopA

/-! ### The matrix without the first row and column -/

section Mat

variable {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

theorem mul_det_le (hA : A.PosDef) {x₀ : ℝ} (h : ∀ y, x₀ * y 0 ^ 2 ≤ y ⬝ᵥ A *ᵥ y) :
    x₀ * (A.submatrix Fin.succ Fin.succ).det ≤ A.det := by
  have hU : IsUnit A.det := hA.det_pos.ne'.isUnit
  have h1 := h (A⁻¹ *ᵥ Pi.single 0 1)
  have h2 : (A⁻¹ *ᵥ Pi.single 0 1) 0 = A⁻¹ 0 0 := by simp
  rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, h2, dotProduct_single, h2, mul_one] at h1
  have h3 : 0 < A⁻¹ 0 0 := hA.inv.diag_pos
  have h4 : A⁻¹ 0 0 = A.det⁻¹ * (A.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero]
  have h5 : x₀ * A⁻¹ 0 0 ≤ 1 := by nlinarith
  rw [h4, mul_left_comm, inv_mul_le_iff₀ hA.det_pos, mul_one] at h5
  exact h5

end Mat

/-! ### The integrand -/

section Drop

variable {L m : ℕ}

/-- The matrix of the lines. -/
@[expose] noncomputable def matQ (L m : ℕ) (V : List (List ℤ)) (x : Fin m → ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  ∑ i, x i • vecMulVec (lineVec L m V i) (lineVec L m V i)

theorem matQ_apply (V : List (List ℤ)) (x : Fin m → ℝ) (a b : Fin (L + 1)) :
    matQ L m V x a b = ∑ i, x i * (lineVec L m V i a * lineVec L m V i b) := by
  rw [matQ, Matrix.sum_apply]
  rfl

theorem dens_eq (V : List (List ℤ)) (bk : List ℕ) (h : ℕ → ℕ) (x : Fin m → ℝ) :
    GaussCert.dens L m V bk h (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 x =
      (∏ i, x i ^ ((h i : ℝ) / 2 - 1)) * ((loopBlock (matQ L m V x)).det ^ 2)⁻¹ *
        Real.exp (-(∑ i : Fin m, (if bk.getD i 0 = 0 then 1 else 0) * x i +
          shellExp (matQ L m V x))) := by
  have h2 : ∑ i ∈ (elec m bk)ᶜ, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i =
      ∑ i : Fin m, (if bk.getD i 0 = 0 then (1 : ℝ) else 0) * x i :=
    sum_subset (subset_univ _) fun i _ hi => by
      rw [mem_compl, not_not, elec, mem_filter] at hi
      rw [hi.2]
      simp
  have h3 (z : ℝ) : z ^ (-(((2 : ℕ) : ℝ) / (1 : ℕ))) = (z ^ 2)⁻¹ := by
    rw [Nat.cast_one, div_one, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]
  rw [GaussCert.dens, h2, h3, Nat.cast_one, div_one, one_mul]
  rfl

/-- The lines without the first line and without the first loop momentum. -/
@[expose] def dropVec (V : List (List ℤ)) : List (List ℤ) := V.tail.map List.tail

theorem lineVec_dropVec (V : List (List ℤ)) (i : Fin m) (j : Fin (L + 1)) :
    lineVec L m (dropVec V) i j = lineVec (L + 1) (m + 1) V i.succ j.succ := by
  have h1 (l : List ℤ) (n : ℕ) : l.tail.getD n 0 = l.getD (n + 1) 0 := by cases l <;> simp
  have h2 (l : List (List ℤ)) (n : ℕ) : (l.map List.tail).getD n [] = (l.getD n []).tail := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[n]? <;> simp
  have h3 : V.tail.getD i [] = V.getD (i + 1) [] := by cases V <;> simp
  rw [lineVec, lineVec, dropVec, h2, h3, h1]
  rfl

/-- **The estimate of the integrand.** -/
theorem dens_cons_le {V : List (List ℤ)} {bk : List ℕ} {h : ℕ → ℕ}
    (hV : ∀ j : Fin (L + 2), lineVec (L + 1) (m + 1) V 0 j = if j = 0 then 1 else 0)
    (hbk : bk.getD 0 0 = 1) {x₀ : ℝ} (hx₀ : 0 < x₀) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hU : 0 < (loopBlock (matQ (L + 1) (m + 1) V (Fin.cons x₀ x))).det) :
    GaussCert.dens (L + 1) (m + 1) V bk h (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1
      (Fin.cons x₀ x) ≤ x₀ ^ ((h 0 : ℝ) / 2 - 1 - 2) *
        GaussCert.dens L m (dropVec V) bk.tail (fun i => h (i + 1)) (1 / (1 : ℕ))
          (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 x := by
  set Q := matQ (L + 1) (m + 1) V (Fin.cons x₀ x) with hQ
  set R := matQ L m (dropVec V) x with hR
  have hform (y : Fin (L + 1) → ℝ) : y ⬝ᵥ loopBlock Q *ᵥ y = x₀ * y 0 ^ 2 +
      ∑ i, x i * (DimReg.loopVec (lineVec (L + 1) (m + 1) V i.succ) ⬝ᵥ y) ^ 2 := by
    have h1 : DimReg.loopVec (lineVec (L + 1) (m + 1) V 0) ⬝ᵥ y = y 0 := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp [DimReg.loopVec, hV]
    rw [hQ, matQ, dotProduct_loopBlock_sum, Fin.sum_univ_succ, h1]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hsymm : Q.IsSymm := by
    rw [hQ, matQ, IsSymm, transpose_sum]
    exact sum_congr rfl fun i _ => by rw [transpose_smul, transpose_vecMulVec]
  have hA : (loopBlock Q).PosDef := by
    have h1 : (loopBlock Q).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact congrArg (fun M => loopBlock M) hsymm
      · rw [star_trivial, hform]
        exact add_nonneg (mul_nonneg hx₀.le (sq_nonneg _))
          (sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _))
    exact h1.posDef_iff_det_ne_zero.2 hU.ne'
  have hent (a b : Fin (L + 1)) : Q a.succ b.succ = R a b := by
    rw [hQ, hR, matQ_apply, matQ_apply, Fin.sum_univ_succ, hV]
    simp [lineVec_dropVec]
  have hsub : (loopBlock Q).submatrix Fin.succ Fin.succ = loopBlock R :=
    Matrix.ext fun a b => hent a.castSucc b.castSucc
  have hB : (loopBlock R).PosDef := hsub ▸ hA.submatrix (Fin.succ_injective _)
  -- the determinant
  have hdet : x₀ * (loopBlock R).det ≤ (loopBlock Q).det := by
    rw [← hsub]
    refine mul_det_le hA fun y => ?_
    rw [hform]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _))
  -- the exponent
  have hexp : shellExp R ≤ shellExp Q := by
    set b : Fin L → ℝ := fun i => R i.castSucc (Fin.last L) with hb
    set z := (loopBlock R)⁻¹ *ᵥ b with hz
    have h1 : b ⬝ᵥ z = shellExp R := by rw [shellExp, schur, sub_sub_cancel]
    have h2 : loopBlock R *ᵥ z = b := by
      rw [hz, mulVec_mulVec, mul_nonsing_inv _ hB.det_pos.ne'.isUnit, one_mulVec]
    have h3 := sq_dotProduct_le_shellExp hsymm hA (Fin.cons 0 z)
    have h4 : (Fin.cons 0 z : Fin (L + 1) → ℝ) ⬝ᵥ (fun i => Q i.castSucc (Fin.last (L + 1))) =
        shellExp R := by
      rw [← h1, dotProduct_comm b z, dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
      exact sum_congr rfl fun i _ => congrArg _ (hent i.castSucc (Fin.last L))
    have h5 : (Fin.cons 0 z : Fin (L + 1) → ℝ) ⬝ᵥ loopBlock Q *ᵥ Fin.cons 0 z = shellExp R := by
      have h6 : z ⬝ᵥ loopBlock R *ᵥ z = shellExp R := by rw [h2, dotProduct_comm, h1]
      rw [← h6, ← hsub, dotProduct, dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
      refine sum_congr rfl fun i _ => congrArg _ ?_
      rw [mulVec, mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
      simp
    rw [h4, h5] at h3
    rcases (shellExp_nonneg hB).eq_or_lt with h6 | h6
    · rw [← h6]
      exact shellExp_nonneg hA
    · rw [sq] at h3
      exact le_of_mul_le_mul_left h3 h6
  -- the product
  have hD := hB.det_pos
  have h1 : ((loopBlock Q).det ^ 2)⁻¹ ≤ (x₀ ^ 2)⁻¹ * ((loopBlock R).det ^ 2)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hdet 2)
  have h2 : ∑ i : Fin (m + 1), (if bk.getD i 0 = 0 then (1 : ℝ) else 0) *
      (Fin.cons x₀ x : Fin (m + 1) → ℝ) i =
        ∑ i : Fin m, (if bk.tail.getD i 0 = 0 then (1 : ℝ) else 0) * x i := by
    rw [Fin.sum_univ_succ, Fin.val_zero, hbk]
    simp
  have h3 : x₀ ^ ((h 0 : ℝ) / 2 - 1 - 2) = x₀ ^ ((h 0 : ℝ) / 2 - 1) * (x₀ ^ 2)⁻¹ := by
    rw [Real.rpow_sub hx₀, Real.rpow_two, div_eq_mul_inv]
  have h4 : 0 ≤ ∏ i, x i ^ ((h (i + 1) : ℝ) / 2 - 1) :=
    prod_nonneg fun i _ => Real.rpow_nonneg (hx i).le _
  rw [dens_eq, dens_eq, h2, h3, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  calc _ ≤ x₀ ^ ((h 0 : ℝ) / 2 - 1) * (∏ i : Fin m, x i ^ ((h (i + 1) : ℝ) / 2 - 1)) *
        ((x₀ ^ 2)⁻¹ * ((loopBlock R).det ^ 2)⁻¹) *
          Real.exp (-(∑ i : Fin m, (if bk.tail.getD i 0 = 0 then (1 : ℝ) else 0) * x i +
            shellExp R)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_ (Real.exp_pos _).le
          (by positivity)
        exact Real.exp_le_exp.2 (by linarith)
    _ = _ := by ring

/-- **The integral over the first parameter** has the value `1`. -/
theorem lintegral_gamma {p : ℕ} (hp : 0 < p) (hp1 : p ≤ 2) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (T ^ p * Real.exp (-(T * x)) * x ^ ((p : ℝ) - 1)) =
      1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (p : ℝ) - 1) (p := 1) (by linarith)
    one_pos hT
  simp only [Real.rpow_one, neg_mul] at h1
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi hp0 hT
  have h3 : Real.Gamma (p : ℝ) = 1 := by
    interval_cases p <;> norm_num
  have h4 (x : ℝ) : T ^ p * Real.exp (-(T * x)) * x ^ ((p : ℝ) - 1) =
      T ^ p * (x ^ ((p : ℝ) - 1) * Real.exp (-(T * x))) := by ring
  simp only [h4]
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      have : (0 : ℝ) < x := hx
      positivity), integral_const_mul, h2, h3, mul_one, Real.rpow_natCast, one_div, inv_pow,
    mul_inv_cancel₀ (pow_pos hT p).ne', ENNReal.ofReal_one]

/-- The integral over the first parameter and over the others. -/
theorem lintegral_orth_succ {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in orth (Fin (m + 1)), F x =
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x in orth (Fin m), F (Fin.cons y x) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h1 (p : ℝ × (Fin m → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p =
        Fin.cons p.1 p.2 := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
      orth (Fin (m + 1)) = Set.Ioi 0 ×ˢ orth (Fin m) := by
    ext p
    rw [Set.mem_preimage, h1, mem_orth, Fin.forall_fin_succ, Set.mem_prod, mem_orth]
    simp
  have h3 := h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _) F
    (orth (Fin (m + 1)))
  rw [h2] at h3
  have h4 : Measurable fun p : ℝ × (Fin m → ℝ) => F (Fin.cons p.1 p.2) := hF.comp measurable_cons
  simp only [h1] at h3
  rw [← h3, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ h4.aemeasurable]

/-- **The bound of the integral** with the factor for the first line. -/
theorem lintegral_dens_le {V : List (List ℤ)} {bk : List ℕ} {h : ℕ → ℕ}
    (hV : ∀ j : Fin (L + 2), lineVec (L + 1) (m + 1) V 0 j = if j = 0 then 1 else 0)
    (hbk : bk.getD 0 0 = 1) (hU : ∀ x ∈ orth (Fin (m + 1)),
      0 < (loopBlock (matQ (L + 1) (m + 1) V x)).det) {p : ℕ} (hp : 0 < p) (hp1 : p ≤ 2)
    (h0 : h 0 = 2 * (p + 2)) {cs : List RegCert}
    (hg : geoAll L m (dropVec V) bk.tail cs = true) {v : ℕ}
    (hv : valAll L m (dropVec V) cs (fun i => h (i + 1)) 1 2 1 0 = some v) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in orth (Fin (m + 1)), ENNReal.ofReal (T ^ p * (Real.exp (-(T * x 0)) *
      GaussCert.dens (L + 1) (m + 1) V bk h (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 x)) ≤
        ENNReal.ofReal (ofUnit v) := by
  have hm : Measurable fun x : Fin (m + 1) → ℝ => ENNReal.ofReal (T ^ p * (Real.exp (-(T * x 0)) *
      GaussCert.dens (L + 1) (m + 1) V bk h (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 x)) :=
    (((by fun_prop : Measurable fun x : Fin (m + 1) → ℝ => Real.exp (-(T * x 0))).mul
      (measurable_dens _ _ _ _)).const_mul _).ennreal_ofReal
  have h1 := lintegral_orth_le hg one_pos one_pos hv le_rfl
  rw [Real.one_rpow, mul_one] at h1
  have h2 : (h 0 : ℝ) / 2 - 1 - 2 = (p : ℝ) - 1 := by
    rw [h0]
    push_cast
    ring
  have h3 (y : ℝ) (hy : 0 < y) : ∫⁻ x in orth (Fin m), ENNReal.ofReal (T ^ p *
      (Real.exp (-(T * (Fin.cons y x : Fin (m + 1) → ℝ) 0)) * GaussCert.dens (L + 1) (m + 1) V bk h
        (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 (Fin.cons y x))) ≤
      ENNReal.ofReal (T ^ p * Real.exp (-(T * y)) * y ^ ((p : ℝ) - 1)) *
        ENNReal.ofReal (ofUnit v) := by
    refine le_trans (setLIntegral_mono' measurableSet_orth fun x hx => ?_)
      ((lintegral_const_mul _ (measurable_dens _ _ _ _).ennreal_ofReal).le.trans
        (mul_le_mul_right h1 _))
    have hx' := mem_orth.1 hx
    have hy' : (Fin.cons y x : Fin (m + 1) → ℝ) ∈ orth (Fin (m + 1)) := by
      rw [mem_orth, Fin.forall_fin_succ]
      exact ⟨by simpa using hy, fun i => by simpa using hx' i⟩
    rw [← ENNReal.ofReal_mul (by positivity), Fin.cons_zero, ← h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, mul_assoc (T ^ p * _)]
    exact mul_le_mul_of_nonneg_left (dens_cons_le hV hbk hy hx' (hU _ hy')) (by positivity)
  rw [lintegral_orth_succ hm]
  refine (setLIntegral_mono' measurableSet_Ioi h3).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_gamma hp hp1 hT, one_mul]

end Drop

/-! ### The functions -/

variable {κ : ℕ} {e : ConvCert × ℕ}

/-- **The check of a bound with one loop less**: the first line has the constant `T` and the first
loop momentum, and its power is `p + 2`. -/
@[expose] def dropOk (κ p : ℕ) (e : ConvCert × ℕ) (B : ℕ) (cs : List RegCert) : Bool :=
  let k := κ / 16 ^ 14
  let on := e.1.on
  let n := on.length - 1
  ((Nat.blt 0 p && Nat.ble p 2) &&
    (decide (((prob.sec k).var (on.getD 0 0)).b = 1) &&
      decide (((prob.sec k).var (on.getD 0 0)).u = [1, 0, 0, 0, 0]))) &&
  ((on.all (fun i => normalZero prob.L ((prob.sec k).var i)) &&
    (Nat.beq ((IntCert.kinds k on).getD 0 0) 1 &&
      Nat.beq (IntCert.powNum κ on 0 0) (2 * (p + 2)))) &&
    (geoAll 3 n (dropVec (IntCert.vecs k on)) (IntCert.kinds k on).tail cs &&
      match valAll 3 n (dropVec (IntCert.vecs k on)) cs (fun i => IntCert.powNum κ on 0 (i + 1))
        1 2 1 0 with
      | some v => Nat.ble v (B * (unit * facOf κ on))
      | none => false))

/-- **The bound of a function with one loop less.** -/
theorem abs_le_of_dropOk {p B : ℕ} {cs : List RegCert} (h : certOk κ e = true)
    (hb : dropOk κ p e B cs = true) {T : ℝ} (hT : 0 < T) :
    |T ^ p * labVal T κ| ≤ B * if T ≤ 1 then 1 else T ^ p := by
  obtain ⟨k, hl, hm, hk, hc, h1, h2, h3⟩ := label_facts h
  have hmass := massSum_eq_first hl h1 hm
  obtain ⟨⟨on, jb, w, z, c⟩, q⟩ := e
  cases on with
  | nil => simp at hm
  | cons i₀ l =>
  simp only [dropOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hk] at hb
  obtain ⟨⟨⟨hp, hp1⟩, hb1, hu⟩, ⟨hn, hk0, h0⟩, hg, h7⟩ := hb
  replace hp := Nat.le_of_ble_eq_true hp
  replace hp1 := Nat.le_of_ble_eq_true hp1
  replace hk0 := Nat.eq_of_beq_eq_true hk0
  replace h0 := Nat.eq_of_beq_eq_true h0
  split at h7
  swap
  · simp at h7
  next v hv =>
  replace h7 := Nat.le_of_ble_eq_true h7
  have hP := Families.shell k
  have hbase := (conv0_of_convOk hP hl hc).base
  set f := lineEmb hl with hf
  have hdens (x : Fin (l.length + 1) → ℝ) : lineDens prob k f (powers κ f) 4 x =
      GaussCert.dens (3 + 1) (l.length + 1) (IntCert.vecs k (i₀ :: l)) (IntCert.kinds k (i₀ :: l))
        (IntCert.powNum κ (i₀ :: l) 0) (1 / (1 : ℕ)) (((2 : ℕ) : ℝ) / (1 : ℕ)) 1 x := by
    have h8 : powers κ f = fun i : Fin (l.length + 1) =>
        (IntCert.powNum κ (i₀ :: l) 0 i : ℝ) / 2 := by
      funext i
      rw [IntCert.powNum_add hl (Nat.zero_le _) h2 i]
      simp
    have h9 : ((2 : ℕ) : ℝ) / (1 : ℕ) = 4 / 2 := by norm_num
    rw [h8, h9]
    exact lineDens_eq_dens hP (fun i => hn _ (List.getElem_mem i.2)) (IntCert.getD_vecs hl)
      (IntCert.getD_kinds hl) _ 4 x
  have hV (j : Fin (3 + 2)) : lineVec (3 + 1) (l.length + 1) (IntCert.vecs k (i₀ :: l)) 0 j =
      if j = 0 then 1 else 0 := by
    have h8 : (IntCert.vecs k (i₀ :: l)).getD ((0 : Fin (l.length + 1)) : ℕ) [] =
        [1, 0, 0, 0, 0] := hu
    rw [lineVec, h8]
    fin_cases j <;> simp
  have h8 := lintegral_dens_le (h := IntCert.powNum κ (i₀ :: l) 0) hV hk0 (fun x hx => by
    have h9 := det_pos_zero hP hbase hx
    rw [Q_eq_lineVec hP (IntCert.getD_vecs hl)] at h9
    exact h9) hp hp1 h0 hg hv hT
  set F : (Fin (l.length + 1) → ℝ) → ℝ := fun x =>
    T ^ p * (Real.exp (-(T * massSum prob k f x)) * lineDens prob k f (powers κ f) 4 x) with hF
  have h9 : ∫⁻ x in orth (Fin (l.length + 1)), ENNReal.ofReal (F x) ≤
      ENNReal.ofReal (ofUnit v) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h8
    rw [← hdens]
    exact congrArg (fun z => ENNReal.ofReal (T ^ p * (Real.exp (-(T * z)) *
      lineDens prob k f (powers κ f) 4 x))) (hmass hb1 x)
  have h10 : ∀ x ∈ orth (Fin (l.length + 1)), 0 ≤ F x := fun x hx =>
    mul_nonneg (pow_nonneg hT.le p) (mul_nonneg (Real.exp_pos _).le
      (lineDens_nonneg hP hbase _ _ hx))
  have hmeas : Measurable F := by
    have h11 : Measurable fun x : Fin (l.length + 1) → ℝ => massSum prob k f x := by
      unfold massSum
      fun_prop
    exact ((Real.measurable_exp.comp (h11.const_mul T).neg).mul
      (measurable_lineDens _ _)).const_mul _
  have h11 : ∫ x in orth (Fin (l.length + 1)), F x ≤ ofUnit v := by
    rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_orth).mono h10)
      hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (ofUnit_nonneg v) h9
  have h12 : 0 ≤ ∫ x in orth (Fin (l.length + 1)), F x := setIntegral_nonneg measurableSet_orth h10
  have h13 : T ^ p * labInt prob k κ f T =
      labFac κ f * ∫ x in orth (Fin (l.length + 1)), F x := by
    rw [labInt, mul_left_comm, ← integral_const_mul]
    rfl
  have hFac : (0 : ℝ) < facOf κ (i₀ :: l) := by exact_mod_cast facOf_pos κ _
  have hu : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  have h14 : labFac κ f * ∫ x in orth (Fin (l.length + 1)), F x ≤ B := by
    rw [labFac_eq, inv_mul_le_iff₀ hFac]
    refine h11.trans ?_
    rw [ofUnit, div_le_iff₀ hu]
    have h15 : (v : ℝ) ≤ B * (unit * facOf κ (i₀ :: l)) := by exact_mod_cast h7
    linarith
  rw [h3 T hT, h13, abs_of_nonneg (mul_nonneg (labFac_nonneg κ f) h12)]
  refine h14.trans (le_mul_of_one_le_right (Nat.cast_nonneg B) ?_)
  split
  · exact le_rfl
  · next h => exact one_le_pow₀ (not_le.1 h).le

end QED.FourLoop.LoopA

end
