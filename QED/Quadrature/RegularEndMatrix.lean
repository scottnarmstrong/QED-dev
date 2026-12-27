/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEnd
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

/-!
# Weighted bounds of matrices and matrix powers with logarithms

Matrices are bounded in the norm which belongs to a positive weight `w`. For a nilpotent matrix `L`
the matrix `grow L m t = ∑ k < m, t ^ k / k! L ^ k` is the exponential of `t L`, and
`flow e L m x`, the product of the diagonal matrix of the powers `x ^ e i` with `grow L m (log x)`,
solves `x Y' = Λ(x) Y` with the matrix `Λ(x) i j = e i δ i j + L i j x ^ (e i - e j)`.
-/

@[expose] public section

open Real Finset Matrix
namespace QED.Quadrature.RegularEnd
noncomputable section

variable {n : ℕ} {w : Fin n → ℝ} {A B : Matrix (Fin n) (Fin n) ℝ} {a c : ℝ}

/-! ### Bounds with a weight -/

/-- The matrix `A` has the norm at most `c` for the weight `w`. -/
def Op (w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  ∀ i, ∑ j, |A i j| * w j ≤ c * w i

/-- The row `l` has the norm at most `c` for the weight `w`. -/
def RowOp (w : Fin n → ℝ) (l : Fin n → ℝ) (c : ℝ) : Prop := ∑ j, |l j| * w j ≤ c

theorem Op.mono (h : Op w A a) (hw : ∀ i, 0 < w i) (hac : a ≤ c) : Op w A c := fun i =>
  (h i).trans (mul_le_mul_of_nonneg_right hac (hw i).le)

theorem Op.add (h : Op w A a) (h' : Op w B c) (hw : ∀ i, 0 < w i) : Op w (A + B) (a + c) := by
  intro i
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h i) (h' i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw j).le

theorem Op.zero : Op w (0 : Matrix (Fin n) (Fin n) ℝ) 0 := fun i => by simp

theorem Op.one : Op w (1 : Matrix (Fin n) (Fin n) ℝ) 1 := fun i => by
  rw [sum_eq_single i (fun j _ hj => by rw [one_apply_ne' hj, abs_zero, zero_mul]) (by simp)]
  simp

theorem Op.smul (h : Op w A a) (r : ℝ) : Op w (r • A) (|r| * a) := fun i => by
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg r)

theorem Op.neg (h : Op w A a) : Op w (-A) a := fun i => by simpa using h i

theorem Op.sum {ι : Type*} {s : Finset ι} {A : ι → Matrix (Fin n) (Fin n) ℝ} {a : ι → ℝ}
    (h : ∀ k ∈ s, Op w (A k) (a k)) (hw : ∀ i, 0 < w i) : Op w (∑ k ∈ s, A k) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Op.zero
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hw

theorem RowOp.vecMul {l : Fin n → ℝ} (h : RowOp w l c) (h' : Op w A a) (hw : ∀ i, 0 < w i)
    (ha : 0 ≤ a) : RowOp w (l ᵥ* A) (c * a) := by
  calc ∑ j, |(l ᵥ* A) j| * w j ≤ ∑ j, ∑ k, |l k| * |A k j| * w j := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw j).le
        change |∑ k, l k * A k j| ≤ _
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => (abs_mul _ _).le)
    _ = ∑ k, |l k| * ∑ j, |A k j| * w j := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ k, |l k| * (a * w k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h' k) (abs_nonneg _)
    _ = a * ∑ k, |l k| * w k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ c * a := by rw [mul_comm c]; exact mul_le_mul_of_nonneg_left h ha

/-- A product with another weight in the middle. -/
theorem Op.mul_mid {v : Fin n → ℝ} (h : ∀ i, ∑ j, |A i j| * v j ≤ a * w i)
    (h' : ∀ i, ∑ j, |B i j| * w j ≤ c * v i) (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) :
    Op w (A * B) (a * c) := fun i => by
  calc ∑ j, |(A * B) i j| * w j ≤ ∑ j, ∑ k, |A i k| * |B k j| * w j := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw j).le
        rw [mul_apply]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => (abs_mul _ _).le)
    _ = ∑ k, |A i k| * ∑ j, |B k j| * w j := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ k, |A i k| * (c * v k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h' k) (abs_nonneg _)
    _ = c * ∑ k, |A i k| * v k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ c * (a * w i) := mul_le_mul_of_nonneg_left (h i) hc
    _ = a * c * w i := by ring

/-- A row times a matrix with another weight in the middle. -/
theorem RowOp.vecMul_mid {v l : Fin n → ℝ} (h : ∑ i, |l i| * v i ≤ a)
    (h' : ∀ i, ∑ j, |B i j| * w j ≤ c * v i) (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) :
    RowOp w (l ᵥ* B) (a * c) := by
  calc ∑ j, |(l ᵥ* B) j| * w j ≤ ∑ j, ∑ k, |l k| * |B k j| * w j := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hw j).le
        change |∑ k, l k * B k j| ≤ _
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => (abs_mul _ _).le)
    _ = ∑ k, |l k| * ∑ j, |B k j| * w j := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ k, |l k| * (c * v k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h' k) (abs_nonneg _)
    _ = c * ∑ k, |l k| * v k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ a * c := by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left h hc

theorem Op.mul (h : Op w A a) (h' : Op w B c) (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) :
    Op w (A * B) (a * c) := fun i => by
  have := RowOp.vecMul (l := A i) (c := a * w i) (h i) h' hw hc
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
  rfl

theorem RowOp.add {l l' : Fin n → ℝ} (h : RowOp w l a) (h' : RowOp w l' c)
    (hw : ∀ i, 0 < w i) : RowOp w (l + l') (a + c) := by
  refine le_trans ?_ (add_le_add h h')
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw j).le

theorem RowOp.smul {l : Fin n → ℝ} (h : RowOp w l a) (r : ℝ) : RowOp w (r • l) (|r| * a) := by
  simp only [RowOp, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg r)

theorem RowOp.mono {l : Fin n → ℝ} (h : RowOp w l a) (hac : a ≤ c) : RowOp w l c := le_trans h hac

theorem RowOp.sum {ι : Type*} {s : Finset ι} {l : ι → Fin n → ℝ} {a : ι → ℝ}
    (h : ∀ k ∈ s, RowOp w (l k) (a k)) (hw : ∀ i, 0 < w i) :
    RowOp w (∑ k ∈ s, l k) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RowOp]
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hw

/-- **A perturbation of the identity** of norm `a < 1` is invertible, and the inverse has the norm
at most `1 / (1 - a)`. -/
theorem Op.inverse (h : Op w A a) (hw : ∀ i, 0 < w i) (ha : a < 1) :
    (1 + A) * (1 + A)⁻¹ = 1 ∧ (1 + A)⁻¹ * (1 + A) = 1 ∧ Op w (1 + A)⁻¹ (1 - a)⁻¹ := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, fun i => (hn.false i).elim⟩
  have hdet : IsUnit (1 + A).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |v i| / w i) univ_nonempty
    have hv1 : v i = -(A *ᵥ v) i := by
      have := congrFun hv0 i
      rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at this
      linarith
    have h1 : |v i| ≤ |v i| / w i * (a * w i) := by
      calc |v i| = |∑ j, A i j * v j| := by rw [hv1, abs_neg]; rfl
        _ ≤ ∑ j, |A i j| * |v j| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => abs_mul _ _)
        _ ≤ ∑ j, |A i j| * (|v i| / w i * w j) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← div_le_iff₀ (hw j)]; exact hi j (mem_univ j)
        _ = |v i| / w i * ∑ j, |A i j| * w j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h i) (div_nonneg (abs_nonneg _) (hw i).le)
    have h2 : |v i| / w i * (a * w i) = a * |v i| := by have := (hw i).ne'; field_simp
    have h3 : |v i| = 0 := by nlinarith [abs_nonneg (v i)]
    refine hv (funext fun j => ?_)
    have h4 := hi j (mem_univ j)
    rw [h3, zero_div, div_le_iff₀ (hw j), zero_mul] at h4
    exact abs_nonpos_iff.mp h4
  have e1 := mul_nonsing_inv (1 + A) hdet
  refine ⟨e1, nonsing_inv_mul (1 + A) hdet, ?_⟩
  set N := (1 + A)⁻¹
  have e2 : N = 1 + -(A * N) := by
    rw [add_mul, one_mul] at e1
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq]; exact e1
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => (∑ j, |N i j| * w j) / w i) univ_nonempty
  set R := (∑ j, |N i j| * w j) / w i
  have hR : 0 ≤ R :=
    div_nonneg (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j).le) (hw i).le
  have hN : Op w N R := fun k => by
    have := hi k (mem_univ k)
    rwa [div_le_iff₀ (hw k)] at this
  have h5 := (Op.one.add ((h.mul hN hw hR).neg) hw) i
  rw [← e2] at h5
  have h6 : R ≤ 1 + a * R := by
    change (∑ j, |N i j| * w j) / w i ≤ _
    rwa [div_le_iff₀ (hw i)]
  refine hN.mono hw ?_
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

/-! ### The exponential of a nilpotent matrix -/

/-- The first `m` terms of the exponential of `t L`. -/
def grow (L : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ range m, (t ^ k / k.factorial) • L ^ k

variable {L : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}

theorem grow_zero (hm : 0 < m) : grow L m 0 = 1 := by
  rw [grow, sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, zero_div, zero_smul])
    fun h => absurd (mem_range.mpr hm) h]
  simp

theorem grow_comm (t : ℝ) : L * grow L m t = grow L m t * L := by
  simp only [grow, mul_sum, sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← pow_succ, ← pow_succ']

theorem grow_deriv (hL : L ^ m = 0) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun t => grow L m t i j) ((L * grow L m t) i j) t := by
  have e (t : ℝ) : grow L m t i j = ∑ k ∈ range m, t ^ k / k.factorial * (L ^ k) i j := by
    simp only [grow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h : HasDerivAt (fun t => ∑ k ∈ range m, t ^ k / k.factorial * (L ^ k) i j)
      (∑ k ∈ range m, k * t ^ (k - 1) / k.factorial * (L ^ k) i j) t :=
    HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow k t).div_const _).mul_const _
  refine (h.congr_of_eventuallyEq (.of_forall e)).congr_deriv ?_
  rcases m with _ | m
  · simp [grow]
  · rw [sum_range_succ']
    simp only [grow, mul_sum, Matrix.mul_smul, ← pow_succ', Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [sum_range_succ (n := m), hL]
    simp only [Matrix.zero_apply, mul_zero, add_zero, Nat.cast_zero, zero_mul, zero_div]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

theorem grow_inverse (hm : 0 < m) (hL : L ^ m = 0) (t : ℝ) : grow L m t * grow L m (-t) = 1 := by
  ext i j
  have h (t : ℝ) : HasDerivAt (fun t => (grow L m t * grow L m (-t)) i j) 0 t := by
    have h₁ : HasDerivAt (fun t => ∑ k, grow L m t i k * grow L m (-t) k j)
        (∑ k, ((L * grow L m t) i k * grow L m (-t) k j +
          grow L m t i k * -(L * grow L m (-t)) k j)) t := by
      refine HasDerivAt.fun_sum fun k _ => (grow_deriv hL t i k).mul ?_
      have := (grow_deriv hL (-t) k j).comp t (hasDerivAt_neg t)
      exact this.congr_deriv (by ring)
    refine (h₁.congr_of_eventuallyEq (.of_forall fun t => mul_apply)).congr_deriv ?_
    have e : L * grow L m t * grow L m (-t) - grow L m t * (L * grow L m (-t)) = 0 := by
      rw [grow_comm, Matrix.mul_assoc, sub_self]
    have := congrFun (congrFun e i) j
    simp only [Matrix.sub_apply, mul_apply, Matrix.zero_apply] at this
    rw [sum_add_distrib, ← this, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mul_apply, mul_neg]
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  rw [this, neg_zero, grow_zero hm, one_mul]

/-- The norm of the exponential, with an arbitrarily small rate `θ`. -/
theorem grow_bound {θ : ℝ} {a : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hθ : 0 < θ)
    (ha : ∀ k < m, 0 ≤ a k) (h : ∀ k < m, Op w (L ^ k) (a k)) (t : ℝ) :
    Op w (grow L m t) ((∑ k ∈ range m, a k / θ ^ k) * exp (θ * |t|)) := by
  rw [sum_mul]
  refine Op.sum (fun k hk => ?_) hw
  have hk' := mem_range.mp hk
  refine ((h k hk').smul _).mono hw ?_
  have h₁ := pow_div_factorial_le_exp (θ * |t|) (by positivity) k
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < k.factorial)]
  have h₂ : |t| ^ k / k.factorial = (θ * |t|) ^ k / k.factorial / θ ^ k := by
    rw [mul_pow]; field_simp
  rw [h₂]
  calc (θ * |t|) ^ k / k.factorial / θ ^ k * a k = (θ * |t|) ^ k / k.factorial * (a k / θ ^ k) := by
        ring
    _ ≤ exp (θ * |t|) * (a k / θ ^ k) :=
        mul_le_mul_of_nonneg_right h₁ (div_nonneg (ha k hk') (by positivity))
    _ = _ := mul_comm _ _

/-! ### Powers with logarithms -/

variable {e : Fin n → ℝ} {x : ℝ}

/-- The diagonal matrix of the powers `x ^ e i`. -/
def pows (e : Fin n → ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => x ^ e i

/-- The matrix `Λ(x) i j = e i δ i j + L i j x ^ (e i - e j)`. -/
def resonant (e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal e + of fun i j => L i j * x ^ (e i - e j)

/-- The matrix `x ^ e exp (L log x)`. -/
def flow (e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := pows e x * grow L m (log x)

/-- The inverse of `flow`. -/
def back (e : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := grow L m (-log x) * pows (-e) x

theorem pows_mul (hx : 0 < x) : pows e x * pows (-e) x = 1 := by
  rw [pows, pows, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [Pi.neg_apply, ← rpow_add hx, add_neg_cancel, rpow_zero]

theorem pows_mul' (hx : 0 < x) : pows (-e) x * pows e x = 1 := by
  simpa using pows_mul (e := -e) hx

theorem flow_back (hm : 0 < m) (hL : L ^ m = 0) (hx : 0 < x) :
    flow e L m x * back e L m x = 1 := by
  rw [flow, back, Matrix.mul_assoc, ← Matrix.mul_assoc (grow L m _), grow_inverse hm hL,
    Matrix.one_mul, pows_mul hx]

theorem back_flow (hm : 0 < m) (hL : L ^ m = 0) (hx : 0 < x) :
    back e L m x * flow e L m x = 1 := mul_eq_one_comm.mp (flow_back hm hL hx)

theorem back_one (hm : 0 < m) : back e L m 1 = 1 := by
  rw [back, log_one, neg_zero, grow_zero hm, Matrix.one_mul, pows]
  simp

theorem resonant_eq (hx : 0 < x) :
    resonant e L x = diagonal e + pows e x * L * pows (-e) x := by
  rw [resonant]
  congr 1
  ext i j
  rw [of_apply, pows, pows, mul_diagonal, diagonal_mul, Pi.neg_apply, sub_eq_add_neg,
    rpow_add hx]
  ring

/-- The derivative of the inverse. -/
theorem back_deriv (hL : L ^ m = 0) (hx : 0 < x) (i j : Fin n) :
    HasDerivAt (fun x => back e L m x i j) (-(x⁻¹ * (back e L m x * resonant e L x) i j)) x := by
  have h (x : ℝ) : back e L m x i j = grow L m (-log x) i j * x ^ (-e j) := by
    rw [back, pows, mul_diagonal, Pi.neg_apply]
  have h₁ : HasDerivAt (fun x => grow L m (-log x) i j)
      ((L * grow L m (-log x)) i j * -x⁻¹) x :=
    HasDerivAt.comp (h₂ := fun t => grow L m t i j) (h := fun x => -log x) x
      (grow_deriv hL (-log x) i j) (hasDerivAt_log hx.ne').neg
  have h₂ := hasDerivAt_rpow_const (x := x) (p := -e j) (Or.inl hx.ne')
  refine ((h₁.mul h₂).congr_of_eventuallyEq (.of_forall h)).congr_deriv ?_
  have e₁ : back e L m x * resonant e L x =
      grow L m (-log x) * diagonal e * pows (-e) x + grow L m (-log x) * L * pows (-e) x := by
    rw [resonant_eq hx, Matrix.mul_add, back]
    congr 1
    · rw [pows, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      ext k
      exact mul_comm _ _
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (pows (-e) x), pows_mul' hx,
        Matrix.mul_one]
  rw [e₁, grow_comm, Matrix.add_apply, pows, mul_diagonal, mul_diagonal, mul_diagonal,
    Pi.neg_apply, rpow_sub_one hx.ne']
  ring

end
end QED.Quadrature.RegularEnd
end
