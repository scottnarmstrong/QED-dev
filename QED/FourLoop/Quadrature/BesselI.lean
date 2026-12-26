/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive modified Bessel function I₀(2√r) and exponential series bounds -/

@[expose] public section

open MeasureTheory Real Set Filter Topology Finset
namespace QFT.FiveMass

noncomputable def coef (n : ℕ) (r : ℝ) := r^n/(n.factorial:ℝ)^2
noncomputable def J (r : ℝ) := ∑' n, coef n r

theorem has_exp (x : ℝ) : HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem trunc {x : ℝ} {N : ℕ} (hx : |x| / (N.succ:ℝ) ≤ 1/2) :
    |exp x - ∑ m ∈ range N, x^m/(m.factorial:ℝ)| ≤ |x|^N/N.factorial*2 := by
  have h := Complex.exp_bound' (x := (x:ℂ)) (n := N) (by simpa using hx)
  rw [← Complex.ofReal_exp] at h
  have he : (∑ m ∈ range N, (x:ℂ)^m/(m.factorial:ℂ)) =
      ((∑ m ∈ range N, x^m/(m.factorial:ℝ) : ℝ):ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real] at h
  exact h

theorem sq_sum {a : ℕ → ℝ} {A : ℝ} (ha : ∀ n, 0 ≤ a n) (hs : HasSum a A) :
    Summable (fun n => (a n)^2) ∧ (∑' n, (a n)^2) ≤ A^2 := by
  have h := hs.summable
  have hb : ∀ n, (a n)^2 ≤ A * a n := by
    intro n
    rw [sq]
    have he := h.le_tsum n (fun i _ => ha i)
    rw [hs.tsum_eq] at he
    exact mul_le_mul_of_nonneg_right he (ha n)
  have hi := Summable.of_nonneg_of_le (fun n => sq_nonneg (a n)) hb (h.mul_left A)
  exact ⟨hi,(hi.tsum_le_tsum hb (h.mul_left A)).trans_eq (by rw [tsum_mul_left,hs.tsum_eq,sq])⟩

theorem coef_sq {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    coef n r = ((√r)^n/(n.factorial:ℝ))^2 := by
  rw [coef,div_pow,← pow_mul,mul_comm n, pow_mul, Real.sq_sqrt hr]

theorem J_sum {r : ℝ} (hr : 0 ≤ r) : Summable (fun n => coef n r) := by
  simp_rw [coef_sq hr]
  exact (sq_sum (by intro n; positivity) (has_exp √r)).1

theorem J_le {r : ℝ} (hr : 0 ≤ r) : J r ≤ exp (2*√r) := by
  rw [J,two_mul,exp_add,← sq]
  simp_rw [coef_sq hr]
  exact (sq_sum (by intro n; positivity) (has_exp √r)).2

theorem J_pos {r : ℝ} (hr : 0 ≤ r) : 0 < J r := by
  refine lt_of_lt_of_le (a := (0:ℝ)) (b := coef 0 r) (by simp [coef]) ?_
  exact (J_sum hr).le_tsum _ fun n _ => by unfold coef; positivity

theorem J_measurable : Measurable J :=
  Measurable.tsum (L := .unconditional _ ) (f := fun n r => coef n r) fun _ => by
    unfold coef; fun_prop

theorem J_partial {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 25) :
    |J r - ∑ n ∈ range 50, coef n r| ≤ 1/10^45 := by
  have ht := (has_exp √r).summable
  let a := fun n : ℕ => (√r)^n/(n.factorial:ℝ)
  have h5 : √r ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he : HasSum (fun n => a (n+50)) (exp √r - ∑ n ∈ range 50, a n) := by
    have h := (summable_nat_add_iff 50).mpr ht
    rw [sub_eq_iff_eq_add.mpr (show exp √r = (∑' n, a (n+50)) + ∑ n ∈ range 50, a n from by
      rw [add_comm,← (has_exp √r).tsum_eq]
      exact (ht.sum_add_tsum_nat_add 50).symm)]
    exact h.hasSum
  have hb := (sq_sum (a := fun n => a (n+50)) (fun _ => by unfold a; positivity) he).2
  have htr := trunc (x := √r) (N := 50) (by rw [abs_of_nonneg (sqrt_nonneg _)]; norm_num; linarith)
  rw [abs_of_nonneg (sqrt_nonneg _)] at htr
  have hbound : |exp √r - ∑ n ∈ range 50, a n| ≤ (5:ℝ)^50 / (50:ℕ).factorial*2 :=
    htr.trans (by gcongr)
  rw [J,← (J_sum hr).sum_add_tsum_nat_add 50,add_sub_cancel_left]
  simp_rw [coef_sq hr]
  rw [abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
  refine hb.trans ?_
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hbound 2).trans (by norm_num [Nat.factorial])

theorem J_bulk {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 25) : J r ≤ 10^5 := by
  have h5 : √r ≤ 5 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  calc
    J r ≤ exp (2*√r) := J_le hr
    _ ≤ exp ((10:ℕ)*1) := exp_le_exp.mpr (by norm_num; linarith)
    _ ≤ (3:ℝ)^10 := by rw [exp_nat_mul]; gcongr
    _ ≤ _ := by norm_num

end QFT.FiveMass
end
