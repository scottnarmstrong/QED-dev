/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualCheck
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Residuals on one panel

The polynomials are functions of `x = (t - c) / r` with `|x| ≤ 1`. The residual of the system
`P' = M P + f` with `M i j = N i j / (r D)` and `f i = F i / (r D)` is bounded in the form used for
regular intervals and for a singular end point `t = 0`, where `D` vanishes to first order. A
second finite test gives the lower bound of `|D|`.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset Set

noncomputable section

/-! ### A lower bound of the leading polynomial -/

/-- The sum of the absolute values of the coefficients after the one of index `z`. -/
def after (b z X n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => Nat.add s (cond (Nat.ble k z) 0
    (Nat.add (Nat.sub (digit b X k) (half b)) (Nat.sub (half b) (digit b X k))))) n

/-- The coefficients of index below `z` vanish. -/
def before (b X z : ℕ) : Bool :=
  Nat.rec true (fun k s => and (Nat.beq (digit b X k) (half b)) s) z

/-- The coefficient of index `z` exceeds the sum of the later ones by at least `δ`. -/
def lower (b z δ : ℕ) (D : Code) : Bool :=
  and (before b D.code z) (and (Nat.ble (Nat.add z 1) D.len)
    (Nat.ble (Nat.add (Nat.add (half b) δ) (after b z D.code D.len)) (digit b D.code z)))

theorem before_sound {b z : ℕ} {D : Code} (h : before b D.code z = true) :
    ∀ k < z, coef b D k = 0 := by
  induction z with
  | zero => intro k hk; omega
  | succ z ih =>
    have h' : (Nat.beq (digit b D.code z) (half b) && before b D.code z) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h'.2 k hk
    · rw [coef, Nat.eq_of_beq_eq_true h'.1, sub_self]

theorem after_eq (b z : ℕ) (D : Code) (n : ℕ) : (after b z D.code n : ℤ) =
    ∑ k ∈ range n, if k ≤ z then 0 else |coef b D k| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : after b z D.code (n + 1) = after b z D.code n + cond (Nat.ble n z) 0
      ((digit b D.code n - half b) + (half b - digit b D.code n)) := rfl
    rw [h, sum_range_succ, Nat.cast_add, ih]
    congr 1
    by_cases hn : n ≤ z
    · rw [ite_eq_left hn, Nat.ble_eq_true_of_le hn]; rfl
    · have : Nat.ble n z = false := by
        rw [← Bool.not_eq_true]; exact fun h => hn (Nat.le_of_ble_eq_true h)
      rw [ite_eq_right hn, this, cond_false, coef]
      push_cast
      rcases le_total (digit b D.code n) (half b) with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega

theorem lower_sound {b z δ : ℕ} {D : Code} (h : lower b z δ D = true) {x : ℝ} (hx : |x| ≤ 1) :
    δ * |x| ^ z ≤ |val b 0 D x| := by
  rw [lower, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  replace h1 : z < D.len := Nat.le_of_ble_eq_true h1
  replace h2 : half b + δ + after b z D.code D.len ≤ digit b D.code z := Nat.le_of_ble_eq_true h2
  have h3 : (δ : ℤ) + after b z D.code D.len ≤ coef b D z := by rw [coef]; omega
  rw [after_eq] at h3
  have hv : val b 0 D x = coef b D z * x ^ z + ∑ k ∈ (range D.len).erase z, coef b D k * x ^ k := by
    rw [add_sum_erase _ (fun k => (coef b D k : ℝ) * x ^ k) (mem_range.mpr h1)]
    simp [val, poly]
  have hr : |∑ k ∈ (range D.len).erase z, (coef b D k : ℝ) * x ^ k| ≤
      (∑ k ∈ range D.len, if k ≤ z then 0 else |(coef b D k : ℝ)|) * |x| ^ z := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => ?_))
    · rw [abs_mul, abs_pow]
      by_cases hz : k ≤ z
      · have : coef b D k = 0 :=
          before_sound h0 k (lt_of_le_of_ne hz (ne_of_mem_erase hk))
        simp [this]
      · rw [ite_eq_right hz]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (abs_nonneg _) hx (not_le.mp hz).le) (abs_nonneg _)
    · split_ifs <;> positivity
  have h4 : (δ : ℝ) + (∑ k ∈ range D.len, if k ≤ z then 0 else |(coef b D k : ℝ)|) ≤
      coef b D z := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ ∑ k ∈ range D.len, if k ≤ z then 0 else |(coef b D k : ℝ)| :=
    sum_nonneg fun k _ => by split_ifs <;> positivity
  have h6 : |(coef b D z : ℝ) * x ^ z| = coef b D z * |x| ^ z := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) δ])]
  have h7 := mul_le_mul_of_nonneg_right h4 (pow_nonneg (abs_nonneg x) z)
  have h8 := abs_sub_abs_le_abs_sub ((coef b D z : ℝ) * x ^ z)
    (-∑ k ∈ (range D.len).erase z, (coef b D k : ℝ) * x ^ k)
  rw [abs_neg, sub_neg_eq_add, ← hv, h6] at h8
  linarith

/-! ### Linear systems -/

variable {N : ℕ}

/-- The approximate solution on a panel with centre `c` and radius `r`. -/
def fn (a p : ℕ) (P : List Code) (c r t : ℝ) (i : Fin N) : ℝ :=
  val a p (P.getD i nil) ((t - c) / r)
/-- Its derivative. -/
def fn' (a p : ℕ) (P : List Code) (c r t : ℝ) (i : Fin N) : ℝ :=
  der a p (P.getD i nil) ((t - c) / r) / r
/-- The equation of index `i`. -/
def eqn (R : List Row) (i : ℕ) : Row := R.getD i ⟨0, nil, []⟩
/-- The matrix of the system. -/
def mat (b : ℕ) (D : Code) (R : List Row) (c r t : ℝ) (i j : Fin N) : ℝ :=
  val b 0 ((eqn R i).terms.getD j nil) ((t - c) / r) / (r * val b 0 D ((t - c) / r))
/-- The inhomogeneous term of the system. -/
def inh (b a p : ℕ) (D : Code) (R : List Row) (c r t : ℝ) (i : Fin N) : ℝ :=
  val a p (eqn R i).f ((t - c) / r) / (r * val b 0 D ((t - c) / r))

theorem hasDerivAt_scaled (a p : ℕ) (k : Code) (c r t : ℝ) :
    HasDerivAt (fun t => val a p k ((t - c) / r)) (der a p k ((t - c) / r) / r) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t - c) / r) (1 / r) t :=
    ((hasDerivAt_id t).sub_const c).div_const r
  have h2 := (hasDerivAt_val a p k ((t - c) / r)).comp t h1
  rwa [mul_one_div] at h2

theorem hasDerivAt_fn (a p : ℕ) (P : List Code) (c r t : ℝ) :
    HasDerivAt (fn (N := N) a p P c r) (fn' a p P c r t) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_scaled a p (P.getD i nil) c r t

section
variable {b a w q n p : ℕ} {D : Code} {P : List Code} {R : List Row}

/-- The residual in the variable `t`. -/
theorem residual_le (hN : P.length = N) (h : rows b a w q n D P P R = true) (i : Fin N)
    {c r t : ℝ} (hr : 0 < r) (hx : |(t - c) / r| ≤ 1) (hD : val b 0 D ((t - c) / r) ≠ 0) :
    |fn' a p P c r t i - ∑ j, mat b D R c r t i j * fn a p P c r t j - inh b a p D R c r t i| ≤
      n * 2 ^ (eqn R i).e / 2 ^ p * |(t - c) / r| ^ q / (r * |val b 0 D ((t - c) / r)|) := by
  have hs := linear_sound (p := p) hN h i hx
  have hd : 0 < r * |val b 0 D ((t - c) / r)| := mul_pos hr (abs_pos.mpr hD)
  rw [le_div_iff₀ hd]
  refine le_trans (le_of_eq ?_) hs
  rw [← abs_of_pos hr, ← abs_mul, ← abs_mul, abs_of_pos hr]
  congr 1
  have h1 : ∀ j : Fin N, mat b D R c r t i j * fn a p P c r t j * (r * val b 0 D ((t - c) / r)) =
      val b 0 ((R.getD i ⟨0, nil, []⟩).terms.getD j nil) ((t - c) / r) *
        val a p (P.getD j nil) ((t - c) / r) := by
    intro j
    simp only [mat, fn, eqn]
    field_simp
  rw [sub_mul, sub_mul, sum_mul, sum_congr rfl fun j _ => h1 j]
  simp only [fn', inh, eqn]
  field_simp

/-- **The residual on a regular panel**, in the form required by `LinearSystem.regular_forward`
and `LinearSystem.regular_backward`. -/
theorem regular (hN : P.length = N) (h : rows b a w q n D P P R = true) {δ : ℕ}
    (hδ : lower b 0 δ D = true) (h0 : 0 < δ) {c r u v d : ℝ} {W : Fin N → ℝ} (hr : 0 < r)
    (hu : c - r ≤ u) (hv : v ≤ c + r)
    (hd : ∀ i : Fin N, n * 2 ^ (eqn R i).e / 2 ^ p ≤ r * δ * (W i * d)) :
    ∀ t ∈ Icc u v, ∀ i, |fn' a p P c r t i - ∑ j, mat b D R c r t i j * fn a p P c r t j -
      inh b a p D R c r t i| ≤ W i * d := by
  intro t ht i
  have hx : |(t - c) / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hl := lower_sound hδ hx
  rw [pow_zero, mul_one] at hl
  have h0' : (0 : ℝ) < δ := by exact_mod_cast h0
  have hD := abs_pos.mp (h0'.trans_le hl)
  refine (residual_le hN h i hr hx hD).trans ?_
  rw [div_le_iff₀ (mul_pos hr (abs_pos.mpr hD))]
  have h1 : 0 ≤ (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p := by positivity
  have h2 : 0 ≤ W i * d := nonneg_of_mul_nonneg_right (h1.trans (hd i)) (by positivity)
  calc _ ≤ (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p :=
        mul_le_of_le_one_right h1 (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ r * δ * (W i * d) := hd i
    _ ≤ r * |val b 0 D ((t - c) / r)| * (W i * d) := by gcongr
    _ = _ := by ring

/-- The residual next to a singular end point: `D` vanishes to first order at `t = 0`. -/
theorem singular_le (hN : P.length = N) (h : rows b a w (q + 1) n D P P R = true) {δ : ℕ}
    (hδ : lower b 1 δ D = true) (h0 : 0 < δ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioc 0 r)
    (i : Fin N) :
    |fn' a p P 0 r t i - ∑ j, mat b D R 0 r t i j * fn a p P 0 r t j - inh b a p D R 0 r t i| ≤
      n * 2 ^ (eqn R i).e / 2 ^ p / (r * δ) * (t / r) ^ q := by
  have hy : 0 < (t - 0) / r := by rw [sub_zero]; exact div_pos ht.1 hr
  have hx : |(t - 0) / r| ≤ 1 := by
    rw [abs_of_pos hy, sub_zero]; exact (div_le_one hr).mpr ht.2
  have hl := lower_sound hδ hx
  have h0' : (0 : ℝ) < δ := by exact_mod_cast h0
  have hD := abs_pos.mp ((mul_pos h0' (pow_pos (abs_pos.mpr hy.ne') 1)).trans_le hl)
  refine (residual_le hN h i hr hx hD).trans ?_
  rw [div_le_iff₀ (mul_pos hr (abs_pos.mpr hD))]
  rw [abs_of_pos hy, sub_zero] at hl ⊢
  rw [sub_zero] at hy
  calc _ = (n : ℝ) * 2 ^ (eqn R i).e / 2 ^ p / (r * δ) * (t / r) ^ q *
        (r * (δ * (t / r) ^ 1)) := by
          rw [pow_succ, pow_one]; field_simp
    _ ≤ _ := by gcongr

/-- **The residual on a panel with a singular end point**, in the form required by
`LinearSystem.singular_out` for the exponent `q + 1`. -/
theorem singular_out (hN : P.length = N) (h : rows b a w (q + 1) n D P P R = true) {δ : ℕ}
    (hδ : lower b 1 δ D = true) (h0 : 0 < δ) {r d : ℝ} {W : Fin N → ℝ} (hr : 0 < r)
    (hd : ∀ i : Fin N, n * 2 ^ (eqn R i).e / 2 ^ p / (r * δ) ≤ W i * d * r ^ q) :
    ∀ t ∈ Ioc 0 r, ∀ i, |fn' a p P 0 r t i - ∑ j, mat b D R 0 r t i j * fn a p P 0 r t j -
      inh b a p D R 0 r t i| ≤ W i * (d * t ^ (((q + 1 : ℕ) : ℝ) - 1)) := by
  intro t ht i
  refine (singular_le hN h hδ h0 hr ht i).trans ?_
  have hp : t ^ (((q + 1 : ℕ) : ℝ) - 1) = t ^ q := by
    rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
  have h1 : 0 < t / r := div_pos ht.1 hr
  calc _ ≤ W i * d * r ^ q * (t / r) ^ q := by gcongr; exact hd i
    _ = _ := by rw [hp, div_pow]; field_simp

/-- **The residual on a panel with a singular end point**, in the form required by
`LinearSystem.singular_into`. -/
theorem singular_into (hN : P.length = N) (h : rows b a w 1 n D P P R = true) {δ : ℕ}
    (hδ : lower b 1 δ D = true) (h0 : 0 < δ) {r d g : ℝ} {W : Fin N → ℝ} (hr : 0 < r)
    (hg : 0 ≤ g) (hd : ∀ i : Fin N, n * 2 ^ (eqn R i).e / 2 ^ p / (r * δ) ≤ W i * d) :
    ∀ t ∈ Ioc 0 r, ∀ i, |fn' a p P 0 r t i - ∑ j, mat b D R 0 r t i j * fn a p P 0 r t j -
      inh b a p D R 0 r t i| ≤ W i * (d * (r / t) ^ g) := by
  intro t ht i
  refine (singular_le (q := 0) hN h hδ h0 hr ht i).trans ?_
  rw [pow_zero, mul_one, ← mul_assoc]
  have h1 : 1 ≤ (r / t) ^ g := Real.one_le_rpow ((one_le_div ht.1).mpr ht.2) hg
  have h2 : (0 : ℝ) ≤ n * 2 ^ (eqn R i).e / 2 ^ p / (r * δ) := by positivity
  exact (hd i).trans (le_mul_of_one_le_right (h2.trans (hd i)) h1)
end

/-! ### Integrals of bilinear forms -/

/-- The bilinear form on a panel. -/
def form (b a a' p p' : ℕ) (D : Code) (C : List (List Code)) (P Q : List Code) (c r t : ℝ) : ℝ :=
  (∑ i : Fin P.length, ∑ j : Fin Q.length, val b 0 ((C.getD i []).getD j nil) ((t - c) / r) *
    val a p (P.getD i nil) ((t - c) / r) * val a' p' (Q.getD j nil) ((t - c) / r)) /
      (r * val b 0 D ((t - c) / r))

theorem continuous_val (a p : ℕ) (k : Code) : Continuous (val a p k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_val a p k x).continuousAt

/-- The derivative of the approximate integral. -/
theorem form_le {b a a' a₀ w q n e m p p' s : ℕ} {D J : Code} {C : List (List Code)}
    {P Q : List Code} (hs : s + m = p + p') (h : bilinear b a a' a₀ w q n e m D J C P Q = true)
    {c r t : ℝ} (hr : 0 < r) (hx : |(t - c) / r| ≤ 1) (hD : val b 0 D ((t - c) / r) ≠ 0) :
    |der a₀ s J ((t - c) / r) / r - form b a a' p p' D C P Q c r t| ≤
      n * 2 ^ e / 2 ^ (p + p') * |(t - c) / r| ^ q / (r * |val b 0 D ((t - c) / r)|) := by
  rw [le_div_iff₀ (mul_pos hr (abs_pos.mpr hD))]
  refine le_trans (le_of_eq ?_) (bilinear_sound hs h hx)
  rw [← abs_of_pos hr, ← abs_mul, ← abs_mul, abs_of_pos hr]
  congr 1
  rw [form, sub_mul, div_mul_cancel₀ _ (mul_ne_zero hr.ne' hD)]
  field_simp

/-- **The integral of a bilinear form over a regular panel.** -/
theorem integral_form {b a a' a₀ w q n e m p p' s : ℕ} {D J : Code} {C : List (List Code)}
    {P Q : List Code} (hs : s + m = p + p') (h : bilinear b a a' a₀ w q n e m D J C P Q = true)
    {δ : ℕ} (hδ : lower b 0 δ D = true) (h0 : 0 < δ) {c r u v : ℝ} (hr : 0 < r) (huv : u ≤ v)
    (hu : c - r ≤ u) (hv : v ≤ c + r) :
    |(∫ t in u..v, form b a a' p p' D C P Q c r t) -
        (val a₀ s J ((v - c) / r) - val a₀ s J ((u - c) / r))| ≤
      n * 2 ^ e / 2 ^ (p + p') / (r * δ) * (v - u) := by
  have hx : ∀ t ∈ Icc u v, |(t - c) / r| ≤ 1 := by
    intro t ht
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have h0' : (0 : ℝ) < δ := by exact_mod_cast h0
  have hl : ∀ t ∈ Icc u v, (δ : ℝ) ≤ |val b 0 D ((t - c) / r)| := fun t ht => by
    simpa using lower_sound hδ (hx t ht)
  have hD : ∀ t ∈ Icc u v, val b 0 D ((t - c) / r) ≠ 0 := fun t ht =>
    abs_pos.mp (h0'.trans_le (hl t ht))
  have hx' : Continuous fun t : ℝ => (t - c) / r := by fun_prop
  have hf : ContinuousOn (form b a a' p p' D C P Q c r) (uIcc u v) := by
    rw [uIcc_of_le huv]
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun t ht => mul_ne_zero hr.ne' (hD t ht)
    · exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (((continuous_val _ _ _).comp hx').mul ((continuous_val _ _ _).comp hx')).mul
          ((continuous_val _ _ _).comp hx')
    · exact continuous_const.mul ((continuous_val _ _ _).comp hx')
  have hg : Continuous fun t => der a₀ s J ((t - c) / r) / r := by
    have : Continuous (der a₀ s J) := (Polynomial.continuous_aeval _).div_const _
    exact (this.comp hx').div_const _
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun t _ => hasDerivAt_scaled a₀ s J c r t) (hg.intervalIntegrable _ _)
  rw [← hG, ← intervalIntegral.integral_sub hf.intervalIntegrable (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr huv)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le huv] at ht
  have ht' : t ∈ Icc u v := ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (form_le hs h hr (hx t ht') (hD t ht')).trans ?_
  have h1 : |(t - c) / r| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) (hx t ht')
  have h2 := hl t ht'
  calc _ ≤ (n : ℝ) * 2 ^ e / 2 ^ (p + p') * 1 / (r * δ) := by gcongr
    _ = _ := by rw [mul_one]

end
end QED.Quadrature.Residual
end
