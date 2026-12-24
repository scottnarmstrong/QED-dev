/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWord
public import Mathlib.Algebra.Polynomial.Derivative
public import QED.ThreeLoopE.SetEMastersI4P1OuterFinitePart
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Regularized values at infinity of iterated integrals

A word with nonnegative letters approaches a polynomial in `log x` as `x → ∞`. The constant term
of this polynomial is the regularized value `mwordInf w`, which is `G(-r₁, …, -rₙ; ∞)`. The
error is bounded with explicit dependence on the smallest and largest letters, so that it is
uniform in parameters. The file also proves that a derivative and a regularized limit determine
a function, and the shuffle products.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog

section Expansion

/-- The function has an expansion in powers of `log` along the filter, with constant term `c`
and a remainder negligible against every power of `log`. -/
def MwordReg (l : Filter ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ P : ℝ[X], P.coeff 0 = c ∧ I4OuterLogExpansion l f P

variable {l : Filter ℝ} {f g : ℝ → ℝ} {a b : ℝ}

theorem MwordReg.congr (h : MwordReg l f a) (hfg : f =ᶠ[l] g) : MwordReg l g a := by
  obtain ⟨P, hP, h⟩ := h
  exact ⟨P, hP, i4_outer_log_expansion_congr h hfg⟩

theorem mwordReg_const (l : Filter ℝ) (a : ℝ) : MwordReg l (fun _ => a) a :=
  ⟨C a, coeff_C_zero, i4_outer_log_expansion_const l a⟩

theorem mwordReg_log (l : Filter ℝ) : MwordReg l log 0 :=
  ⟨X, coeff_X_zero, i4_outer_log_expansion_log l⟩

theorem MwordReg.add (hf : MwordReg l f a) (hg : MwordReg l g b) :
    MwordReg l (fun x => f x + g x) (a + b) := by
  obtain ⟨P, hP, h⟩ := hf
  obtain ⟨Q, hQ, h'⟩ := hg
  exact ⟨P + Q, by rw [coeff_add, hP, hQ], i4_outer_log_expansion_add h h'⟩

theorem MwordReg.sub (hf : MwordReg l f a) (hg : MwordReg l g b) :
    MwordReg l (fun x => f x - g x) (a - b) := by
  obtain ⟨P, hP, h⟩ := hf
  obtain ⟨Q, hQ, h'⟩ := hg
  exact ⟨P - Q, by rw [coeff_sub, hP, hQ], i4_outer_log_expansion_sub h h'⟩

theorem MwordReg.mul (hf : MwordReg l f a) (hg : MwordReg l g b) :
    MwordReg l (fun x => f x * g x) (a * b) := by
  obtain ⟨P, hP, h⟩ := hf
  obtain ⟨Q, hQ, h'⟩ := hg
  exact ⟨P * Q, by rw [mul_coeff_zero, hP, hQ], i4_outer_log_expansion_mul h h'⟩

theorem MwordReg.const_mul (hf : MwordReg l f a) (q : ℝ) :
    MwordReg l (fun x => q * f x) (q * a) := (mwordReg_const l q).mul hf

theorem MwordReg.pow (hf : MwordReg l f a) (n : ℕ) :
    MwordReg l (fun x => f x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using mwordReg_const l 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem mwordReg_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} {A : β → ℝ}
    (h : ∀ q ∈ L, MwordReg l (F q) (A q)) :
    MwordReg l (fun x => (L.map fun q => F q x).sum) (L.map A).sum := by
  induction L with
  | nil => simpa using mwordReg_const l 0
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- A power bound at `0` gives a negligible remainder. -/
theorem mwordReg_of_le_zero {A δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in 𝓝[>] (0 : ℝ), |f y - g y| ≤ A * y ^ δ) (hg : MwordReg (𝓝[>] 0) g a) :
    MwordReg (𝓝[>] 0) f a := by
  have h0 : MwordReg (𝓝[>] 0) (fun y => f y - g y) 0 := by
    refine ⟨0, coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    obtain ⟨C, hC, hlog⟩ := mword_log_pow_le n (half_pos hδ)
    have ht := (tendsto_rpow_nhdsGT_zero (half_pos hδ)).const_mul (|A| * C * 2)
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [h, Ioo_mem_nhdsGT one_pos] with y hy hy1
    have e1 := rpow_pos_of_pos hy1.1 δ
    have e2 : y ^ (δ / 2) ≤ y ^ (-(δ / 2)) :=
      rpow_le_rpow_of_exponent_ge hy1.1 hy1.2.le (by linarith)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      _ ≤ (|A| * y ^ δ) * (C * (2 * y ^ (-(δ / 2)))) :=
        mul_le_mul (hy.trans (mul_le_mul_of_nonneg_right (le_abs_self A) e1.le))
          ((hlog y hy1.1).trans (mul_le_mul_of_nonneg_left (by linarith) hC))
          (by positivity) (by positivity)
      _ = |A| * C * 2 * (y ^ δ * y ^ (-(δ / 2))) := by ring
      _ = _ := by rw [← rpow_add hy1.1]; ring_nf
  simpa using h0.add hg

/-- A power bound at infinity gives a negligible remainder. -/
theorem mword_remainder_atTop {A δ : ℝ} (hδ : 0 < δ) (h : ∀ᶠ x in atTop, |f x| ≤ A * x ^ (-δ))
    (n : ℕ) : Tendsto (fun x => f x * log x ^ n) atTop (𝓝 0) := by
  obtain ⟨C, hC, hlog⟩ := mword_log_pow_le n (half_pos hδ)
  have ht := (tendsto_rpow_neg_atTop (half_pos hδ)).const_mul (|A| * C * 2)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have e1 := rpow_pos_of_pos hx0 (-δ)
  have e2 : x ^ (-(δ / 2)) ≤ x ^ (δ / 2) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc
    _ ≤ (|A| * x ^ (-δ)) * (C * (2 * x ^ (δ / 2))) :=
      mul_le_mul (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self A) e1.le))
        ((hlog x hx0).trans (mul_le_mul_of_nonneg_left (by linarith) hC))
        (by positivity) (by positivity)
    _ = |A| * C * 2 * (x ^ (-δ) * x ^ (δ / 2)) := by ring
    _ = _ := by rw [← rpow_add hx0]; ring_nf

/-- A finite limit at `0` is the constant term. -/
theorem MwordReg.eq_of_tendsto_zero (h : MwordReg (𝓝[>] 0) f a)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 b)) : b = a := by
  obtain ⟨P, hP, h⟩ := h
  rw [← hP]
  exact i4_outer_finite_part_eq tendsto_log_nhdsGT_zero hf h

/-- A finite limit at infinity is the constant term. -/
theorem MwordReg.eq_of_tendsto_atTop (h : MwordReg atTop f a)
    (hf : Tendsto f atTop (𝓝 b)) : b = a := by
  obtain ⟨P, hP, h⟩ := h
  have h0 : Tendsto (fun x => f x - P.eval (log x)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one] using h 0
  have h1 : Tendsto (fun x => P.eval (log x)) atTop (𝓝 b) := by
    simpa only [sub_sub_cancel, sub_zero] using hf.sub h0
  have h2 : Tendsto (fun x => P.eval x) atTop (𝓝 b) := by
    refine (h1.comp tendsto_exp_atTop).congr fun x => ?_
    simp only [Function.comp_apply, log_exp]
  obtain ⟨h3, h4⟩ := (P.tendsto_nhds_iff).1 h2
  rw [← hP, ← h3, leadingCoeff, natDegree_eq_zero_iff_degree_le_zero.2 h4]

theorem MwordReg.unique_zero (h : MwordReg (𝓝[>] 0) f a) (h' : MwordReg (𝓝[>] 0) f b) :
    a = b := by
  have := (h.sub h').eq_of_tendsto_zero (b := 0) (by simp)
  linarith

theorem MwordReg.unique_atTop (h : MwordReg atTop f a) (h' : MwordReg atTop f b) : a = b := by
  have := (h.sub h').eq_of_tendsto_atTop (b := 0) (by simp)
  linarith

/-- **Uniqueness.** The derivative and the regularized limit at `0` determine a function. -/
theorem mword_eq_of_deriv {f g d : ℝ → ℝ} {B c : ℝ}
    (hf : ∀ y ∈ Ioo 0 B, HasDerivAt f (d y) y) (hg : ∀ y ∈ Ioo 0 B, HasDerivAt g (d y) y)
    (hf0 : MwordReg (𝓝[>] 0) f c) (hg0 : MwordReg (𝓝[>] 0) g c) : EqOn f g (Ioo 0 B) := by
  intro x hx
  have hd (t : ℝ) (ht : t ∈ Ioo 0 B) : HasDerivAt (fun y => f y - g y) 0 t :=
    ((hf t ht).sub (hg t ht)).congr_deriv (sub_self _)
  have he : Tendsto (fun y => f y - g y) (𝓝[>] 0) (𝓝 (f x - g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (hx.1.trans hx.2)] with t ht
    exact ((IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo) isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hx).symm
  have := (hf0.sub hg0).eq_of_tendsto_zero he
  linarith

end Expansion

section Shuffle

variable {α : Type*} [DecidableEq α] {K : α → ℝ → ℝ} {o : α} {B : ℝ}

/-- The regularized limit at the base point of a nonempty word is `0`. -/
theorem mwordK_reg_zero {w : List α} (hB : 0 < B) (hw : ∀ a ∈ w, MwordGood K o B a) :
    MwordReg (𝓝[>] 0) (mwordK K o w) (if w = [] then 1 else 0) := by
  by_cases hz : MwordZeros o w
  · have h := ((mwordReg_log (𝓝[>] (0 : ℝ))).pow w.length).const_mul
      ((w.length.factorial : ℝ)⁻¹)
    have e : (w.length.factorial : ℝ)⁻¹ * 0 ^ w.length = if w = [] then 1 else 0 := by
      cases w <;> simp
    rw [e] at h
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [mwordK_of_zeros hz]
    ring
  · rw [ite_eq_right (by rintro rfl; exact hz (mwordZeros_nil o))]
    obtain ⟨C, _, h⟩ := mwordK_local_bound hw (half_lt_self hB) (ε := 1 / 4)
      (by norm_num) le_rfl
    refine mwordReg_of_le_zero (g := fun _ => 0) (A := C) (δ := 1 / 4) (by norm_num) ?_
      (mwordReg_const _ 0)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hB)] with y hy
    simpa using (h y ⟨hy.1, hy.2.le⟩).2 hz

theorem mwordK_sum_hasDerivAt (a : α) (L : List (List α))
    (hL : ∀ w ∈ L, ∀ c ∈ a :: w, MwordGood K o B c) {x : ℝ} (hx : x ∈ Ioo 0 B) :
    HasDerivAt (fun t => (L.map fun w => mwordK K o (a :: w) t).sum)
      (K a x * (L.map fun w => mwordK K o w x).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((mwordK_hasDerivAt (hL w List.mem_cons_self) hx).add
      (ih fun v hv => hL v (List.mem_cons_of_mem _ hv))).congr_deriv (by ring)

/-- **Shuffle product** of words with the same argument. -/
theorem mwordK_mul : ∀ (u v : List α), (∀ a ∈ u, MwordGood K o B a) →
    (∀ a ∈ v, MwordGood K o B a) → ∀ x ∈ Ioo (0 : ℝ) B,
    mwordK K o u x * mwordK K o v x = ((shuffle u v).map fun w => mwordK K o w x).sum
  | [], v, _, _, x, _ => by simp
  | a :: u, [], _, _, x, _ => by simp
  | a :: u, b :: v, hu, hv, x, hx => by
    have hB := hx.1.trans hx.2
    have hu' : ∀ c ∈ u, MwordGood K o B c := fun c hc => hu c (List.mem_cons_of_mem _ hc)
    have hv' : ∀ c ∈ v, MwordGood K o B c := fun c hc => hv c (List.mem_cons_of_mem _ hc)
    have hsh {u v w : List α} (hu : ∀ a ∈ u, MwordGood K o B a)
        (hv : ∀ a ∈ v, MwordGood K o B a) (hw : w ∈ shuffle u v) :
        ∀ c ∈ w, MwordGood K o B c := fun c hc =>
      (List.mem_append.1 ((perm_of_mem_shuffle hw).mem_iff.1 hc)).elim (hu c) (hv c)
    refine mword_eq_of_deriv (B := B) (c := 0)
      (f := fun y => mwordK K o (a :: u) y * mwordK K o (b :: v) y)
      (d := fun y => K a y * mwordK K o u y * mwordK K o (b :: v) y +
        mwordK K o (a :: u) y * (K b y * mwordK K o v y))
      (fun y hy => (mwordK_hasDerivAt hu hy).mul (mwordK_hasDerivAt hv hy))
      (g := fun y => ((shuffle (a :: u) (b :: v)).map fun w => mwordK K o w y).sum)
      (fun y hy => ?_) ?_ ?_ hx
    · have h1 := mwordK_sum_hasDerivAt a (shuffle u (b :: v)) (fun w hw c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hu _ List.mem_cons_self
        · exact hsh hu' hv hw c hc) hy
      have h2 := mwordK_sum_hasDerivAt b (shuffle (a :: u) v) (fun w hw c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hv _ List.mem_cons_self
        · exact hsh hu hv' hw c hc) hy
      rw [← mwordK_mul u (b :: v) hu' hv y hy] at h1
      rw [← mwordK_mul (a :: u) v hu hv' y hy] at h2
      refine ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      simp only [shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, Pi.add_apply]
    · simpa using (mwordK_reg_zero hB hu).mul (mwordK_reg_zero hB hv)
    · have h := mwordReg_sum (l := 𝓝[>] (0 : ℝ)) (shuffle (a :: u) (b :: v))
        (F := fun w => mwordK K o w) (A := fun _ => 0) fun w hw => by
          have hl := length_of_mem_shuffle hw
          have := mwordK_reg_zero hB (hsh hu hv hw)
          rwa [ite_eq_right (by rintro rfl; simp at hl)] at this
      simpa using h
termination_by u v => u.length + v.length

end Shuffle

section Infinity

/-- Antiderivative of a polynomial without constant term. -/
noncomputable def mwordPrim (P : ℝ[X]) : ℝ[X] := P.sum fun n a => monomial (n + 1) (a / (n + 1))

theorem mwordPrim_derivative (P : ℝ[X]) : derivative (mwordPrim P) = P := by
  unfold mwordPrim
  conv_rhs => rw [← P.sum_monomial_eq]
  simp only [Polynomial.sum, derivative_sum, derivative_monomial]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  congr 1
  push_cast
  field_simp

@[simp] theorem mwordPrim_coeff_zero (P : ℝ[X]) : (mwordPrim P).coeff 0 = 0 := by
  simp [mwordPrim, Polynomial.sum, coeff_monomial]

theorem mwordPrim_coeff_succ (P : ℝ[X]) (n : ℕ) :
    (mwordPrim P).coeff (n + 1) = P.coeff n / (n + 1) := by
  have h := congrArg (fun Q => Polynomial.coeff Q n) (mwordPrim_derivative P)
  simp only [Polynomial.coeff_derivative] at h
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← h]
  field_simp

/-- The polynomial in `log x` that the word approaches at infinity. -/
noncomputable def mwordAsym : List ℝ → ℝ[X]
  | [] => 1
  | a :: w => C (limUnder atTop fun x => mword (a :: w) x - (mwordPrim (mwordAsym w)).eval (log x))
      + mwordPrim (mwordAsym w)

/-- The regularized value at infinity, `G(-r₁, …, -rₙ; ∞)` with `log ∞` replaced by `0`. -/
noncomputable def mwordInf (w : List ℝ) : ℝ := (mwordAsym w).coeff 0

@[simp] theorem mwordInf_nil : mwordInf [] = 1 := by simp [mwordInf, mwordAsym]

theorem mwordAsym_coeff_succ (a : ℝ) (w : List ℝ) (n : ℕ) :
    (mwordAsym (a :: w)).coeff (n + 1) = (mwordAsym w).coeff n / (n + 1) := by
  rw [mwordAsym, coeff_add, coeff_C_succ, zero_add, mwordPrim_coeff_succ]

/-- A derivative with power decay gives a limit at infinity with a power rate. -/
theorem mword_tail {g g' : ℝ → ℝ} {Λ A p q : ℝ} (hΛ : 0 < Λ) (hp : 0 < p) (hq : 0 < q)
    (hg : ∀ x > 0, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Ioi 0))
    (hb : ∀ x ≥ Λ, |g' x| ≤ A * (x ^ (-p - 1) + x ^ (-q - 1))) :
    ∀ x ≥ Λ, |g x - limUnder atTop g| ≤ A * (x ^ (-p) / p + x ^ (-q) / q) := by
  intro x hx
  have hx0 : 0 < x := hΛ.trans_le hx
  have i1 := integrableOn_Ioi_rpow_of_lt (show -p - 1 < -1 by linarith) hx0
  have i2 := integrableOn_Ioi_rpow_of_lt (show -q - 1 < -1 by linarith) hx0
  have hB : IntegrableOn (fun t : ℝ => A * (t ^ (-p - 1) + t ^ (-q - 1))) (Ioi x) :=
    (i1.add i2).const_mul A
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx0.le
  have hbd : ∀ᵐ t ∂volume.restrict (Ioi x), ‖g' t‖ ≤ A * (t ^ (-p - 1) + t ^ (-q - 1)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hb t (hx.trans (le_of_lt ht)))
  have hi : IntegrableOn g' (Ioi x) :=
    hB.mono' ((hc.mono hsub).aestronglyMeasurable measurableSet_Ioi) hbd
  have hd : ∀ t ∈ Ici x, HasDerivAt g (g' t) t := fun t ht => hg t (hx0.trans_le ht)
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hd t (le_of_lt ht)) hi
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
  have hn := norm_integral_le_of_norm_le hB hbd
  rw [hI, Real.norm_eq_abs, abs_sub_comm, integral_const_mul, integral_add i1 i2,
    integral_Ioi_rpow_of_lt (by linarith) hx0, integral_Ioi_rpow_of_lt (by linarith) hx0] at hn
  refine hn.trans (le_of_eq ?_)
  rw [show -p - 1 + 1 = -p by ring, show -q - 1 + 1 = -q by ring, neg_div_neg_eq, neg_div_neg_eq]

/-- The letters of the word are `0` or in `[μ, Λ]`. -/
def MwordIn (μ Λ : ℝ) (w : List ℝ) : Prop := ∀ r ∈ w, r = 0 ∨ μ ≤ r ∧ r ≤ Λ

theorem MwordIn.tail {μ Λ a : ℝ} {w : List ℝ} (h : MwordIn μ Λ (a :: w)) : MwordIn μ Λ w :=
  fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem MwordIn.nonneg {μ Λ : ℝ} {w : List ℝ} (hμ : 0 < μ) (h : MwordIn μ Λ w) :
    ∀ r ∈ w, 0 ≤ r := fun r hr => (h r hr).elim (fun e => e.ge) fun e => hμ.le.trans e.1

theorem MwordIn.bound {μ Λ : ℝ} {w : List ℝ} (hμ : 0 < μ) (h : MwordIn μ Λ w) (x : ℝ) :
    MwordBdd mwordKernel 0 1 μ x w := mwordBdd_real hμ (fun r hr => (h r hr).imp_right (·.1)) x

theorem mwordIn_exists {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    ∃ μ Λ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ≤ Λ ∧ MwordIn μ Λ w := by
  induction w with
  | nil => exact ⟨1, 1, one_pos, le_rfl, le_rfl, fun r hr => by simp at hr⟩
  | cons a w ih =>
    obtain ⟨μ, Λ, h0, h1, h2, h⟩ := ih fun r hr => hw r (List.mem_cons_of_mem _ hr)
    rcases (hw a List.mem_cons_self).eq_or_lt with ha | ha
    · refine ⟨μ, Λ, h0, h1, h2, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact Or.inl ha.symm
      · exact h r hr
    · refine ⟨min μ a, max Λ a, lt_min h0 ha, (min_le_left _ _).trans h1,
        (min_le_left _ _).trans (h2.trans (le_max_left _ _)), fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact Or.inr ⟨min_le_right _ _, le_max_right _ _⟩
      · exact (h r hr).imp_right fun e =>
          ⟨(min_le_left _ _).trans e.1, e.2.trans (le_max_left _ _)⟩

/-- **Uniform approach to infinity.** -/
theorem mwordAsym_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List ℝ, w.length = n → ∀ μ Λ : ℝ, 0 < μ → μ ≤ 1 → μ ≤ Λ →
      MwordIn μ Λ w → ∀ x ≥ Λ, |mword w x - (mwordAsym w).eval (log x)| ≤
        C * μ ^ (-(2 * ε)) * Λ ^ (1 / 2 : ℝ) *
          (x ^ (-(1 / 2 - ε)) + x ^ (-(1 / 2 + ε))) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun w hw μ Λ _ _ _ _ x _ => ?_⟩
    rw [List.length_eq_zero_iff.1 hw]
    simp [mwordAsym]
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, h'⟩ := mwordK_bound (α := ℝ) n hε hε' le_rfl
    refine ⟨4 * (2 * C + D), by positivity, fun w hw μ Λ hμ hμ' hΛ hin => ?_⟩
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    have hw' : w.length = n := by simpa using hw
    have hΛ0 : 0 < Λ := hμ.trans_le hΛ
    have hnn := hin.nonneg hμ
    have ha0 : 0 ≤ a := hnn a List.mem_cons_self
    have haΛ : a ≤ Λ := (hin a List.mem_cons_self).elim (fun e => e ▸ hΛ0.le) (·.2)
    set P := mwordAsym w with hP
    set M := μ ^ (-(2 * ε)) * Λ ^ (1 / 2 : ℝ) with hM
    have hM0 : 0 ≤ M := by positivity
    let g : ℝ → ℝ := fun x => mword (a :: w) x - (mwordPrim P).eval (log x)
    let g' : ℝ → ℝ := fun x => (x + a)⁻¹ * mword w x - x⁻¹ * P.eval (log x)
    have hg (x : ℝ) (hx : x > 0) : HasDerivAt g (g' x) x := by
      have h2 := ((mwordPrim P).hasDerivAt (log x)).comp x (hasDerivAt_log hx.ne')
      rw [mwordPrim_derivative, mul_comm] at h2
      exact (mword_hasDerivAt hnn hx).sub h2
    have hc : ContinuousOn g' (Ioi 0) := by
      refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
        (mword_continuousOn (hin.tail.nonneg hμ))) (ContinuousOn.mul (continuousOn_id.inv₀ ?_)
        (P.continuous.comp_continuousOn (continuousOn_log.mono fun x hx => (ne_of_gt hx))))
      · intro x hx
        have : 0 < x := hx
        positivity
      · exact fun x hx => ne_of_gt hx
    have hb (x : ℝ) (hx : x ≥ Λ) : |g' x| ≤ ((2 * C + D) * M) *
        (x ^ (-(1 / 2 - ε) - 1) + x ^ (-(1 / 2 + ε) - 1)) := by
      have hx0 : 0 < x := hΛ0.trans_le hx
      have e1 := h w hw' μ Λ hμ hμ' hΛ hin.tail x hx
      have e2 := (h' mwordKernel 0 w hw' μ x hμ hμ' hx0 (hin.tail.bound hμ x)).1
      change |mword w x| ≤ _ at e2
      set W := mword w x
      set E := P.eval (log x)
      set S := x ^ (-(1 / 2 - ε)) + x ^ (-(1 / 2 + ε)) with hS
      have hS0 : 0 < S := by positivity
      have k2 : |(x + a)⁻¹ - x⁻¹| ≤ Λ ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
        have h1 : (x + a)⁻¹ - x⁻¹ = -(a / (x + a)) * x⁻¹ := by field_simp; ring
        have h2 : a / (x + a) ≤ Λ / x := by
          rw [div_le_div_iff₀ (by linarith) hx0]
          nlinarith
        have h3 : Λ / x ≤ (Λ / x) ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [← rpow_one (Λ / x)]
          exact rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hx0).2 hx) (by norm_num)
        rw [h1, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a / (x + a)),
          abs_of_pos (inv_pos.2 hx0)]
        refine mul_le_mul_of_nonneg_right ((h2.trans h3).trans (le_of_eq ?_))
          (inv_pos.2 hx0).le
        rw [div_rpow hΛ0.le hx0.le, rpow_neg hx0.le, div_eq_mul_inv]
      have k3 : x ^ (-(1 / 2 : ℝ)) * (x ^ ε + x ^ (-ε)) = S := by
        rw [mul_add, ← rpow_add hx0, ← rpow_add hx0, hS]
        ring_nf
      have k4 : x⁻¹ * S = x ^ (-(1 / 2 - ε) - 1) + x ^ (-(1 / 2 + ε) - 1) := by
        rw [rpow_sub_one hx0.ne', rpow_sub_one hx0.ne', hS]
        ring
      have k5 : g' x = x⁻¹ * (W - E) + ((x + a)⁻¹ - x⁻¹) * W := by
        simp only [g', W, E]; ring
      rw [k5, ← k4]
      have hxi : 0 < x⁻¹ := inv_pos.2 hx0
      calc
        _ ≤ |x⁻¹ * (W - E)| + |((x + a)⁻¹ - x⁻¹) * W| := abs_add_le _ _
        _ ≤ x⁻¹ * (C * μ ^ (-(2 * ε)) * Λ ^ (1 / 2 : ℝ) * S) +
            (Λ ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹) *
              (D * μ ^ (-(2 * ε)) * (x ^ ε + x ^ (-ε))) := by
          rw [abs_mul, abs_mul, abs_of_pos hxi]
          exact add_le_add (mul_le_mul_of_nonneg_left e1 hxi.le)
            (mul_le_mul k2 e2 (abs_nonneg _) (by positivity))
        _ = (C + D) * M * (x⁻¹ * S) := by rw [← k3, hM]; ring
        _ ≤ _ := by
          have : 0 ≤ C * M * (x⁻¹ * S) := by positivity
          linarith
    intro x hx
    have hx0 : 0 < x := hΛ0.trans_le hx
    have key := mword_tail hΛ0 (show 0 < 1 / 2 - ε by linarith) (show 0 < 1 / 2 + ε by linarith)
      hg hc hb x hx
    have e0 : mword (a :: w) x - (mwordAsym (a :: w)).eval (log x) = g x - limUnder atTop g := by
      simp only [mwordAsym, eval_add, eval_C, g, ← hP]
      ring
    rw [e0]
    refine key.trans ?_
    have hp1 : x ^ (-(1 / 2 - ε)) / (1 / 2 - ε) ≤ 4 * x ^ (-(1 / 2 - ε)) := by
      rw [div_le_iff₀ (by linarith)]
      have := rpow_pos_of_pos hx0 (-(1 / 2 - ε))
      nlinarith
    have hp2 : x ^ (-(1 / 2 + ε)) / (1 / 2 + ε) ≤ 4 * x ^ (-(1 / 2 + ε)) := by
      rw [div_le_iff₀ (by linarith)]
      have := rpow_pos_of_pos hx0 (-(1 / 2 + ε))
      nlinarith
    calc
      _ ≤ ((2 * C + D) * M) * (4 * x ^ (-(1 / 2 - ε)) + 4 * x ^ (-(1 / 2 + ε))) := by gcongr
      _ = _ := by rw [hM]; ring

theorem mword_reg_zero {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    MwordReg (𝓝[>] 0) (mword w) (if w = [] then 1 else 0) :=
  mwordK_reg_zero one_pos fun r hr => mwordGood_real (Or.inl (hw r hr))

theorem mword_expansion_atTop {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    I4OuterLogExpansion atTop (mword w) (mwordAsym w) := by
  obtain ⟨μ, Λ, h0, h1, h2, h⟩ := mwordIn_exists hw
  obtain ⟨C, hC, hb⟩ := mwordAsym_bound w.length (ε := 1 / 4) (by norm_num) le_rfl
  refine mword_remainder_atTop (δ := 1 / 4)
    (A := C * μ ^ (-(2 * (1 / 4) : ℝ)) * Λ ^ (1 / 2 : ℝ) * 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (max Λ 1)] with x hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  refine (hb w rfl μ Λ h0 h1 h2 h x ((le_max_left _ _).trans hx)).trans ?_
  have e1 : x ^ (-(1 / 2 + 1 / 4) : ℝ) ≤ x ^ (-(1 / 4) : ℝ) :=
    rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have e2 : (-(1 / 2 - 1 / 4) : ℝ) = -(1 / 4) := by norm_num
  have hΛ : 0 < Λ := h0.trans_le h2
  rw [e2, mul_assoc _ (2 : ℝ)]
  gcongr
  linarith

theorem mword_reg_atTop {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    MwordReg atTop (mword w) (mwordInf w) := ⟨_, rfl, mword_expansion_atTop hw⟩

theorem mword_mul (u v : List ℝ) (hu : ∀ r ∈ u, 0 ≤ r) (hv : ∀ r ∈ v, 0 ≤ r) {x : ℝ}
    (hx : 0 < x) : mword u x * mword v x = ((shuffle u v).map fun w => mword w x).sum :=
  mwordK_mul (B := x + 1) u v (fun r hr => mwordGood_real (Or.inl (hu r hr)))
    (fun r hr => mwordGood_real (Or.inl (hv r hr))) x ⟨hx, by linarith⟩

theorem mwordInf_mul (u v : List ℝ) (hu : ∀ r ∈ u, 0 ≤ r) (hv : ∀ r ∈ v, 0 ≤ r) :
    mwordInf u * mwordInf v = ((shuffle u v).map mwordInf).sum := by
  have h1 := (mword_reg_atTop hu).mul (mword_reg_atTop hv)
  have h2 := mwordReg_sum (l := atTop) (shuffle u v) (F := mword) (A := mwordInf)
    fun w hw => mword_reg_atTop fun r hr =>
      (List.mem_append.1 ((perm_of_mem_shuffle hw).mem_iff.1 hr)).elim (hu r) (hv r)
  refine h1.unique_atTop (h2.congr ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (mword_mul u v hu hv hx).symm

/-- A word of zeros has regularized value `0`. -/
theorem mwordInf_zeros {w : List ℝ} (hw : MwordZeros 0 w) (hne : w ≠ []) : mwordInf w = 0 := by
  have h := ((mwordReg_log atTop).pow w.length).const_mul ((w.length.factorial : ℝ)⁻¹)
  rw [zero_pow (by simpa using hne), mul_zero] at h
  refine (mword_reg_atTop fun r hr => (hw r hr).ge).unique_atTop
    (h.congr (Eventually.of_forall fun x => ?_))
  simp only [mword, mwordK_of_zeros hw]
  ring

theorem mword_singleton {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    mword [r] x = log (x + r) - log r := by
  have hw : ∀ s ∈ [r], 0 ≤ s := fun s hs => (List.mem_singleton.1 hs) ▸ hr.le
  refine mword_eq_of_deriv (B := x + 1) (c := 0) (d := fun y => (y + r)⁻¹)
    (fun y hy => by simpa using mword_hasDerivAt hw hy.1)
    (g := fun y => log (y + r) - log r) (fun y hy => ?_) (by simpa using mword_reg_zero hw) ?_
    ⟨hx, by linarith⟩
  · have hyr : y + r ≠ 0 := by linarith [hy.1]
    simpa using (((hasDerivAt_id y).add_const r).log hyr).sub_const (log r)
  · refine mwordReg_of_le_zero (g := fun _ => 0) (A := r⁻¹) (δ := 1) one_pos ?_
      (mwordReg_const _ 0)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : 0 < y := hy
    rw [sub_zero, ← log_div (by positivity) hr.ne', rpow_one,
      abs_of_nonneg (log_nonneg ((one_le_div hr).2 (by linarith)))]
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring

theorem mwordInf_singleton {r : ℝ} (hr : 0 < r) : mwordInf [r] = -log r := by
  have h1 : MwordReg atTop (fun x => log x - log r) (0 - log r) :=
    (mwordReg_log _).sub (mwordReg_const _ _)
  rw [zero_sub] at h1
  obtain ⟨P, hP, h⟩ := mword_reg_atTop (w := [r]) fun s hs => (List.mem_singleton.1 hs) ▸ hr.le
  have h2 : MwordReg atTop (fun x => mword [r] x - (log x - log r)) 0 := by
    refine ⟨0, coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    refine mword_remainder_atTop (A := r) (δ := 1) one_pos ?_ n
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [mword_singleton hr hx, show log (x + r) - log r - (log x - log r) =
      log (x + r) - log x by ring, ← log_div (by positivity) hx.ne',
      abs_of_nonneg (log_nonneg ((one_le_div hx).2 (by linarith))), rpow_neg_one]
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h3 := (h2.add h1)
  rw [zero_add] at h3
  exact MwordReg.unique_atTop ⟨P, hP, h⟩ (h3.congr (Eventually.of_forall fun x => by ring))

end Infinity

end QED.Polylog

end
