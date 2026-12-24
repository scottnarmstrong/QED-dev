/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansionDecay
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-!
# A density in the class that is integrable at `y = 0` tends to zero there

A member of `WexpMem M` is, for `Y → ∞` and locally uniformly in `X`, a polynomial in `Y` with
continuous coefficients (`WexpMem.locPoly`). If for almost every `T` it is not bounded away from
zero along a curve that tends to `T`, then all the coefficients vanish, and it tends to zero for
every `X` (`WexpMem.tendsto_zero_of_ae`). The hypothesis comes from a finite part:
`FPable.not_pole`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial

namespace QED.Polylog

/-- Near `Y = ∞`, and locally uniformly in `X`, the function is a polynomial in `Y` of bounded
degree with continuous coefficients. -/
def LocPoly (f : ℝ → ℝ → ℝ) : Prop := ∃ (N : ℕ) (P : ℝ → ℝ[X]), (∀ X, (P X).natDegree < N) ∧
  (∀ j, Continuous fun X => (P X).coeff j) ∧
  ∀ X, Tendsto (fun p : ℝ × ℝ => f p.1 p.2 - (P p.1).eval p.2) (𝓝 X ×ˢ atTop) (𝓝 0)

variable {f g : ℝ → ℝ → ℝ} {M : Set ℝ}

theorem LocPoly.add (hf : LocPoly f) (hg : LocPoly g) : LocPoly fun X Y => f X Y + g X Y := by
  obtain ⟨N, P, h1, h2, h3⟩ := hf
  obtain ⟨N', P', h1', h2', h3'⟩ := hg
  refine ⟨max N N', fun X => P X + P' X, fun X => (natDegree_add_le _ _).trans_lt
    (max_lt_max (h1 X) (h1' X)), fun j => ?_, fun X => ?_⟩
  · simp only [coeff_add]
    exact (h2 j).add (h2' j)
  · have := (h3 X).add (h3' X)
    rw [add_zero] at this
    exact this.congr fun p => by rw [eval_add]; ring

theorem LocPoly.congr (hf : LocPoly f) (h : ∀ X Y, 0 ≤ Y → f X Y = g X Y) : LocPoly g := by
  obtain ⟨N, P, h1, h2, h3⟩ := hf
  refine ⟨N, P, h1, h2, fun X => (h3 X).congr' ?_⟩
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop 0)] with p hp
  rw [h _ _ hp]

/-- A bound that is exponentially small for `Y → ∞` and `X` bounded. -/
theorem tendsto_zero_of_exp_bound {k : ℕ} {C ε b : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ∀ X Y, 0 ≤ Y → |f X Y| ≤ Y ^ k * (C * exp (b * |X| - ε * Y))) (X : ℝ) :
    Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝 X ×ˢ atTop) (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ hε).const_mul
    (C * exp (|b| * (|X| + 1)))
  simp only [mul_zero, rpow_natCast] at h1
  refine squeeze_zero_norm' ?_ (h1.comp tendsto_snd)
  have h2 : ∀ᶠ x in 𝓝 X, |x| < |X| + 1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually (eventually_ge_atTop 0)]
    with p hp hY
  refine (h _ _ hY).trans ?_
  have h3 : b * |p.1| ≤ |b| * (|X| + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hp.le (abs_nonneg _))
  calc _ ≤ p.2 ^ k * (C * exp (|b| * (|X| + 1) - ε * p.2)) := by gcongr
    _ = _ := by
      rw [sub_eq_add_neg, exp_add, Function.comp_apply, neg_mul]
      ring

theorem LocPoly.of_ray {m : ℝ} {h : ℝ → ℝ} (hh : WexpE h) (k : ℕ) :
    LocPoly fun X Y => Y ^ k * h (X + m * Y) := by
  have key {ς : ℝ} (hς : ς * m = -|m|) (hς1 : |ς| = 1) (hm : m ≠ 0) (Q : ℝ[X])
      (hQ : WexpRate ς 0 fun X _ => h X - Q.eval X) : LocPoly fun X Y => Y ^ k * h (X + m * Y) := by
    refine ⟨k + Q.natDegree + 1, fun x => X ^ k * (taylor x Q).comp (C m * X), fun x => ?_,
      fun j => ?_, ?_⟩
    · refine Nat.lt_succ_of_le (natDegree_mul_le.trans ?_)
      refine add_le_add (natDegree_X_pow_le k) (natDegree_comp_le.trans ?_)
      rw [natDegree_taylor]
      exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le m X).trans natDegree_X_le)).trans_eq
        (mul_one _)
    · simp only [coeff_X_pow_mul', comp_C_mul_X_coeff, taylor_coeff]
      split_ifs
      · exact (Polynomial.continuous _).mul continuous_const
      · exact continuous_const
    · obtain ⟨e, he, h1⟩ := hQ
      obtain ⟨A, hA, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
      have hm' : 0 < |m| := abs_pos.2 hm
      refine tendsto_zero_of_exp_bound (f := fun x y => y ^ k * h (x + m * y) -
        (X ^ k * (taylor x Q).comp (C m * X)).eval y) (k := k) (C := A) (ε := e / 2 * |m|)
        (b := e / 2) (by positivity) hA fun x y hy => ?_
      have e1 : y ^ k * h (x + m * y) - (X ^ k * (taylor x Q).comp (C m * X)).eval y =
          y ^ k * (h (x + m * y) - Q.eval (x + m * y)) := by
        simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_C, taylor_eval]
        rw [add_comm (m * y) x]
        ring
      rw [e1, abs_mul, abs_of_nonneg (pow_nonneg hy k)]
      refine mul_le_mul_of_nonneg_left ((h1 (x + m * y) 0 le_rfl).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA)) (pow_nonneg hy k)
      have h2 : ς * x ≤ |x| := (le_abs_self _).trans_eq (by rw [abs_mul, hς1, one_mul])
      have h3 : ς * (e / 2) * (x + m * y) = e / 2 * (ς * x) + e / 2 * (ς * m) * y := by ring
      rw [h3, hς]
      nlinarith
  obtain ⟨P, Q, hP, hQ⟩ := hh.expansion
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact key (by rw [abs_of_neg hm]; ring) (by simp) hm.ne P hP
  · refine ⟨k + 1, fun x => C (h x) * X ^ k, fun x => Nat.lt_succ_of_le
      (natDegree_C_mul_X_pow_le _ _), fun j => ?_, fun X => ?_⟩
    · simp only [coeff_C_mul, coeff_X_pow]
      exact (hh.cont 0 le_rfl).mul continuous_const
    · refine tendsto_const_nhds.congr fun p => ?_
      simp only [zero_mul, add_zero, eval_mul, eval_C, eval_pow, eval_X]
      ring
  · exact key (by rw [abs_of_pos hm]; ring) (by simp) hm.ne' Q hQ

/-- **The members of the class are polynomials in `Y` for `Y → ∞`, locally uniformly in `X`.** -/
theorem WexpMem.locPoly (hf : WexpMem M f) : LocPoly f := by
  induction hf with
  | ray k hm hh => exact .of_ray hh k
  | small ha hs =>
    rename_i a s
    refine ⟨1, fun _ => 0, fun _ => by simp, fun _ => by simpa using continuous_const, ?_⟩
    obtain ⟨C, hC, h⟩ := hs.grow 1 one_pos
    refine tendsto_zero_of_exp_bound (f := fun X Y => s X Y - (0 : ℝ[X]).eval Y) (k := 0) (b := 1)
      (neg_pos.2 ha) hC fun X Y hY => ?_
    simpa using h X Y hY
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ h1 h2 => exact h2.congr h1

/-- The leading coefficient along a curve. -/
theorem locPoly_lead {N : ℕ} {P : ℝ → ℝ[X]} (hc : ∀ j, Continuous fun X => (P X).coeff j)
    (hd : ∀ X, (P X).natDegree < N + 1) {T : ℝ} {ξ : ℝ → ℝ} (hξ : Tendsto ξ atTop (𝓝 T)) :
    Tendsto (fun Y => (P (ξ Y)).eval Y / Y ^ N) atTop (𝓝 ((P T).coeff N)) := by
  have h (j : ℕ) (hj : j ∈ Finset.range (N + 1)) : Tendsto
      (fun Y => (P (ξ Y)).coeff j * (Y ^ j / Y ^ N)) atTop
      (𝓝 (if j = N then (P T).coeff N else 0)) := by
    have h1 := ((hc j).tendsto T).comp hξ
    split_ifs with e
    · subst e
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with Y hY
      simp [div_self (pow_pos hY j).ne']
    · have hj' : j < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) e
      simpa using h1.mul (tendsto_pow_div_pow_atTop_zero hj')
  have h2 := tendsto_finsetSum _ h
  rw [Finset.sum_ite_eq' _ N, ite_eq_left (Finset.self_mem_range_succ N)] at h2
  refine h2.congr fun Y => ?_
  rw [eval_eq_sum_range' (hd (ξ Y)), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _ |>.symm

/-- **Vanishing at `Y = ∞` for every `X`**, from almost every `T` and curves that tend to `T`. -/
theorem WexpMem.tendsto_zero_of_ae (hf : WexpMem M f) {ξ : ℝ → ℝ → ℝ}
    (hξ : ∀ T, Tendsto (ξ T) atTop (𝓝 T))
    (h : ∀ᵐ T, ∀ c, 0 < c → ¬∀ᶠ Y in atTop, c ≤ |f (ξ T Y) Y|) (X : ℝ) :
    Tendsto (fun Y => f X Y) atTop (𝓝 0) := by
  obtain ⟨N, P, h1, h2, h3⟩ := hf.locPoly
  have hP : ∀ N, (∀ X, (P X).natDegree < N) → ∀ X, P X = 0 := by
    intro N
    induction N with
    | zero => exact fun h X => absurd (h X) (Nat.not_lt_zero _)
    | succ N ih =>
      intro hd
      have h0 : ∀ X, (P X).coeff N = 0 := by
        by_contra! hne
        have ho : IsOpen {X | (P X).coeff N ≠ 0} := isOpen_ne_fun (h2 N) continuous_const
        obtain ⟨T, hT, hbad⟩ := (ho.measure_pos volume hne).ne' |> fun hm =>
          (frequently_ae_iff.2 hm).and_eventually h |>.exists
        have h4 := locPoly_lead h2 hd (hξ T)
        have h5 : Tendsto (fun Y => (f (ξ T Y) Y - (P (ξ T Y)).eval Y) * (Y ^ N)⁻¹) atTop
            (𝓝 0) := by
          refine ((h3 T).comp ((hξ T).prodMk tendsto_id)).zero_mul_isBoundedUnder_le ?_
          refine isBoundedUnder_of_eventually_le (a := 1) ?_
          filter_upwards [eventually_ge_atTop 1] with Y hY
          rw [Function.comp_apply, norm_inv, norm_pow, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hY)
        have h6 := (h4.add h5).abs
        rw [add_zero] at h6
        have hc := abs_pos.2 hT
        refine hbad _ (half_pos hc) ?_
        filter_upwards [h6.eventually_const_lt (half_lt_self hc), eventually_ge_atTop 1]
          with Y hY hY1
        have hp : 1 ≤ Y ^ N := one_le_pow₀ hY1
        have e : (P (ξ T Y)).eval Y / Y ^ N +
            (f (ξ T Y) Y - (P (ξ T Y)).eval Y) * (Y ^ N)⁻¹ = f (ξ T Y) Y / Y ^ N := by ring
        rw [e, abs_div, abs_of_pos (by linarith : 0 < Y ^ N)] at hY
        exact hY.le.trans (div_le_self (abs_nonneg _) hp)
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · intro X
        rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.1 (hd X)), h0, C_0]
      · refine ih fun X => ?_
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hd X)) fun e => ?_
        have h7 : P X = 0 := leadingCoeff_eq_zero.1 (by rw [leadingCoeff, e, h0])
        rw [h7, natDegree_zero] at e
        omega
  have := (h3 X).comp ((tendsto_const_nhds (x := X)).prodMk tendsto_id)
  exact this.congr fun Y => by simp [hP N h1]

/-- **A function with a finite part has no pole of order one at `a > 0`**, along a one-sided
filter `l` at `a`. -/
theorem FPable.not_pole {φ : ℝ → ℝ} (hφ : FPable φ) {a : ℝ} (ha : 0 < a) {l : Filter ℝ} [NeBot l]
    [TendstoIxxClass Icc l l] (hl : l ≤ 𝓝[≠] a) {c : ℝ} (hc : 0 < c) :
    ¬∀ᶠ x in l, c ≤ |x - a| * |φ x| := by
  intro h
  obtain ⟨_, P, Q, hi, _⟩ := hφ
  have hla : l ≤ 𝓝 a := hl.trans nhdsWithin_le_nhds
  have hi' : IntegrableOn (fun x => φ x - logTail P Q x) (Icc (a / 2) (2 * a)) := by
    unfold dlogMeasure at hi
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at hi
    have h0 : IntegrableOn (fun x => (ENNReal.ofReal x⁻¹).toReal • (φ x - logTail P Q x))
      (Ioi 0) := hi
    have h1 : IntegrableOn (fun x => (ENNReal.ofReal x⁻¹).toReal • (φ x - logTail P Q x))
      (Icc (a / 2) (2 * a)) := h0.mono_set fun x hx => lt_of_lt_of_le (half_pos ha) hx.1
    refine (h1.continuousOn_mul (g := fun x => x) continuousOn_id isCompact_Icc).congr_fun
      (fun x hx => ?_) measurableSet_Icc
    have hx0 : 0 < x := lt_of_lt_of_le (half_pos ha) hx.1
    simp only [ENNReal.toReal_ofReal (inv_pos.2 hx0).le, smul_eq_mul]
    field_simp
  have hx : Tendsto (fun x => x - a) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left hla).sub_const a
    · filter_upwards [hl self_mem_nhdsWithin] with x hx using sub_ne_zero.2 hx
  have hb : ∃ B, ∀ᶠ x in l, |logTail P Q x| ≤ B := by
    have k (R : ℝ[X]) : ∀ᶠ x in l, |R.eval (log x)| < |R.eval (log a)| + 1 := by
      have : ContinuousAt (fun x => |R.eval (log x)|) a :=
        (R.continuous.continuousAt.comp (continuousAt_log ha.ne')).abs
      exact hla (this.eventually_lt continuousAt_const (by linarith))
    refine ⟨max (|P.eval (log a)| + 1) (|Q.eval (log a)| + 1), ?_⟩
    filter_upwards [k P, k Q] with x h1 h2
    unfold logTail
    split_ifs
    · exact h1.le.trans (le_max_left _ _)
    · exact h2.le.trans (le_max_right _ _)
  obtain ⟨B, hB⟩ := hb
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter
    (f := fun x => log (x - a)) l (hla (Icc_mem_nhds (by linarith) (by linarith))) ?_
    (tendsto_abs_atBot_atTop.comp (tendsto_log_nhdsNE_zero.comp hx)) ?_ hi'
  · filter_upwards [hl self_mem_nhdsWithin] with x hx
    have h1 : DifferentiableAt ℝ (fun x => x - a) x := by fun_prop
    exact h1.log (sub_ne_zero.2 hx)
  · refine Asymptotics.IsBigO.of_bound (2 / c) ?_
    have h0 : Tendsto (fun x => |x - a| * B) l (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_iff.1 hx).1.abs).mul_const B
    filter_upwards [h, hB, hl self_mem_nhdsWithin, h0.eventually_lt_const (half_pos hc)]
      with x h1 h2 h3 h4
    have h5 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 h3)
    have h6 : deriv (fun x => log (x - a)) x = (x - a)⁻¹ := by
      rw [deriv_comp_sub_const, deriv_log]
    rw [h6, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, inv_le_iff_one_le_mul₀ h5]
    have h7 : |φ x| ≤ |φ x - logTail P Q x| + B :=
      (by simpa using abs_add_le (φ x - logTail P Q x) (logTail P Q x) :
        |φ x| ≤ _).trans (by gcongr)
    have h8 := mul_le_mul_of_nonneg_left h7 h5.le
    rw [show 2 / c * |φ x - logTail P Q x| * |x - a| =
      2 * (|x - a| * |φ x - logTail P Q x|) / c by ring, le_div_iff₀ hc]
    linarith

end QED.Polylog

end
