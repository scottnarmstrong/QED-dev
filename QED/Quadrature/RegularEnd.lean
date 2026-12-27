/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.BoundarySingular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integral up to a regular singular end point

`Z` solves a linear system on `(0, b]` and `V` is an approximate fundamental matrix near the
singular point `0`. The coefficients `c = V⁻¹ Z` then have limits at `0`. If a row `ℓ` consists of
terms `x ^ a (log x) ^ k` up to a small remainder and `ℓ c` is integrable up to `0`, the limits
satisfy linear equations: the coefficients of all terms with `a ≤ -1` vanish exactly. So these
terms do not contribute to the error, however large they are, and the integral up to the end point
is the sum of the elementary integrals of the other terms, with an explicit error.

No bound of the solution near `0` is used, only the integrability of the one combination. The gain
`μ` of the approximate fundamental matrix must exceed the order `q` of the pole of the row minus
one.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory
namespace QED.Quadrature.RegularEnd

/-! ### Powers and logarithms -/

/-- The function `x ^ a (log x) ^ k`. -/
noncomputable def term (p : ℝ × ℕ) (x : ℝ) : ℝ := x ^ p.1 * log x ^ p.2

/-- The integral of `x ^ a (log x) ^ k` over `(0, b]` for `-1 < a`. -/
noncomputable def moment (a b : ℝ) : ℕ → ℝ
  | 0 => b ^ (a + 1) / (a + 1)
  | k + 1 => (b ^ (a + 1) * log b ^ (k + 1) - (k + 1) * moment a b k) / (a + 1)

theorem term_tendsto {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ a * log x ^ k) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using LinearSystem.power_zero ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (div_pos ha hk')).pow k
  rw [zero_pow hk.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_pow, ← rpow_natCast (x ^ (a / k)), ← rpow_mul (le_of_lt hx), div_mul_cancel₀ _ hk'.ne',
    mul_comm]

theorem term_cont (p : ℝ × ℕ) : ContinuousOn (term p) (Ioi 0) := fun x hx =>
  ((continuousAt_rpow_const x p.1 (.inl (ne_of_gt hx))).mul
    ((continuousAt_log (ne_of_gt hx)).pow _)).continuousWithinAt

theorem inv_log_tendsto : Tendsto (fun x : ℝ => (log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero

/-- A term is negligible against a term with a smaller power, or with the same power and more
logarithms. -/
theorem ratio_tendsto {p r : ℝ × ℕ} (h : r.1 < p.1 ∨ r.1 = p.1 ∧ p.2 < r.2) :
    Tendsto (fun x => term p x / term r x) (𝓝[>] 0) (𝓝 0) := by
  have hl : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  rcases h with h | ⟨h, hk⟩
  · have h₁ := (term_tendsto (sub_pos.2 h) p.2).mul (inv_log_tendsto.pow r.2)
    rw [zero_mul] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hl] with x hx hx1
    have hx : (0 : ℝ) < x := hx
    have := (rpow_pos_of_pos hx r.1).ne'
    have := (log_neg hx hx1).ne
    rw [term, term, rpow_sub hx, inv_pow]
    field_simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hk
    have h₁ := inv_log_tendsto.pow (d + 1)
    rw [zero_pow d.succ_ne_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hl] with x hx hx1
    have hx : (0 : ℝ) < x := hx
    have := (rpow_pos_of_pos hx r.1).ne'
    have := (log_neg hx hx1).ne
    rw [term, term, ← h, hd, inv_pow]
    field_simp
    ring

/-- **Integrability forces the singular coefficients to vanish.** -/
theorem coefficients_zero {T : Finset (ℝ × ℕ)} {A : ℝ × ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hT : ∀ p ∈ T, p.1 ≤ -1) (hi : IntegrableOn (fun x => ∑ p ∈ T, A p * term p x) (Ioc 0 b)) :
    ∀ p ∈ T, A p = 0 := by
  classical
  by_contra! h
  obtain ⟨p, hp, hA⟩ := h
  set S := T.filter fun p => A p ≠ 0 with hS
  obtain ⟨r, hr, hm⟩ := S.exists_min_image (fun p => toLex (p.1, -(p.2 : ℤ)))
    ⟨p, mem_filter.2 ⟨hp, hA⟩⟩
  obtain ⟨hrT, hrA⟩ := mem_filter.1 hr
  -- after division by the leading term the sum tends to its coefficient
  have hlim : Tendsto (fun x => ∑ p ∈ S, A p * (term p x / term r x)) (𝓝[>] 0) (𝓝 (A r)) := by
    have hl : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    have e : A r = ∑ p ∈ S, if p = r then A r else 0 := by simp [hr]
    rw [e]
    refine tendsto_finsetSum _ fun p hp => ?_
    split_ifs with hpr
    · subst hpr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hl] with x hx hx1
      have hx : (0 : ℝ) < x := hx
      rw [div_self, mul_one]
      exact mul_ne_zero (rpow_pos_of_pos hx _).ne' (pow_ne_zero _ (log_neg hx hx1).ne)
    · have h₁ := hm p hp
      rw [Prod.Lex.toLex_le_toLex] at h₁
      have h₂ : r.1 < p.1 ∨ r.1 = p.1 ∧ p.2 < r.2 := by
        refine h₁.imp id fun ⟨h, h'⟩ => ⟨h, ?_⟩
        have h' : -(r.2 : ℤ) ≤ -(p.2 : ℤ) := h'
        refine lt_of_le_of_ne (by omega) fun e => hpr (Prod.ext h.symm e)
      simpa using (ratio_tendsto h₂).const_mul (A p)
  have hsum (x : ℝ) : ∑ p ∈ T, A p * term p x = ∑ p ∈ S, A p * term p x := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · simp [not_not.1 h]
  -- so the sum is at least a multiple of `1 / x`
  have hlow : ∀ᶠ x in 𝓝[>] (0 : ℝ), |A r| / 2 * x ^ (-1 : ℝ) ≤ |∑ p ∈ T, A p * term p x| := by
    have h₁ : ∀ᶠ x in 𝓝[>] (0 : ℝ), |A r| / 2 < |∑ p ∈ S, A p * (term p x / term r x)| :=
      hlim.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hrA)))
    have h₂ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < exp (-1) := nhdsWithin_le_nhds (gt_mem_nhds (exp_pos _))
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with x h₁ h₂ hx
    have hx : (0 : ℝ) < x := hx
    have hx1 : x ≤ 1 := h₂.le.trans (exp_le_one_iff.2 (by norm_num))
    have hlog : log x < -1 := (log_lt_iff_lt_exp hx).2 h₂
    have ht : x ^ (-1 : ℝ) ≤ |term r x| := by
      rw [term, abs_mul, abs_of_pos (rpow_pos_of_pos hx _), abs_pow]
      have h₃ : 1 ≤ |log x| ^ r.2 := one_le_pow₀ (by rw [abs_of_neg (by linarith)]; linarith)
      have h₄ := rpow_le_rpow_of_exponent_ge hx hx1 (hT r hrT)
      have := rpow_pos_of_pos hx (-1)
      nlinarith
    have h0 : term r x ≠ 0 := abs_pos.1 ((rpow_pos_of_pos hx _).trans_le ht)
    have e : ∑ p ∈ T, A p * term p x = (∑ p ∈ S, A p * (term p x / term r x)) * term r x := by
      rw [hsum, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      field_simp
    rw [e, abs_mul]
    exact mul_le_mul h₁.le ht (rpow_pos_of_pos hx _).le (abs_nonneg _)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlow.and (Ioc_mem_nhdsGT hb))
  have hδ : 0 < δ := hδ
  have hn : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 δ) := by
    have h₁ : IntegrableOn (fun x => (|A r| / 2)⁻¹ * ‖∑ p ∈ T, A p * term p x‖) (Ioo 0 δ) :=
      ((hi.mono_set fun x hx => (hsub hx).2).norm).const_mul _
    refine h₁.mono' ?_ ?_
    · exact (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        .inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h₂ := (hsub hx).1
      have h₃ : 0 < |A r| / 2 := half_pos (abs_pos.2 hrA)
      rw [Real.norm_of_nonneg (rpow_pos_of_pos hx.1 _).le, inv_mul_eq_div, le_div_iff₀ h₃, mul_comm]
      exact h₂
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hn)

/-- The elementary integrals. -/
theorem term_integral {a b : ℝ} (ha : -1 < a) (hb : 0 < b) (k : ℕ) :
    IntegrableOn (term (a, k)) (Ioc 0 b) ∧ ∫ x in Ioc 0 b, term (a, k) x = moment a b k := by
  have ha' : 0 < a + 1 := by linarith
  induction k with
  | zero =>
    have h₁ : IntegrableOn (fun x : ℝ => x ^ a) (Ioc 0 b) :=
      (intervalIntegral.intervalIntegrable_rpow' ha).1
    have e : term (a, 0) = fun x => x ^ a := by ext x; simp [term]
    rw [e, moment, ← intervalIntegral.integral_of_le hb.le, integral_rpow (.inl ha),
      zero_rpow ha'.ne', sub_zero]
    exact ⟨h₁, rfl⟩
  | succ k ih =>
    obtain ⟨i₀, e₀⟩ := ih
    -- the next term is of the order of a smaller power
    have i₁ : IntegrableOn (term (a, k + 1)) (Ioc 0 b) := by
      have h₀ : 0 < (a + 1) / 2 := by linarith
      obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Ioc 0 b, |x ^ ((a + 1) / 2) * log x ^ (k + 1)| ≤ C := by
        have hc : ContinuousOn (Function.update
            (fun x : ℝ => x ^ ((a + 1) / 2) * log x ^ (k + 1)) 0 0) (Icc 0 b) := by
          have e : Icc 0 b \ {0} = Ioc 0 b := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_Icc, mem_singleton_iff, Set.mem_Ioc]
            exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
              fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
          rw [continuousOn_update_iff, e]
          exact ⟨(term_cont ((a + 1) / 2, k + 1)).mono Ioc_subset_Ioi_self, fun _ =>
            (term_tendsto h₀ (k + 1)).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine ⟨C, fun x hx => ?_⟩
        have := hC x (Ioc_subset_Icc_self hx)
        rwa [Function.update_of_ne hx.1.ne', norm_eq_abs] at this
      have h₂ : IntegrableOn (fun x : ℝ => C * x ^ ((a - 1) / 2)) (Ioc 0 b) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul C
      refine h₂.mono' (((term_cont _).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have e : term (a, k + 1) x =
          x ^ ((a + 1) / 2) * log x ^ (k + 1) * x ^ ((a - 1) / 2) := by
        rw [term, mul_right_comm, ← rpow_add hx.1]
        congr 2
        ring
      rw [norm_eq_abs, e, abs_mul, abs_of_pos (rpow_pos_of_pos hx.1 ((a - 1) / 2))]
      exact mul_le_mul_of_nonneg_right (hC x hx) (rpow_pos_of_pos hx.1 _).le
    refine ⟨i₁, ?_⟩
    -- integration by parts
    let B : ℝ → ℝ := Function.update (fun x => x ^ (a + 1) * log x ^ (k + 1)) 0 0
    have hB : ContinuousOn B (Icc 0 b) := by
      have e : Icc 0 b \ {0} = Ioc 0 b := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Icc, mem_singleton_iff, Set.mem_Ioc]
        exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
          fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
      rw [continuousOn_update_iff, e]
      exact ⟨(term_cont (a + 1, k + 1)).mono Ioc_subset_Ioi_self, fun _ =>
        (term_tendsto ha' (k + 1)).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
    have i₂ : IntegrableOn (fun x => (a + 1) * term (a, k + 1) x + (k + 1) * term (a, k) x)
        (Ioc 0 b) := (i₁.const_mul _).add (i₀.const_mul _)
    have h := integral_eq_of_hasDerivAt_off_countable_of_le B
      (fun x => (a + 1) * term (a, k + 1) x + (k + 1) * term (a, k) x) hb.le
      countable_empty hB (fun x hx => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 i₂)
    · rw [intervalIntegral.integral_of_le hb.le, integral_add (i₁.const_mul _) (i₀.const_mul _),
        integral_const_mul, integral_const_mul, e₀] at h
      simp only [B, Function.update_self, Function.update_of_ne hb.ne', sub_zero] at h
      rw [moment, eq_div_iff ha'.ne']
      linarith
    · have hx0 : 0 < x := hx.1.1
      have h₁ := (hasDerivAt_rpow_const (p := a + 1) (.inl hx0.ne')).mul
        ((hasDerivAt_log hx0.ne').pow (k + 1))
      refine (h₁.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp only [term, Pi.pow_apply, add_sub_cancel_right, Nat.add_sub_cancel]
        rw [rpow_add_one hx0.ne']
        push_cast
        field_simp
      · filter_upwards [lt_mem_nhds hx0] with z hz using Function.update_of_ne hz.ne' _ _

/-! ### The coefficients of the solution -/

variable {n : ℕ} {w : Fin n → ℝ} {b h μ : ℝ}

/-- A function with derivative of the order `t ^ (μ - 1)` has a limit at zero. -/
theorem limit_row {g g' : ℝ → ℝ} {S : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hg : ∀ t ∈ Ioc 0 b, HasDerivWithinAt g (g' t) (Ioc 0 b) t)
    (hS : ∀ t ∈ Ioc 0 b, |g' t| ≤ S * t ^ (μ - 1)) :
    ∃ l, ∀ t ∈ Ioc 0 b, |g t - l| ≤ S / μ * t ^ μ := by
  have hS0 : 0 ≤ S / μ := div_nonneg (nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hS b ⟨hb, le_rfl⟩)) (rpow_pos_of_pos hb _)) hμ.le
  have inc {ε t : ℝ} (ht : t ∈ Ioc 0 b) (hε : ε ∈ Ioc 0 t) : |g t - g ε| ≤ S / μ * t ^ μ := by
    have h₁ := LinearSystem.increment_bound hμ hg hS ht hε
    have h₂ := mul_nonneg hS0 (rpow_pos_of_pos hε.1 μ).le
    linarith
  let u : ℕ → ℝ := fun k => b * (1 / ((k : ℝ) + 1))
  have u₀ (k : ℕ) : 0 < u k := mul_pos hb Nat.one_div_pos_of_nat
  have u₁ {k m : ℕ} (hkm : k ≤ m) : u m ≤ u k :=
    mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hkm) hb.le
  have u₂ (k : ℕ) : u k ≤ b := by simpa [u] using u₁ (Nat.zero_le k)
  have ut : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
  have ut' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ut, .of_forall u₀⟩
  have hu : CauchySeq fun k => g (u k) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (S / μ * u N ^ μ)) (fun k m N hk hm => ?_) ?_
    · have h₁ := inc ⟨u₀ N, u₂ N⟩ ⟨u₀ k, u₁ hk⟩
      have h₂ := inc ⟨u₀ N, u₂ N⟩ ⟨u₀ m, u₁ hm⟩
      have h₃ := abs_sub_le (g (u k)) (g (u N)) (g (u m))
      rw [abs_sub_comm (g (u k)) (g (u N))] at h₃
      rw [Real.dist_eq]
      linarith
    · simpa using (((LinearSystem.power_zero hμ).comp ut').const_mul (S / μ)).const_mul 2
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨l, fun t ht => le_of_tendsto (hl.const_sub (g t)).abs ?_⟩
  filter_upwards [ut.eventually (gt_mem_nhds ht.1)] with k hk using inc ht ⟨u₀ k, hk.le⟩

/-- The coefficients stay bounded if their system has an integrable matrix. -/
theorem coefficient_bound {c : ℝ → Fin n → ℝ} {H : ℝ → Fin n → Fin n → ℝ} {e : ℝ}
    (hw : ∀ i, 0 < w i) (hμ : 0 < μ)
    (hc : ∀ t ∈ Ioc 0 b, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) (Ioc 0 b) t)
    (hH : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (he : ∀ i, |c b i| ≤ w i * e) :
    ∀ t ∈ Ioc 0 b, ∀ i, |c t i| ≤ w i * (e * exp (h * b ^ μ / μ)) := by
  intro t ht i
  have hs : Icc t b ⊆ Ioc 0 b := fun x hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have hb : 0 < b := ht.1.trans_le ht.2
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_left
    (LinearSystem.rate_nonneg hw i (hH b ⟨hb, le_rfl⟩)) (rpow_pos_of_pos hb _)
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have := LinearSystem.backward (D := c) (K := H) (r := fun _ _ => 0) (a := t) (b := b)
    (κ := fun x => h * x ^ (μ - 1)) (δ := fun _ => 0)
    (B := fun x => e * exp (h / μ * (b ^ μ - x ^ μ)))
    (B' := fun x => h * x ^ (μ - 1) * (e * exp (h / μ * (b ^ μ - x ^ μ))) + 0)
    (k := h * (t ^ (μ - 1) + b ^ (μ - 1))) hw
    (fun x hx => by simpa only [add_zero] using (hc x (hs hx)).mono hs)
    (fun x hx j => (LinearSystem.diagonal_le (hH x (hs hx) j) hw).2)
    (fun x _ j => by simp) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => le_rfl)
    (by simpa using he) t ⟨le_rfl, ht.2⟩ i
  · refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ he0) (hw i).le)
    refine exp_le_exp.2 ?_
    have h₁ := mul_nonneg (div_nonneg hh hμ.le) (rpow_pos_of_pos ht.1 μ).le
    calc h / μ * (b ^ μ - t ^ μ) = h * b ^ μ / μ - h / μ * t ^ μ := by ring
      _ ≤ _ := by linarith
  · refine mul_le_mul_of_nonneg_left ?_ hh
    have hx0 := (hs hx).1
    have p₁ := (rpow_pos_of_pos ht.1 (μ - 1)).le
    have p₂ := (rpow_pos_of_pos hb (μ - 1)).le
    rcases le_total 0 (μ - 1) with h₁ | h₁
    · linarith [rpow_le_rpow hx0.le hx.2 h₁]
    · linarith [rpow_le_rpow_of_nonpos ht.1 hx.1 h₁]
  · have hx0 := (hs hx).1
    refine ((((hasDerivAt_rpow_const (p := μ) (.inl hx0.ne')).const_sub (b ^ μ)).const_mul
      (h / μ)).exp.const_mul e).congr_deriv ?_
    field_simp
    ring

/-- **Limits of the coefficients**, with an explicit rate. -/
theorem coefficient_limit {c : ℝ → Fin n → ℝ} {H : ℝ → Fin n → Fin n → ℝ} {e κ : ℝ}
    (hw : ∀ i, 0 < w i) (hb : 0 < b) (hμ : 0 < μ)
    (hc : ∀ t ∈ Ioc 0 b, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) (Ioc 0 b) t)
    (hH : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (he : ∀ i, |c b i| ≤ w i * e) (hκ : h * (e * exp (h * b ^ μ / μ)) / μ ≤ κ) :
    ∃ c₀ : Fin n → ℝ, ∀ t ∈ Ioc 0 b, ∀ i, |c t i - c₀ i| ≤ w i * (κ * t ^ μ) := by
  have hB := coefficient_bound hw hμ hc hH he
  have key (i : Fin n) : ∃ l, ∀ t ∈ Ioc 0 b, |c t i - l| ≤ w i * (κ * t ^ μ) := by
    have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
    obtain ⟨l, hl⟩ := limit_row (g := fun t => c t i) (S := w i * (h * (e * exp (h * b ^ μ / μ))))
      hb hμ (fun t ht => hasDerivWithinAt_pi.mp (hc t ht) i) fun t ht => by
        calc |∑ j, H t i j * c t j| ≤ ∑ j, |H t i j| * w j * (e * exp (h * b ^ μ / μ)) := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
              rw [abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hB t ht j) (abs_nonneg _)
          _ = (∑ j, |H t i j| * w j) * (e * exp (h * b ^ μ / μ)) := (sum_mul _ _ _).symm
          _ ≤ h * t ^ (μ - 1) * w i * (e * exp (h * b ^ μ / μ)) :=
              mul_le_mul_of_nonneg_right (hH t ht i) (by positivity)
          _ = _ := by ring
    refine ⟨l, fun t ht => (hl t ht).trans ?_⟩
    calc _ = w i * (h * (e * exp (h * b ^ μ / μ)) / μ * t ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hκ (rpow_pos_of_pos ht.1 _).le) (hw i).le
  choose c₀ h₀ using key
  exact ⟨c₀, fun t ht i => h₀ i t ht⟩

/-! ### The integral -/

variable {T : Finset (ℝ × ℕ)} {α : ℝ × ℕ → Fin n → ℝ} {l c : ℝ → Fin n → ℝ} {F : ℝ → ℝ}
  {c₀ : Fin n → ℝ} {κ G lam d q ν : ℝ}

/-- The indices of the integrable terms. -/
noncomputable def regular (T : Finset (ℝ × ℕ)) : Finset (ℝ × ℕ) :=
  open scoped Classical in T.filter fun p => -1 < p.1

/-- **The integral up to a regular singular end point.** The coefficients `c` tend to `c₀` with
the rate `x ^ μ`; the row `l` consists of the terms `T` and a remainder of the order `x ^ ν`. If
`F = l c` is integrable, the coefficients of the terms with `a ≤ -1` vanish at `c₀`, and the
integral is the sum of the elementary integrals of the other terms up to an explicit error. -/
theorem integral_end (hb : 0 < b)
    (hF : ∀ x ∈ Ioc 0 b, F x = ∑ j, l x j * c x j) (hi : IntegrableOn F (Ioc 0 b))
    (hc : ∀ x ∈ Ioc 0 b, ∀ i, |c x i - c₀ i| ≤ w i * (κ * x ^ μ)) (h₀ : ∀ i, |c₀ i| ≤ w i * G)
    (hl : ∀ x ∈ Ioc 0 b, ∑ j, |l x j| * w j ≤ lam * x ^ (-q)) (hq : q < μ + 1)
    (hr : ∀ x ∈ Ioc 0 b, ∑ j, |l x j - ∑ p ∈ T, α p j * term p x| * w j ≤ d * x ^ ν)
    (hν : -1 < ν) (hκ : 0 ≤ κ) (hG : 0 ≤ G) :
    (∀ p ∈ T, p.1 ≤ -1 → ∑ j, α p j * c₀ j = 0) ∧
      |(∫ x in Ioc 0 b, F x) - ∑ p ∈ regular T, (∑ j, α p j * c₀ j) * moment p.1 b p.2| ≤
        lam * κ * (b ^ (μ - q + 1) / (μ - q + 1)) + d * G * (b ^ (ν + 1) / (ν + 1)) := by
  classical
  set A : ℝ × ℕ → ℝ := fun p => ∑ j, α p j * c₀ j with hA
  set E : ℝ → ℝ := fun x => F x - ∑ p ∈ T, A p * term p x with hE
  have hreg : regular T = T.filter fun p => -1 < p.1 := by
    unfold regular
    congr
  -- the remainder
  have bE : ∀ x ∈ Ioc 0 b, |E x| ≤ lam * κ * x ^ (μ - q) + d * G * x ^ ν := by
    intro x hx
    have e : E x = ∑ j, l x j * (c x j - c₀ j) +
        ∑ j, (l x j - ∑ p ∈ T, α p j * term p x) * c₀ j := by
      have e₁ : ∑ p ∈ T, A p * term p x = ∑ j, (∑ p ∈ T, α p j * term p x) * c₀ j := by
        simp only [hA, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
      rw [hE]
      simp only
      rw [hF x hx, e₁, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have b₁ {u v : Fin n → ℝ} {K : ℝ} (hv : ∀ j, |v j| ≤ w j * K) :
        |∑ j, u j * v j| ≤ (∑ j, |u j| * w j) * K := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    have hx0 := (rpow_pos_of_pos hx.1 μ).le
    calc |E x| ≤ lam * x ^ (-q) * (κ * x ^ μ) + d * x ^ ν * G := by
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (b₁ (hc x hx)).trans (mul_le_mul_of_nonneg_right (hl x hx) (by positivity))
          · exact (b₁ h₀).trans (mul_le_mul_of_nonneg_right (hr x hx) hG)
      _ = lam * κ * (x ^ (-q) * x ^ μ) + d * G * x ^ ν := by ring
      _ = _ := by rw [← rpow_add hx.1]; congr 3; ring
  have pw {a : ℝ} (ha : -1 < a) := term_integral ha hb 0
  have pe (a : ℝ) : term (a, 0) = fun x => x ^ a := by ext x; simp [term]
  have i₁ : IntegrableOn (fun x => lam * κ * x ^ (μ - q) + d * G * x ^ ν) (Ioc 0 b) := by
    have h₁ := (pw (a := μ - q) (by linarith)).1
    have h₂ := (pw hν).1
    rw [pe] at h₁ h₂
    exact (h₁.const_mul _).add (h₂.const_mul _)
  have iT (p : ℝ × ℕ) (hp : -1 < p.1) : IntegrableOn (term p) (Ioc 0 b) :=
    (term_integral hp hb p.2).1
  have iE : IntegrableOn E (Ioc 0 b) := by
    refine i₁.mono' (hi.aestronglyMeasurable.sub ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact continuousOn_finsetSum _ fun p _ =>
        continuousOn_const.mul ((term_cont p).mono Ioc_subset_Ioi_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using bE x hx
  have iR : IntegrableOn (fun x => ∑ p ∈ regular T, A p * term p x) (Ioc 0 b) :=
    integrable_finsetSum _ fun p hp =>
      (iT p (by rw [hreg] at hp; exact (mem_filter.1 hp).2)).const_mul _
  have esplit (x : ℝ) : ∑ p ∈ T, A p * term p x = ∑ p ∈ regular T, A p * term p x +
      ∑ p ∈ T.filter (fun p => ¬ -1 < p.1), A p * term p x := by
    rw [hreg, sum_filter_add_sum_filter_not]
  have zero : ∀ p ∈ T.filter (fun p => ¬ -1 < p.1), A p = 0 := by
    refine coefficients_zero hb (fun p hp => not_lt.1 (mem_filter.1 hp).2) ?_
    refine ((hi.sub iE).sub iR).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hE, esplit x]
    ring
  refine ⟨fun p hp h => zero p (mem_filter.2 ⟨hp, not_lt.2 h⟩), ?_⟩
  have e : ∫ x in Ioc 0 b, F x = (∫ x in Ioc 0 b, E x) +
      ∑ p ∈ regular T, A p * moment p.1 b p.2 := by
    have e₁ : ∑ p ∈ regular T, A p * moment p.1 b p.2 =
        ∫ x in Ioc 0 b, ∑ p ∈ regular T, A p * term p x := by
      rw [integral_finsetSum _ fun p hp =>
        (iT p (by rw [hreg] at hp; exact (mem_filter.1 hp).2)).const_mul _]
      refine sum_congr rfl fun p hp => ?_
      rw [integral_const_mul]
      congr 1
      exact (term_integral (by rw [hreg] at hp; exact (mem_filter.1 hp).2) hb p.2).2.symm
    rw [e₁, ← integral_add iE iR]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hE, esplit x]
    rw [sum_eq_zero (s := T.filter fun p => ¬ -1 < p.1) fun p hp => by rw [zero p hp, zero_mul]]
    ring
  rw [e, add_sub_cancel_right]
  have h₁ := (pw (a := μ - q) (by linarith))
  have h₂ := (pw hν)
  rw [pe, moment] at h₁ h₂
  rw [← h₁.2, ← h₂.2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.1.const_mul _) (h₂.1.const_mul _)]
  exact norm_integral_le_of_norm_le (f := E) i₁ (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using bE x hx)

/-- **Regular singular end point, from an approximate start value.** The coefficients solve a
linear system with the matrix `H` of the order `x ^ (μ - 1)`, and are known at `b` up to `ε`. The
integral of `l c` up to the end point is the sum of the elementary integrals of the terms with
`a > -1`, taken with the approximate coefficients `γ`. The terms with `a ≤ -1` do not enter. -/
theorem regular_end {H : ℝ → Fin n → Fin n → ℝ} {γ : Fin n → ℝ} {g ε : ℝ}
    (hw : ∀ i, 0 < w i) (hb : 0 < b) (hμ : 0 < μ)
    (hc : ∀ t ∈ Ioc 0 b, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) (Ioc 0 b) t)
    (hH : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (hγ : ∀ i, |c b i - γ i| ≤ w i * ε) (hg : ∀ i, |γ i| ≤ w i * g)
    (hκ : h * ((g + ε) * exp (h * b ^ μ / μ)) / μ ≤ κ) (hκ0 : 0 ≤ κ) (hg0 : 0 ≤ g) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ Ioc 0 b, F x = ∑ j, l x j * c x j) (hi : IntegrableOn F (Ioc 0 b))
    (hl : ∀ x ∈ Ioc 0 b, ∑ j, |l x j| * w j ≤ lam * x ^ (-q)) (hq : q < μ + 1)
    (hr : ∀ x ∈ Ioc 0 b, ∑ j, |l x j - ∑ p ∈ T, α p j * term p x| * w j ≤ d * x ^ ν)
    (hν : -1 < ν) :
    ∃ c₀ : Fin n → ℝ, (∀ p ∈ T, p.1 ≤ -1 → ∑ j, α p j * c₀ j = 0) ∧
      (∀ x ∈ Ioc 0 b, ∀ i, |c x i - c₀ i| ≤ w i * (κ * x ^ μ)) ∧
      (∀ i, |c₀ i - γ i| ≤ w i * (ε + κ * b ^ μ)) ∧
      |(∫ x in Ioc 0 b, F x) - ∑ p ∈ regular T, (∑ j, α p j * γ j) * moment p.1 b p.2| ≤
        lam * κ * (b ^ (μ - q + 1) / (μ - q + 1)) +
          d * (g + ε + κ * b ^ μ) * (b ^ (ν + 1) / (ν + 1)) +
          (ε + κ * b ^ μ) * ∑ p ∈ regular T, (∑ j, |α p j| * w j) * |moment p.1 b p.2| := by
  have hbb : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  have he (i : Fin n) : |c b i| ≤ w i * (g + ε) := by
    have := abs_add_le (c b i - γ i) (γ i)
    rw [sub_add_cancel] at this
    linarith [hγ i, hg i]
  obtain ⟨c₀, h₀⟩ := coefficient_limit hw hb hμ hc hH he hκ
  have h₁ (i : Fin n) : |c₀ i - γ i| ≤ w i * (ε + κ * b ^ μ) := by
    have h₂ := h₀ b hbb i
    have h₃ := abs_sub_le (c₀ i) (c b i) (γ i)
    rw [abs_sub_comm (c₀ i) (c b i)] at h₃
    linarith [hγ i]
  have h₂ (i : Fin n) : |c₀ i| ≤ w i * (g + ε + κ * b ^ μ) := by
    have := abs_add_le (c₀ i - γ i) (γ i)
    rw [sub_add_cancel] at this
    linarith [h₁ i, hg i]
  have hb' := (rpow_pos_of_pos hb μ).le
  obtain ⟨z, hz⟩ := integral_end (T := T) (α := α) hb hF hi h₀ h₂ hl hq hr hν hκ0
    (by positivity)
  refine ⟨c₀, z, h₀, h₁, ?_⟩
  have h₄ : |∑ p ∈ regular T, (∑ j, α p j * c₀ j) * moment p.1 b p.2 -
      ∑ p ∈ regular T, (∑ j, α p j * γ j) * moment p.1 b p.2| ≤
      (ε + κ * b ^ μ) * ∑ p ∈ regular T, (∑ j, |α p j| * w j) * |moment p.1 b p.2| := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [← sub_mul, abs_mul, ← sum_sub_distrib, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    calc |α p j| * |c₀ j - γ j| ≤ |α p j| * (w j * (ε + κ * b ^ μ)) :=
          mul_le_mul_of_nonneg_left (h₁ j) (abs_nonneg _)
      _ = _ := by ring
  have h₅ := abs_sub_le (∫ x in Ioc 0 b, F x)
    (∑ p ∈ regular T, (∑ j, α p j * c₀ j) * moment p.1 b p.2)
    (∑ p ∈ regular T, (∑ j, α p j * γ j) * moment p.1 b p.2)
  linarith

/-! ### From a linear system to its coefficients -/

open Matrix in
/-- The coefficients `c = W Z` of a solution `Z` of `Z' = B Z` with respect to the columns of
`V = W⁻¹` solve a linear system. If `W` is an exact inverse fundamental matrix, its matrix is
zero. -/
theorem coefficient_deriv {Z : ℝ → Fin n → ℝ} {B W' : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {W : ℝ → Matrix (Fin n) (Fin n) ℝ} {S : Set ℝ} {t : ℝ}
    (hZ : HasDerivWithinAt Z (B *ᵥ Z t) S t)
    (hW : ∀ i j, HasDerivWithinAt (fun t => W t i j) (W' i j) S t) (hV : V * W t = 1) :
    HasDerivWithinAt (fun t => W t *ᵥ Z t)
      (fun i => ∑ j, ((W' + W t * B) * V) i j * (W t *ᵥ Z t) j) S t := by
  have e : (fun i => ∑ j, ((W' + W t * B) * V) i j * (W t *ᵥ Z t) j) =
      W' *ᵥ Z t + W t *ᵥ (B *ᵥ Z t) := by
    change ((W' + W t * B) * V) *ᵥ (W t *ᵥ Z t) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one, add_mulVec, mulVec_mulVec]
  rw [e]
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  have h : HasDerivWithinAt (fun t => ∑ j, W t i j * Z t j)
      (∑ j, (W' i j * Z t j + W t i j * (B *ᵥ Z t) j)) S t :=
    HasDerivWithinAt.fun_sum fun j _ => (hW i j).mul (hasDerivWithinAt_pi.mp hZ j)
  refine h.congr_deriv ?_
  rw [sum_add_distrib]
  rfl

open Matrix in
/-- The matrix of the coefficients in terms of the residual `V' - B V` of the approximate
fundamental matrix. -/
theorem coefficient_matrix {B V' W' : Matrix (Fin n) (Fin n) ℝ}
    {V W : ℝ → Matrix (Fin n) (Fin n) ℝ} {S : Set ℝ} {t : ℝ} (hS : UniqueDiffWithinAt ℝ S t)
    (ht : t ∈ S) (hW : ∀ i j, HasDerivWithinAt (fun t => W t i j) (W' i j) S t)
    (hV : ∀ i j, HasDerivWithinAt (fun t => V t i j) (V' i j) S t)
    (h : ∀ t ∈ S, W t * V t = 1) :
    (W' + W t * B) * V t = -(W t * (V' - B * V t)) := by
  have e : W' * V t + W t * V' = 0 := by
    ext i j
    have h₁ : HasDerivWithinAt (fun t => ∑ k, W t i k * V t k j)
        (∑ k, (W' i k * V t k j + W t i k * V' k j)) S t :=
      HasDerivWithinAt.fun_sum fun k _ => (hW i k).mul (hV k j)
    have h₂ : HasDerivWithinAt (fun t => ∑ k, W t i k * V t k j) 0 S t := by
      refine (hasDerivWithinAt_const t S ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr
        (fun x hx => ?_) ?_
      · rw [← h x hx, mul_apply]
      · rw [← h t ht, mul_apply]
    have := hS.eq_deriv _ h₁ h₂
    rw [sum_add_distrib] at this
    simpa only [Matrix.add_apply, mul_apply, Matrix.zero_apply] using this
  rw [Matrix.add_mul, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc]
  abel

open Matrix in
/-- A row applied to the solution is the row `r V` applied to the coefficients. -/
theorem row_coefficients {V W : Matrix (Fin n) (Fin n) ℝ} (h : V * W = 1) (r Z : Fin n → ℝ) :
    ∑ j, r j * Z j = ∑ j, (r ᵥ* V) j * (W *ᵥ Z) j := by
  change r ⬝ᵥ Z = (r ᵥ* V) ⬝ᵥ (W *ᵥ Z)
  rw [← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

end QED.Quadrature.RegularEnd
end
