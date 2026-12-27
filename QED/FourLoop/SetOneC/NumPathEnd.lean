/-
Released under Apache 2.0.
-/
module
public import QED.Quadrature.LinearSystemIntegral
public import QED.Quadrature.LinearSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The last panel: a singular end point with logarithms

A linear system `X' = (N / t + M(t)) X` on `(0, b]` is compared with an approximate solution
`P(t) = ∑ k < m, log (t / b) ^ k * p k (t)`.

* `log_residual`: the residual of `P` from the residuals of the levels `p k`, which satisfy the
  system with the additional term `(k + 1) / t * p (k + 1)`; the logarithms cost the factor
  `k! / h ^ k` and the weight `(b / t) ^ h`.
* `end_value`: for a function whose row of `N` is zero, `X b - ∫ X'` over `(0, b]`, its value
  at the end point `t = 0`, is compared with the limit of `P`. The error of the
  other functions enters through the integral of `(b / t) ^ h`.
* `end_log`: both together.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Finset

namespace QED.FourLoop.DressedLoop.Num.PathEnd

open QED.Quadrature.LinearSystem

noncomputable section

variable {n : ℕ} {w : Fin n → ℝ} {b h t : ℝ}

/-! ### Powers of the logarithm -/

/-- `|log (t / b)| ^ k ≤ (k! / h ^ k) (b / t) ^ h`. -/
theorem log_pow_le (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Set.Ioc 0 b) (k : ℕ) :
    |log (t / b) ^ k| ≤ k.factorial / h ^ k * (b / t) ^ h := by
  have hq : 0 < b / t := div_pos hb ht.1
  have h1 : log (t / b) = -log (b / t) := by rw [← log_inv, inv_div]
  have h2 : 0 ≤ log (b / t) := log_nonneg ((one_le_div ht.1).mpr ht.2)
  have h3 := pow_div_factorial_le_exp (h * log (b / t)) (mul_nonneg hh.le h2) k
  rw [abs_pow, h1, abs_neg, abs_of_nonneg h2, rpow_def_of_pos hq, mul_comm (log (b / t)) h]
  rw [div_le_iff₀ (by positivity), mul_pow] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### The approximate solution -/

/-- The approximation `∑ k < m, log (t / b) ^ k * p k i t`. -/
def approx (b : ℝ) (m : ℕ) (p : ℕ → ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ range m, log (t / b) ^ k * p k t i

/-- The derivative of `approx`, with the terms collected by powers of the logarithm. -/
def approx' (b : ℝ) (m : ℕ) (p p' : ℕ → ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ range m, log (t / b) ^ k * (p' k t i + (k + 1) / t * p (k + 1) t i)

theorem hasDerivAt_approx {m : ℕ} {p p' : ℕ → ℝ → Fin n → ℝ} (hb : 0 < b) (ht : 0 < t)
    (i : Fin n) (hp : ∀ k < m, HasDerivAt (fun t => p k t i) (p' k t i) t)
    (hm : p m t i = 0) : HasDerivAt (fun t => approx b m p t i) (approx' b m p p' t i) t := by
  have hl : HasDerivAt (fun t => log (t / b)) (1 / t) t := by
    have h1 : HasDerivAt (fun t => t / b) (1 / b) t := (hasDerivAt_id t).div_const b
    refine (h1.log (div_pos ht hb).ne').congr_deriv ?_
    field_simp
  have h1 : HasDerivAt (fun t => approx b m p t i) (∑ k ∈ range m,
      ((k : ℝ) * log (t / b) ^ (k - 1) * (1 / t) * p k t i + log (t / b) ^ k * p' k t i)) t :=
    HasDerivAt.fun_sum fun k hk => (hl.fun_pow k).mul (hp k (mem_range.mp hk))
  refine h1.congr_deriv ?_
  have h2 : ∑ k ∈ range m, (k : ℝ) * log (t / b) ^ (k - 1) * (1 / t) * p k t i =
      ∑ k ∈ range m, log (t / b) ^ k * ((k + 1) / t * p (k + 1) t i) := by
    have e := sum_range_succ (fun k : ℕ => (k : ℝ) * log (t / b) ^ (k - 1) * (1 / t) * p k t i) m
    have e' := sum_range_succ' (fun k : ℕ => (k : ℝ) * log (t / b) ^ (k - 1) * (1 / t) * p k t i) m
    rw [hm, mul_zero, add_zero] at e
    rw [← e, e']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel, Nat.cast_add_one]
    ring
  rw [sum_add_distrib, h2, ← sum_add_distrib, approx']
  exact sum_congr rfl fun k _ => by ring

/-- **The residual from the residuals of the levels.** -/
theorem log_residual {m : ℕ} {p p' : ℕ → ℝ → Fin n → ℝ} {A : Fin n → Fin n → ℝ} {ρ : ℕ → ℝ}
    {d : ℝ} (hb : 0 < b) (hh : 0 < h) (ht : t ∈ Set.Ioc 0 b) (i : Fin n)
    (hr : ∀ k < m, |p' k t i + (k + 1) / t * p (k + 1) t i - ∑ j, A i j * p k t j| ≤ ρ k)
    (hd : ∑ k ∈ range m, k.factorial / h ^ k * ρ k ≤ d) :
    |approx' b m p p' t i - ∑ j, A i j * approx b m p t j| ≤ d * (b / t) ^ h := by
  have hq : 0 < (b / t) ^ h := rpow_pos_of_pos (div_pos hb ht.1) _
  have e : approx' b m p p' t i - ∑ j, A i j * approx b m p t j = ∑ k ∈ range m,
      log (t / b) ^ k * (p' k t i + (k + 1) / t * p (k + 1) t i - ∑ j, A i j * p k t j) := by
    simp only [approx, approx', mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [e]
  calc _ ≤ ∑ k ∈ range m, k.factorial / h ^ k * (b / t) ^ h * ρ k := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
        rw [abs_mul]
        exact mul_le_mul (log_pow_le hb hh ht k) (hr k (mem_range.mp hk)) (abs_nonneg _)
          (by positivity)
    _ = (∑ k ∈ range m, k.factorial / h ^ k * ρ k) * (b / t) ^ h := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := by gcongr

/-! ### The value at the end point -/

/-- A function with an integrable derivative on `(0, b]` and a bound of the derivative. -/
theorem limit_of_deriv {D D' : ℝ → ℝ} {c : ℝ} (hb : 0 < b) (hh : h < 1)
    (hD : ∀ t ∈ Set.Ioc 0 b, HasDerivWithinAt D (D' t) (Set.Ioc 0 b) t)
    (hc : ∀ t ∈ Set.Ioc 0 b, |D' t| ≤ c * (b / t) ^ h) :
    IntegrableOn D' (Set.Ioc 0 b) ∧
      Tendsto D (𝓝[>] 0) (𝓝 (D b - ∫ t in Set.Ioc 0 b, D' t)) ∧
      |∫ t in Set.Ioc 0 b, D' t| ≤ c * (b / (1 - h)) := by
  obtain ⟨hi, hv⟩ := weight_integral hb hh
  have hd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt D (D' t) t := fun t ht =>
    (hD t ⟨ht.1, ht.2.le⟩).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)
  have hm : AEStronglyMeasurable D' (volume.restrict (Set.Ioc 0 b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine (measurable_deriv D).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hd t ht).deriv
  have hI : IntegrableOn D' (Set.Ioc 0 b) := (hi.const_mul c).mono' hm
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
      (norm_eq_abs _).trans_le (hc t ht)))
  refine ⟨hI, ?_, ?_⟩
  · have h0 : IntervalIntegrable D' volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 hI
    have hcont : ContinuousOn (fun s => ∫ t in s..b, D' t) (Set.uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval_left (by
        rw [Set.uIcc_comm, ← intervalIntegrable_iff'] ; exact h0.symm)
    have h1 : Tendsto (fun s => ∫ t in s..b, D' t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, D' t)) := by
      refine (hcont 0 Set.left_mem_uIcc).tendsto.mono_left ?_
      rw [Set.uIcc_of_le hb.le]
      exact nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hb) Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hb.le] at h1
    refine (h1.const_sub (D b)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    have hsub : Set.Icc s b ⊆ Set.Ioc 0 b := fun x hx => ⟨hs.1.trans_le hx.1, hx.2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le
      (fun x hx => ((hD x (hsub hx)).mono hsub).continuousWithinAt)
      (fun x hx => hd x ⟨hs.1.trans hx.1, hx.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).2
        (hI.mono_set (Set.Ioc_subset_Ioc_left hs.1.le)))]
    ring
  · rw [← hv, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := D') (hi.const_mul c)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hc))

variable {X P P' : ℝ → Fin n → ℝ} {N : Fin n → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ}
  {L d e : ℝ}

/-- **The value at the singular end point** of a function `i` without a pole in its equation. -/
theorem end_value (hb : 0 < b) (hh1 : h < 1) (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Set.Ioc 0 b,
      HasDerivWithinAt X (fun i => ∑ j, (N i j / t + M t i j) * X t j) (Set.Ioc 0 b) t)
    (hP : ∀ t ∈ Set.Ioc 0 b, HasDerivWithinAt P (P' t) (Set.Ioc 0 b) t)
    (hN : ∀ i, -N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ h * w i)
    (hM : ∀ t ∈ Set.Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hd : ∀ t ∈ Set.Ioc 0 b, ∀ i,
      |P' t i - ∑ j, (N i j / t + M t i j) * P t j| ≤ w i * d * (b / t) ^ h)
    (he : ∀ i, |X b i - P b i| ≤ w i * e)
    {i : Fin n} (hi : ∀ j, N i j = 0) {Λ C v : ℝ}
    (hΛ : ∀ t ∈ Set.Ioc 0 b, ∑ j, |M t i j| * w j ≤ Λ)
    (hC : ∀ t ∈ Set.Ioc 0 b, ∀ j, |P t j| ≤ C * w j * (b / t) ^ h)
    (hv : Tendsto (fun t => P t i) (𝓝[>] 0) (𝓝 v)) :
    IntegrableOn (fun t => ∑ j, M t i j * X t j) (Set.Ioc 0 b) ∧
      |X b i - (∫ t in Set.Ioc 0 b, ∑ j, M t i j * X t j) - v| ≤
        w i * e + (Λ * (exp (L * b) * (e + d * b)) + w i * d) * (b / (1 - h)) := by
  have hbb : b ∈ Set.Ioc 0 b := ⟨hb, le_rfl⟩
  set E := exp (L * b) * (e + d * b) with hE
  have hs := singular_into (f := fun _ _ => 0) hw (by simpa only [add_zero] using hX) hP hN hM
    (fun t ht i => by simpa only [sub_zero, mul_assoc] using hd t ht i) he
  have hd0 : 0 ≤ d := by
    have := (abs_nonneg _).trans (hd b hbb i)
    rw [div_self hb.ne', one_rpow, mul_one] at this
    exact nonneg_of_mul_nonneg_right this (hw i)
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he i)) (hw i)
  have hE0 : 0 ≤ E := by positivity
  have hΛ0 : 0 ≤ Λ :=
    (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j).le).trans (hΛ b hbb)
  -- the difference
  have h1 := limit_of_deriv (D := fun t => X t i - P t i)
    (D' := fun t => ∑ j, M t i j * X t j - P' t i) (c := Λ * E + w i * d) hb hh1
    (fun t ht => by
      have h2 := (hasDerivWithinAt_pi.mp (hX t ht) i).fun_sub (hasDerivWithinAt_pi.mp (hP t ht) i)
      simpa only [hi, zero_div, zero_add] using h2)
    (fun t ht => by
      have hq : 0 < (b / t) ^ h := rpow_pos_of_pos (div_pos hb ht.1) _
      have h2 := hd t ht i
      simp only [hi, zero_div, zero_add] at h2
      have e1 : ∑ j, M t i j * X t j - P' t i = ∑ j, M t i j * (X t j - P t j) -
          (P' t i - ∑ j, M t i j * P t j) := by
        simp only [mul_sub, sum_sub_distrib]
        ring
      have h3 : |∑ j, M t i j * (X t j - P t j)| ≤ Λ * (E * (b / t) ^ h) := by
        calc _ ≤ ∑ j, |M t i j| * w j * (E * (b / t) ^ h) := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
              rw [abs_mul, mul_assoc]
              have h4 := hs t ht j
              rw [mul_comm ((b / t) ^ h)] at h4
              gcongr
          _ ≤ _ := by
              rw [← sum_mul]
              have := hΛ t ht
              gcongr
      rw [e1]
      refine (abs_sub _ _).trans ?_
      calc _ ≤ Λ * (E * (b / t) ^ h) + w i * d * (b / t) ^ h := add_le_add h3 h2
        _ = _ := by ring)
  -- the function itself
  have h5 := limit_of_deriv (D := fun t => X t i) (D' := fun t => ∑ j, M t i j * X t j)
    (c := Λ * (C + E)) hb hh1
    (fun t ht => by simpa only [hi, zero_div, zero_add] using hasDerivWithinAt_pi.mp (hX t ht) i)
    (fun t ht => by
      have hq : 0 < (b / t) ^ h := rpow_pos_of_pos (div_pos hb ht.1) _
      have hx : ∀ j, |X t j| ≤ w j * ((C + E) * (b / t) ^ h) := fun j => by
        have e2 : X t j = P t j + (X t j - P t j) := by ring
        rw [e2]
        refine (abs_add_le _ _).trans ((add_le_add (hC t ht j) (hs t ht j)).trans_eq ?_)
        ring
      have hCE : 0 ≤ (C + E) * (b / t) ^ h :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hx i)) (hw i)
      calc _ ≤ ∑ j, |M t i j| * w j * ((C + E) * (b / t) ^ h) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
            rw [abs_mul, mul_assoc]
            have := hx j
            gcongr
        _ ≤ Λ * ((C + E) * (b / t) ^ h) := by
            rw [← sum_mul]
            have := hΛ t ht
            gcongr
        _ = _ := by ring)
  refine ⟨h5.1, ?_⟩
  have h6 := tendsto_nhds_unique (h5.2.1.sub hv) h1.2.1
  rw [h6]
  refine (abs_sub _ _).trans (add_le_add (he i) h1.2.2)

/-- **The last panel.** The approximation has the levels `p k`, `k < m`, whose residuals are
bounded by `w i * ρ k`; `v` is the value of the level `0` of the function `i` at `t = 0`. -/
theorem end_log {m : ℕ} {p p' : ℕ → ℝ → Fin n → ℝ} {ρ : ℕ → ℝ} (hb : 0 < b) (hh : 0 < h)
    (hh1 : h < 1) (hw : ∀ i, 0 < w i)
    (hX : ∀ t ∈ Set.Ioc 0 b,
      HasDerivWithinAt X (fun i => ∑ j, (N i j / t + M t i j) * X t j) (Set.Ioc 0 b) t)
    (hN : ∀ i, -N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ h * w i)
    (hM : ∀ t ∈ Set.Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hp : ∀ k < m, ∀ i t, HasDerivAt (fun t => p k t i) (p' k t i) t)
    (hpm : ∀ t i, p m t i = 0) (hm : 0 < m)
    (hr : ∀ t ∈ Set.Ioc 0 b, ∀ k < m, ∀ i, |p' k t i + (k + 1) / t * p (k + 1) t i -
      ∑ j, (N i j / t + M t i j) * p k t j| ≤ w i * ρ k)
    (hd : ∑ k ∈ range m, k.factorial / h ^ k * ρ k ≤ d)
    (he : ∀ i, |X b i - p 0 b i| ≤ w i * e)
    {i : Fin n} (hi : ∀ j, N i j = 0) {Λ : ℝ}
    (hΛ : ∀ t ∈ Set.Ioc 0 b, ∑ j, |M t i j| * w j ≤ Λ) (h0 : ∀ k < m, k ≠ 0 → p k 0 i = 0) :
    IntegrableOn (fun t => ∑ j, M t i j * X t j) (Set.Ioc 0 b) ∧
      |X b i - (∫ t in Set.Ioc 0 b, ∑ j, M t i j * X t j) - p 0 0 i| ≤
        w i * e + (Λ * (exp (L * b) * (e + d * b)) + w i * d) * (b / (1 - h)) := by
  have hcont : ∀ k < m, ∀ j, Continuous fun t => p k t j := fun k hk j =>
    continuous_iff_continuousAt.mpr fun t => (hp k hk j t).continuousAt
  -- a bound of the levels
  have hB : ∀ k < m, ∀ j, ∃ B, ∀ t ∈ Set.Icc 0 b, |p k t j| ≤ B := fun k hk j =>
    (isCompact_Icc.exists_bound_of_continuousOn (hcont k hk j).continuousOn)
  choose! B hB using hB
  have hB0 : ∀ k < m, ∀ j, 0 ≤ B k j := fun k hk j =>
    (abs_nonneg _).trans (hB k hk j 0 ⟨le_rfl, hb.le⟩)
  set C := ∑ j, ∑ k ∈ range m, k.factorial / h ^ k * B k j / w j with hCdef
  refine end_value (P := approx b m p) (P' := approx' b m p p') (C := C) (v := p 0 0 i) hb
    hh1 hw hX (fun t ht => hasDerivWithinAt_pi.mpr fun j => (hasDerivAt_approx hb ht.1 j
      (fun k hk => hp k hk j t) (hpm t j)).hasDerivWithinAt) hN hM (fun t ht j => ?_)
    (fun j => ?_) hi hΛ (fun t ht j => ?_) ?_
  · refine log_residual (p := p) (p' := p') (A := fun i j => N i j / t + M t i j)
      (ρ := fun k => w j * ρ k) hb hh ht j (fun k hk => hr t ht k hk j) ?_
    have := mul_le_mul_of_nonneg_left hd (hw j).le
    refine le_trans (le_of_eq ?_) this
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · have e1 : approx b m p b j = p 0 b j := by
      rw [approx, sum_eq_single_of_mem 0 (mem_range.mpr hm) fun k _ hk => by
        rw [div_self hb.ne', log_one, zero_pow hk, zero_mul]]
      rw [pow_zero, one_mul]
    rw [e1]
    exact he j
  · have hq : 0 < (b / t) ^ h := rpow_pos_of_pos (div_pos hb ht.1) _
    have h1 : ∑ k ∈ range m, k.factorial / h ^ k * B k j / w j ≤ C :=
      single_le_sum (f := fun j => ∑ k ∈ range m, k.factorial / h ^ k * B k j / w j)
        (fun j _ => sum_nonneg fun k hk => div_nonneg
          (mul_nonneg (by positivity) (hB0 k (mem_range.mp hk) j)) (hw j).le) (mem_univ j)
    calc _ ≤ ∑ k ∈ range m, k.factorial / h ^ k * (b / t) ^ h * B k j := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul (log_pow_le hb hh ht k)
            (hB k (mem_range.mp hk) j t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (by positivity)
      _ = (∑ k ∈ range m, k.factorial / h ^ k * B k j / w j) * w j * (b / t) ^ h := by
          rw [sum_mul, sum_mul]
          refine sum_congr rfl fun k _ => ?_
          have := (hw j).ne'
          field_simp
      _ ≤ _ := by
          have := hw j
          gcongr
  · have h2 : ∀ k ∈ range m, Tendsto (fun t => log (t / b) ^ k * p k t i) (𝓝[>] 0)
        (𝓝 (if k = 0 then p 0 0 i else 0)) := by
      intro k hk
      have hk' := mem_range.mp hk
      rcases eq_or_ne k 0 with rfl | hne
      · simpa using ((hcont 0 hk' i).tendsto 0).mono_left nhdsWithin_le_nhds
      · rw [ite_eq_right hne]
        -- `p k` is of order `t`, and `t (b / t) ^ (1 / 2)` tends to zero
        have h3 := (hp k hk' i 0).tendsto_slope_zero_right
        simp only [zero_add, h0 k hk' hne, sub_zero, smul_eq_mul] at h3
        have h4 : Tendsto (fun t => log (t / b) ^ k * t) (𝓝[>] 0) (𝓝 0) := by
          have h5 : Tendsto (fun t : ℝ => k.factorial / (1 / 2) ^ k * (b ^ (1 / 2 : ℝ) *
              t ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
            have h6 : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
              have := (continuousAt_rpow_const (0 : ℝ) (1 / 2) (.inr (by norm_num))).tendsto
              rw [zero_rpow (by norm_num)] at this
              exact this.mono_left nhdsWithin_le_nhds
            simpa using (h6.const_mul (b ^ (1 / 2 : ℝ))).const_mul
              ((k.factorial : ℝ) / (1 / 2) ^ k)
          refine squeeze_zero_norm' ?_ h5
          filter_upwards [Ioc_mem_nhdsGT hb] with t ht
          rw [norm_eq_abs, abs_mul, abs_of_pos ht.1]
          calc _ ≤ k.factorial / (1 / 2) ^ k * (b / t) ^ (1 / 2 : ℝ) * t := by
                have := log_pow_le hb (by norm_num : (0 : ℝ) < 1 / 2) ht k
                have := ht.1
                gcongr
            _ = _ := by
                have h7 : t = t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
                  rw [← rpow_add ht.1]
                  norm_num
                have h8 := (rpow_pos_of_pos ht.1 (1 / 2 : ℝ)).ne'
                rw [div_rpow hb.le ht.1.le]
                nth_rewrite 2 [h7]
                field_simp
        have h9 := h4.mul h3
        rw [zero_mul] at h9
        refine h9.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : t ≠ 0 := ne_of_gt ht
        field_simp
    have h10 := tendsto_finsetSum _ h2
    rw [sum_ite_eq' (range m) 0 fun _ => p 0 0 i, ite_eq_left (mem_range.mpr hm)] at h10
    exact h10

end

end QED.FourLoop.DressedLoop.Num.PathEnd

end
