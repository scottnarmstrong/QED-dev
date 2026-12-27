/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Expansions at a regular singular point, uniform in a parameter

Functions `F s d` of a parameter `s` in a set `K` and of `0 < d ≤ 1` are compared with a scale
`e d`, with one constant for all `s` in `K`. The expansions have the form
`F₀ s + F₁ s * d` with an error of the size `d² (1 - log d)`. Solutions of
`r' = 2 r / d + g` are expanded up to order `d²`, where a term `d² log d` appears.
-/

@[expose] public section

open Real Set Filter Topology
namespace QED.ChainPilot.Twin.Space.Edge
noncomputable section

variable {K : Set ℝ} {e e' : ℝ → ℝ} {F G F' : ℝ → ℝ → ℝ} {A B A₀ A₁ B₀ B₁ W c : ℝ → ℝ}

/-- `F s d` is at most a constant times `e d`, with one constant for all `s` in `K` and all
`0 < d ≤ 1`. -/
def Small (K : Set ℝ) (e : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → |F s d| ≤ C * e d

/-- The factor `1 - log d`. -/
def ell (d : ℝ) : ℝ := 1 - log d

theorem ell_one {d : ℝ} (h : 0 < d) (h' : d ≤ 1) : 1 ≤ ell d := by
  have := log_nonpos h.le h'
  rw [ell]; linarith

theorem log_ell {d : ℝ} (h : 0 < d) (h' : d ≤ 1) : |log d| ≤ ell d := by
  have := log_nonpos h.le h'
  rw [ell, abs_of_nonpos this]; linarith

namespace Small

theorem congr (h : Small K e F) (hg : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → G s d = F s d) :
    Small K e G := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s hs d hd hd' => by rw [hg s hs d hd hd']; exact h s hs d hd hd'⟩

theorem scale (h : Small K e F) (he : ∀ d, 0 < d → d ≤ 1 → e d ≤ e' d) : Small K e' F := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s hs d hd hd' =>
    (h s hs d hd hd').trans (mul_le_mul_of_nonneg_left (he d hd hd') hC)⟩

theorem add (h : Small K e F) (h' : Small K e G) : Small K e fun s d => F s d + G s d := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, fun s hs d hd hd' => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h s hs d hd hd') (h' s hs d hd hd')

theorem neg (h : Small K e F) : Small K e fun s d => -F s d := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s hs d hd hd' => by rw [abs_neg]; exact h s hs d hd hd'⟩

theorem sub (h : Small K e F) (h' : Small K e G) : Small K e fun s d => F s d - G s d :=
  (h.add h'.neg).congr fun _ _ _ _ _ => sub_eq_add_neg _ _

theorem mul (h : Small K e F) (h' : Small K e' G) :
    Small K (fun d => e d * e' d) fun s d => F s d * G s d := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C * D, mul_nonneg hC hD, fun s hs d hd hd' => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (h s hs d hd hd') (h' s hs d hd hd') (abs_nonneg _)
    ((abs_nonneg _).trans (h s hs d hd hd'))).trans_eq (by ring)

/-- A bounded factor does not change the scale. -/
theorem mul_one (h : Small K e F) (h' : Small K 1 G) : Small K e fun s d => F s d * G s d :=
  (h.mul h').scale fun _ _ _ => (_root_.mul_one _).le

theorem one_mul (h : Small K 1 F) (h' : Small K e G) : Small K e fun s d => F s d * G s d :=
  (h'.mul_one h).congr fun _ _ _ _ _ => mul_comm _ _

/-- A function of `d` alone. -/
theorem self {f : ℝ → ℝ} (h : ∀ d, 0 < d → d ≤ 1 → |f d| ≤ e d) : Small K e fun _ d => f d :=
  ⟨1, zero_le_one, fun _ _ d hd hd' => by rw [_root_.one_mul]; exact h d hd hd'⟩

theorem var : Small K (fun d => d) fun _ d => d := self fun _ hd _ => (abs_of_pos hd).le

theorem const (x : ℝ) : Small K 1 fun _ _ => x :=
  ⟨|x|, abs_nonneg x, fun _ _ _ _ _ => by simp⟩

/-- A continuous function on a compact set is bounded. -/
theorem of_cont (hK : IsCompact K)
    (h : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (K ×ˢ Icc 0 1)) : Small K 1 F := by
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨max C 0, le_max_right _ _, fun s hs d hd hd' => ?_⟩
  simpa using (hC (s, d) ⟨hs, hd.le, hd'⟩).trans (le_max_left C 0)

theorem of_param (hK : IsCompact K) (h : ContinuousOn A K) : Small K 1 fun s _ => A s :=
  of_cont hK (h.comp continuous_fst.continuousOn fun _ hz => hz.1)

theorem mono {K' : Set ℝ} (h : Small K e F) (hK : K' ⊆ K) : Small K' e F := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s hs => h s (hK hs)⟩

/-- A small function tends to zero, uniformly in the parameter. -/
theorem uniform (h : Small K e F) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    TendstoUniformlyOn (fun d s => F s d) (fun _ => 0) (𝓝[>] 0) K := by
  obtain ⟨C, hC, h⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h₁ : Tendsto (fun d => C * e d) (𝓝[>] 0) (𝓝 0) := by simpa using he.const_mul C
  filter_upwards [h₁.eventually_lt_const hε, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with d hd hd' s hs
  rw [dist_comm, dist_zero_right, norm_eq_abs]
  exact (h s hs d hd'.1 hd'.2).trans_lt hd

theorem limit (h : Small K e F) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) {s : ℝ} (hs : s ∈ K) :
    Tendsto (F s) (𝓝[>] 0) (𝓝 0) := (h.uniform he).tendsto_at hs

end Small

/-! ### Integration in `d` -/

/-- The mean value theorem with two functions, as an estimate. -/
theorem compare {f g E E' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) (hE : ∀ x ∈ Icc a b, HasDerivAt E (E' x) x)
    (hp : ∀ x ∈ Icc a b, 0 < E' x) (h : ∀ x ∈ Icc a b, |g x| ≤ C * E' x) :
    |f b - f a| ≤ C * (E b - E a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨x, hx, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx)) E E'
    (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
    (fun x hx => hE x (Ioo_subset_Icc_self hx))
  obtain ⟨y, hy, e'⟩ := exists_hasDerivAt_eq_slope E E' hab
    (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
    (fun x hx => hE x (Ioo_subset_Icc_self hx))
  have hx' := Ioo_subset_Icc_self hx
  have hE₀ : 0 < E b - E a := by
    have h₁ := hp y (Ioo_subset_Icc_self hy)
    rw [e'] at h₁
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp h₁
  have h₀ := hp x hx'
  have e₁ : (E b - E a) * |g x| = |f b - f a| * E' x := by
    rw [← abs_of_pos hE₀, ← abs_mul, e, abs_mul, abs_of_pos h₀]
  have h₁ := mul_le_mul_of_nonneg_left (h x hx') hE₀.le
  rw [e₁] at h₁
  refine le_of_mul_le_mul_right (h₁.trans_eq ?_) h₀
  ring

/-- **Integration from `d = 0`.** -/
theorem rise (hc : ∀ s ∈ K, ContinuousOn (F s) (Icc 0 1))
    (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → HasDerivAt (F s) (F' s d) d)
    (he : MonotoneOn e (Ioc 0 1)) (h : Small K e F') :
    Small K (fun d => d * e d) fun s d => F s d - F s 0 := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun s hs d h₀ h₁ => ?_⟩
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope (F s) (F' s) h₀
    ((hc s hs).mono (Icc_subset_Icc_right h₁))
    (fun x hx => hd s hs x hx.1 (hx.2.le.trans h₁))
  have hb := (h s hs x hx.1 (hx.2.le.trans h₁)).trans
    (mul_le_mul_of_nonneg_left (he ⟨hx.1, hx.2.le.trans h₁⟩ ⟨h₀, h₁⟩ hx.2.le) hC)
  rw [ex, sub_zero, abs_div, abs_of_pos h₀, div_le_iff₀ h₀] at hb
  exact hb.trans_eq (by ring)

theorem ell_deriv {d : ℝ} (h : 0 < d) : HasDerivAt ell (-d⁻¹) d :=
  (hasDerivAt_log h.ne').const_sub 1

theorem mono_var : MonotoneOn (fun d : ℝ => d) (Ioc 0 1) := fun _ _ _ _ h => h

theorem mono_ell (n : ℕ) : MonotoneOn (fun d : ℝ => d ^ (n + 1) * ell d) (Ioc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
  · exact fun x hx => ((hasDerivAt_pow _ x).mul (ell_deriv hx.1)).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun x hx =>
      ((hasDerivAt_pow _ x).mul (ell_deriv hx.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx
    have h := ((hasDerivAt_pow (n + 1) x).mul (ell_deriv hx.1)).deriv
    change 0 ≤ deriv ((fun d : ℝ => d ^ (n + 1)) * ell) x
    rw [h]
    have h₁ := ell_one hx.1 hx.2.le
    have h₀ := hx.1
    have : ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) * ell x + x ^ (n + 1) * -x⁻¹ =
        x ^ n * ((n : ℝ) * ell x + (ell x - 1)) := by
      rw [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp; ring
    rw [this]
    have : 0 ≤ ell x - 1 := by linarith
    have : 0 ≤ ell x := by linarith
    positivity

/-- The scale `d (1 - log d)` and its products with powers of `d` tend to zero. -/
theorem scale_limit (n : ℕ) : Tendsto (fun d : ℝ => d ^ (n + 1) * ell d) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun d : ℝ => d ^ (n + 1) - d ^ n * (d * log d) :=
    (continuous_pow _).sub ((continuous_pow n).mul continuous_mul_log)
  have h₁ := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, mul_zero, sub_zero] at h₁
  exact h₁.congr fun d => by rw [ell]; ring

/-! ### The singular equation `r' = 2 r / d + g` -/

theorem quotient_deriv {r : ℝ → ℝ} {g d : ℝ} (h : 0 < d) (hr : HasDerivAt r (2 * r d / d + g) d) :
    HasDerivAt (fun d => r d / d ^ 2) (g / d ^ 2) d := by
  refine (hr.fun_div (hasDerivAt_pow 2 d) (pow_ne_zero 2 h.ne')).congr_deriv ?_
  field_simp
  push_cast
  ring

/-- A bounded right side gives a solution of first order. -/
theorem round_one (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 →
      HasDerivAt (F s) (2 * F s d / d + G s d) d)
    (h₁ : Small K 1 F) (h : Small K 1 G) : Small K (fun d => d) F := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h₁⟩ := h₁
  refine ⟨D + C, add_nonneg hD hC, fun s hs d h₀ h' => ?_⟩
  have hx (x : ℝ) (hx : x ∈ Icc d 1) : 0 < x := h₀.trans_le hx.1
  have k := compare (E := fun x => -x⁻¹) (E' := fun x => (x ^ 2)⁻¹) (C := C) h'
    (fun x hx' => quotient_deriv (hx x hx') (hd s hs x (hx x hx') hx'.2))
    (fun x hx' => ((hasDerivAt_inv (hx x hx').ne').neg).congr_deriv (by ring))
    (fun x hx' => by have := hx x hx'; positivity)
    (fun x hx' => by
      have := hx x hx'
      have hb := h s hs x this hx'.2
      simp only [Pi.one_apply, mul_one] at hb
      rw [abs_div, abs_of_pos (pow_pos this 2), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb (by positivity))
  have k₁ := h₁ s hs 1 one_pos le_rfl
  simp only [Pi.one_apply, mul_one, one_pow, div_one, inv_one] at k k₁
  have k₂ : |F s d / d ^ 2| ≤ D + C * (d⁻¹ - 1) := by
    have a := abs_sub_abs_le_abs_sub (F s d / d ^ 2) (F s 1)
    rw [abs_sub_comm] at a
    linarith
  rw [abs_div, abs_of_pos (pow_pos h₀ 2), div_le_iff₀ (pow_pos h₀ 2)] at k₂
  refine k₂.trans ?_
  have e₁ : (D + C * (d⁻¹ - 1)) * d ^ 2 = D * d ^ 2 + C * d - C * d ^ 2 := by
    field_simp; ring
  have e₂ : d ^ 2 ≤ d := by nlinarith
  rw [e₁]
  nlinarith [mul_le_mul_of_nonneg_left e₂ hD, mul_nonneg hC (sq_nonneg d)]

/-- A right side of first order gives a solution of the size `d² (1 - log d)`. -/
theorem round_two (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 →
      HasDerivAt (F s) (2 * F s d / d + G s d) d)
    (h₁ : Small K 1 F) (h : Small K (fun d => d) G) : Small K (fun d => d ^ 2 * ell d) F := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h₁⟩ := h₁
  refine ⟨D + C, add_nonneg hD hC, fun s hs d h₀ h' => ?_⟩
  have hx (x : ℝ) (hx : x ∈ Icc d 1) : 0 < x := h₀.trans_le hx.1
  have k := compare (E := log) (E' := fun x => x⁻¹) (C := C) h'
    (fun x hx' => quotient_deriv (hx x hx') (hd s hs x (hx x hx') hx'.2))
    (fun x hx' => hasDerivAt_log (hx x hx').ne')
    (fun x hx' => inv_pos.mpr (hx x hx'))
    (fun x hx' => by
      have := hx x hx'
      have hb := h s hs x this hx'.2
      rw [abs_div, abs_of_pos (pow_pos this 2), div_le_iff₀ (pow_pos this 2)]
      exact hb.trans_eq (by field_simp))
  have k₁ := h₁ s hs 1 one_pos le_rfl
  simp only [Pi.one_apply, mul_one, one_pow, div_one, log_one, zero_sub] at k k₁
  have k₂ : |F s d / d ^ 2| ≤ D + C * -log d := by
    have a := abs_sub_abs_le_abs_sub (F s d / d ^ 2) (F s 1)
    rw [abs_sub_comm] at a
    linarith
  rw [abs_div, abs_of_pos (pow_pos h₀ 2), div_le_iff₀ (pow_pos h₀ 2)] at k₂
  refine k₂.trans ?_
  have l := log_nonpos h₀.le h'
  have : (D + C * -log d) ≤ (D + C) * ell d := by
    rw [ell]; nlinarith [mul_nonneg hD (neg_nonneg.mpr l)]
  exact (mul_le_mul_of_nonneg_right this (sq_nonneg d)).trans_eq (by ring)

/-- A function whose derivative is of the size `1 - log d` has a limit at `d = 0`. -/
theorem settle (hd : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → HasDerivAt (F s) (F' s d) d)
    (h₁ : Small K 1 fun s _ => F s 1) (h : Small K ell F') :
    ∃ c : ℝ → ℝ, Small K 1 (fun s _ => c s) ∧
      Small K (fun d => d * ell d) fun s d => F s d - c s := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h₁⟩ := h₁
  have hE (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => x * (2 - log x)) (ell x) x := by
    refine ((hasDerivAt_id x).mul ((hasDerivAt_log hx.ne').const_sub 2)).congr_deriv ?_
    simp only [id_eq, ell]; field_simp; ring
  have key (s : ℝ) (hs : s ∈ K) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
      |F s b - F s a| ≤ C * (b * (2 - log b) - a * (2 - log a)) :=
    compare hab (fun x hx => hd s hs x (ha.trans_le hx.1) (hx.2.trans hb))
      (fun x hx => hE x (ha.trans_le hx.1))
      (fun x hx => zero_lt_one.trans_le (ell_one (ha.trans_le hx.1) (hx.2.trans hb)))
      (fun x hx => h s hs x (ha.trans_le hx.1) (hx.2.trans hb))
  have hpos (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) : 0 ≤ x * (2 - log x) := by
    have := log_nonpos hx.le hx'
    exact mul_nonneg hx.le (by linarith)
  have hl (s : ℝ) (hs : s ∈ K) : ∃ y, Tendsto (F s) (𝓝[>] 0) (𝓝 y) := by
    have hm : MonotoneOn (fun x => F s x + C * (x * (2 - log x))) (Ioo 0 1) := by
      intro a ha b hb hab
      have := (abs_le.mp (key s hs a b ha.1 hab hb.2.le)).1
      change F s a + C * (a * (2 - log a)) ≤ F s b + C * (b * (2 - log b))
      linarith
    have hb : BddBelow ((fun x => F s x + C * (x * (2 - log x))) '' Ioo 0 1) := by
      refine ⟨F s 1 - C * 2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have a := (abs_le.mp (key s hs x 1 hx.1 hx.2.le le_rfl)).2
      have b := mul_nonneg hC (hpos x hx.1 hx.2.le)
      simp only [log_one, sub_zero, one_mul] at a
      change F s 1 - C * 2 ≤ F s x + C * (x * (2 - log x))
      linarith
    have t := hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr one_pos) hb
    have hz : Tendsto (fun x : ℝ => C * (x * (2 - log x))) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun x : ℝ => C * (2 * x - x * log x) := by
        have := continuous_mul_log
        fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [mul_zero, zero_mul, sub_zero] at this
      exact this.congr fun x => by ring
    exact ⟨_, (t.sub hz).congr fun x => by ring⟩
  choose! y hy using hl
  have hn (s : ℝ) (hs : s ∈ K) (d : ℝ) (h₀ : 0 < d) (h' : d ≤ 1) :
      |F s d - y s| ≤ C * (d * (2 - log d)) := by
    refine le_of_tendsto (tendsto_const_nhds.sub (hy s hs)).abs ?_
    filter_upwards [Ioo_mem_nhdsGT h₀] with a ha
    refine (key s hs a d ha.1 ha.2.le h').trans (mul_le_mul_of_nonneg_left ?_ hC)
    linarith [hpos a ha.1 (ha.2.le.trans h')]
  refine ⟨y, ⟨D + C * 2, by positivity, fun s hs d _ _ => ?_⟩, ⟨C * 2, by positivity,
    fun s hs d h₀ h' => (hn s hs d h₀ h').trans ?_⟩⟩
  · have a := hn s hs 1 one_pos le_rfl
    have b := h₁ s hs 1 one_pos le_rfl
    simp only [log_one, sub_zero, one_mul, Pi.one_apply, mul_one] at a b ⊢
    have := abs_sub_abs_le_abs_sub (y s) (F s 1)
    rw [abs_sub_comm] at this
    linarith
  · have l := log_nonpos h₀.le h'
    have : d * (2 - log d) ≤ 2 * (d * ell d) := by
      rw [ell]; nlinarith [mul_nonneg h₀.le (neg_nonneg.mpr l)]
    exact (mul_le_mul_of_nonneg_left this hC).trans_eq (by ring)

/-! ### Functions which are Lipschitz at `d = 0` -/

/-- `F s d` is bounded and differs from `A s` by at most a constant times `d`. -/
structure Flat (K : Set ℝ) (F : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop where
  bound : Small K 1 fun s _ => A s
  near : Small K (fun d => d) fun s d => F s d - A s

namespace Flat

theorem size (h : Flat K F A) : Small K 1 F :=
  ((h.near.scale (e' := 1) fun _ _ h => h).add h.bound).congr fun _ _ _ _ _ => by ring

theorem param (h : Small K 1 fun s _ => A s) : Flat K (fun s _ => A s) A :=
  ⟨h, ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩⟩

theorem const (x : ℝ) : Flat K (fun _ _ => x) fun _ => x := param (Small.const x)

theorem var : Flat K (fun _ d => d) fun _ => 0 :=
  ⟨Small.const 0, Small.var.congr fun _ _ _ _ _ => by ring⟩

theorem add (h : Flat K F A) (h' : Flat K G B) :
    Flat K (fun s d => F s d + G s d) fun s => A s + B s :=
  ⟨h.bound.add h'.bound, (h.near.add h'.near).congr fun _ _ _ _ _ => by ring⟩

theorem neg (h : Flat K F A) : Flat K (fun s d => -F s d) fun s => -A s :=
  ⟨h.bound.neg, h.near.neg.congr fun _ _ _ _ _ => by ring⟩

theorem sub (h : Flat K F A) (h' : Flat K G B) :
    Flat K (fun s d => F s d - G s d) fun s => A s - B s :=
  ⟨h.bound.sub h'.bound, (h.near.sub h'.near).congr fun _ _ _ _ _ => by ring⟩

theorem mul (h : Flat K F A) (h' : Flat K G B) :
    Flat K (fun s d => F s d * G s d) fun s => A s * B s :=
  ⟨h.bound.mul_one h'.bound, ((h.near.mul_one h'.size).add (h.bound.one_mul h'.near)).congr
    fun _ _ _ _ _ => by ring⟩

theorem pow (h : Flat K F A) (n : ℕ) : Flat K (fun s d => F s d ^ n) fun s => A s ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using const (K := K) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The inverse of a function with a positive lower bound. -/
theorem inv (h : Flat K F A) (hi : Small K 1 fun s d => (F s d)⁻¹)
    (hj : Small K 1 fun s _ => (A s)⁻¹) (hF : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → F s d ≠ 0)
    (hA : ∀ s ∈ K, A s ≠ 0) : Flat K (fun s d => (F s d)⁻¹) fun s => (A s)⁻¹ :=
  ⟨hj, ((h.near.neg.mul_one hi).mul_one hj).congr fun s hs d h₀ h₁ => by
    have := hF s hs d h₀ h₁
    have := hA s hs
    field_simp
    ring⟩

theorem congr (h : Flat K F A) (hF : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → G s d = F s d)
    (hA : ∀ s ∈ K, B s = A s) : Flat K G B :=
  ⟨h.bound.congr fun s hs _ _ _ => hA s hs,
    h.near.congr fun s hs d h₀ h₁ => by rw [hF s hs d h₀ h₁, hA s hs]⟩

end Flat

/-! ### Expansions of first order -/

/-- `F s d = A₀ s + A₁ s * d` up to an error of the size `d² (1 - log d)`. -/
structure Jet (K : Set ℝ) (F : ℝ → ℝ → ℝ) (A₀ A₁ : ℝ → ℝ) : Prop where
  bound₀ : Small K 1 fun s _ => A₀ s
  bound₁ : Small K 1 fun s _ => A₁ s
  near : Small K (fun d => d ^ 2 * ell d) fun s d => F s d - (A₀ s + A₁ s * d)

theorem small_sq : Small K (fun d => d ^ 2 * ell d) fun _ d => d ^ 2 :=
  Small.self fun d h h' => by
    rw [abs_of_nonneg (sq_nonneg d)]
    exact le_mul_of_one_le_right (sq_nonneg d) (ell_one h h')

namespace Jet

theorem flat (h : Jet K F A₀ A₁) : Flat K F A₀ := by
  refine ⟨h.bound₀, ((h.near.scale (e' := fun d => d) fun d h₀ h₁ => ?_).add
    (h.bound₁.one_mul Small.var)).congr fun _ _ _ _ _ => by ring⟩
  have h₂ : d * ell d ≤ 1 := by
    have := add_one_le_exp (-log d)
    rw [exp_neg, exp_log h₀] at this
    rw [ell]
    calc d * (1 - log d) ≤ d * d⁻¹ := mul_le_mul_of_nonneg_left (by linarith) h₀.le
      _ = 1 := mul_inv_cancel₀ h₀.ne'
  nlinarith

theorem size (h : Jet K F A₀ A₁) : Small K 1 F := h.flat.size

theorem param (h : Small K 1 fun s _ => A s) : Jet K (fun s _ => A s) A fun _ => 0 :=
  ⟨h, Small.const 0, ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩⟩

theorem const (x : ℝ) : Jet K (fun _ _ => x) (fun _ => x) fun _ => 0 := param (Small.const x)

theorem var : Jet K (fun _ d => d) (fun _ => 0) fun _ => 1 :=
  ⟨Small.const 0, Small.const 1, ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩⟩

theorem add (h : Jet K F A₀ A₁) (h' : Jet K G B₀ B₁) :
    Jet K (fun s d => F s d + G s d) (fun s => A₀ s + B₀ s) fun s => A₁ s + B₁ s :=
  ⟨h.bound₀.add h'.bound₀, h.bound₁.add h'.bound₁,
    (h.near.add h'.near).congr fun _ _ _ _ _ => by ring⟩

theorem neg (h : Jet K F A₀ A₁) :
    Jet K (fun s d => -F s d) (fun s => -A₀ s) fun s => -A₁ s :=
  ⟨h.bound₀.neg, h.bound₁.neg, h.near.neg.congr fun _ _ _ _ _ => by ring⟩

theorem sub (h : Jet K F A₀ A₁) (h' : Jet K G B₀ B₁) :
    Jet K (fun s d => F s d - G s d) (fun s => A₀ s - B₀ s) fun s => A₁ s - B₁ s :=
  ⟨h.bound₀.sub h'.bound₀, h.bound₁.sub h'.bound₁,
    (h.near.sub h'.near).congr fun _ _ _ _ _ => by ring⟩

theorem mul (h : Jet K F A₀ A₁) (h' : Jet K G B₀ B₁) :
    Jet K (fun s d => F s d * G s d) (fun s => A₀ s * B₀ s)
      fun s => A₀ s * B₁ s + A₁ s * B₀ s :=
  ⟨h.bound₀.mul_one h'.bound₀, (h.bound₀.mul_one h'.bound₁).add (h.bound₁.mul_one h'.bound₀),
    (((h.near.mul_one h'.size).add (h.bound₀.one_mul h'.near)).add
      ((h.bound₁.one_mul (((Small.var.mul h'.flat.near).congr fun _ _ _ _ _ => rfl).scale
        (e' := fun d => d ^ 2 * ell d) fun d h₀ h₁ => by
          rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg d) (ell_one h₀ h₁))))).congr
      fun _ _ _ _ _ => by ring⟩

theorem pow (h : Jet K F A₀ A₁) : Jet K (fun s d => F s d ^ 2) (fun s => A₀ s ^ 2)
    fun s => 2 * A₀ s * A₁ s := by
  have := h.mul h
  refine ⟨this.bound₀.congr fun _ _ _ _ _ => sq _, this.bound₁.congr fun _ _ _ _ _ => by ring,
    this.near.congr fun _ _ _ _ _ => by ring⟩

/-- The inverse of a function with a positive lower bound. -/
theorem inv (h : Jet K F A₀ A₁) (hi : Small K 1 fun s d => (F s d)⁻¹)
    (hj : Small K 1 fun s _ => (A₀ s)⁻¹) (hF : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → F s d ≠ 0)
    (hA : ∀ s ∈ K, A₀ s ≠ 0) :
    Jet K (fun s d => (F s d)⁻¹) (fun s => (A₀ s)⁻¹) fun s => -A₁ s * ((A₀ s)⁻¹ * (A₀ s)⁻¹) := by
  have hq : Small K (fun d => d ^ 2 * ell d) fun s d => d * (F s d - A₀ s) :=
    (Small.var.mul h.flat.near).scale fun d h₀ h₁ => by
      rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg d) (ell_one h₀ h₁)
  refine ⟨hj, h.bound₁.neg.mul_one (hj.mul_one hj),
    (((h.near.neg.mul_one hj).add (h.bound₁.one_mul (hq.mul_one (hj.mul_one hj)))).mul_one
      hi).congr fun s hs d h₀ h₁ => ?_⟩
  have := hF s hs d h₀ h₁
  have := hA s hs
  field_simp
  ring

theorem congr (h : Jet K F A₀ A₁) (hF : ∀ s ∈ K, ∀ d, 0 < d → d ≤ 1 → G s d = F s d)
    (h₀ : ∀ s ∈ K, B₀ s = A₀ s) (h₁ : ∀ s ∈ K, B₁ s = A₁ s) : Jet K G B₀ B₁ :=
  ⟨h.bound₀.congr fun s hs _ _ _ => h₀ s hs, h.bound₁.congr fun s hs _ _ _ => h₁ s hs,
    h.near.congr fun s hs d hd hd' => by rw [hF s hs d hd hd', h₀ s hs, h₁ s hs]⟩

end Jet

/-- **Differentiation of a limit.** -/
theorem limit_deriv {f g : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hd : ∀ s, 0 < s → ∀ d, 0 < d → d ≤ 1 → HasDerivAt (fun s => F s d) (F' s d) s)
    (hf : ∀ s, 0 < s → Tendsto (F s) (𝓝[>] 0) (𝓝 (f s)))
    (hg : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → Small K e fun s d => F' s d - g s)
    {s : ℝ} (hs : 0 < s) : HasDerivAt f (g s) s := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (l := 𝓝[>] (0 : ℝ)) (f := fun d s => F s d)
    (f' := fun d s => F' s d) isOpen_Ioi ?_ ?_ (fun s hs => hf s hs) (mem_Ioi.mpr hs)
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
    intro K hK hKc
    have h := (hg K hKc hK).uniform he
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with d hd s hs
    have := hd s hs
    rwa [dist_comm, dist_zero_right, ← dist_eq_norm, dist_comm] at this
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with d hd' s hs
    exact hd s hs d hd'.1 hd'.2

end
end QED.ChainPilot.Twin.Space.Edge
end
