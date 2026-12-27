/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceInner
public import QED.FourLoop.SetTwoB.TwinSpaceDiag
public import QED.FourLoop.SetTwoB.TwinSpaceLargeUnif
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One integral with a pole at equal squares

The integral of the average of `1/C`, divided by `t - s`, over `t > s` diverges logarithmically at
`t = s`. Its finite part is differentiated in `s`. The derivative is again a finite part, of the
average of `1/C²` divided by `t - s`, plus elementary functions of `s` and the value of the average
at `t = s`.

The proof uses the change of the averages when both squares move together. This derivative has no
pole at `t = s`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Pilot
open Diag
open QED.ChainPilot.Twin.Space.Inner (Part Local Counter Family part_integral)
open Large (Expansion)
variable {s t d s₀ : ℝ}

/-! ### Both squares move together -/

/-- The derivative of the average of `1/C` in the second square, for `s < t`. -/
def alongT (s t : ℝ) : ℝ :=
  pole s t / ((t - s) * t) + (3 * second s t - (s - 2) / (s * t)) / t

/-- The derivative of the average of `1/C` when both squares move together. -/
def drift (s t : ℝ) : ℝ :=
  ((3 * t + 2) / (s * t) - 1 / t - average 0 0 1 s t / s - (t + s + 4) / s * second s t -
    3 / s * average 0 (-1) 1 s t) / t

/-- The derivative in the first square. -/
theorem along_first (hs : 0 < s) (h : s < t) :
    HasDerivAt (fun s => average 0 0 1 s t) (drift s t - alongT s t) s := by
  have ht := hs.trans h
  have hf := Flow.flow_first hs ht h.ne 0
  have hd := averages.left s t hs ht h.ne
  have he := averages.right s t hs ht h.ne
  have e : average (-1) 0 1 s t = average 0 (-1) 1 s t + (s - t) / t := by
    rw [hd, he, max_eq_right h.le]; ring
  refine HasDerivAt.congr_deriv (f := fun s => average 0 0 1 s t) hf ?_
  change Flow.speed 0 t s = _
  rw [Flow.speedOne ht hs, averages.swap 0 0 1 s t hs ht, averages.swap 0 0 2 s t hs ht,
    averages.swap (-1) 0 1 s t hs ht, averages.swap 0 (-1) 1 s t hs ht, e,
    second_eq hs ht h.ne, drift, alongT, pole]
  have h₂ : t - s ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem avg_at {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive)
    (hs : 0 < s) (ht : 0 < t) : ContinuousAt (fun z : ℝ × ℝ => f z.1 z.2) (s, t) :=
  hf.continuousAt (positive_open.mem_nhds ⟨hs, ht⟩)

theorem drift_cont : ContinuousOn (fun z : ℝ × ℝ => drift z.1 z.2) positive := by
  have h₁ := average_cont 0 0
  have h₂ := average_cont 0 (-1)
  have h₃ := second_cont
  have n₁ (z : ℝ × ℝ) (hz : z ∈ positive) : z.1 ≠ 0 := ne_of_gt hz.1
  have n₂ (z : ℝ × ℝ) (hz : z ∈ positive) : z.2 ≠ 0 := ne_of_gt hz.2
  unfold drift
  fun_prop (disch := first | assumption | (intro z hz; exact mul_ne_zero (n₁ z hz) (n₂ z hz)))

theorem alongT_cont (hs : 0 < s) (h : s < t) :
    ContinuousAt (fun z : ℝ × ℝ => alongT z.1 z.2) (s, t) := by
  have ht := hs.trans h
  have h₁ := avg_at pole_cont hs ht
  have h₂ := avg_at second_cont hs ht
  have n₁ : s ≠ 0 := hs.ne'
  have n₂ : t ≠ 0 := ht.ne'
  have n₃ : t - s ≠ 0 := sub_ne_zero.mpr h.ne'
  unfold alongT
  refine (h₁.div (by fun_prop) (mul_ne_zero n₃ n₂)).add (((h₂.const_mul 3).sub
    (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero n₁ n₂))).div (by fun_prop) n₂)

/-- **The derivative along a parallel to the diagonal** has no pole at `t = s`. -/
theorem along (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (fun s => average 0 0 1 s (s + d)) (drift s (s + d)) s := by
  have h : s < s + d := by linarith
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 (s, s + d), 0 < v.1 ∧ v.1 < v.2 :=
    (continuousAt_fst.eventually (lt_mem_nhds hs)).and
      (continuousAt_fst.eventually_lt continuousAt_snd h)
  have c₂ := alongT_cont hs h
  have c₁ := (avg_at drift_cont hs (hs.trans h)).sub c₂
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hL (x : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ x = L x := by ext; simp [L]
  have key := hasStrictFDerivAt_uncurry_coprod (u := (s, s + d)) (f := average 0 0 1)
    (f₁ := fun x y => L (drift x y - alongT x y)) (f₂ := fun x y => L (alongT x y))
    (near.mono fun v hv => by
      have := (along_first hv.1 hv.2).hasFDerivAt
      rw [hL] at this
      exact this)
    (near.mono fun v hv => by
      have := (one_flow hv.1 hv.2).hasFDerivAt
      rw [hL] at this
      exact this)
    (L.continuous.continuousAt.comp c₁) (L.continuous.continuousAt.comp c₂)
  have hp : HasDerivAt (fun x : ℝ => (x, x + d)) ((1 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk ((hasDerivAt_id' s).add_const d)
  have hc := key.hasFDerivAt.comp_hasDerivAt s hp
  have e : (L (drift s (s + d) - alongT s (s + d))).coprod (L (alongT s (s + d)))
      ((1 : ℝ), (1 : ℝ)) = drift s (s + d) := by
    rw [ContinuousLinearMap.coprod_apply, ← hL, ← hL]
    simp
  exact hc.congr_deriv e

theorem line_limit {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) positive) :
    TendstoLocallyUniformlyOn (fun d s => f s (s + d)) (fun s => f s s) (𝓝[>] 0) (Ioi 0) :=
  fun u hu x hx => by
    obtain ⟨U, hU, h⟩ := uniform hf u hu x hx
    exact ⟨U, hU, h.filter_mono nhdsWithin_le_nhds⟩

/-- The average of `1/C` at equal squares is differentiable. -/
theorem diagonal (hs : 0 < s) : HasDerivAt (fun s => average 0 0 1 s s) (drift s s) s :=
  hasDerivAt_of_tendstoLocallyUniformlyOn (l := 𝓝[>] (0 : ℝ)) (g' := fun s => drift s s)
    (f' := fun d s => drift s (s + d)) (f := fun d s => average 0 0 1 s (s + d)) isOpen_Ioi
    (line_limit (f := drift) drift_cont)
    (eventually_mem_nhdsWithin.mono fun _ hd _ hx => along hx hd)
    (fun _ hx => (line_limit (f := average 0 0 1) (average_cont 0 0)).tendsto_at hx) hs

/-! ### Bounds near the diagonal -/

/-- For `s` in `U` the function is bounded at `t = s`, and its difference from this value is at
most a constant times `t - s`. -/
def Near (U : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ s ∈ U, |f s s| ≤ C ∧
  ∀ d, 0 < d → d ≤ 1 → |f s (s + d) - f s s| ≤ C * d

variable {U : Set ℝ} {f g : ℝ → ℝ → ℝ}

theorem Near.add (hf : Near U f) (hg : Near U g) : Near U fun s t => f s t + g s t := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨C + D, by positivity, fun s hs => ⟨(abs_add_le _ _).trans
    (add_le_add (h s hs).1 (h' s hs).1), fun d h₀ h₁ => ?_⟩⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h s hs).2 d h₀ h₁) ((h' s hs).2 d h₀ h₁))

theorem Near.mul (hf : Near U f) (hg : Near U g) : Near U fun s t => f s t * g s t := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨D, hD, h'⟩ := hg
  refine ⟨3 * (C * D), by positivity, fun s hs => ⟨?_, fun d h₀ h₁ => ?_⟩⟩
  · rw [abs_mul]
    nlinarith [mul_le_mul (h s hs).1 (h' s hs).1 (abs_nonneg _) hC, mul_nonneg hC hD]
  · have a₁ := (h s hs).1
    have a₂ := (h s hs).2 d h₀ h₁
    have b₁ := (h' s hs).1
    have b₂ := (h' s hs).2 d h₀ h₁
    have e : f s (s + d) * g s (s + d) - f s s * g s s =
        (f s (s + d) - f s s) * (g s (s + d) - g s s) +
          ((f s (s + d) - f s s) * g s s + f s s * (g s (s + d) - g s s)) := by ring
    have p₁ := mul_le_mul a₂ b₂ (abs_nonneg _) (by positivity)
    have p₂ := mul_le_mul a₂ b₁ (abs_nonneg _) (by positivity)
    have p₃ := mul_le_mul a₁ b₂ (abs_nonneg _) hC
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul _ _).le ((abs_add_le _ _).trans
      (add_le_add (abs_mul _ _).le (abs_mul _ _).le))).trans ?_)
    nlinarith [mul_nonneg hC hD, mul_nonneg (mul_nonneg hC hD) h₀.le]

/-- A bounded function of the first square. -/
theorem near_first {r : ℝ → ℝ} {C : ℝ} (h : ∀ s ∈ U, |r s| ≤ C) : Near U fun s _ => r s :=
  ⟨|C|, abs_nonneg _, fun s hs => ⟨(h s hs).trans (le_abs_self C), fun d h₀ _ => by
    rw [sub_self, abs_zero]; positivity⟩⟩

theorem near_second {C : ℝ} (h : ∀ s ∈ U, |s| ≤ C) : Near U fun _ t => t :=
  ⟨|C| + 1, by positivity, fun s hs => ⟨by linarith [h s hs, le_abs_self C], fun d h₀ _ => by
    rw [add_sub_cancel_left, abs_of_pos h₀]
    nlinarith [abs_nonneg C]⟩⟩

theorem near_inv {a : ℝ} (ha : 0 < a) (h : ∀ s ∈ U, a ≤ s) : Near U fun _ t => t⁻¹ := by
  refine ⟨a⁻¹ + a⁻¹ * a⁻¹, by positivity, fun s hs => ⟨?_, fun d h₀ _ => ?_⟩⟩
  · have := h s hs
    rw [abs_of_pos (inv_pos.mpr (ha.trans_le this))]
    have := inv_anti₀ ha this
    have : 0 ≤ a⁻¹ * a⁻¹ := by positivity
    linarith
  · have h₁ := h s hs
    have hs₀ := ha.trans_le h₁
    have e : (s + d)⁻¹ - s⁻¹ = -(s⁻¹ * (s + d)⁻¹ * d) := by field_simp; ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
    have i₁ := inv_anti₀ ha h₁
    have i₂ : (s + d)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith)
    have : s⁻¹ * (s + d)⁻¹ ≤ a⁻¹ * a⁻¹ := mul_le_mul i₁ i₂ (by positivity) (by positivity)
    have : 0 < a⁻¹ := by positivity
    gcongr
    linarith

/-! ### Bounds for all larger `t` -/

/-- A function which is continuous for positive squares, and whose expansion at large `t` begins
with the power `N`, is bounded by a constant times `1 / t ^ N`, uniformly for `s ≤ t`. -/
theorem far_bound {f g : ℝ → ℝ → ℝ} {A : ℕ → ℝ → ℝ} {K M a b : ℝ} {V : Set ℝ} {N : ℕ}
    (he : Expansion V K M f A) (hA : ∀ n < N, A n = 0) (hV : Icc a b ⊆ V)
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) positive)
    (hfg : ∀ s t, 0 < s → s < t → f s t = g s t) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t, s ≤ t → |g s t| ≤ C / t ^ N := by
  obtain ⟨C, hC, h⟩ := he.remainder N
  have hK := zero_lt_one.trans_le he.one_le
  rcases (Icc a b).eq_empty_or_nonempty with h₀ | ⟨s₁, hs₁⟩
  · exact ⟨0, le_rfl, fun s hs => by simp [h₀] at hs⟩
  have ha : 0 < a := he.pos a (hV ⟨le_rfl, hs₁.1.trans hs₁.2⟩)
  have hk : IsCompact (Icc a b ×ˢ Icc a (4 * K + b)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn (hg.mono fun z hz =>
    ⟨ha.trans_le hz.1.1, ha.trans_le hz.2.1⟩)
  refine ⟨C + |D| * (4 * K + b) ^ N, ?_, fun s hs t ht => ?_⟩
  · have := ha.trans_le (hs₁.1.trans hs₁.2)
    positivity
  have hs₀ := ha.trans_le hs.1
  have ht₀ := hs₀.trans_le ht
  have hb := hs₀.trans_le hs.2
  rcases le_or_gt t (4 * K + b) with h₁ | h₁
  · have h₂ := hD (s, t) ⟨hs, hs.1.trans ht, h₁⟩
    rw [le_div_iff₀ (pow_pos ht₀ N)]
    have h₃ : |g s t| * t ^ N ≤ |D| * (4 * K + b) ^ N := by
      have : |g s t| ≤ |D| := h₂.trans (le_abs_self D)
      gcongr
    linarith
  · have h₂ := (h s (hV hs) t (by linarith)).1
    rw [Finset.sum_eq_zero fun n hn => by simp [hA n (Finset.mem_range.mp hn)], sub_zero,
      hfg s t hs₀ (by linarith [hs.2])] at h₂
    refine h₂.trans ?_
    gcongr
    have : 0 ≤ |D| * (4 * K + b) ^ N := by positivity
    linarith

/-! ### The family -/

/-- Near `s₀` the function `joined n` differs from its value at `t = s` by at most a constant times
`t - s`. -/
def Close (n : Fin 7) (s₀ : ℝ) : Prop := ∃ U ∈ 𝓝 s₀, ∃ C, ∀ s ∈ U, ∀ d, 0 < d → d ≤ 1 →
  |joined n s (s + d) - joined n s s| ≤ C * d

theorem Close.near {n : Fin 7} (h : Close n s₀) (hs₀ : 0 < s₀) :
    ∀ᶠ e in 𝓝[>] 0, Near (Ioo (s₀ - e) (s₀ + e)) (joined n) := by
  obtain ⟨U, hU, C, hC⟩ := h
  have hc := (edge_cont n).continuousAt (Ioi_mem_nhds hs₀)
  have hb : ∀ᶠ s in 𝓝 s₀, |joined n s s| < |joined n s₀ s₀| + 1 :=
    hc.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨e, he, hV⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hb)
  filter_upwards [Ioo_mem_nhdsGT he] with x hx
  refine ⟨|C| + (|joined n s₀ s₀| + 1), by positivity, fun s hs => ?_⟩
  have hs' := hV (show s ∈ Metric.ball s₀ e by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hx.2])
  have hs₂ : |joined n s s| < |joined n s₀ s₀| + 1 := hs'.2
  refine ⟨by linarith [abs_nonneg C], fun d h₀ h₁ => (hC s hs'.1 d h₀ h₁).trans ?_⟩
  have := le_abs_self C
  have := abs_nonneg (joined n s₀ s₀)
  gcongr
  linarith

theorem drift_near {a b : ℝ} (ha : 0 < a) (hU : ∀ s ∈ U, a ≤ s ∧ s ≤ b) (h₀ : Near U (joined 0))
    (h₁ : Near U (joined 1)) (h₃ : Near U (joined 3)) : Near U drift := by
  have hi : ∀ s ∈ U, |s⁻¹| ≤ a⁻¹ := fun s hs => by
    rw [abs_of_pos (inv_pos.mpr (ha.trans_le (hU s hs).1))]
    exact inv_anti₀ ha (hU s hs).1
  have ns := near_first (U := U) (r := fun s => s⁻¹) hi
  have hb : ∀ s ∈ U, |s| ≤ b := fun s hs => by
    rw [abs_of_pos (ha.trans_le (hU s hs).1)]; exact (hU s hs).2
  have nx := near_first (U := U) (r := fun s => s) hb
  have nt := near_second (U := U) hb
  have ni := near_inv (U := U) ha fun s hs => (hU s hs).1
  have nc (c : ℝ) := near_first (U := U) (r := fun _ => c) (C := |c|) fun _ _ => le_rfl
  have key := ((((((((nc 3).mul nt).add (nc 2)).mul ns).mul ni).add ((nc (-1)).mul ni)).add
    (((nc (-1)).mul ns).mul h₀)).add ((((nc (-1)).mul ((nt.add nx).add (nc 4))).mul ns).mul
      h₁)).add (((nc (-3)).mul ns).mul h₃) |>.mul ni
  convert key using 3 with s t
  simp only [drift, joined, Flow.entry, Flow.label]
  simp
  ring

/-- The product of the drift and `t` is bounded for large `t`. -/
theorem drift_far {a b : ℝ} (ha : 0 < a) {C₀ C₁ C₃ : ℝ} (p₀ : 0 ≤ C₀) (p₁ : 0 ≤ C₁) (p₃ : 0 ≤ C₃)
    (h₀ : ∀ s ∈ Icc a b, ∀ t, s ≤ t → |average 0 0 1 s t| ≤ C₀ / t ^ 1)
    (h₁ : ∀ s ∈ Icc a b, ∀ t, s ≤ t → |second s t| ≤ C₁ / t ^ 1)
    (h₃ : ∀ s ∈ Icc a b, ∀ t, s ≤ t → |average 0 (-1) 1 s t| ≤ C₃ / t ^ 0) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t, s ≤ t → 1 ≤ t → |drift s t| ≤ C / t := by
  refine ⟨5 / a + 1 + C₀ / a + (5 + |b|) / a * C₁ + 3 / a * C₃, by positivity,
    fun s hs t hst ht => ?_⟩
  have hs₀ := ha.trans_le hs.1
  have ht₀ := zero_lt_one.trans_le ht
  have q₀ := h₀ s hs t hst
  have q₁ := h₁ s hs t hst
  have q₃ := h₃ s hs t hst
  rw [pow_one] at q₀ q₁
  rw [pow_zero, div_one] at q₃
  have r₁ : |(3 * t + 2) / (s * t)| ≤ 5 / a := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul hs.1 ht zero_le_one hs₀.le, mul_le_mul_of_nonneg_right hs.1 ht₀.le]
  have r₂ : |1 / t| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_one ht₀).mpr ht
  have r₃ : |average 0 0 1 s t / s| ≤ C₀ / a := by
    rw [abs_div, abs_of_pos hs₀]
    exact div_le_div₀ p₀ (q₀.trans (div_le_self p₀ ht)) ha hs.1
  have r₄ : |(t + s + 4) / s * second s t| ≤ (5 + |b|) / a * C₁ := by
    have e : (t + s + 4) / s * (C₁ / t) = ((t + s + 4) / t) / s * C₁ := by field_simp
    have u : (t + s + 4) / t ≤ 5 + |b| := by
      rw [div_le_iff₀ ht₀]
      nlinarith [hs.2, le_abs_self b, abs_nonneg b]
    rw [abs_mul, abs_of_pos (a := (t + s + 4) / s) (by positivity)]
    refine (mul_le_mul_of_nonneg_left q₁ (by positivity)).trans (e.le.trans ?_)
    have := hs.1
    gcongr
  have r₅ : |3 / s * average 0 (-1) 1 s t| ≤ 3 / a * C₃ := by
    rw [abs_mul, abs_of_pos (a := 3 / s) (by positivity)]
    have := hs.1
    gcongr
  rw [drift, abs_div, abs_of_pos ht₀]
  refine div_le_div_of_nonneg_right ?_ ht₀.le
  rw [abs_le] at *
  constructor <;> linarith [r₁.1, r₁.2, r₂.1, r₂.2, r₃.1, r₃.2, r₄.1, r₄.2, r₅.1, r₅.2]

/-- The bound for the family, integrable over all positive `d`. -/
theorem bound_integrable (C : ℝ) : IntegrableOn (fun d : ℝ => 2 * C * (1 + d ^ 2)⁻¹) (Ioi 0) :=
  (integrable_inv_one_add_sq.const_mul _).integrableOn

/-- The counterterm at `t = s`: the pole of the family at `d = 0`. -/
def counter (U : Set ℝ) (hU : ∀ s ∈ U, 0 < s) : Counter U :=
  Counter.pole (fun s => average 0 0 1 s s) (fun s => drift s s) fun s hs => diagonal (hU s hs)

/-- **The bounds** for the average of `1/C` divided by `d = t - s`, on a small interval of `s`. -/
theorem family (hs₀ : 0 < s₀) (h₀ : Close 0 s₀) (h₁ : Close 1 s₀) (h₃ : Close 3 s₀) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ (hU : ∀ s ∈ Ioo (s₀ - e) (s₀ + e), 0 < s) (C : ℝ),
      Family (Ioo (s₀ - e) (s₀ + e)) (fun s d => average 0 0 1 s (s + d) / d)
        (fun s d => drift s (s + d) / d) (counter _ hU) (Counter.zero _)
        (fun d => 2 * C * (1 + d ^ 2)⁻¹) := by
  have ha : 0 < 3 / 4 * s₀ := by positivity
  have hV : Icc (3 / 4 * s₀) (5 / 4 * s₀) ⊆ Ioo (s₀ / 2) (2 * s₀) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨M₀, e₀⟩ := average_expansion hs₀ 0 (j := 0) (k := 1) (by norm_num)
  obtain ⟨M₁, e₁⟩ := average_expansion hs₀ 0 (j := 0) (k := 2) (by norm_num)
  obtain ⟨M₃, e₃⟩ := average_expansion hs₀ 0 (j := -1) (k := 1) (by norm_num)
  obtain ⟨C₀, p₀, f₀⟩ := far_bound (N := 1) e₀
    (fun n hn => averageCoef_low 0 (by norm_num; omega)) hV (average_cont 0 0) fun _ _ _ _ => rfl
  obtain ⟨C₁, p₁, f₁⟩ := far_bound (N := 1) e₁
    (fun n hn => averageCoef_low 0 (by norm_num; omega)) hV second_cont
      fun _ _ hs h => second_eq hs (hs.trans h) h.ne
  obtain ⟨C₃, p₃, f₃⟩ := far_bound (N := 0) e₃ (fun n hn => absurd hn (Nat.not_lt_zero n)) hV
    (average_cont 0 (-1)) fun _ _ _ _ => rfl
  obtain ⟨D, hD, fd⟩ := drift_far ha p₀ p₁ p₃ f₀ f₁ f₃
  filter_upwards [h₀.near hs₀, h₁.near hs₀, h₃.near hs₀,
    Ioo_mem_nhdsGT (show 0 < s₀ / 4 by positivity)] with e n₀ n₁ n₃ he
  have hin (s : ℝ) (hs : s ∈ Ioo (s₀ - e) (s₀ + e)) : s ∈ Icc (3 / 4 * s₀) (5 / 4 * s₀) :=
    ⟨by linarith [hs.1, he.2], by linarith [hs.2, he.2]⟩
  have hU (s : ℝ) (hs : s ∈ Ioo (s₀ - e) (s₀ + e)) : 0 < s := ha.trans_le (hin s hs).1
  obtain ⟨E, hE, g₁⟩ := drift_near ha (fun s hs => hin s hs) n₀ n₁ n₃
  obtain ⟨E₀, hE₀, g₀⟩ := n₀
  have hj (s t : ℝ) : joined 0 s t = average 0 0 1 s t := by simp [joined, Flow.entry, Flow.label]
  simp only [hj] at g₀
  refine ⟨hU, C₀ + D + E + E₀, ?_⟩
  have small {x C d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hC : C ≤ C₀ + D + E + E₀)
      (h : |x| ≤ C * d) : |x / d| ≤ 2 * (C₀ + D + E + E₀) * (1 + d ^ 2)⁻¹ := by
    have h' : |x / d| ≤ C := by rwa [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have : 0 ≤ C₀ + D + E + E₀ := by positivity
    nlinarith [abs_nonneg (x / d),
      mul_nonneg this (sub_nonneg.mpr (pow_le_one₀ hd.le hd₁ (n := 2))),
      sq_nonneg d, mul_le_mul_of_nonneg_right (h'.trans hC) (by positivity : 0 ≤ 1 + d ^ 2)]
  have large {x C s d : ℝ} (hs : 0 < s) (hd : 1 < d) (hC₀ : 0 ≤ C) (hC : C ≤ C₀ + D + E + E₀)
      (h : |x| ≤ C / (s + d)) : |x / d| ≤ 2 * (C₀ + D + E + E₀) * (1 + d ^ 2)⁻¹ := by
    have hd₀ : 0 < d := zero_lt_one.trans hd
    have h₁ : |x| ≤ C / d := h.trans (div_le_div_of_nonneg_left hC₀ hd₀ (by linarith))
    rw [abs_div, abs_of_pos hd₀, ← div_eq_mul_inv, div_le_div_iff₀ hd₀ (by positivity)]
    rw [le_div_iff₀ hd₀] at h₁
    have h₂ : |x| * d ≤ C₀ + D + E + E₀ := h₁.trans hC
    have h₃ : 1 ≤ d ^ 2 := one_le_pow₀ hd.le
    have h₄ : |x| * (1 + d ^ 2) ≤ |x| * (2 * d ^ 2) := by gcongr; linarith
    calc |x| * (1 + d ^ 2) ≤ |x| * d * (2 * d) := h₄.trans_eq (by ring)
      _ ≤ (C₀ + D + E + E₀) * (2 * d) := by gcongr
      _ = _ := by ring
  refine ⟨fun s hs d hd => ?_, fun s hs d hd => ?_, fun s hs d hd h => ?_, fun s hs d hd => ?_,
    fun s hs d hd h => ?_, fun s hs d hd => ?_, bound_integrable _⟩
  · have hd₀ : 0 < d := hd
    have c := avg_at (average_cont 0 0) (hU s hs) (add_pos (hU s hs) hd₀)
    exact ((ContinuousAt.comp (f := fun d : ℝ => (s, s + d)) c (by fun_prop)).div
      continuousAt_id hd₀.ne').continuousWithinAt
  · exact (along (hU s hs) hd).div_const d
  · have := small hd h (by linarith) ((g₀ s hs).2 d hd h)
    rwa [sub_div, div_eq_mul_inv (average 0 0 1 s s)] at this
  · have hs' := hU s hs
    have := large hs' hd p₀ (by linarith)
      (by simpa using f₀ s (hin s hs) (s + d) (by linarith))
    simpa [Counter.zero] using this
  · have := small hd h (by linarith) ((g₁ s hs).2 d hd h)
    rwa [sub_div, div_eq_mul_inv (drift s s)] at this
  · have hs' := hU s hs
    have := large hs' hd hD (by linarith) (fd s (hin s hs) (s + d) (by linarith) (by linarith))
    simpa [Counter.zero] using this

/-! ### The three finite parts on the right side -/

/-- The finite part of the integral of `1/t` over `t > s`. -/
theorem part_larger (hs : 0 < s) :
    Local (fun d => 1 / (s + d)) ∧
      Part (fun d => 1 / (s + d)) 0 (fun d => log (s + d)) (-log s) := by
  have hc : ContinuousOn (fun d : ℝ => 1 / (s + d)) (Ioi 0) :=
    continuousOn_const.div (by fun_prop) fun d hd => (add_pos hs hd).ne'
  refine ⟨.of_continuousOn hc, ?_⟩
  have t₀ : Tendsto (fun a : ℝ => -log (s + a)) (𝓝[>] 0) (𝓝 (-log s)) := by
    have : ContinuousAt (fun a : ℝ => -log (s + a)) 0 :=
      (ContinuousAt.log (by fun_prop) (by simpa using hs.ne')).neg
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine Tendsto.congr' ?_ (t₀.comp tendsto_fst)
  filter_upwards [Inner.ends_pos] with x hx
  have e : ∫ d in x.1..x.2, 1 / (s + d) = log (s + x.2) - log (s + x.1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun d hd =>
      ((hasDerivAt_id' d).const_add s).log
        (add_pos hs ((lt_min hx.1 hx.2).trans_le hd.1)).ne')
      (Local.of_continuousOn hc _ _ hx.1 hx.2)
  simp only [Function.comp_apply, Pi.zero_apply, e]
  ring

/-- The finite part of the integral of `1/(t - s)`. -/
theorem part_gap : Local (fun d => 1 / d) ∧ Part (fun d => 1 / d) log log 0 := by
  have hc : ContinuousOn (fun d : ℝ => 1 / d) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun d hd => ne_of_gt hd
  refine ⟨.of_continuousOn hc, Tendsto.congr' ?_ tendsto_const_nhds⟩
  filter_upwards [Inner.ends_pos] with x hx
  have e : ∫ d in x.1..x.2, 1 / d = log x.2 - log x.1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun d hd => by
      simpa using hasDerivAt_log ((lt_min hx.1 hx.2).trans_le hd.1).ne')
      (Local.of_continuousOn hc _ _ hx.1 hx.2)
  rw [e]
  ring

theorem average_vanish (hs : 0 < s) :
    Tendsto (fun d => average 0 0 1 s (s + d)) atTop (𝓝 0) := by
  obtain ⟨M, e⟩ := average_expansion hs 0 (j := 0) (k := 1) (by norm_num)
  obtain ⟨C, -, h⟩ := e.remainder 1
  have hl : Tendsto (fun d : ℝ => C / (s + d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ s tendsto_id)
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (4 * (7 * (2 * s + 4)))] with d hd
  have := (h s ⟨by linarith, by linarith⟩ (s + d) (by linarith)).1
  simpa [averageCoef_low 0 (j := 0) (k := 1) (n := 0) (by norm_num)] using this

/-- The drift at equal squares. -/
theorem drift_diagonal (hs : 0 < s) : drift s s = -(1 / s ^ 2) + 2 / s * second s s := by
  rw [drift, second_value hs]
  field_simp
  ring

/-- **The derivative of one integral of the system.** Let `F s` be the finite part of the integral
of the average of `1/C` over `t - s`, for `t > s`, and `G` the same for the average of `1/C²` at
`s₀`. Then `F' = 2 G / s₀ - log s₀ / s₀² + a / s₀`, where `a` is the average of `1/C` at `t = s₀`.
The three hypotheses `Close` are bounds near `t = s`. -/
theorem integral_deriv (hs₀ : 0 < s₀) (h₀ : Close 0 s₀) (h₁ : Close 1 s₀) (h₃ : Close 3 s₀)
    {F : ℝ → ℝ} {G : ℝ}
    (hF : ∀ᶠ s in 𝓝 s₀, Part (fun d => average 0 0 1 s (s + d) / d)
      (fun d => average 0 0 1 s s * log d) 0 (F s))
    (hG : Part (fun d => average 0 0 2 s₀ (s₀ + d) / d) (fun d => second s₀ s₀ * log d) 0 G) :
    HasDerivAt F (2 / s₀ * G - log s₀ / s₀ ^ 2 + average 0 0 1 s₀ s₀ / s₀) s₀ := by
  obtain ⟨e₁, he₁, hball⟩ := Metric.eventually_nhds_iff.mp hF
  obtain ⟨e, ⟨hU, C, fam⟩, he⟩ := ((family hs₀ h₀ h₁ h₃).and (Ioo_mem_nhdsGT he₁)).exists
  have hn : Ioo (s₀ - e) (s₀ + e) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith [he.1]) (by linarith [he.1])
  have cb : ContinuousOn (fun d => average 0 0 2 s₀ (s₀ + d) / d) (Ioi 0) := by
    have c : ContinuousOn (fun d => second s₀ (s₀ + d) / d) (Ioi 0) := fun d hd => by
      have hd₀ : 0 < d := hd
      exact ((ContinuousAt.comp (f := fun d : ℝ => (s₀, s₀ + d))
        (avg_at second_cont hs₀ (add_pos hs₀ hd₀)) (by fun_prop)).div continuousAt_id
          hd₀.ne').continuousWithinAt
    refine c.congr fun d hd => ?_
    have hd₀ : 0 < d := hd
    simp only
    rw [second_eq hs₀ (add_pos hs₀ hd₀) (by linarith)]
  have key := fam.deriv_split hn (F := F) (fun s hs => hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, he.2]))
    (φ := ![fun d => 1 / (s₀ + d), fun d => 1 / d, fun d => average 0 0 2 s₀ (s₀ + d) / d])
    (ζ := ![0, log, fun d => second s₀ s₀ * log d]) (κ := ![fun d => log (s₀ + d), log, 0])
    (c := ![1 / s₀ ^ 2, -(1 / s₀ ^ 2), 2 / s₀]) (I := ![-log s₀, 0, G])
    (g := fun d => -(average 0 0 1 s₀ (s₀ + d) / s₀)) (g₀ := -(average 0 0 1 s₀ s₀ / s₀)) (g₁ := 0)
    ?_ ?_ ?_ ?_ ?_
  · refine key.congr_deriv ?_
    simp [Fin.sum_univ_three]
    ring
  · intro j
    fin_cases j
    exacts [(part_larger hs₀).1, part_gap.1, .of_continuousOn cb]
  · intro j
    fin_cases j
    exacts [(part_larger hs₀).2, part_gap.2, hG]
  · intro d hd
    have h : s₀ < s₀ + d := by linarith
    refine (((one_flow hs₀ h).comp_const_add s₀ d).div_const s₀).neg.congr_deriv ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    rw [drift, pole, second_eq hs₀ (hs₀.trans h) h.ne]
    have : s₀ + d ≠ 0 := by positivity
    rw [add_sub_cancel_left]
    field_simp
    ring
  · have t₀ := ((line_limit (f := average 0 0 1) (average_cont 0 0)).tendsto_at
      (show s₀ ∈ Ioi 0 from hs₀)).div_const s₀ |>.neg
    refine t₀.congr fun d => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val, counter, Counter.pole, Counter.sep,
      drift_diagonal hs₀, Pi.zero_apply]
    ring
  · have t₁ : Tendsto (fun d : ℝ => log (s₀ + d) - log d) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun d : ℝ => s₀ / d + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := s₀)).div_atTop tendsto_id |>.add_const (1 : ℝ)
      have h₂ := h₁.log one_ne_zero
      rw [log_one] at h₂
      refine h₂.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      rw [← log_div (by positivity) hd.ne', add_div, div_self hd.ne']
    have t₂ := ((average_vanish hs₀).div_const s₀).neg.add (t₁.const_mul (1 / s₀ ^ 2))
    simp only [zero_div, neg_zero, mul_zero, add_zero] at t₂
    refine t₂.congr fun d => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val, Counter.zero, Pi.zero_apply]
    ring

/-- The finite part `F` of the last theorem exists near `s₀`. -/
theorem integral_exists (hs₀ : 0 < s₀) (h₀ : Close 0 s₀) (h₁ : Close 1 s₀) (h₃ : Close 3 s₀) :
    ∀ᶠ s in 𝓝 s₀, ∃ I, Part (fun d => average 0 0 1 s (s + d) / d)
      (fun d => average 0 0 1 s s * log d) 0 I := by
  obtain ⟨e, ⟨hU, C, fam⟩, he⟩ :=
    ((family hs₀ h₀ h₁ h₃).and self_mem_nhdsWithin).exists
  have he' : 0 < e := he
  filter_upwards [Ioo_mem_nhds (show s₀ - e < s₀ by linarith) (show s₀ < s₀ + e by linarith)]
    with s hs
  exact ⟨_, fam.exists_part hs⟩

end Pilot
end
end QED.ChainPilot.Twin.Space
end
