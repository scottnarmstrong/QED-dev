/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMember
public import QED.FourLoop.SetTwoB.TwinSpaceTeleComp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The first two coefficients at a large second square

The first two coefficients in `1/t` of the averages, of the simple rational functions, of the root
`disc t` and of the angle. With them the counterterms at infinity are explicit.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Large
variable {s t s₀ : ℝ} {f g : ℝ → ℝ → ℝ} {A B : ℕ → ℝ → ℝ}

/-! ### Coefficients as limits -/

theorem limit_of {F : ℝ → ℝ} {a : ℕ → ℝ} {C T : ℝ} (N : ℕ)
    (h : ∀ t, T ≤ t → |F t - ∑ n ∈ Finset.range (N + 1), a n / t ^ n| ≤ C / t ^ (N + 1)) :
    Tendsto (fun t => t ^ N * (F t - ∑ n ∈ Finset.range N, a n / t ^ n)) atTop (𝓝 (a N)) := by
  have hz : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz)
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht ht₀
  have e : t ^ N * (F t - ∑ n ∈ Finset.range N, a n / t ^ n) - a N =
      t ^ N * (F t - ∑ n ∈ Finset.range (N + 1), a n / t ^ n) := by
    rw [Finset.sum_range_succ]; field_simp; ring
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h t ht) (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem Expandable.limit (h : Expandable s f A) (N : ℕ) :
    Tendsto (fun t => t ^ N * (f s t - ∑ n ∈ Finset.range N, A n s / t ^ n)) atTop
      (𝓝 (A N s)) := by
  obtain ⟨U, K, M, hs, a⟩ := h
  obtain ⟨C, -, hC⟩ := a.remainder (N + 1)
  exact limit_of (a := fun n => A n s) N fun t ht => (hC s hs t ht).1

theorem Expandable.limitT (h : Expandable s f A) (N : ℕ) :
    Tendsto (fun t => t ^ N * (t * deriv (f s) t - ∑ n ∈ Finset.range N, -(n * A n s) / t ^ n))
      atTop (𝓝 (-(N * A N s))) := by
  obtain ⟨U, K, M, hs, a⟩ := h
  obtain ⟨C, -, hC⟩ := a.remainder (N + 1)
  exact limit_of (F := fun t => t * deriv (f s) t) (a := fun n => -(n * A n s)) N
    fun t ht => (hC s hs t ht).2.2

/-! ### The averages -/

/-- The leading coefficient of an average. -/
theorem averageCoef_lead (hs : 0 < s) (i j k : ℤ) :
    averageCoef i j k (j + k).toNat s = average i 0 0 s 1 := by
  have hp := radius_pos hs
  have h := (coef_series hs (half_pos hp) (half_lt_self hp) i j k).coeff_zero 1
  rw [averageCoef, ite_eq_right (lt_irrefl _), Nat.sub_self, taylor, circleCoef, mul_zero]
  rw [average_eq one_pos, FormalMultilinearSeries.coeff, h, series_zero s i j k ((1 / √1 : ℝ) : ℂ)]
  simp

theorem coef_first (hs : 0 < s) : averageCoef 1 0 1 1 s = phi s :=
  (averageCoef_lead hs 1 0 1).trans (averages.first s 1 hs one_pos)

theorem coef_one (hs : 0 < s) : averageCoef 0 0 1 1 s = 1 :=
  (averageCoef_lead hs 0 0 1).trans (averages.one s 1 hs one_pos)

theorem coef_two (hs : 0 < s) : averageCoef 0 0 2 2 s = 1 :=
  (averageCoef_lead hs 0 0 2).trans (averages.one s 1 hs one_pos)

theorem coef_right (hs : 0 < s) : averageCoef 0 (-1) 1 0 s = 1 :=
  (averageCoef_lead hs 0 (-1) 1).trans (averages.one s 1 hs one_pos)

theorem gap_limit (s : ℝ) : Tendsto (fun t => t / (t - s)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 + s / (t - s)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_id))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop s] with t ht
  have : t - s ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp; ring

/-- The second coefficients of the averages of `B/C` and of `1/C`. -/
theorem coef_next (hs : 0 < s) : averageCoef 0 (-1) 1 1 s = 0 ∧ averageCoef 0 0 1 2 s = -1 := by
  have e₁ := Expandable.average hs 0 (j := 0) (k := 1) (by norm_num)
  have e₂ := Expandable.average hs 0 (j := 0) (k := 2) (by norm_num)
  have e₃ := Expandable.average hs 0 (j := -1) (k := 1) (by norm_num)
  have c₁ : averageCoef 0 0 1 0 = 0 := averageCoef_low 0 (by norm_num)
  have c₂ : averageCoef 0 0 2 0 = 0 := averageCoef_low 0 (by norm_num)
  have c₃ : averageCoef 0 0 2 1 = 0 := averageCoef_low 0 (by norm_num)
  have l₁ := e₁.limit 1
  have l₂ := e₂.limit 2
  have l₃ := e₃.limit 1
  have d₁ := e₁.limitT 2
  have d₃ := e₃.limitT 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul, c₁, c₂, c₃, Pi.zero_apply, sub_zero,
    zero_div, coef_one hs, coef_two hs, coef_right hs, zero_sub, Nat.cast_ofNat] at l₁ l₂ l₃ d₁ d₃
  set b := averageCoef 0 (-1) 1 1 s
  set a := averageCoef 0 0 1 2 s
  have hg := gap_limit s
  have hz : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto (fun t => t * (Edge.res s (t - s) + 2 / s)) atTop (𝓝 (1 + 3 * b)) := by
    have h := (l₁.add ((l₂.mul hz).const_mul (4 * (s + 1)))).add (l₃.const_mul 3)
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ := hs.trans ht
    rw [Edge.res_eq, Edge.one, Edge.two, Edge.right, add_sub_cancel]
    rw [← Diag.joined_eq hs ht₀ ht.ne 0, ← Diag.joined_eq hs ht₀ ht.ne 1,
      ← Diag.joined_eq hs ht₀ ht.ne 3]
    change _ = t * (average 0 0 1 s t + 4 * (s + 1) * average 0 0 2 s t +
      3 * average 0 (-1) 1 s t - (3 * s + 2) / s + 2 / s)
    field_simp; ring
  have slope (n : Fin 7) (p : ℝ → ℝ) (hp : ∀ d, 0 < d → HasDerivAt (fun d => Diag.joined n s (s +
      d))
      (p d) d) {t : ℝ} (ht : s < t) : deriv (Flow.entry n s) t = p (t - s) := by
    have h := (hp (t - s) (sub_pos.mpr ht)).comp_sub_const t s
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [add_sub_cancel]
    exact Diag.joined_eq hs (hs.trans hx) hx.ne n
  have two (t : ℝ) (ht : s < t) : Edge.two s (t - s) = average 0 0 2 s t := by
    rw [Edge.two, add_sub_cancel]
    exact (Diag.joined_eq hs (hs.trans ht) ht.ne 1).symm
  have right (t : ℝ) : Edge.right s (t - s) = average 0 (-1) 1 s t := by
    rw [Edge.right, add_sub_cancel]; rfl
  have b₀ : b = 0 := by
    have h := (((hg.mul hr).sub (hg.const_mul 2)).add l₂).sub l₃
    have k := tendsto_nhds_unique d₃ (h.congr' (by
      filter_upwards [eventually_gt_atTop s] with t ht
      have ht₀ := hs.trans ht
      have hd : t - s ≠ 0 := sub_ne_zero.mpr ht.ne'
      have e := slope 3 _ (fun d hd => Edge.right_deriv hs hd) ht
      change deriv (average 0 (-1) 1 s) t = _ at e
      rw [e, Edge.restRight, two t ht, right, add_sub_cancel]
      field_simp; ring))
    linarith
  have h := ((hg.mul hr).sub (hg.const_mul 2)).add (l₂.const_mul 3)
  have k := tendsto_nhds_unique d₁ (h.congr' (by
    filter_upwards [eventually_gt_atTop s] with t ht
    have ht₀ := hs.trans ht
    have hd : t - s ≠ 0 := sub_ne_zero.mpr ht.ne'
    have e := slope 0 _ (fun d hd => Edge.one_deriv hs hd) ht
    change deriv (average 0 0 1 s) t = _ at e
    rw [e, Edge.restOne, two t ht, add_sub_cancel]
    field_simp; ring))
  exact ⟨b₀, by linarith⟩

/-! ### Two coefficients -/

/-- An expansion near every positive `s`, with the first two coefficients `a₀` and `a₁`. -/
def Leads (f : ℝ → ℝ → ℝ) (a₀ a₁ : ℝ → ℝ) : Prop :=
  ∃ A, (∀ s₀, 0 < s₀ → Expandable s₀ f A) ∧ ∀ s, 0 < s → A 0 s = a₀ s ∧ A 1 s = a₁ s

namespace Leads
variable {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ → ℝ}

theorem mul (h : Leads f a₀ a₁) (h' : Leads g b₀ b₁) (e₀ : ∀ s, 0 < s → c₀ s = a₀ s * b₀ s)
    (e₁ : ∀ s, 0 < s → c₁ s = a₀ s * b₁ s + a₁ s * b₀ s) :
    Leads (fun s t => f s t * g s t) c₀ c₁ := by
  obtain ⟨A, hA, a⟩ := h
  obtain ⟨B, hB, b⟩ := h'
  refine ⟨_, fun s₀ h => (hA s₀ h).mul (hB s₀ h), fun s hs => ⟨?_, ?_⟩⟩
  · simp [Expansion.conv, e₀ s hs, a s hs, b s hs]
  · simp [Expansion.conv, Finset.Nat.antidiagonal_succ, e₁ s hs, a s hs, b s hs]

theorem congr (h : Leads f a₀ a₁) (hg : ∀ s t, 0 < s → s < t → g s t = f s t) :
    Leads g a₀ a₁ := by
  obtain ⟨A, hA, a⟩ := h
  exact ⟨A, fun s₀ h => (hA s₀ h).congr hg rfl, a⟩

theorem const (c : ℝ) : Leads (fun _ _ => c) (fun _ => c) fun _ => 0 :=
  ⟨_, fun _ h => Expandable.const h c, fun _ _ => by simp⟩

theorem inv : Leads (fun _ t => t⁻¹) (fun _ => 0) fun _ => 1 :=
  ⟨_, fun _ h => Expandable.inv h, fun _ _ => by simp⟩

/-- The function `t/(t + a + b s)`. -/
theorem ratio (a b : ℝ) : Leads (fun s t => t * (t + (a + b * s))⁻¹) (fun _ => 1)
    fun s => -(a + b * s) := by
  have hd (s : ℝ) : HasDerivAt (fun s => a + b * s) b s :=
    (((hasDerivAt_id' s).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ⟨_, fun s₀ h => (Expandable.pole h (c := fun s => a + b * s)
    (.of_forall fun s => (hd s).differentiableAt) ?_).shift fun _ => by simp, fun s _ => by simp⟩
  rw [show deriv (fun s => a + b * s) = fun _ => b from funext fun s => (hd s).deriv]
  exact continuousAt_const

/-- An average. -/
theorem average (i : ℤ) {j k : ℤ} (hjk : 0 ≤ j + k)
    (h : ∀ s, 0 < s → averageCoef i j k 0 s = a₀ s ∧ averageCoef i j k 1 s = a₁ s) :
    Leads (Space.average i j k) a₀ a₁ := ⟨_, fun _ hs => Expandable.average hs i hjk, h⟩

/-- An average which decays, multiplied by `t`. -/
theorem average_shift (i : ℤ) {j k : ℤ} (hjk : 0 < j + k)
    (h : ∀ s, 0 < s → averageCoef i j k 1 s = a₀ s ∧ averageCoef i j k 2 s = a₁ s) :
    Leads (fun s t => t * Space.average i j k s t) a₀ a₁ :=
  ⟨_, fun _ hs => (Expandable.average hs i hjk.le).shift fun s => by
    rw [averageCoef_low i (by omega)]; rfl, h⟩

end Leads

/-- The average of `1/C`. -/
theorem leads_one : Leads (average 0 0 1) (fun _ => 0) fun _ => 1 :=
  .average 0 (by norm_num) fun s hs =>
    ⟨congrFun (averageCoef_low 0 (by norm_num)) s, coef_one hs⟩

theorem leads_one_shift : Leads (fun s t => t * average 0 0 1 s t) (fun _ => 1) fun _ => -1 :=
  .average_shift 0 (by norm_num) fun _ hs => ⟨coef_one hs, (coef_next hs).2⟩

/-- The average of `B/C`. -/
theorem leads_right : Leads (average 0 (-1) 1) (fun _ => 1) fun _ => 0 :=
  .average 0 (by norm_num) fun _ hs => ⟨coef_right hs, (coef_next hs).1⟩

/-- The average of `1/(A C)`. -/
theorem leads_first : Leads (average 1 0 1) (fun _ => 0) phi :=
  .average 1 (by norm_num) fun s hs =>
    ⟨congrFun (averageCoef_low 1 (by norm_num)) s, coef_first hs⟩

/-- The averages with two or more powers of `1/t`. -/
theorem leads_zero (i : ℤ) {j k : ℤ} (h : 2 ≤ j + k) :
    Leads (average i j k) (fun _ => 0) fun _ => 0 :=
  .average i (by omega) fun s _ => ⟨congrFun (averageCoef_low i (by omega)) s,
    congrFun (averageCoef_low i (by omega)) s⟩

/-! ### The root and the angle -/

theorem root_deriv : HasDerivAt (fun y : ℝ => √(1 + 4 * y)) 2 0 := by
  have h : HasDerivAt (fun y : ℝ => 1 + 4 * y) 4 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 4).const_add 1).congr_deriv (mul_one 4)
  refine (h.sqrt (by norm_num)).congr_deriv ?_
  norm_num

theorem root_analytic : AnalyticAt ℝ (fun y : ℝ => √(1 + 4 * y)) 0 := by
  have h : AnalyticAt ℝ (fun y : ℝ => 1 + 4 * y) 0 := by fun_prop
  have h' := ((h.log (by norm_num)).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp
  refine h'.congr ?_
  have hc : ContinuousAt (fun y : ℝ => 1 + 4 * y) 0 := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < 1 + 4 * 0 by norm_num))] with y hy
  rw [sqrt_eq_rpow, rpow_def_of_pos hy]
  rfl

/-- The root `disc t` over `t`. -/
theorem leads_root : Leads (fun _ t => √(1 + 4 * t⁻¹)) (fun _ => 1) fun _ => 2 := by
  obtain ⟨a, h₀, h₁, h⟩ := Expandable.analytic root_analytic
  refine ⟨_, h, fun _ _ => ⟨h₀.trans (by simp), h₁.trans root_deriv.deriv⟩⟩

/-- The angle without its logarithm. -/
theorem leads_angle : Leads (fun _ t => 2 * log ((1 + √(1 + 4 * t⁻¹)) / 2)) (fun _ => 0)
    fun _ => 2 := by
  have hv : (1 + √(1 + 4 * (0 : ℝ))) / 2 = 1 := by norm_num
  have hd := (((root_deriv.const_add 1).div_const 2).log (by rw [hv]; exact one_ne_zero)).const_mul
      2
  have ha : AnalyticAt ℝ (fun y : ℝ => 2 * log ((1 + √(1 + 4 * y)) / 2)) 0 :=
    analyticAt_const.mul (AnalyticAt.log (f := fun y : ℝ => (1 + √(1 + 4 * y)) / 2)
      ((analyticAt_const.add root_analytic).div_const) (by rw [hv]; exact one_pos))
  obtain ⟨a, h₀, h₁, h⟩ := Expandable.analytic ha
  refine ⟨_, h, fun _ _ => ⟨h₀.trans (by rw [hv]; simp), h₁.trans (hd.deriv.trans ?_)⟩⟩
  rw [hv]; norm_num

theorem disc_eq (ht : 0 < t) : disc t = t * √(1 + 4 * t⁻¹) := by
  rw [disc, ← sqrt_sq ht.le, ← sqrt_mul (sq_nonneg _), sqrt_sq ht.le]
  congr 1; field_simp

theorem angle_eq (ht : 0 < t) :
    Tele.angle t = 2 * log ((1 + √(1 + 4 * t⁻¹)) / 2) + log t := by
  rw [Tele.angle, Dressing.angle ht, loopRoot, div_eq_mul_inv 4 t]; ring

/-! ### Four coefficients -/

/-- An expansion with one logarithm near every positive `s`; the first two coefficients are `a₀`,
`a₁`, and with the logarithm `b₀`, `b₁`. -/
def Grows (f : ℝ → ℝ → ℝ) (a₀ a₁ b₀ b₁ : ℝ → ℝ) : Prop :=
  ∃ X Y, Leads X a₀ a₁ ∧ Leads Y b₀ b₁ ∧ ∀ s t, 0 < s → s < t → f s t = X s t + log t * Y s t

namespace Grows
variable {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ : ℝ → ℝ}

theorem of_leads (h : Leads f a₀ a₁) : Grows f a₀ a₁ (fun _ => 0) fun _ => 0 :=
  ⟨f, _, h, .const 0, fun _ _ _ _ => by simp⟩

theorem mul (h : Grows f a₀ a₁ b₀ b₁) (h' : Leads g c₀ c₁) :
    Grows (fun s t => f s t * g s t) (fun s => a₀ s * c₀ s) (fun s => a₀ s * c₁ s + a₁ s * c₀ s)
      (fun s => b₀ s * c₀ s) fun s => b₀ s * c₁ s + b₁ s * c₀ s := by
  obtain ⟨X, Y, hX, hY, e⟩ := h
  refine ⟨_, _, hX.mul h' (fun _ _ => rfl) fun _ _ => rfl, hY.mul h' (fun _ _ => rfl) fun _ _ =>
      rfl,
    fun s t hs ht => ?_⟩
  beta_reduce
  rw [e s t hs ht]; ring

theorem congr (h : Grows f a₀ a₁ b₀ b₁) (hg : ∀ s t, 0 < s → s < t → g s t = f s t)
    (h₀ : ∀ s, 0 < s → c₀ s = a₀ s) (h₁ : ∀ s, 0 < s → c₁ s = a₁ s)
    (h₂ : ∀ s, 0 < s → d₀ s = b₀ s) (h₃ : ∀ s, 0 < s → d₁ s = b₁ s) : Grows g c₀ c₁ d₀ d₁ := by
  obtain ⟨X, Y, ⟨A, hA, a⟩, ⟨B, hB, b⟩, e⟩ := h
  exact ⟨X, Y, ⟨A, hA, fun s hs => by rw [h₀ s hs, h₁ s hs]; exact a s hs⟩,
    ⟨B, hB, fun s hs => by rw [h₂ s hs, h₃ s hs]; exact b s hs⟩,
    fun s t hs ht => by rw [hg s t hs ht, e s t hs ht]⟩

end Grows

/-- The product of the root and the angle, over `t`. -/
theorem grows_arc : Grows (fun _ t => t⁻¹ * Tele.arc t) (fun _ => 0) (fun _ => 2) (fun _ => 1)
    fun _ => 2 := by
  refine ⟨_, _, leads_root.mul leads_angle (c₀ := fun _ => 0) (c₁ := fun _ => 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num), leads_root, fun s t hs ht => ?_⟩
  have ht₀ := hs.trans ht
  beta_reduce
  rw [Tele.arc, disc_eq ht₀, angle_eq ht₀]
  field_simp

theorem grows_angle : Grows (fun _ t => Tele.angle t) (fun _ => 0) (fun _ => 2) (fun _ => 1)
    fun _ => 0 :=
  ⟨_, _, leads_angle, .const 1, fun s t hs ht => by
    beta_reduce; rw [angle_eq (hs.trans ht), mul_one]⟩

end Large
end
end QED.ChainPilot.Twin.Space
end
