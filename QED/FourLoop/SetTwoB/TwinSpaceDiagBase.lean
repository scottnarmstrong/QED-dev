/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceLarge
public import QED.FourLoop.SetTwoB.TwinSpaceAverages
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averages which are continuous across equal squares

The square of `k + l` is at least `2 √(s t) (1 + g)` where `g` is the cosine of the angle between
the two momenta. The reciprocal of `1 + g` is integrable over the angles. Hence an average whose
integrand is bounded by the reciprocal of `(k + l)²` is a continuous function of both squares, also
where they are equal.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Diag
open Large (between between_abs angles_meas)
variable {s t : ℝ} {F : Letters → ℂ}

/-- The square of the sum of the two momenta. -/
def total (s t : ℝ) (w : ℝ × ℝ × ℝ) : ℝ := s + t + 2 * (√s * √t) * between w

theorem total_eq (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    point s t w 0 + point s t w 1 + point s t w 2 = (total s t w : ℂ) := by
  simp only [point, total, between, Fin.isValue, Matrix.cons_val]
  push_cast
  ring

theorem total_re (s t : ℝ) (w : ℝ × ℝ × ℝ) : (lineC (point s t w)).re = total s t w :=
  lineC_re s t w

theorem between_ge (w : ℝ × ℝ × ℝ) : 0 ≤ 1 + between w := by
  linarith [(abs_le.mp (between_abs w)).1]

theorem total_ge (hs : 0 < s) (ht : 0 < t) (w : ℝ × ℝ × ℝ) :
    2 * (√s * √t) * (1 + between w) ≤ total s t w := by
  have h₁ := sq_sqrt hs.le
  have h₂ := sq_sqrt ht.le
  unfold total
  nlinarith [sq_nonneg (√s - √t)]

theorem total_pos (hs : 0 < s) (ht : 0 < t) {w : ℝ × ℝ × ℝ} (hw : 0 < 1 + between w) :
    0 < total s t w :=
  lt_of_lt_of_le (by positivity) (total_ge hs ht w)

theorem between_cont : Continuous between := by unfold between; fun_prop

/-- Opposite momenta form a null set. -/
theorem opposite : ∀ᵐ w ∂volume.restrict angles, 0 < 1 + between w := by
  have hn : volume {w : ℝ × ℝ × ℝ | w.1 + w.2.1 = π} = 0 := by
    have hm : MeasurableSet {w : ℝ × ℝ × ℝ | w.1 + w.2.1 = π} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine .of_forall fun a => ?_
    have e : Prod.mk a ⁻¹' {w : ℝ × ℝ × ℝ | w.1 + w.2.1 = π} = {π - a} ×ˢ univ := by
      ext ⟨b, c⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
      constructor <;> intro h <;> linarith
    simp only [e, Pi.zero_apply]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_singleton, zero_mul]
  have h₁ : ∀ᵐ w ∂volume.restrict angles, w.1 + w.2.1 ≠ π :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hn)
  filter_upwards [h₁, ae_restrict_mem angles_meas] with w h ⟨ha, hb, _⟩
  refine lt_of_le_of_ne (between_ge w) fun e => h ?_
  have s₁ := sin_nonneg_of_mem_Icc ha
  have s₂ := sin_nonneg_of_mem_Icc hb
  have h₂ : cos (w.1 + w.2.1) ≤ between w := by
    rw [cos_add, between]
    nlinarith [mul_nonneg s₁ s₂, neg_one_le_cos w.2.2]
  have h₃ : cos (w.1 + w.2.1 - π) = 1 := by
    rw [cos_sub_pi]
    linarith [neg_one_le_cos (w.1 + w.2.1)]
  have h₄ := (cos_eq_one_iff_of_lt_of_lt (by linarith [ha.1, hb.1, pi_pos])
    (by linarith [ha.2, hb.2, pi_pos])).mp h₃
  linarith

/-- The reciprocal of the square of the sum has a bounded integral for unequal squares. -/
theorem reciprocal (ht : 0 < t) (h : t < 1) :
    IntegrableOn (fun w => jacobian w * (total 1 t w)⁻¹) angles ∧
      ∫ w in angles, jacobian w * (total 1 t w)⁻¹ = π ^ 2 / 2 := by
  have hc : Continuous fun w => jacobian w * (total 1 t w)⁻¹ := by
    refine jacobian_cont.mul (Continuous.inv₀ ?_ fun w => ?_)
    · have := between_cont
      unfold total; fun_prop
    · rw [← total_re]
      exact (lineC_pos one_pos ht h.ne' w).ne'
  refine ⟨hc.continuousOn.integrableOn_compact angles_compact, ?_⟩
  have e := AverageMean.square_larger ht h
  have e₁ (w : ℝ × ℝ × ℝ) : (jacobian w : ℂ) *
      (point 1 t w 0 + point 1 t w 1 + point 1 t w 2)⁻¹ =
        ((jacobian w * (total 1 t w)⁻¹ : ℝ) : ℂ) := by
    rw [total_eq]; push_cast; ring
  simp only [mean, e₁] at e
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at e
  have hp := pi_pos.ne'
  have h₁ : ∀ I : ℝ, I = π ^ 2 / 2 * (2 / π ^ 2 * I) := fun I => by field_simp
  rw [h₁ (∫ w in angles, jacobian w * (total 1 t w)⁻¹), e, div_one, mul_one]

/-- Fatou's inequality for the norms of a sequence which converges almost everywhere. -/
theorem fatou {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : ℕ → α → ℝ} {f : α → ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (f x)))
    (hG : ∀ n, AEStronglyMeasurable (G n) μ) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ liminf (fun n => ∫⁻ x, ‖G n x‖ₑ ∂μ) atTop := by
  have e : ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, liminf (fun n => ‖G n x‖ₑ) atTop ∂μ :=
    lintegral_congr_ae (h.mono fun x hx => hx.enorm.liminf_eq.symm)
  rw [e]
  exact lintegral_liminf_le' fun n => (hG n).enorm

/-- The reciprocal of `1 + g` is integrable over the angles. -/
theorem weight_int : IntegrableOn (fun w => jacobian w * (1 + between w)⁻¹) angles := by
  have hj : ∀ᵐ w ∂volume.restrict angles, 0 ≤ jacobian w := by
    filter_upwards [ae_restrict_mem angles_meas] with w ⟨_, _, hc⟩
    exact mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hc)
  let τ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have h₁ (n : ℕ) : 0 < τ n ∧ τ n < 1 := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h₂ : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  have hl : Tendsto τ atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using this.const_sub 1
  have hh : IntegrableOn (fun w => jacobian w * (2 * (1 + between w))⁻¹) angles := by
    refine ⟨(jacobian_cont.measurable.mul ((continuous_const.mul
      (continuous_const.add between_cont)).measurable.inv)).aestronglyMeasurable, ?_⟩
    have hf := fatou (μ := volume.restrict angles)
      (G := fun n (w : ℝ × ℝ × ℝ) => jacobian w * (total 1 (τ n) w)⁻¹)
      (f := fun w : ℝ × ℝ × ℝ => jacobian w * (2 * (1 + between w))⁻¹) (by
        filter_upwards [opposite] with w hw
        have h₂ : Tendsto (fun n => total 1 (τ n) w) atTop (𝓝 (2 * (1 + between w))) := by
          have h₃ : Tendsto (fun n => 1 + τ n + 2 * (√1 * √(τ n)) * between w) atTop
              (𝓝 (1 + 1 + 2 * (√1 * √1) * between w)) :=
            (hl.const_add 1).add (((hl.sqrt.const_mul √1).const_mul 2).mul_const _)
          rw [sqrt_one, mul_one, mul_one] at h₃
          simpa only [total, mul_add, mul_one, one_add_one_eq_two, sqrt_one] using h₃
        exact (h₂.inv₀ (by positivity)).const_mul _)
      (fun n => (reciprocal (h₁ n).1 (h₁ n).2).1.aestronglyMeasurable)
    refine lt_of_le_of_lt hf (lt_of_le_of_lt (b := ENNReal.ofReal (π ^ 2 / 2)) ?_
      ENNReal.ofReal_lt_top)
    have hq : liminf (fun _ : ℕ => ENNReal.ofReal (π ^ 2 / 2)) atTop =
        ENNReal.ofReal (π ^ 2 / 2) := liminf_const _
    rw [← hq]
    refine liminf_le_liminf (.of_forall fun n => ?_)
    have hr := reciprocal (h₁ n).1 (h₁ n).2
    rw [← ofReal_integral_norm_eq_lintegral_enorm hr.1, ← hr.2]
    refine (congrArg ENNReal.ofReal (integral_congr_ae ?_)).le
    filter_upwards [hj] with w hw
    refine norm_of_nonneg (mul_nonneg hw (inv_nonneg.mpr ?_))
    rw [← total_re]
    exact (lineC_pos one_pos (h₁ n).1 (h₁ n).2.ne' w).le
  refine IntegrableOn.congr_fun (hh.const_mul 2) (fun w _ => ?_) angles_meas
  simp only [mul_inv]
  ring

/-- The pairs of positive squares. -/
abbrev positive : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

theorem positive_open : IsOpen positive := isOpen_Ioi.prod isOpen_Ioi

/-- **Continuity of an average in both squares**, under a bound by `1/(1 + g)`. -/
theorem mean_cont (hc : ∀ z ∈ positive, ∀ w, 0 < 1 + between w →
      ContinuousAt (fun z : ℝ × ℝ => F (point z.1 z.2 w)) z)
    (hm : ∀ z ∈ positive, Measurable fun w => F (point z.1 z.2 w))
    (hb : ∀ z ∈ positive, ∃ M, ∀ᶠ y in 𝓝 z, ∀ w ∈ angles, 0 < 1 + between w →
      ‖F (point y.1 y.2 w)‖ ≤ M * (1 + between w)⁻¹) :
    ContinuousOn (fun z : ℝ × ℝ => mean F z.1 z.2) positive := by
  intro z hz
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
  obtain ⟨M, hM⟩ := hb z hz
  refine continuousAt_of_dominated (bound := fun w => M * (jacobian w * (1 + between w)⁻¹))
    ?_ ?_ (weight_int.const_mul M) ?_
  · filter_upwards [positive_open.mem_nhds hz] with y hy
    exact ((Complex.measurable_ofReal.comp jacobian_cont.measurable).mul
      (hm y hy)).aestronglyMeasurable
  · filter_upwards [hM] with y hy
    filter_upwards [opposite, ae_restrict_mem angles_meas] with w h₁ h₂
    have hj : 0 ≤ jacobian w := mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc h₂.2.2)
    rw [norm_mul, Complex.norm_real, norm_of_nonneg hj]
    exact (mul_le_mul_of_nonneg_left (hy w h₂ h₁) hj).trans_eq (by ring)
  · filter_upwards [opposite] with w hw
    exact continuousAt_const.mul (hc z hz w hw)

/-! ### Powers with one common line -/

theorem point_joint (i : Fin 5) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => point q.1.1 q.1.2 q.2 i := by
  fin_cases i <;> simp only [point, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem point_left (i : Fin 5) (w : ℝ × ℝ × ℝ) :
    Continuous fun z : ℝ × ℝ => point z.1 z.2 w i :=
  (point_joint i).comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z, w))

/-- The compact neighbourhood of a pair of squares. -/
theorem nearby {z : ℝ × ℝ} (hz : z ∈ positive) : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ∈ 𝓝 z ∧
    K ⊆ positive ∧ ∃ m, 0 < m ∧ ∀ y ∈ K, m ≤ 2 * (√y.1 * √y.2) := by
  obtain ⟨h₁, h₂⟩ := hz
  have h₁' : 0 < z.1 := h₁
  have h₂' : 0 < z.2 := h₂
  refine ⟨Icc (z.1 / 2) (2 * z.1) ×ˢ Icc (z.2 / 2) (2 * z.2), isCompact_Icc.prod isCompact_Icc,
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith)), fun y hy => ⟨?_, ?_⟩,
        2 * (√(z.1 / 2) * √(z.2 / 2)), by positivity, fun y hy => ?_⟩
  · exact lt_of_lt_of_le (half_pos h₁') hy.1.1
  · exact lt_of_lt_of_le (half_pos h₂') hy.2.1
  · have a := sqrt_le_sqrt hy.1.1
    have b := sqrt_le_sqrt hy.2.1
    gcongr

theorem total_inv {m : ℝ} (hs : 0 < s) (ht : 0 < t) (hm : 0 < m) (h : m ≤ 2 * (√s * √t))
    {w : ℝ × ℝ × ℝ} (hw : 0 < 1 + between w) : (total s t w)⁻¹ ≤ m⁻¹ * (1 + between w)⁻¹ := by
  rw [← mul_inv]
  exact inv_anti₀ (by positivity)
    ((mul_le_mul_of_nonneg_right h hw.le).trans (total_ge hs ht w))

theorem lineC_inv (hs : 0 < s) (ht : 0 < t) {w : ℝ × ℝ × ℝ} (hw : 0 < 1 + between w) :
    ‖(lineC (point s t w))⁻¹‖ ≤ (total s t w)⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (total_pos hs ht hw) ?_
  rw [← total_re]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem lineC_ne' (hs : 0 < s) (ht : 0 < t) {w : ℝ × ℝ × ℝ} (hw : 0 < 1 + between w) :
    lineC (point s t w) ≠ 0 := fun e => by
  have h := total_pos hs ht hw
  rw [← total_re, e, Complex.zero_re] at h
  exact lt_irrefl _ h

theorem lineC_left (w : ℝ × ℝ × ℝ) : Continuous fun z : ℝ × ℝ => lineC (point z.1 z.2 w) :=
  ((((point_left 0 w).add (point_left 1 w)).add (point_left 2 w)).add (point_left 3 w)).add
    (point_left 4 w)

/-- **The averages with one common line** are continuous in both squares, also where the squares
are equal. -/
theorem power_mean_cont (i j : ℤ) :
    ContinuousOn (fun z : ℝ × ℝ => mean (power i j 1) z.1 z.2) positive := by
  have cA : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => lineA (point q.1.1 q.1.2 q.2) :=
    (point_joint 0).add (point_joint 3)
  have cB : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => lineB (point q.1.1 q.1.2 q.2) :=
    (point_joint 1).add (point_joint 4)
  have cP : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      lineA (point q.1.1 q.1.2 q.2) ^ (-i) * lineB (point q.1.1 q.1.2 q.2) ^ (-j))
      (positive ×ˢ univ) :=
    (cA.continuousOn.zpow₀ _ fun q hq => .inl (lineA_ne hq.1.1 _ _)).mul
      (cB.continuousOn.zpow₀ _ fun q hq => .inl (lineB_ne hq.1.2 _ _))
  refine mean_cont (fun z hz w hw => ?_) (fun z hz => ?_) fun z hz => ?_
  · have h₁ : ContinuousAt (fun z : ℝ × ℝ => lineA (point z.1 z.2 w) ^ (-i) *
        lineB (point z.1 z.2 w) ^ (-j)) z :=
      (cP.comp (by fun_prop : ContinuousOn (fun z : ℝ × ℝ => (z, w)) positive)
        fun y hy => ⟨hy, mem_univ _⟩).continuousAt (positive_open.mem_nhds hz)
    exact h₁.mul ((lineC_left w).continuousAt.zpow₀ _ (.inl (lineC_ne' hz.1 hz.2 hw)))
  · have h₁ : Continuous fun w => lineA (point z.1 z.2 w) ^ (-i) *
        lineB (point z.1 z.2 w) ^ (-j) :=
      ((lineA_cont _ _).zpow₀ _ fun w => .inl (lineA_ne hz.1 _ w)).mul
        ((lineB_cont _ _).zpow₀ _ fun w => .inl (lineB_ne hz.2 _ w))
    have h₂ := h₁.measurable.mul (lineC_cont z.1 z.2).measurable.inv
    have e : (fun w => power i j 1 (point z.1 z.2 w)) = fun w =>
        lineA (point z.1 z.2 w) ^ (-i) * lineB (point z.1 z.2 w) ^ (-j) *
          (lineC (point z.1 z.2 w))⁻¹ := by
      funext w
      rw [power, zpow_neg_one]
    rw [e]
    exact h₂
  · obtain ⟨K, hK, hn, hp, m, hm, hb⟩ := nearby hz
    obtain ⟨M, hM⟩ := (hK.prod angles_compact).exists_bound_of_continuousOn
      (cP.mono (prod_mono hp (subset_univ _)))
    refine ⟨M * m⁻¹, ?_⟩
    filter_upwards [hn] with y hy w hw hg
    have h₁ := hM (y, w) ⟨hy, hw⟩
    have h₂ := (lineC_inv (hp hy).1 (hp hy).2 hg).trans
      (total_inv (hp hy).1 (hp hy).2 hm (hb y hy) hg)
    rw [power, norm_mul, zpow_neg_one]
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq (by ring)
end Diag
end
end QED.ChainPilot.Twin.Space
end
