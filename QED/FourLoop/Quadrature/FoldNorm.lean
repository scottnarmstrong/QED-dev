/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.FoldWeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability and a finite norm bound for a once-dispersed squared insertion
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
open QFT.Corner
namespace QFT.Fold
noncomputable section

variable {f g : ℝ → ℝ} {A B q x t y : ℝ}
theorem sqrt_moment : Has μ (fun t => 1 / √(1-t)) 2 := by
  have hd : ∀ z ∈ J, HasDerivWithinAt (fun x : ℝ => 1-x^2) (-(2*z)) J z := by
    intro z _
    simpa using! ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)).hasDerivWithinAt (s:=J)
  have hi : InjOn (fun x : ℝ => 1-x^2) J := by
    intro x hx y hy h
    exact (pow_left_inj₀ hx.1.le hy.1.le (by decide : 2 ≠ 0)).mp
      (show x^2=y^2 by dsimp at h;linarith)
  have hs : (fun x : ℝ => 1-x^2) '' J = J := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : 2 ≠ 0)),
        sub_lt_self _ (pow_pos hx.1 _)⟩
    intro hz
    have hp := sub_pos.mpr hz.2
    exact ⟨√(1-z),⟨Real.sqrt_pos.mpr hp,by nlinarith [Real.sq_sqrt hp.le,hz.1]⟩,
      by dsimp; rw [Real.sq_sqrt hp.le,sub_sub_cancel]⟩
  have hv := reparam (f:=fun t => 1 / √(1-t)) (g:=fun _ => 2 * 1) hd hi hs (by
    intro z hz
    have hp := hz.1
    rw [abs_neg,abs_of_pos (by positivity : 0 < 2*z),sub_sub_cancel,Real.sqrt_sq hp.le]
    field_simp) (one_has.mul 2).1
  exact ⟨hv.1,hv.2.1.trans ((one_has.mul 2).2.trans (by norm_num))⟩

theorem total (h : Suitable f A) :
    Integrable (weight f) square ∧ (∫ u, |weight f u| ∂square) ≤ 128*A^2 := by
  have hg := (one_has.prod sqrt_moment).mul (64 * A^2)
  have he : ∀ᵐ u ∂square, ‖weight f u‖ ≤ 64*A^2*(1*(1 / √(1-u.2))) := by
    filter_upwards [both] with u hu
    rw [Real.norm_eq_abs]
    exact (weight_bound h hu.1 hu.2).trans_eq (by ring)
  have hi := hg.1.mono' (weight_meas h).aestronglyMeasurable he
  exact ⟨hi,(integral_mono_ae hi.abs hg.1 he).trans_eq (hg.2.trans (by ring))⟩

theorem bounded (h : Suitable f A) {k : ℝ → ℝ} (hm : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ x ∂μ, |k x| ≤ B) :
    Integrable (applyTo f k) square ∧ |fold f k| ≤ 128*A^2 * B := by
  have hu := total h
  have hb := (hu.1.abs.mul_const B)
  have he : ∀ᵐ u ∂square, ‖applyTo f k u‖ ≤ |weight f u| * B := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hk] with u hq
    rw [applyTo,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have ht : 0 ≤ B := by
    simpa [μ,J] using (show 0 ≤ ∫ _ : ℝ, B ∂μ from
      integral_nonneg_of_ae (hk.mono fun _ hu => (abs_nonneg _).trans hu))
  refine ⟨hb.mono' (hu.1.aestronglyMeasurable.mul hm.comp_fst) he,?_⟩
  rw [fold,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb he).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hu.2 ht

theorem convergence (h : Suitable f A) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ → ℝ} {k : ℝ → ℝ} (hg : ∀ᶠ i in l, AEStronglyMeasurable (g i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, |g i x| ≤ B)
    (hk : ∀ᵐ x ∂μ, Tendsto (fun i => g i x) l (𝓝 (k x))) :
    (∀ᶠ i in l, Integrable (applyTo f (g i)) square) ∧
    Tendsto (fun i => fold f (g i)) l (𝓝 (fold f k)) := by
  have hr := (hg.and hb).mono fun _ hi => (bounded h hi.1 hi.2).1
  refine ⟨hr,tendsto_integral_filter_of_dominated_convergence
    (fun u => |weight f u| * B) (hr.mono fun _ hi => hi.aestronglyMeasurable) ?_
    ((total h).1.abs.mul_const B) ?_⟩
  · filter_upwards [hb] with i hi
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hi] with u hu
    rw [applyTo,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hk] with u hu
  exact hu.const_mul _

end
end QFT.Fold
end
