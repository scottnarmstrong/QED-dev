/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.FoldNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonsingular change of variable on each fixed-ratio slice
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
open QFT.Corner
namespace QFT.Fold
noncomputable section

variable {f g : ℝ → ℝ} {A B q x t y : ℝ}
variable {k : ℝ → ℝ}

def incoming (f k : ℝ → ℝ) (t x : ℝ) := 32 * f x * (x/t*f (x/t)) * k x / (1-t^4)
def outgoing (f k : ℝ → ℝ) (t x : ℝ) :=
  32 * f x * (x*t^3*f (x*t)) * k x / (1-t^4)

theorem moving_part (h : Suitable f A) (hk : Measurable k) (hb : ∀ x ∈ J, |k x| ≤ B)
    (ht : t ∈ J) :
    Integrable (fun x => t * incoming f k t (x*t)) μ ∧ Integrable (outgoing f k t) μ := by
  have hm := h.measurable
  have hp := h.positive
  have hn := ht.1
  have hsin : Measurable (fun x => t * incoming f k t (x*t)) := by unfold incoming;fun_prop
  have hsout : Measurable (outgoing f k t) := by unfold outgoing;fun_prop
  have hu : Integrable (fun _ : ℝ => 32*A*(1*A)*B / |1-t^4|) μ := integrable_const _
  constructor
  · refine hu.mono' hsin.aestronglyMeasurable (inside.mono fun x hx => ?_)
    rw [Real.norm_eq_abs,incoming,mul_div_cancel_right₀ _ hn.ne',abs_mul,abs_of_pos hn]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans ?_
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hx.1,
      abs_of_pos (by norm_num : (0:ℝ) < 32)]
    have hh := prod_mem hx ht
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (h.bound _ hh.1) (by norm_num))
      (mul_le_mul hx.2.le (h.bound _ hx.1) (abs_nonneg _) one_pos.le)
      (mul_nonneg hx.1.le (abs_nonneg _)) (by positivity))
      (hb _ hh) (abs_nonneg _) (by positivity)
  refine hu.mono' hsout.aestronglyMeasurable (inside.mono fun x hx => ?_)
  have hh := prod_mem hx ht
  have hr : x*t^3 ≤ 1 :=
    (mul_le_of_le_one_right hx.1.le (pow_le_one₀ hn.le ht.2.le)).trans hx.2.le
  have hv := mul_pos hx.1 (pow_pos hn 3)
  rw [Real.norm_eq_abs,outgoing,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hv,
    abs_of_pos (by norm_num : (0:ℝ) < 32)]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.bound _ hx.1) (by norm_num))
    (mul_le_mul hr (h.bound _ hh.1) (abs_nonneg _) one_pos.le)
    (mul_nonneg hv.le (abs_nonneg _)) (by positivity))
    (hb _ hx) (abs_nonneg _) (by positivity)

theorem reindex (h : Suitable f A) (hk : Measurable k) (hb : ∀ x ∈ J, |k x| ≤ B)
    (ht : t ∈ J) :
    (∫ x, applyTo f k (x,t) ∂μ) =
      ∫ x, t * incoming f k t (x*t) - outgoing f k t x ∂μ := by
  have hp := ht.1
  have h₀ : ∀ x ∈ J, HasDerivWithinAt (fun u => u*t) t J x := by
    intro x _
    simpa using (hasDerivAt_id' x).mul_const t |>.hasDerivWithinAt (s:=J)
  have h₁ : InjOn (fun u => u*t) J := fun _ _ _ _ he => mul_right_cancel₀ hp.ne' he
  have h₂ : (fun u => u*t) '' J = Ioo 0 t := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mul_pos hv.1 hp,mul_lt_of_lt_one_left hp hv.2⟩
    · intro hu
      exact ⟨u/t,⟨div_pos hu.1 hp,(div_lt_one hp).mpr hu.2⟩,div_mul_cancel₀ _ hp.ne'⟩
  obtain ⟨hi,ho⟩ := moving_part h hk hb ht
  have he := (reparam (f:=incoming f k t) h₀ h₁ h₂
    (fun _ _ => by rw [abs_of_pos hp]) hi).gate measurableSet_Ioo (Ioo_subset_Ioo_right ht.2.le)
  have hg : (Ioo 0 t).indicator (incoming f k t) =ᵐ[μ] incoming f k t := by
    filter_upwards [inside] with x hx
    by_cases hl : x < t
    · exact indicator_of_mem (show x ∈ Ioo 0 t from ⟨hx.1,hl⟩) _
    rw [indicator_of_notMem (show x ∉ Ioo 0 t from fun hh => hl hh.2)]
    simp [incoming,h.vanish _ ((one_le_div hp).mpr (le_of_not_gt hl))]
  have hv : ∀ x, applyTo f k (x,t) = incoming f k t x - outgoing f k t x := by
    intro x
    dsimp only [applyTo,weight,flux,incoming,outgoing]
    rw [show x/t*t^2=x*t by field_simp,
      show x/t*t^4=x*t^3 by field_simp]
    ring
  simp_rw [hv]
  have him : Integrable (incoming f k t) μ := he.1.congr hg
  rw [integral_sub him ho,integral_sub hi ho,← integral_congr_ae hg]
  exact congrArg (· - _) he.2.1

end
end QFT.Fold
end
