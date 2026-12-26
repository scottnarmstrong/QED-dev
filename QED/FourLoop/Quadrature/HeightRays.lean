/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopePower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remove an unknown constant by testing all positive integer powers
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Filter Topology
namespace QFT.Slopes
noncomputable section

variable {ι : Type} {s : Finset ι} {b : ι → ℝ} {c : ι → ℂ} {K R B : ℝ}

def seq (s : Finset ι) (b : ι → ℝ) (c : ι → ℂ) (k : ℕ) :=
  ∑ i ∈ s, c i * (b i:ℂ)^k

theorem ray_leading (h : ∀ i ∈ s, 0 ≤ b i) (hr : 0 < R)
    (hm : ∀ i ∈ s, b i ≤ R) :
    Tendsto (fun k => seq s b c k / (R:ℂ)^k) atTop
      (𝓝 (∑ i ∈ s with b i = R, c i)) := by
  simp only [seq,Finset.sum_div,Finset.sum_filter]
  refine tendsto_finsetSum _ fun i hi => ?_
  by_cases hh : b i=R
  · have h₁ : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [hh,↓reduceIte,mul_div_cancel_right₀ _ (pow_ne_zero _ h₁)]
    exact tendsto_const_nhds
  have hthin := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (h i hi) hr.le)
    ((div_lt_one hr).mpr (lt_of_le_of_ne (hm i hi) hh))
  have ht := ((Complex.continuous_ofReal.tendsto _).comp hthin).const_mul (c i)
  simpa only [hh,↓reduceIte,Function.comp_def,Complex.ofReal_zero,mul_zero,
    Complex.ofReal_pow,Complex.ofReal_div,div_pow,mul_div_assoc] using ht

theorem ray_zero (h : ∀ i ∈ s, 0 ≤ b i) (hB : 0 ≤ B) (hr : B < R)
    (hm : ∀ i ∈ s, b i ≤ R) (hk : ∀ᶠ k : ℕ in atTop, ‖seq s b c k‖ ≤ K * B^k) :
    (∑ i ∈ s with b i = R, c i) = 0 := by
  have hp := hB.trans_lt hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hp.le)
    ((div_lt_one hp).mpr hr)).const_mul K
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (ray_leading h hp hm) (squeeze_zero_norm' ?_ ht)
  filter_upwards [hk] with k h
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem discard (h : (∑ i ∈ s with b i = R, c i) = 0) (k : ℕ) :
    seq (s.filter fun i => b i ≠ R) b c k = seq s b c k := by
  have hh : (∑ i ∈ s with b i = R, c i * (b i:ℂ)^k) = 0 := by
    calc
      _ = (∑ i ∈ s with b i = R, c i) * (R:ℂ)^k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = 0 := by rw [h,zero_mul]
  have hv := Finset.sum_filter_add_sum_filter_not s (fun i => b i = R)
    (fun i => c i * (b i:ℂ)^k)
  rw [hh,zero_add] at hv
  exact hv

theorem ray_height (h : ∀ i ∈ s, 0 ≤ b i) (hB : 0 ≤ B)
    (hk : ∀ᶠ k : ℕ in atTop, ‖seq s b c k‖ ≤ K * B^k) :
    ‖seq s b c 1‖ ≤ (∑ i ∈ s, ‖c i‖) * B := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · simp [e,seq]
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s b e
    rcases le_or_gt (b i) B with hl|hl
    · rw [seq,Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [pow_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (h j hj)]
      exact mul_le_mul_of_nonneg_left ((hm j hj).trans hl) (norm_nonneg _)
    have hzero := ray_zero h hB hl hm hk
    have hs : s.filter (fun j => b j ≠ b i) ⊂ s :=
      Finset.filter_ssubset.mpr ⟨i,hi,fun hn => hn rfl⟩
    rw [←discard hzero]
    refine (ih _ hs (fun j hj => h j (hs.1 hj)) ?_).trans
      (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg hs.1 (fun _ _ _ => norm_nonneg _)) hB)
    filter_upwards [hk] with k hv
    rwa [discard hzero]

end
end QFT.Slopes
end
