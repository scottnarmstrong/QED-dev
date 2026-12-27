/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinDifferenceLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eliminating the heavy derivative limit by varying the upper test mass
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Difference
noncomputable section
open Ward.Host
open Probe (right bend contract)
variable {a b x y A B U M T K : ℝ} {H : ℝ → ℝ} {P : Params}

theorem shift (H : ℝ → ℝ) (B y : ℝ) :
    y * (B * right H B) = (H ((1+y)*B) - H B) +
      y^2 * (B^2 * bend H B ((1+y)*B)) := by
  rw [← recover H B,show y^2 * (B^2 * bend H B ((1+y)*B)) =
      ((1+y)*B-B)*(((1+y)*B-B)*bend H B ((1+y)*B)) by ring,
    recover_bend]
  ring

theorem drift (d : Range A B) (h : Control A B M H) (hy : y ∈ Ioc (0:ℝ) 1) :
    |B * right H B| ≤ |H ((1+y)*B) - H B|/y + y*M := by
  have he : (1+y)*B ∈ Icc (B/2) (2*B) := by
    have := d.upper
    constructor <;> nlinarith [hy.1,hy.2]
  apply le_of_mul_le_mul_left _ hy.1
  rw [← abs_of_pos hy.1,← abs_mul,abs_of_pos hy.1,shift,mul_add,mul_div_cancel₀ _ hy.1.ne']
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (h.near _ he) (sq_nonneg _)

variable {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {F : ι → ℝ → ℝ}

theorem endpoint (h : ∀ᶠ i in l, Range (α i) (β i) ∧ Control (α i) (β i) M (F i))
    (hv : ∀ c ∈ Icc (1:ℝ) 2, Tendsto (fun i => F i (c*β i) - F i U) l (𝓝 K)) :
    Tendsto (fun i => β i * right (F i) (β i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let y := min 1 (ε/2/(|M|+1))
  have hy : y ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (by positivity),min_le_left _ _⟩
  have hm : y*M ≤ ε/2 := calc
    _ ≤ y*(|M|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) hy.1.le
    _ ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h₀ : Tendsto (fun i => F i (β i) - F i U) l (𝓝 K) := by
    simpa only [one_mul] using hv 1 ⟨le_rfl,by norm_num⟩
  have h₁ := ((hv (1+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩).sub h₀).abs.div_const y
  simp only [sub_self,sub_sub_sub_cancel_right,abs_zero,zero_div] at h₁
  filter_upwards [h,h₁.eventually (gt_mem_nhds (half_pos he))] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  exact (drift hi.1 hi.2 hy).trans_lt (by linarith)
end
end QED.ChainPilot.Twin.Difference
end
