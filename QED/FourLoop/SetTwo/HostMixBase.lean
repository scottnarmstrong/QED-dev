/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameLimit
public import QED.FourLoop.SetTwo.ResolventSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common bound on all analytic readings of a bounded family
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

structure Family (P : Params) (B : ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  small : ∀ x, Test P B (F x)
  analytic : ∀ x, AnalyticOnNhd ℂ (F x) (zone P)
  varies : ∀ z ∈ zone P, Continuous (fun x => F x z)

theorem Family.fits (h : Family P B F) (x : ℝ) : Resolvent.Fits P (F x) :=
  ⟨⟨_,h.small x⟩,h.analytic x⟩

theorem Family.continuous (h : Family P B F) (hg : Resolvent.Rule P G) :
    Continuous (fun x => G (F x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_nhds_iff_seq_tendsto.mpr fun v hv => ?_
  exact hg.closed (Y:=fun i => F (v i)) ⟨h.small x,.of_forall fun _ => h.small _,
    fun z hz => ((h.varies z hz).tendsto x).comp hv⟩ (h.analytic x) fun _ => h.analytic _

theorem Family.bounded (h : Family P B F) (hg : Resolvent.Rule P G) :
    ∃ C : ℝ, ∀ x, |G (F x)| ≤ C := by
  by_contra! hh
  choose v hv using fun i : ℕ => hh (i + 1)
  let r (i : ℕ) := 1/((i:ℝ)+1)
  let Y (i : ℕ) (z : ℂ) := (r i:ℂ) * F (v i) z
  have hr (i : ℕ) : 0 < r i := by unfold r;positivity
  have hr' (i : ℕ) : r i ≤ 1 := div_le_self zero_le_one (by simp)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hB := (h.small 0).positive
  have hy : Converges P B atTop Y (fun _ => 0) := by
    refine ⟨(Test.constant P 0).weaken (by simpa using hB),.of_forall (fun i => ?_),fun z hz => ?_⟩
    · refine ((h.small (v i)).scale (r i)).weaken ?_
      rw [norm_real,Real.norm_eq_abs,abs_of_pos (hr i)]
      exact mul_le_of_le_one_left hB (hr' i)
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (g:=fun i => r i * (B * (1+‖z‖))) ?_ (by simpa using ht.mul_const (B*(1+‖z‖)))
      intro i
      dsimp only [Y]
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (hr i)]
      exact mul_le_mul_of_nonneg_left ((h.small _).bound z hz) (hr i).le
  have hw := hg.closed hy analyticOnNhd_const (fun i => ((h.fits _).scale (r i)).2)
  rw [hg.zero] at hw
  obtain ⟨i,hi⟩ := (hw.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))).exists
  change |G (fun z => (r i:ℂ)*F (v i) z)| < 1 at hi
  rw [hg.real (h.fits _) _,abs_mul,abs_of_pos (hr i)] at hi
  dsimp only [r] at hi
  rw [one_div,inv_mul_lt_iff₀ (by positivity),
    mul_one] at hi
  exact (hv i).not_ge hi.le
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
