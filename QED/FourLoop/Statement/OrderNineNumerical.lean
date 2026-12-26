/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineRemainder
import Mathlib.Tactic.Linarith

/-!
# Worked numerical acceptance tests for a future remainder calculation

The centers and radii below are planning choices. The hypotheses are
substantial. Neither the limit of the remaining graphs nor an estimate
of their sum is asserted here.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Numerical.Level
open QED.Graded QED.ChainPilot QED.GradedProof.X2
namespace QED.OrderNine
noncomputable section
open KS QFT

variable {A B r : ℝ} {b out : Ball}

theorem Window.enlarge (h : Window A r) {R : ℝ} (hR : dist A B + r ≤ R) :
    Window B R := by
  intro P he hm η hη
  apply monotone (h P he hm η hη)
  intro z hz
  have ht := dist_triangle z (A:ℂ) (B:ℂ)
  rw [dist_cast,dist_eq_norm,dist_eq_norm] at ht
  linarith

theorem WithSources.produce (h : WithSources Mixed.others b.mid b.rad)
    (cost : (addBoth b).accepts out = true) : Window out.mid out.rad := by
  apply h.window.enlarge
  have hh := of_decide_eq_true cost
  change |b.mid + both.mid - out.mid| + (b.rad+both.rad) ≤ out.rad at hh
  have hg : |(b.mid:ℝ)+both.mid-out.mid| + (b.rad+both.rad) ≤ (out.rad:ℝ) := by exact_mod_cast hh
  rw [Real.dist_eq,show (b.mid:ℝ)+knownValue-out.mid =
    (b.mid+both.mid-out.mid)+(knownValue-both.mid) by ring]
  have hs := abs_add_le ((b.mid:ℝ)+both.mid-out.mid) (knownValue-both.mid)
  have hc := both_covers
  unfold Ball.Covers at hc
  linarith

/-- Convergence suffices separately. The centers of future enclosures
may be unrelated to this finite calculation. -/
def Refinable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℚ, WithSources Mixed.others a ε

theorem refinable_iff : Refinable ↔ ∃! A : ℝ, Target A := by
  constructor
  · intro h
    choose a ha using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
    obtain ⟨A,hA,_⟩ := from_sequence (a := fun n => (a n:ℝ)+knownValue)
      (fun n => (ha n).window) tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨A,hA,fun _ hB => unique hB hA⟩
  · rintro ⟨A,hA,_⟩ ε he
    obtain ⟨a,ha,hε⟩ := exists_rat_btwn (show A-knownValue < A-knownValue+ε by linarith)
    refine ⟨a,?_⟩
    have hh : Window ((a:ℝ)+knownValue) ε :=
      Window.enlarge hA (by rw [Real.dist_eq,add_zero,abs_le]; constructor <;> linarith)
    simpa only [add_sub_cancel_right] using window_iff_sources.mp hh

theorem WithSources.publish {width : ℚ} (h : WithSources Mixed.others b.mid b.rad)
    (ex : Refinable) (cost : (addBoth b).accepts out = true) (tight : 2*out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width :=
  from_single (refinable_iff.mp ex).exists (h.produce cost) tight

def coarse : Ball := ⟨-1.92845,0.000045⟩
def fine : Ball := ⟨-1.9284479,0.00000049⟩
def firstGoal : Ball := ⟨-1.91225,0.00005⟩
def nextGoal : Ball := ⟨-1.91224575,0.0000005⟩

theorem coarse_test : (addBoth coarse).accepts firstGoal = true := by decide +kernel
theorem fine_test : (addBoth fine).accepts nextGoal = true := by decide +kernel

theorem rejects_slack :
    (addBoth {fine with rad := 0.0000005}).accepts nextGoal = false := by decide +kernel

theorem first_pass (ex : Refinable) (h : WithSources Mixed.others (-1.92845) 0.000045) :
    Enclosed (-1.91230) (-1.91220) 0.0001 := by
  have hh : WithSources Mixed.others coarse.mid coarse.rad := by
    norm_num [coarse] at h ⊢
    exact h
  have he := hh.publish (width:=0.0001) ex coarse_test (by decide +kernel)
  rw [show firstGoal.mid - firstGoal.rad = -1.91230 by decide +kernel,
    show firstGoal.mid + firstGoal.rad = -1.91220 by decide +kernel] at he
  exact he

theorem second_pass (ex : Refinable) (h : WithSources Mixed.others (-1.9284479) 0.00000049) :
    Enclosed (-1.91224625) (-1.91224525) 0.000001 := by
  have hh : WithSources Mixed.others fine.mid fine.rad := by
    norm_num [fine] at h ⊢
    exact h
  have he := hh.publish (width:=0.000001) ex fine_test (by decide +kernel)
  rw [show nextGoal.mid - nextGoal.rad = -1.91224625 by decide +kernel,
    show nextGoal.mid + nextGoal.rad = -1.91224525 by decide +kernel] at he
  exact he

end
end QED.OrderNine
end
