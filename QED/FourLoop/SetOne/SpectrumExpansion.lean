/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumAtom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite expansion with controlled polynomial degree and no residual prescription
-/

@[expose] public section
open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.ChainPilot.Spectral QED.OrderNine
namespace QED.ChainPilot.Dispersion.Continuation
noncomputable section
variable {P : Params} {D : Ct} {m M x ε s : ℝ} {z : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
open QFT.Fold.Extension (height)
open QED.TwoLoop.VPHalfAtAssembly
variable (d : Density m μ) (r : ℕ)
variable {n : ℕ} {F : Scalar} {f : ℂ → ℂ}

inductive Expansion (m : ℝ) (n : ℕ) : (ℂ → ℂ) → Prop
  | line {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      (d : Density m μ) (r : ℕ) {j : ℕ} (hj : j ≤ n) :
      Expansion m n (fun z => z^j * atom d r z)
  | add {f g : ℂ → ℂ} : Expansion m n f → Expansion m n g → Expansion m n (fun z => f z + g z)
  | scale {f : ℂ → ℂ} (c : ℂ) : Expansion m n f → Expansion m n (fun z => c * f z)

def Extends (m : ℝ) (F : Scalar) (f : ℂ → ℂ) :=
  ∀ s : ℝ, -(m^2) < s → Tendsto (fun ε => F ε s) (𝓝[>] 0) (𝓝 (f s))

theorem extend (hm : 0 < m) (h : Series m n F) :
    ∃ f, Expansion m n f ∧ Extends m F f := by
  induction h with
  | atom d r hj =>
    exact ⟨_,.line d r hj,fun _ hs => (approach d r hm hs).const_mul _⟩
  | add _ _ i j =>
    obtain ⟨f,hf,hi⟩ := i
    obtain ⟨g,hg,hj⟩ := j
    exact ⟨_,hf.add hg,fun s hs => (hi s hs).add (hj s hs)⟩
  | scale hc _ i =>
    obtain ⟨f,hf,hi⟩ := i
    exact ⟨_,.scale _ hf,fun s hs => hc.mul (hi s hs)⟩
  | congr _ h i =>
    obtain ⟨f,hf,hi⟩ := i
    exact ⟨f,hf,fun s hs => (hi s hs).congr'
      (ev_pos_le_one.mono fun ε ht => h.1 ε ht.1 ht.2 s)⟩

theorem Expansion.holomorphic (h : Expansion m n f) (hm : 0 < m) :
    AnalyticOnNhd ℂ f (region m) := by
  induction h with
  | line d r hj =>
    exact fun z hz => (analyticAt_id.pow _).mul (analytic d r hm z hz)
  | add _ _ i j => exact fun z hz => (i z hz).add (j z hz)
  | scale c _ i => exact fun z hz => analyticAt_const.mul (i z hz)

theorem Expansion.growth (h : Expansion m n f) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ region m, ‖f z‖ ≤ C * (1+‖z‖)^n := by
  induction h with
  | @line Ω _ μ _ d r j hj =>
    obtain ⟨C,hC,hb⟩ := atom_bound d r hm
    refine ⟨C,hC,fun z hz => ?_⟩
    rw [norm_mul,norm_pow,mul_comm]
    refine mul_le_mul (hb z hz) ?_ (by positivity) hC
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)
  | add _ _ i j =>
    obtain ⟨a,ha,hf⟩ := i
    obtain ⟨b,hb,hg⟩ := j
    refine ⟨a+b,add_nonneg ha hb,fun z hz => ?_⟩
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hf z hz) (hg z hz))
  | scale c _ i =>
    obtain ⟨a,ha,hf⟩ := i
    refine ⟨‖c‖*a,by positivity,fun z hz => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf z hz) (norm_nonneg _)
end
end QED.ChainPilot.Dispersion.Continuation
end
