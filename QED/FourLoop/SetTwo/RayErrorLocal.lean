/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorCompact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Small compact Lipschitz constants in the product filter
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

abbrev photons : Filter (ℝ × ℝ) := 𝓝[>] 0 ×ˢ atTop

theorem range {δ R : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in photons, 0 < p.1 ∧ p.1 < δ ∧ R < p.2 := by
  have ht : Tendsto Prod.fst photons (𝓝[>] (0:ℝ)) := tendsto_fst
  have hs : Tendsto Prod.snd photons atTop := tendsto_snd
  exact (ht.eventually self_mem_nhdsWithin).and
    (((ht.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)).and
      (hs.eventually (eventually_gt_atTop R)))

theorem local_rate (L H : ℝ) :
    Tendsto (fun p : ℝ × ℝ => L*p.1^(1/4:ℝ) + H*(p.2⁻¹)^(1/2:ℝ)) photons (𝓝 0) := by
  have ht : Tendsto Prod.fst photons (𝓝 (0:ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun p : ℝ × ℝ => p.2⁻¹) photons (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_snd
  have hv := ((ht.rpow_const (p := 1/4) (Or.inr (by norm_num))).const_mul L).add
    ((hs.rpow_const (p := 1/2) (Or.inr (by norm_num))).const_mul H)
  simpa [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0), Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
    using hv

theorem small_on (w : Config P Φ rep m) {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε) :
    ∀ᶠ p in photons, ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
      ‖remainder Φ rep P.e p.1 p.2 x - remainder Φ rep P.e p.1 p.2 y‖ ≤ ε*|x-y| := by
  obtain ⟨L,H,_,_,h⟩ := compact w hS
  filter_upwards [range (R := 1) one_pos, (local_rate L H).eventually (gt_mem_nhds hε)]
    with p hp hr
  intro x hx y hy
  exact (h p.1 p.2 hp.1 hp.2.1.le hp.2.2.le x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hr) (abs_nonneg _))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
