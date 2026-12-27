/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recover the limiting bound and weighted measurability without extra hypotheses
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

theorem Control.bounded {F : Cut → Kernel} (h : Control F K) :
    ∃ C ≥ (0:ℝ), ∀ᵐ v ∂square, |K v| ≤ C := by
  obtain ⟨C,hc⟩ := h.bound
  obtain ⟨p,hp⟩ := exists_seq_tendsto photon
  have hb : ∀ n : ℕ, ∀ᵐ v ∂square, (∀ᵐ w ∂square, |F (p n) w| ≤ C) → |F (p n) v| ≤ C := by
    intro n
    by_cases hn : ∀ᵐ w ∂square, |F (p n) w| ≤ C
    · exact hn.mono fun _ x _ => x
    exact Eventually.of_forall fun _ ha => (hn ha).elim
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [h.converge,ae_all_iff.mpr hb] with v hv h
  refine (le_of_tendsto (hv.comp hp).abs ?_).trans (le_abs_self C)
  exact (hp.eventually hc).mono fun n hn => h _ hn

theorem measurable_limit {F : Cut → Kernel} (h : Control F K)
    (hI : ∀ᶠ p in photon, Integrable (test f f (F p)) square) :
    AEStronglyMeasurable (test f f K) square := by
  classical
  let U (p : Cut) := if Integrable (test f f (F p)) square then test f f (F p) else 0
  have hu (p : Cut) : AEStronglyMeasurable (U p) square := by
    unfold U
    split
    · exact Integrable.aestronglyMeasurable (by assumption)
    exact aestronglyMeasurable_zero
  refine aestronglyMeasurable_of_tendsto_ae photon hu ?_
  filter_upwards [h.converge] with v hv
  refine (hv.const_mul (f v.1 * f v.2)).congr' ?_
  filter_upwards [hI] with p hp
  unfold U
  rw [ite_eq_left hp]
  rfl

theorem unit_control (h : Pass K) : Control (stage OrderNine.unit) K :=
  h OrderNine.unit (by norm_num [OrderNine.unit]) (by norm_num [OrderNine.unit])
end
end QED.ChainPilot.Twin
end
