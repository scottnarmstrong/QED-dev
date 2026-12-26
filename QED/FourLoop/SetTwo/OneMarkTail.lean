/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkDecay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Joint domination of every translated photon tail
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

structure Envelope (R : ℝ → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  measurable : Measurable R
  decay : ∀ x, 0 ≤ x → ‖R x‖ ≤ A * (1+x^2)⁻¹

theorem Test.envelope (h : Test P B f) (hp : Regulated P) : Envelope (radial P f) (cap P B) :=
  ⟨cap_nn P h.positive,(h.continuous hp).measurable,fun _ => h.decay hp⟩

def major (A x : ℝ) := A * (1 + x^2)⁻¹

theorem major_int (A : ℝ) : Integrable (major A) := integrable_inv_one_add_sq.const_mul A

theorem Envelope.bound (h : Envelope R A) (hx : 0 ≤ x) : ‖R x‖ ≤ A := by
  refine (h.decay _ hx).trans (mul_le_of_le_one_right h.nonneg ?_)
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem Envelope.shift (h : Envelope R A) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    ‖R (a+x)‖ ≤ major A x := by
  refine (h.decay _ (add_nonneg ha hx)).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  exact inv_anti₀ (by positivity) (by nlinarith)

theorem Envelope.tail (h : Envelope R A) (ha : 0 ≤ a) :
    IntegrableOn (fun u => R (a+u)) (Ioi 0) := by
  refine Integrable.mono' (major_int A).integrableOn
    (h.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact h.shift ha (le_of_lt hx)

theorem Envelope.cost (h : Envelope R A) (ha : 0 ≤ a) :
    ‖photonTail R a‖ ≤ A * π := by
  have hn := h.nonneg
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), major A u := by
      apply norm_integral_le_of_norm_le (major_int A).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact h.shift ha (le_of_lt hu)
    _ ≤ ∫ u, major A u := setIntegral_le_integral (major_int A)
      (Eventually.of_forall fun u => by unfold major; positivity)
    _ = _ := by unfold major; rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem Envelope.measurable_tail (h : Envelope R A) : Measurable (photonTail R) := by
  have hf : StronglyMeasurable fun r : ℝ × ℝ => R (r.1 + r.2) :=
    (h.measurable.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
