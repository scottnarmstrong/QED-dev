/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.FiftyFiveBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subtract the fifty-five physical diagrams and leave the full 836 together
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
namespace QED.OrderNine.FiftyFive
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {s : Scheme} {P : Params} {A r : ℝ}

local instance : AddCommMonoid Amplitude := by
  letI : AddCommMonoid Vertex := inferInstance
  letI : AddCommMonoid (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

def remaining := Nineteen.remaining.erase .IIa
def residual (s : Scheme) := ∑ j ∈ remaining, routed (lookup roster) s j

theorem nine : remaining = {.Ic,.Id,.IIb,.III,.IVa,.IVb,.IVc,.IVd,.V} := by decide +kernel

theorem size : remaining.card = 9 ∧
    (Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length +
      ((only roster .IIa).rows 9).length = 55 ∧
    (kept 9).length - ((Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length +
      ((only roster .IIa).rows 9).length) = 836 := by
  rw [Nineteen.counts.2.2.1,Single.counts.1,live_length.1]
  decide +kernel

theorem split (s : Scheme) : Nineteen.residual s = Single.contribution s + residual s := by
  have ha : Job.IIa ∈ Nineteen.remaining := by decide +kernel
  rw [Nineteen.residual,← Finset.add_sum_erase _ _ ha]
  rfl

theorem split_b (s : Scheme) : residual s = Solitary.contribution s + SixtyOne.residual s := by
  have hb : Job.IIb ∈ remaining := by decide +kernel
  rw [residual,← Finset.add_sum_erase _ _ hb]
  rfl

theorem account (s : Scheme) : total = amplitude s + residual s := by
  rw [Nineteen.account s,split,amplitude,add_assoc]

theorem window (hs : ready s) : Window A r ↔ Band (residual s) (A - coefficient) r := by
  rw [Nineteen.window hs.2,split]
  have h := Centered.physical hs.1
  constructor
  · intro hb
    have hk := hb.add h.neg
    rw [add_comm (Single.contribution s),add_neg_cancel_right,
      show A - Nineteen.coefficient + -QFT.Corner.result = A - coefficient by
        unfold coefficient
        ring] at hk
    exact hk
  intro hb
  have hk := hb.add h
  rw [add_comm (residual s),
    show A - coefficient + QFT.Corner.result = A - Nineteen.coefficient by
      unfold coefficient
      ring] at hk
  exact hk

theorem exact (hs : ready s) : Target A ↔ Block (residual s) (A - coefficient) := by
  rw [Target,window hs,Band.exact_iff]

theorem moving_b (hs : SixtyOne.planned s) : Window A r ↔
    SixtyOne.Moving (SixtyOne.residual s) Solitary.full (A - coefficient) r := by
  rw [window (s := s) ⟨hs.1,hs.2.2⟩,split_b, SixtyOne.moving (Solitary.evaluates hs.2.1)]

theorem fifty_five :
    total = amplitude Single.scheme + residual Single.scheme ∧
    Block (amplitude Single.scheme) coefficient ∧
    (-0.477732267266949 < coefficient ∧ coefficient < -0.477732267266946) ∧
    (∀ A r, Window A r ↔ Band (residual Single.scheme) (A - coefficient) r) ∧
    (∀ A, Target A ↔ Block (residual Single.scheme) (A - coefficient)) :=
  ⟨account _,closed arranged,interval,fun _ _ => window arranged,fun _ => exact arranged⟩
end
end QED.OrderNine.FiftyFive
end
