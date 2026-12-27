/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.SetTwoBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A cutoff-independent subtotal of sixty-one diagrams and the untouched eight-job residual
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
namespace QED.OrderNine.SetTwo
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {s : Scheme} {P : Params} {A r : ℝ}

local instance : AddCommMonoid Amplitude := by
  letI : AddCommMonoid Vertex := inferInstance
  letI : AddCommMonoid (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

def part (s : Scheme) := FiftyFive.amplitude s + Solitary.contribution s
def subtotal := FiftyFive.coefficient + Twin.result

theorem grouped (s : Scheme) : part s = knownPart + amplitude s := by
  unfold part FiftyFive.amplitude Nineteen.amplitude amplitude
  simp only [add_assoc]

theorem grouped_value : subtotal = knownValue + coefficient := by
  unfold subtotal FiftyFive.coefficient Nineteen.coefficient coefficient
  ring

theorem physical (hs : SixtyOne.planned s) : Block (part s) subtotal := by
  rw [grouped,grouped_value]
  exact known_block.add (closed hs)

theorem vertex (hs : SixtyOne.planned s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    VertexValue (part s) P A ↔ A = subtotal := by
  rw [grouped,grouped_value]
  have h := (lower_iff he hm).mp ((known_lower he hm).plus (lower_all hs he hm))
  exact ⟨fun k => k.unique hm h,fun e => e.symm ▸ h⟩

theorem unique (hs : SixtyOne.planned s) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ∃! z : ℝ, VertexValue (part s) P z :=
  ⟨_,(vertex hs he hm).mpr rfl,fun _ hz => (vertex hs he hm).mp hz⟩

theorem account (s : Scheme) : total = part s + SixtyOne.residual s := by
  rw [FiftyFive.account s,FiftyFive.split_b,part,add_assoc]

theorem window (hs : SixtyOne.planned s) :
    Window A r ↔ Band (SixtyOne.residual s) (A - subtotal) r := by
  rw [FiftyFive.window (s := s) ⟨hs.1,hs.2.2⟩,FiftyFive.split_b]
  have h := Twin.block hs.2.1
  constructor
  · intro hb
    have hk := hb.add h.neg
    rw [add_comm (Solitary.contribution s),add_neg_cancel_right,
      show A - FiftyFive.coefficient + -Twin.result = A - subtotal by
        unfold subtotal
        ring] at hk
    exact hk
  intro hb
  have hk := hb.add h
  rw [add_comm (SixtyOne.residual s),
    show A - subtotal + Twin.result = A - FiftyFive.coefficient by
      unfold subtotal
      ring] at hk
  exact hk

theorem exact (hs : SixtyOne.planned s) :
    Target A ↔ Block (SixtyOne.residual s) (A - subtotal) := by
  rw [Target,window hs,Band.exact_iff]

theorem sixty_one :
    total = part Single.scheme + SixtyOne.residual Single.scheme ∧
    Block (amplitude Single.scheme) coefficient ∧
    Block (part Single.scheme) subtotal ∧
    (∀ A r, Window A r ↔ Band (SixtyOne.residual Single.scheme) (A - subtotal) r) ∧
    (∀ A, Target A ↔ Block (SixtyOne.residual Single.scheme) (A - subtotal)) :=
  ⟨account _,closed SixtyOne.arranged,physical SixtyOne.arranged,
    fun _ _ => window SixtyOne.arranged,fun _ => exact SixtyOne.arranged⟩
end
end QED.OrderNine.SetTwo
end
