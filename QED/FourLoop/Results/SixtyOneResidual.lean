/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.SixtyOneBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Keep the two moving real scalars in the remaining eight-job test
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
namespace QED.OrderNine.SixtyOne
noncomputable section
open Campaign Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {P : Params} {D : Ct} {A r : ℝ}
variable {f g : Params → ℝ} {Y Z : Amplitude}

local instance : AddCommMonoid Amplitude := by
  letI : AddCommMonoid Vertex := inferInstance
  letI : AddCommMonoid (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

def remaining := (Nineteen.remaining.erase .IIa).erase .IIb
def residual (s : Scheme) := ∑ j ∈ remaining, routed (lookup roster) s j

def signed (s : Scheme) := Single.contribution s + Solitary.contribution s
def scalar (P : Params) := Single.full P + Solitary.full P
def planned (s : Scheme) := Single.Sends s ∧ Solitary.Sends s ∧ Balance.Sends s

variable {s : Scheme}

theorem arranged : planned Single.scheme := Single.sends

theorem eight : remaining = {.Ic,.Id,.III,.IVa,.IVb,.IVc,.IVd,.V} := by decide +kernel

theorem size : remaining.card = 8 ∧
    (Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length +
      ((only roster .IIa).rows 9).length + ((only roster .IIb).rows 9).length = 61 ∧
    (kept 9).length - ((Seven.ia ++ Seven.ib).length + ((only roster .IIc).rows 9).length +
      ((only roster .IIa).rows 9).length + ((only roster .IIb).rows 9).length) = 830 := by
  rw [Nineteen.counts.2.2.1,Single.counts.1,Solitary.counts.1,live_length.1]
  decide +kernel

theorem split (s : Scheme) : Nineteen.residual s = signed s + residual s := by
  have ha : Job.IIa ∈ Nineteen.remaining := by decide +kernel
  have hb : Job.IIb ∈ Nineteen.remaining.erase .IIa := by decide +kernel
  rw [Nineteen.residual,← Finset.add_sum_erase _ _ ha,← Finset.add_sum_erase _ _ hb,← add_assoc]
  rfl

theorem evaluates (h : planned s) : Evaluates (signed s) scalar :=
  combine (Single.evaluates h.1) (Solitary.evaluates h.2.1)

theorem window (h : planned s) : Window A r ↔
    Moving (residual s) scalar (A - Nineteen.coefficient) r := by
  rw [Nineteen.window h.2.2,split,moving (evaluates h)]

theorem target (h : planned s) : Target A ↔
    Moving (residual s) scalar (A - Nineteen.coefficient) 0 :=
  window h

theorem account (s : Scheme) :
    total = Nineteen.amplitude s + (signed s + residual s) := by
  rw [Nineteen.account s, split]

theorem reduction :
    total = Nineteen.amplitude Single.scheme + (signed Single.scheme + residual Single.scheme) ∧
    Block (Nineteen.amplitude Single.scheme) Nineteen.coefficient ∧
    Evaluates (signed Single.scheme) scalar ∧
    (∀ A r, Window A r ↔ Moving (residual Single.scheme) scalar (A - Nineteen.coefficient) r) ∧
    (∀ A, Target A ↔ Moving (residual Single.scheme) scalar (A - Nineteen.coefficient) 0) :=
  ⟨account Single.scheme,Nineteen.closed arranged.2.2,
    evaluates arranged,fun _ _ => window arranged,fun _ => target arranged⟩
end
end QED.OrderNine.SixtyOne
end
