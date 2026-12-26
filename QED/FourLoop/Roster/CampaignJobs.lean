/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCodes

/-! # Family names for order-nine graph assignments -/

@[expose] public section
open QED.WickModel
namespace QED.OrderNine.Campaign

/-- Kinds of residual work. Unclassified rows stay in the sum. -/
inductive Job
  | Ic | Id | IIa | IIb | IIc | III | IVa | IVb | IVc | IVd | V | unassigned
  deriving DecidableEq, Repr

instance : Fintype Job :=
  ⟨⟨([.Ic,.Id,.IIa,.IIb,.IIc,.III,.IVa,.IVb,.IVc,.IVd,.V,.unassigned] : List Job),by decide⟩,
    by intro j; cases j <;> decide⟩

abbrev Classifier (ι : Type) := ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
  Contraction 1 1 κ → Graded.Grading κ → ι

end QED.OrderNine.Campaign
end
