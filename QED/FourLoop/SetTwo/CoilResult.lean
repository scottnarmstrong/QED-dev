/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilFamily
public import QED.FourLoop.SetTwo.MarkedAll
public import QED.FourLoop.SetTwo.CoilCheck4
public import QED.FourLoop.SetTwo.CoilCheck5
public import QED.FourLoop.SetTwo.CoilCheck6
public import QED.FourLoop.SetTwo.CoilCheck7
public import QED.FourLoop.SetTwo.CoilCheck8
public import QED.FourLoop.SetTwo.CoilCheck9
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All three Set II families at zero prescription on the specified contours
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

open OrderNine.Campaign OrderNine.Campaign.Ledger

theorem tidyIIc : ∀ n, ((hostsIIc n).all fun H => decide (Tidy H)) = true
  | 4 => bandIIc_4
  | 5 => bandIIc_5
  | 6 => bandIIc_6
  | 7 => bandIIc_7
  | 8 => bandIIc_8
  | 9 => bandIIc_9
  | 0 | 1 | 2 | 3 | _ + 10 => rfl

theorem tidyIIa : ∀ n, ((hostsIIa n).all fun H => decide (Tidy H)) = true
  | 4 => bandIIa_4
  | 5 => bandIIa_5
  | 6 => bandIIa_6
  | 7 => bandIIa_7
  | 8 => bandIIa_8
  | 9 => bandIIa_9
  | 0 | 1 | 2 | 3 | _ + 10 => rfl

theorem tidyIIb : ∀ n, ((hostsIIb n).all fun H => decide (Tidy H)) = true
  | 4 => bandIIb_4
  | 5 => bandIIb_5
  | 6 => bandIIb_6
  | 7 => bandIIb_7
  | 8 => bandIIb_8
  | 9 => bandIIb_9
  | 0 | 1 | 2 | 3 | _ + 10 => rfl

/-- An open neighborhood of the rest energies, independent of the spatial
components. The same width works for all three selections. -/
theorem setII (hp : Regulated P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Done .IIc roster hostsIIc P D p' p ∧
    Done .IIa roster hostsIIa P D p' p ∧
    Done .IIb roster hostsIIb P D p' p :=
  ⟨all routedIIc integralIIc tidyIIc hp hd hb,all routedIIa integralIIa tidyIIa hp hd hb,
    all routedIIb integralIIb tidyIIb hp hd hb⟩

theorem around_rest (hp : Regulated P) (hd : OrderNine.lower P D)
    (r : Vec) (hr : r 0 = P.m) :
    ∀ᶠ y : Vec × Vec in 𝓝 (r,r),
      Done .IIc roster hostsIIc P D y.1 y.2 ∧
      Done .IIa roster hostsIIa P D y.1 y.2 ∧
      Done .IIb roster hostsIIb P D y.1 y.2 := by
  have hl : ∀ᶠ y : Vec × Vec in 𝓝 (r,r), band P y.1 y.2 := by
    have h0 : |r 0-P.m| < delta P/2 := by simpa [hr] using half_pos (width hp).1
    have h₁ : Continuous (fun y : Vec × Vec => |y.2 0-P.m|) := by fun_prop
    have h₂ : Continuous (fun y : Vec × Vec => |y.1 0-P.m|) := by fun_prop
    exact ((h₁.tendsto (r,r)).eventually (gt_mem_nhds h0)).and
      ((h₂.tendsto (r,r)).eventually (gt_mem_nhds h0))
  exact hl.mono fun _ h => setII hp hd h
end
end QED.ChainPilot.Marked.Coil
end
