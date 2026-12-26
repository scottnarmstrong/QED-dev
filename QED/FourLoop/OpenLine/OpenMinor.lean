/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenGradedSoft
public import QED.FourLoop.OpenLine.OpenDeterminant
public import QED.ChainProof.SetDWardParamSchur

/-!
# The mean-versus-transfer minor inequality at arbitrary loop count
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetDWard QED.Integration.LoopParam
open Matrix
namespace Shell
abbrev Fields (n L : ℕ) := Fin n ⊕ Fin L × Bool
abbrev Col (L : ℕ) := Fin L ⊕ Fin 1

variable (O : OpenData C L) (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)

def left : Col L → Fin (n+2) :=
  Sum.elim (fun j => (d j).1.1.castSucc) 0
def right : Col L → Fin (n+2) :=
  Sum.elim (fun j => (d j).head.1.castSucc) (fun _ => Fin.last (n+1))

def chooseRow : Fields n L → Intervals.Label (n+1) (Col L) :=
  Sum.elim (fun i => .inl (O.line i).1.1) (fun j => .inr (.inl j.1))

def weight (side : Fin n → Bool) : Fields n L → ℤ :=
  Sum.elim (fun i => if side i then 1 else -1) 0

def mean (n L : ℕ) : Fields n L → ℤ := Sum.elim (fun _ => 1) 0

def mat (O : OpenData C L) (Q : Params) (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)
    (f : Col L → Fields n L) (b : Fields n L → ℤ) : Matrix (Col L) (Col L) ℤ :=
  Matrix.of fun j => Sum.elim ((projLines O Q (row d) side).row (f j)) (fun _ => b (f j))

theorem agrees (Q : Params) (f : Col L → Fields n L) (ho : O.phot = d) (i c : Col L) :
    mat O Q d side f (mean n L) i c = Intervals.rows (left d) (right d) (chooseRow O (f i)) c := by
  simp only [mat,Matrix.of_apply]
  rcases f i with i|j <;> rcases c with c|c
  · simp [Intervals.rows,left,right,chooseRow,projLines,row,tube]
  · simp [Intervals.rows,left,right,chooseRow,mean,tube]
  · simp [Intervals.rows,chooseRow,projLines,ho,photon_row]
    by_cases e : c = j.1
    · simp [e]
    · simp [e,Ne.symm e]
  · simp [Intervals.rows,chooseRow,mean]

theorem minor (h : Standard C) (Q : Params) (ho : O.phot = d) (f : Col L → Fields n L) :
    (mat O Q d side f (mean n L)).det ^ 2 ≤ (mat O Q d side f (weight side)).det ^ 2 := by
  have he (c : Col L) : left d c ≤ right d c := by
    rcases c with j|j
    · simpa [left,right] using (h.ordered (d j)).le
    · exact Fin.zero_le _
  apply Intervals.parity (left d) (right d) he _ _ _ (agrees O d side Q f ho)
  intro i c
  rcases c with j|j
  · rfl
  · simp only [mat,Matrix.of_apply,Sum.elim_inr]
    rcases f i with l|p
    · simp only [weight,mean,Sum.elim_inl]
      split_ifs <;> rfl
    · rfl

end Shell

end
end QED.OpenCatalogue.Routing
end
