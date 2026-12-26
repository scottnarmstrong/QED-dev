/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraWeighted
public import QED.ChainProof.SetECtLineAmp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Collapse both fixed-end spin families to an ordered matrix product
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}

abbrev Mat := Matrix Id Id ℂ

theorem last_sum (a : Id) (f : (Fin (n+1) → Id) → ℂ) :
    (∑ l, (if l (Fin.last n) = a then (1:ℂ) else 0) * f l) =
      ∑ l : Fin n → Id, f (Fin.snoc l a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Id)).sum_comp,Fintype.sum_prod_type]
  simp [Fin.snocEquiv]

theorem first_sum (a : Id) (f : (Fin (n+1) → Id) → ℂ) :
    (∑ l, (if l 0 = a then (1:ℂ) else 0) * f l) =
      ∑ l : Fin n → Id, f (Fin.cons a l) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Id)).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv]

theorem contract (G : Fin (n+1) → Mat) (E : Fin n → Mat) (a b : Id) :
    (∑ x : (Fin n → Id) × (Fin n → Id),
      (∏ i, G i ((Fin.snoc x.1 a : Fin (n+1) → Id) i)
        ((Fin.cons b x.2 : Fin (n+1) → Id) i)) *
      ∏ i, E i (x.2 i) (x.1 i)) = lineProd n G E a b := by
  rw [← sum_lineProd,Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum,last_sum,first_sum,Fin.snoc_castSucc,Fin.cons_succ]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
