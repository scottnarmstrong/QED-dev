/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraZero
public import QED.FourLoop.SetTwo.PanelFull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identify the inserted photon line in every reduced open tensor
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

def Fed (S : Outer r) : Prop :=
  ∀ i, ∃ j : Fin S.s, S.feed i = basis (.inl j)
instance (S : Outer r) : Decidable (Fed S) := by unfold Fed; infer_instance

theorem common : ∀ i, ∃ j : Fin (shapesIIc i).s,
    ∀ k, (shapesIIc i).feed k = basis (.inl j) := by decide +kernel

theorem fed_b : ∀ i, Fed (shapesIIb i) := by decide +kernel

theorem fed_c (i : Fin 17) : Fed (shapesIIc i) := by
  obtain ⟨j,hj⟩ := common i
  exact fun k => ⟨j,hj k⟩

theorem feed_eq (P : Params) (p' p : Vec) (x : E S.s) (i : Fin r)
    {j : Fin S.s} (h : S.feed i = basis (.inl j)) :
    mark P S.plain p' p x i = turn (-delta P) (x j) := by
  change applyRow p' p (mainLine P S.s x) (S.feed i) = _
  rw [h]
  simp only [applyRow,basis,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Sum.inl.injEq,
    reduceCtorEq,ite_false,ite_smul,one_smul,zero_smul,add_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rfl

theorem replace (hp : Physical P) (hd : QED.OrderNine.lower P D) (p' p : Vec) (t : Ends)
    (h : Fed S) :
    body P D p' p t S (low (oneLoop P D)) = body P D p' p t S (vp P) := by
  funext x
  refine Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨j,hj⟩ := h i
  rw [feed_eq P p' p x i hj]
  exact (routed hp hd _ _).1
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
