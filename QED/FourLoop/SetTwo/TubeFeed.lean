/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeDevice
public import QED.FourLoop.SetTwo.CoilAll
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Main photon energies lie in the polarization strip
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.PowerCounting.Detour QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {H : Host} {p' p : Vec}

def First (H : Host) : Prop :=
  ∀ i, (H.A i = .bubble ∨ ∃ j, H.A i = .tree 0 j) ∧
    H.feed i (.inr false) = 0 ∧ H.feed i (.inr true) = 0 ∧
    ∃ j : Fin H.s, ∀ l, H.feed i (.inl (H.mainLoop l)) = if l = j then 1 else 0

instance (H : Host) : Decidable (First H) := by
  unfold First
  infer_instance

theorem at_mark (P : Params) (p' p : Vec) (x : E H.s)
    (h : First H) (i : Fin H.r) :
    ∃ j : Fin H.s, mark P H p' p x i = turn (-delta P) (x j) := by
  obtain ⟨_,h1,h2,j,hj⟩ := h i
  refine ⟨j,?_⟩
  simp only [mark,line,onMain,h1,h2,hj,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_zero]
  rfl

theorem photon (hp : Regulated P) (x : Vec) :
    ∃ (z : ℂ) (y : Space), z ∈ strip P.m ∧ turn (-delta P) x = -mk z y := by
  obtain ⟨hd,hm,_⟩ := width hp
  refine ⟨zeta * ((- x 0 : ℝ) : ℂ) + delta P,-Fin.tail x,in_strip ?_,?_⟩
  · rw [abs_of_pos hd]
    linarith
  · rw [turn,mk_neg,neg_neg,ofReal_neg,ofReal_neg]
    congr 1
    ring

theorem many (h : First H) (hp : Regulated P) (D : Ct) (p' p : Vec) :
    Many P D H p' p (oneLoop P D) := by
  intro x i
  rcases (h i).1 with ha | ⟨j,ha⟩
  · obtain ⟨l,hl⟩ := at_mark P p' p x h i
    obtain ⟨z,y,hz,he⟩ := photon hp (x l)
    rw [ha,hl,he]
    exact bubble hp D y hz
  · rw [ha]
    exact tree P D _ 0 j
end
end QED.ChainPilot.Marked.Coil.Tube
end
