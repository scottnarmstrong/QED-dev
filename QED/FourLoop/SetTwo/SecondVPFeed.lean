/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPStrip
public import QED.FourLoop.SetTwo.PanelFull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every external momentum in the 153 positions of II(a) is a single shifted photon
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}
open QED.PowerCounting.Detour
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {H : Host} {p' p : Vec}

def Fed (H : Host) : Prop :=
  ∀ i, H.feed i (.inr false) = 0 ∧ H.feed i (.inr true) = 0 ∧
    ∃ j : Fin H.s, ∀ l, H.feed i (.inl (H.mainLoop l)) = if l = j then 1 else 0

instance (H : Host) : Decidable (Fed H) := by
  unfold Fed
  infer_instance

theorem at_mark (P : Params) (p' p : Vec) (x : E H.s) (h : Fed H) (i : Fin H.r) :
    ∃ j : Fin H.s, mark P H p' p x i = turn (-delta P) (x j) := by
  obtain ⟨h1,h2,j,hj⟩ := h i
  refine ⟨j,?_⟩
  simp only [mark,line,onMain,h1,h2,hj,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_zero]
  rfl

theorem photon_strip (hp : Regulated P) (x : Vec) :
    ∃ (z : ℂ) (u : Space), z ∈ strip (threshold P) ∧ turn (-delta P) x = mk z u := by
  refine ⟨zeta * (x 0 : ℂ) + ((-delta P:ℝ):ℂ),Fin.tail x,in_strip ?_,rfl⟩
  have hh := threshold_pos hp
  rw [abs_neg,show delta P = threshold P / 8 from rfl,abs_of_pos (by positivity)]
  linarith

theorem checkIIa : ∀ n, ((hostsIIa n).all fun H => decide (Fed H)) = true
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 0 | 1 | 2 | 3 | _ + 10 => rfl
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end
