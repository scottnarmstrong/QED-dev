/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityRoute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eliminate the probe index and check both ends of both photon lines
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCMainB QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.Integration.TwoLoop (lineDenom lineMomentum castLoopMatrix class5LoopMatrix pvLines)
open QED.ChainPilot.Mixed (realize)
variable {i : Fin 12} {T : ℝ}

def paint (i : Fin 12) (μ : Id) (l : Fin 4 → Id) (j : Fin 5) :=
  (label i j).elim μ l

theorem labels : ∀ i, label i (hole i) = none ∧
    ∀ j, label i ((hole i).succAbove j) = some j := by decide +kernel

theorem locations : ∀ i,
    ctEndA i 0 = (hole i).succAbove (bare i).b ∧
    ctEndB i 0 = (hole i).succAbove (bare i).a ∧
    (skR i).rev = (hole i).succAbove ((bare i).other 0).2.2 ∧
    (skT i).rev = (hole i).succAbove ((bare i).other 0).2.1 := by decide +kernel

theorem paint_at (i : Fin 12) (μ : Id) (l : Fin 4 → Id) (j : Fin 4) :
    paint i μ l ((hole i).succAbove j) = l j := by
  rw [paint,(labels i).2]
  rfl

theorem probe (i : Fin 12) (μ : Id) (f : (Fin 5 → Id) → ℂ) :
    (∑ l, kron μ (l (Fin.rev (skE i))) * f l) = ∑ l : Fin 4 → Id, f (paint i μ l) := by
  let e := Fin.insertNthEquiv (fun _ : Fin 5 => Id) (hole i)
  have he (x : Id) (l : Fin 4 → Id) : e (x,l) = paint i x l := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change (x,l) = (paint i x l (hole i),fun j => paint i x l ((hole i).succAbove j))
    simp only [paint,(labels i).1,(labels i).2]
    rfl
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have hx (x : Id) (l : Fin 4 → Id) : e (x,l) (skE i).rev = x :=
    Fin.insertNth_apply_same (α:=fun _ : Fin 5 => Id) _ _ _
  simp only [hx,kron,ite_mul,one_mul,zero_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,he]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
