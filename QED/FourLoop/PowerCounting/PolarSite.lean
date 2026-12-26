/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two allowed fermion sites and the photon contact
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof

theorem spin_site (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ) (k : Line C → Vec)
    (x : Index κ) (v : FermionVertex κ) (a : Port G → PhotonSlot κ) (p : Option (Port G))
    (hm : Match v a p) (hg : level g v.1 = 0) :
    site P (flavors P) D φ g 0 0 k v.1 (atVertex x v.1) =
      insertion P D (φ v) (x.2.2 ∘ a) (cv (psiMomentum₂ C 0 k v)) p (x.1 v) (x.2.1 v) := by
  simp only [site,hg,here,atVertex,flOf,v.2,↓reduceDIte]
  cases p with
  | none =>
    rw [read_fermionCt _ _ _ _ _ _ _ _ _ _ _ _ hm,insertion,kinetic_real]
    rfl
  | some p =>
    obtain ⟨hk,hv⟩ := hm
    have he : a p = ⟨v.1,⟨0,by rw [hk]; decide⟩⟩ := by
      refine QED.ChainProof.Enum.ps_ext hv ?_
      have hu : (a p).2.val < 1 := (a p).2.isLt.trans_eq (by rw [hv,hk];rfl)
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hu)
    rw [read_gauge _ _ _ _ _ _ _ _ _ _ _ _ hk,insertion,Function.comp_apply,he]
    rfl

namespace Valid
variable (h : Valid B w X g)
include h

theorem level_zero (i : Fin N) : level g i = 0 := by
  unfold level
  split
  · rfl
  exact h.grade _

theorem tree_site (P : Params) (D : Ct) (φ : Graded.Flavoring Fields κ) (x : Loops (t+1))
    (z : ℝ) (a : Index κ) (i : Fin d) :
    site P (flavors P) D φ g 0 0 (h.cutPlane x z) (X.z i) (atVertex a (X.z i)) =
      photonV P D (cv (Frame.axis (rotate (atWire x (B.transfer i))) z))
        (a.2.2 (X.a (B.tree i 0))) (a.2.2 (X.a (B.tree i 1))) := by
  have hh (j : Fin 2) : X.a (B.tree i j) =
      ⟨X.z i,⟨j.val,by rw [h.kind i]; exact j.isLt⟩⟩ :=
    QED.ChainProof.Enum.ps_ext (h.ct i j).1 (h.ct i j).2
  simp only [site,h.level_zero,here,atVertex]
  rw [read_photonCt _ _ _ _ _ _ _ _ _ _ _ _ (h.kind i),photonV_real,← h.transfer_input x z i,
    hh 0,hh 1]
  rfl

end Valid

end
end QED.PowerCounting.Polarization
end
