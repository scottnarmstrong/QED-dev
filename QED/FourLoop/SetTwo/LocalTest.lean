/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalFold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The real prescription computes the deformed Pauli entry
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

def project (C : Plate n 2 0) (P : Params) (D : Ct) (T : ℝ)
    (p' p : Vec) : Field := fun ε k =>
  pauliNum P.m p' p (test C P D T p' p ε k)

theorem tested {C : Plate n 2 0} (hp : Regulated P) (ht : Photon.admits P T)
    (hb : band P p' p) (hs : Drive.Sound C) (D : Ct) :
    Reaches (project C P D T p' p)
      (pauliNum P.m p' p (Unity.read C P D T p' p)) := by
  apply Reaches.trace
  intro μ a b
  have ht' := hs.limit D (a,b,μ) hp hb ht (show (0:ℝ) < 1 from zero_lt_one)
  have he : ∀ (x : E 1), (fun _ => x 0) = x := by
    intro x
    funext i
    rw [Subsingleton.elim i 0]
  have h (ε : ℝ) : (fun x : E 1 => test C P D T p' p ε (x 0) μ a b) =
      (fun x => Drive.dressed C P D (a,b,μ) T 1 p' p ε (cv ∘ x)) := by
    funext x
    dsimp only [test,Matrix.of_apply]
    rw [he x]
  refine ⟨?_,?_⟩
  · intro ε hε
    apply efInt_of_joint_one
    rw [h]
    exact (((hs.spectral D (a,b,μ) hp ht zero_lt_one).scale hb).real ε hε).1
  · simp_rw [← jointEnergyFirstIntegral_one,h]
    exact ht'

theorem test_value {C : Plate n 2 0} (hp : Regulated P) (ht : Photon.admits P T)
    (hb : band P p' p) (hs : Drive.Sound C) (h : Reaches (project C P D T p' p) z) :
    pauliNum P.m p' p (Unity.read C P D T p' p) = z :=
  tendsto_nhds_unique (tested hp ht hb hs D).limit h.limit

def paired (P : Params) (p' p k : Vec) (A B : M4) :=
  pauliNum P.m p' p (fun μ => vertexChain P.e μ A B (transverse (cv k)))

theorem current_eq (P : Params) (D : Ct) (T : ℝ) (p' p : Vec) (he : 0 < ε)
    (k : Vec) (i : Fin 3) :
    project (current i) P D T p' p ε k =
      (base P * d₁ P D * square k * cloud P T ε k) *
      paired P p' p k (step P ε (p'+k)) (step P ε (p+k)) := by
  have h := identity P D T p' p he k (current i) (d₁ P D)
    (step P ε (p'+k)) (step P ε (p+k)) rfl rfl
    (fun t l => inserted_current P D p' p t l ε k i)
  rw [project,funext h,pauliNum_smul]
  rfl

theorem kinetic_eq (P : Params) (D : Ct) (T : ℝ) (p' p : Vec) (he : 0 < ε)
    (k : Vec) (i : Fin 2) :
    project (kinetic i) P D T p' p ε k =
      (base P * square k * cloud P T ε k) *
      paired P p' p k (out P D ε i.rev (p'+k)) (inn P D ε i.rev (p+k)) := by
  have h := identity P D T p' p he k (kinetic i) 1
    (out P D ε i.rev (p'+k)) (inn P D ε i.rev (p+k)) rfl rfl
    (fun t l => inserted_mass P D p' p t l ε k i)
  rw [project,funext h,pauliNum_smul,mul_one]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
