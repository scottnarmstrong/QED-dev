/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalCurrent
public import QED.FourLoop.SetTwo.LocalKinetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contract both photon indices and keep all five denominators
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

def base (P : Params) := Photon.alpha P * (((P.Λ^2-P.mγ^2)^2:ℝ):ℂ)
def square (k : Vec) := (Minkowski.dot k k : ℂ)

theorem fold (P : Params) (T : ℝ) (he : 0 < ε) (k : Vec) (ν ρ : Id) :
    singly P ε (cv k) ν ρ * Drive.spectral P T 1 ε (cv k) =
      (1/I) * base P * square k * cloud P T ε k * transverse (cv k) ν ρ := by
  have hd : diff P ε (cv k) = photonScalar P.mγ P.Λ ε k := by rw [diff,denC_cv,denC_cv]; rfl
  have hh : ∏ j, (denom (phMs P j) ε k)⁻¹ = phDen P ε k := by
    simp only [phDen,propDenom_eq_denom,Fin.prod_univ_succ,Fin.prod_univ_zero,phMs,
      Matrix.cons_val_zero,Matrix.cons_val_succ]
    ring
  rw [singly,hd,cbPhotonScalar_sq P he,hh,Drive.spectral,one_mul,denC_cv,dotC_cv]
  unfold cloud square base
  rw [propDenom]
  ring

def test (C : Plate n 2 0) (P : Params) (D : Ct) (T : ℝ)
    (p' p : Vec) (ε : ℝ) (k : Vec) : Mat :=
  fun μ => Matrix.of fun a b =>
    Drive.dressed C P D (a,b,μ) T 1 p' p ε (cv ∘ (fun _ => k))

theorem identity (P : Params) (D : Ct) (T : ℝ) (p' p : Vec) (he : 0 < ε) (k : Vec)
    (C : Plate n 2 0) (c : ℂ) (A B : M4) (ha : C.a = 0) (hb : C.b = 1)
    (h : ∀ t l, spin P D t l C p' p ε k = normal P * c * chain t l A B) (μ : Fin 4) :
    test C P D T p' p ε k μ = (base P * c * square k * cloud P T ε k) •
      vertexChain P.e μ A B (transverse (cv k)) := by
  ext a b
  have hh (t : Ends) (l : Fin 2 → Id) :
      C.spin P D p' p t ε (cv ∘ (fun _ => k)) l = normal P * c * chain t l A B := h t l
  simp only [test,Matrix.of_apply,Drive.dressed,Plate.first,Plate.spectators,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul,hh,ha,hb]
  rw [mul_assoc,Finset.sum_mul,← (piFinTwoEquiv (fun _ => Id)).symm.sum_comp,
    Fintype.sum_prod_type,vertexChain]
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  change Mixed.norm 1 * ((normal P * c *
    (gamma ρ * A * gamma μ * B * gamma ν) a b * singly P ε (cv k) ν ρ) *
      Drive.spectral P T 1 ε (cv k)) = _
  rw [mul_assoc _ (singly ..),fold P T he]
  unfold Mixed.norm normal
  rw [Nat.mul_one]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
