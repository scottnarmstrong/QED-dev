/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalTest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ward identities before combining the electron denominators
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

variable (P : Params) (p' p k : Vec) (A B C : M4) (c : ℂ)

theorem mul_out : paired P p' p k (c • A) B = c * paired P p' p k A B := by
  simp only [paired,vertexChain_smul_out,pauliNum_smul]
theorem mul_in : paired P p' p k A (c • B) = c * paired P p' p k A B := by
  simp only [paired,vertexChain_smul_in,pauliNum_smul]
theorem add_out :
    paired P p' p k (A+B) C = paired P p' p k A C + paired P p' p k B C := by
  simp only [paired,vertexChain_add_out,PauliZeroLimit.pauliNum_add]
theorem add_in :
    paired P p' p k A (B+C) = paired P p' p k A B + paired P p' p k A C := by
  simp only [paired,vertexChain_add_in,PauliZeroLimit.pauliNum_add]

def kk (k : Vec) (ν ρ : Fin 4) := (Minkowski.lower k ν:ℂ) * (Minkowski.lower k ρ:ℂ)

theorem cov_eq (ν : Id) : cov (cv k) ν = (Minkowski.lower k ν : ℂ) := by
  fin_cases ν <;> simp [cov,signAt,eta,cv,Minkowski.lower_eq,Minkowski.metric]

theorem split :
    paired P p' p k A B =
      square k * pauliNum P.m p' p (fun μ => vertexChain P.e μ A B gPhoton) -
      pauliNum P.m p' p (fun μ => vertexChain P.e μ A B (kk k)) := by
  have hh : transverse (cv k) =
      (fun ν ρ => square k * gPhoton ν ρ + (-1) * kk k ν ρ) := by
    funext ν ρ
    rw [transverse,dotC_cv,cov_eq,cov_eq,neg_one_mul,← sub_eq_add_neg]
    rfl
  simp only [paired,hh,vertexChain_add_photon,vertexChain_smul_photon,PauliZeroLimit.pauliNum_add,
    pauliNum_smul]
  rw [neg_one_mul,sub_eq_add_neg]

def whole := paired P p' p k (electronNumerator P.m (p'+k)) (electronNumerator P.m (p+k))

def gap (d : Fin 2) :=
  paired P p' p k (if d = 0 then electronNumerator P.m (p'+k) else 1)
    (if d = 0 then 1 else electronNumerator P.m (p+k))

def free (d : Fin 2) := ((Minkowski.dot (side d p' p+k) (side d p' p+k) + P.m^2:ℝ):ℂ)

theorem whole_eq (hp : Regulated P) (hs : Shell P p' p) :
    whole P p' p k = square k * pauliChain P.e P.m p' p k := by
  rw [whole,split]
  unfold kk
  rw [pauliNum_longitudinal P.e hp.hm.ne' hs.left hs.right hs.transfer,sub_zero]
  rfl

theorem gap_eq (hs : Shell P p' p) (d : Fin 2) :
    gap P p' p k d =
      square k * undChain P.e P.m d p' p k -
      chainC P.e * free P p' p k d.rev * spatial P.m d p' p k := by
  rw [gap,split]
  unfold kk
  refine congrArg (fun x : ℂ => square k * undChain P.e P.m d p' p k - x) ?_
  fin_cases d
  · exact pauliNum_longitudinal_in P.e hs.left p k
  · exact pauliNum_longitudinal_out P.e hs.right p' k
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
