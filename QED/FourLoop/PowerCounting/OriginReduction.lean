/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpReading
public import QED.FourLoop.PowerCounting.BendSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At zero momentum all counterterm tests reduce to 39 direct entries
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Origin
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.OrderNine.Campaign.Source.Reduction.Lines
open QED.GradedProof QED.GradedProof.GEx2

def block (P : Params) (D : Ct) (J : Finset ℕ) := photonBlock P D J 0 2 2

theorem zero_bound (hp : Regulated P) : -(lightRadius P)^2 < dot 0 0 := by
  simpa [dot_eq] using neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))

theorem old_zero (hp : Regulated P) (hd : OrderNine.lower P D) :
    Tendsto (fun ε => blend P D 2 (pi2 P) ε 0 2 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,v,w,_,_,a,b,c,ha,hb,hc,_⟩ := known hp hd
  let r := x P (flavors P) (cleared D 2)
  let photonTest := QED.OrderNine.Campaign.Source.Reduction.photon
  have he : B (blend P D 2 (pi2 P)) ((2*r-1)*a + ((2:ℕ)*r)*b + c) :=
    photonTest.add (photonTest.add (photonTest.scale _ ha) (photonTest.scale _ hb)) hc
  simpa using he 0 (by simp [dot_eq]) 2 2

theorem direct (hp : Regulated P) (hd : OrderNine.lower P D) :
    vacuum0 P (cleared D 2) 3 0 2 2 = block P D lightInputs := by
  have ht := vacuum_limit hp hd (k:=3) le_rfl (zero_bound hp) 2 2
  simp only [photon_eq] at ht
  change Tendsto (fun ε => pi3 P D ε 0 2 2) _ _ at ht
  rw [pi_eq hd] at ht
  have hh := photon_block hp hd (J:=lightInputs) (zero_bound hp) 2 2
  rw [photon39] at hh
  exact tendsto_nhds_unique ht (by simpa only [add_zero] using! hh.add (old_zero hp hd))

theorem extension (hp : Regulated P) (hd : OrderNine.lower P D) :
    (∃ E, through P E) ↔ block P D lightInputs = 0 := by
  rw [RealForm.extension hp hd,direct hp hd]

theorem matching (hp : Regulated P) (hd : OrderNine.lower P D) :
    PowerCounting.matching P D ↔ block P D lightInputs = 0 :=
  (fixed_iff hp hd).symm.trans (extension hp hd)

theorem valid (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : block P D lightInputs = 0) : through P (fixedCt P D) :=
  fixed_valid hp hd ((matching hp hd).mpr h)

end
end QED.PowerCounting.Origin
end
