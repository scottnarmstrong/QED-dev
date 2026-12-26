/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalMerge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One doubled line and the Ward remainder in the five-pole basis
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

theorem prod_cloud (P : Params) (T ε : ℝ) (k : Vec) :
    ∏ i, (denom (poles P T i) ε k)⁻¹ = cloud P T ε k := by
  simp only [poles,specMs,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,cloud,phDen,propDenom_eq_denom]
  ring

variable (P : Params) (T : ℝ) (p' p k : Vec) (ε : ℝ) (N : Vec → ℂ) (j : ℕ) (d : Fin 2)

theorem solo_eq : solo P T p' p N j ε k =
    square k ^ j * N k * (F P p' p k ε d.rev * F P p' p k ε d) * cloud P T ε k := by
  simp only [solo,powInt,prodIntegrand,prod_cloud,F,invF,square,propDenom_eq_denom,mul_inv]
  fin_cases d <;> simp [side] <;> ring

theorem double_eq : double P T p' p N j d ε k =
    square k ^ j * N k * (F P p' p k ε d.rev * F P p' p k ε d * F P p' p k ε d) *
      cloud P T ε k := by
  simp only [double,dblPowInt,dblProdIntegrand,prod_cloud,F,invF,square,propDenom_eq_denom,mul_inv]
  fin_cases d <;> simp [side,dblMom] <;> ring

def ward (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) : Field :=
  fun ε k =>
    let ρ := F P p' p k ε d
    square k * cloud P T ε k * (free P p' p k d.rev * F P p' p k ε d.rev) *
      (ρ + a ε * (ρ*ρ)) * spatial P.m d p' p k

theorem ward_eq {ε : ℝ} (he : 0 < ε) :
    let q := side d p' p
    let L := spatial P.m d p' p
    ward P T p' p d ε k = trail P T p' p d ε k +
      a ε * solo P T q q L 1 ε k + a ε * solo P T p' p L 1 ε k +
      a ε * (a ε * double P T p' p L 1 d ε k) := by
  intro q L
  have h (u : Fin 2) : F P q q k ε u = F P p' p k ε d := by
    unfold F
    rw [show side u q q = q by simp [side]]
  rw [ward,cancel P p' p k he,solo_eq P T q q k ε L 1 d,solo_eq P T p' p k ε L 1 d,
    double_eq,h,h,trail,light]
  unfold L
  change square k * cloud P T ε k * (1 + a ε * F P p' p k ε d.rev) *
    (F P p' p k ε d + a ε * (F P p' p k ε d * F P p' p k ε d)) * spatial P.m d p' p k =
    square k * (F P p' p k ε d * cloud P T ε k) * spatial P.m d p' p k + _ + _ + _
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
