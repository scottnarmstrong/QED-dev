/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separate the common wave-function term from the mass shift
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

def b (P : Params) (D : Ct) : ℂ := ((dm P D * P.m:ℝ):ℂ) - (d₂ P D:ℂ)*P.m
def w (P : Params) (D : Ct) := -(d₂ P D:ℂ)
def a (ε : ℝ) := (ε:ℂ)*I
def invF (P : Params) (ε : ℝ) (q : Vec) := (propDenom P.m ε q)⁻¹

def F (P : Params) (p' p k : Vec) (ε : ℝ) (d : Fin 2) := invF P ε (side d p' p + k)

theorem cancel (P : Params) (p' p k : Vec) (he : 0 < ε) (d : Fin 2) :
    free P p' p k d * F P p' p k ε d = 1 + a ε * F P p' p k ε d := by
  have h : free P p' p k d = propDenom P.m ε (side d p' p+k) + a ε := by
    rw [free,propDenom,a,sub_add_cancel]
  rw [h,F,invF,add_mul,mul_inv_cancel₀ (propDenom_ne_zero he.ne' _)]

theorem step_eq (P : Params) (ε : ℝ) (q : Vec) :
    step P ε q = invF P ε q • electronNumerator P.m q := rfl

def shift (P : Params) (D : Ct) (q : Vec) : M4 :=
  w P D • electronNumerator P.m q + b P D • (1 : M4)

theorem shift_eq (P : Params) (D : Ct) (q : Vec) :
    -mergeY P.m (d₂ P D) (dm P D) q = shift P D q := by
  rw [mergeY,shift,w,b,neg_add,neg_smul,← neg_smul (r:= (_ - _ : ℂ)),neg_sub]

theorem ins_eq (P : Params) (D : Ct) (he : 0 < ε) (q : Vec) :
    ins P D ε q = invF P ε q • shift P D q +
      (invF P ε q * invF P ε q) • (-(2 * (P.m:ℂ) * b P D) • electronNumerator P.m q) +
      (a ε * (invF P ε q * invF P ε q)) • shift P D q := by
  rw [ins,electronInsertion_merge _ _ _ _ he.ne',shift_eq,neg_smul]
  rfl

def placeAt (P : Params) (p' p k : Vec) (d : Fin 2) (X : M4) :=
  if d = 0 then paired P p' p k (electronNumerator P.m (p'+k)) X
  else paired P p' p k X (electronNumerator P.m (p+k))

theorem place_smul (P : Params) (p' p k : Vec) (d : Fin 2) (c : ℂ) (X : M4) :
    placeAt P p' p k d (c • X) = c * placeAt P p' p k d X := by
  unfold placeAt
  split
  · exact mul_in ..
  · exact mul_out ..

theorem place_add (P : Params) (p' p k : Vec) (d : Fin 2) (X Y : M4) :
    placeAt P p' p k d (X + Y) = placeAt P p' p k d X + placeAt P p' p k d Y := by
  unfold placeAt
  split
  · exact add_in ..
  · exact add_out ..

theorem place_whole (P : Params) (p' p k : Vec) (d : Fin 2) :
    placeAt P p' p k d (electronNumerator P.m (side d p' p+k)) = whole P p' p k := by
  fin_cases d <;> rfl

theorem place_gap (P : Params) (p' p k : Vec) (d : Fin 2) :
    placeAt P p' p k d 1 = gap P p' p k d := by
  fin_cases d <;> rfl

theorem insert_eq (P : Params) (D : Ct) (p' p k : Vec) (ε : ℝ) (d : Fin 2) :
    paired P p' p k (out P D ε d (p'+k)) (inn P D ε d (p+k)) =
      F P p' p k ε d.rev * placeAt P p' p k d (ins P D ε (side d p' p+k)) := by
  fin_cases d
  · exact mul_out ..
  · exact mul_in ..
def merged (P : Params) (D : Ct) (p' p k : Vec) (d : Fin 2) :=
  w P D * whole P p' p k + b P D * gap P p' p k d

theorem merge_at (P : Params) (D : Ct) (p' p k : Vec) (he : 0 < ε) (d : Fin 2) :
    paired P p' p k (out P D ε d (p'+k)) (inn P D ε d (p+k)) =
    let ρ := F P p' p k ε d
    F P p' p k ε d.rev * (ρ * merged P D p' p k d +
      ρ * ρ * (-(2 * (P.m:ℂ) * b P D) * whole P p' p k) +
      a ε * (ρ * ρ) * merged P D p' p k d) := by
  rw [insert_eq,ins_eq P D he]
  simp only [shift,place_add,place_smul,place_whole,place_gap]
  rfl

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
