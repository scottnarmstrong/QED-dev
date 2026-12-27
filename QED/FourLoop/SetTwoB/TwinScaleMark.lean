/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleGauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Trace the current with unit coefficient back to the transverse tensor
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

def coupling (P : Params) := QED.ChainPilot.Mixed.norm 1 * Local.normal P * (1/I * Photon.alpha P)

def attach (k : CVec) (Z : Mat) :=
  ∑ l : Fin 2 → Id, transverse k (l 0) (l 1) • (gamma (l 1) * Z * gamma (l 0))

theorem attach_eq (k : CVec) (Z : Mat) :
    attach k Z = dotC k k • wrap Z - slashC k * Z * slashC k := by
  rw [attach,← index.sum_comp,Fintype.sum_prod_type]
  have h (i j : Id) : index (i,j) = ![i,j] := rfl
  simp only [h,Matrix.cons_val_zero,Matrix.cons_val_one,transverse,
    sub_smul,Finset.sum_sub_distrib]
  congr 1
  · simp only [Ports.diagonal,mul_ite,mul_zero,ite_smul,zero_smul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,wrap,Finset.smul_sum,smul_smul]
  · rw [slash_form,Finset.sum_mul,Finset.mul_sum]
    simp only [Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

def chain (P : Params) (p' p : Vec) (k : CVec) (μ : Id) :=
  S P.m (cv p'+k) * gamma μ * S P.m (cv p+k)

def value (P : Params) (T : ℝ) (p' p : Vec) (x : Vec) (μ : Id) :=
  let k := shifted P x
  (coupling P * radial P T k) • attach k (chain P p' p k μ)

theorem current_unit (hp : Regulated P) (T : ℝ) (p' p : Vec) (t : Ends) (x : E 1) :
    (Ports.current 1).unit P (probe P) p' p t x T =
      value P T p' p (x 0) t.2.2 t.1 t.2.1 := by
  have h (l) : (Ports.current 1).spectators P 0 (mainLine P 1 x) l = 1 := by
    simp [Plate.spectators]
  have hx : mainLine P 1 x 0 = shifted P (x 0) := rfl
  have hi : (Ports.current 1).j = 0 := rfl
  have ha : (Ports.current 1).a = 0 := rfl
  have hb : (Ports.current 1).b = 1 := rfl
  simp only [Plate.unit,Plate.first,spin_eq hp,hi,ha,hb,h,hx,value,chain,attach,
    Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Local.chain,singly,radial,coupling,mul_assoc]
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end
