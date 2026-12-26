/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four prescribed real readings suffice for the new counterterm level
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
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
open Matrix QED.ChainProof.SetANestedAt
variable {k : ℕ} {s a c b : ℝ}
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}

def restVec (m : ℝ) : Vec := ![m,0,0,0]

theorem rest_dot (m : ℝ) : dot (restVec m) (restVec m) = -m^2 := by
  simp [dot_eq,restVec]
  ring

theorem projector_norm (m : ℝ) :
    trace (massProj m (restVec m) * gamma 0 * massProj m (restVec m)) = 8*(m:ℂ)^2 := by
  have h : gamma 0 = slash (restVec (-1)) := by
    simp [slash,Fin.sum_univ_four,restVec,Minkowski.lower_eq]
  rw [h,massProj,trace_mass_sub_slash_mul_slash_mul_mass_sub_slash]
  simp [dot_eq,restVec]
  ring

def readCharge (m : ℝ) (F : Vec → Vertex) :=
  (trace (massProj m (restVec m) * F (restVec m) 0 * massProj m (restVec m)) / (8*(m:ℂ)^2)).re

theorem readCharge_eq (hm : 0 < m) {F : Vec → Vertex} (h : ChargeCheck m F c) :
    readCharge m F = c := by
  have hx := h (restVec m) (rest_dot _) hm 0
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold readCharge
  unfold sameSpin at hx
  rw [hx,Matrix.mul_smul,Matrix.smul_mul,trace_smul,projector_norm,smul_eq_mul,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hm')),ofReal_re]

structure Inputs0 where
  mass : ℝ
  slope : ℝ
  charge : ℝ
  photon : ℝ

def readings0 (P : Params) (D : Ct) : Inputs0 :=
  let E := cleared D 2
  let f := scalar P.m (self0 P E 3)
  ⟨(f (-P.m)).re, (deriv f (-P.m)).re, readCharge P.m (charge0 P E 3),
    (vacuum0 P E 3 ray 0 0).re⟩

def fixedCt (P : Params) (D : Ct) : Ct :=
  let z := readings0 P D
  canonical P D z.mass z.slope z.charge z.photon

theorem readings_eq (hp : Regulated P) (h : Identities P D s a c b) :
    readings0 P D = ⟨s,a,c,b⟩ := by
  obtain ⟨_,hs,ha⟩ := (mass_check hp).mp h.1
  have hc := readCharge_eq hp.hm ((charge_check hp.hm (F:=charge0 P (cleared D 2) 3)).mpr h.2.1)
  have hb := h.2.2 ray ray_sq 0 0
  simp only [readings0,hs,ha.deriv,hc,hb,ofReal_re]
  simp [ray]

def matching (P : Params) (D : Ct) : Prop :=
  let z := readings0 P D
  let E := cleared D 2
  MassCheck P.m (collar P) (self0 P E 3) z.mass z.slope ∧
    ChargeCheck P.m (charge0 P E 3) z.charge ∧ LightIdentity P E z.photon

theorem matching_iff (hp : Regulated P) :
    matching P D ↔ Identities P D (readings0 P D).mass (readings0 P D).slope
      (readings0 P D).charge (readings0 P D).photon :=
  and_congr (mass_check hp).symm (and_congr (charge_check hp.hm) Iff.rfl)

theorem fixed_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    (∃ E, through P E) ↔ matching P D := by
  rw [exists_iff hp hd,matching_iff hp]
  constructor
  · rintro ⟨s,a,c,b,h⟩
    rw [readings_eq hp h]
    exact h
  · exact fun h => ⟨_,_,_,_,h⟩

theorem fixed_valid (hp : Regulated P) (hd : OrderNine.lower P D) (h : matching P D) :
    through P (fixedCt P D) :=
  ((sources_iff hp hd).mpr ((matching_iff hp).mp h)).renorm hp hd

end
end QED.PowerCounting
end
