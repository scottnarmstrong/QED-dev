/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctControl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two independent spectral photon masses on a marked host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open Metric
variable {v : ℝ × ℝ}

def allowed (P : Params) (T : ℝ × ℝ) := admits P T.1 ∧ admits P T.2

def masses (v : ℝ × ℝ) := (mass v.1,mass v.2)

theorem permit (hp : Regulated P) (hv : v.1 ∈ J ∧ v.2 ∈ J) : allowed P (masses v) :=
  ⟨spectral_mass hp hv.1,spectral_mass hp hv.2⟩

def twin (P : Params) (C : Plate n a 1) (T : ℝ × ℝ) (x : E 2) :=
  Ports.Uniform.fraction P C.j T.1 x * Ports.Uniform.fraction P (C.other 0).1 T.2 x

theorem factor_bound (hp : Regulated P) (C : Plate n a 1) {T : ℝ × ℝ} (ht : allowed P T) :
    Continuous (twin P C T) ∧ ∀ x, ‖twin P C T x‖ ≤ 49 := by
  obtain ⟨ca,na⟩ := Ports.Uniform.frac hp C.j ht.1
  obtain ⟨cb,nb⟩ := Ports.Uniform.frac hp (C.other 0).1 ht.2
  refine ⟨ca.mul cb,fun x => ?_⟩
  rw [twin,norm_mul]
  exact (mul_le_mul (na x) (nb x) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def hostValue (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (C : Plate n a 1) (T : ℝ × ℝ) :=
  zeta^2 * ∫ x, first C P D p' p t 0 (mainLine P 2 x) * twin P C T x

theorem host_cover (hp : Regulated P) {C : Plate n a 1} (hc : Drive.Sound C) (D : Ct) (t : Ends) :
    Ports.Uniform.Cover (allowed P) (fun u T =>
      hostValue P D (curveMomentum P.m u) (restMomentum P.m) t C T) := by
  have h := (control D t hc hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero];exact Unity.rest_band hp)
  have hi := Ports.Uniform.integrate (A:=allowed P) (ψ:=twin P C) h
    (fun _ ht => factor_bound hp C ht)
  exact hi.scalar (zeta^2)

theorem part_eq (P : Params) (q : ℂ) (hu : u ∈ J) :
    part P q u = (density P u : ℂ) * pole q (mass u) := by
  rw [part,pole_eq q hu,density,ofReal_div,ofReal_pow]
  have hn := ofReal_ne_zero.mpr hu.1.ne'
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
