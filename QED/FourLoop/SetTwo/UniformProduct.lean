/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A multiplier bounded uniformly through the two apparent poles
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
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
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
variable {T : ℝ} {L : ℕ}
open Metric

def fraction (P : Params) (j : Fin L) (T : ℝ) (x : E L) :=
  Photon.pole (Photon.scale P (mainLine P L x j)) T

def factor (P : Params) (j : Fin L) (T : ℝ) (x : E L) :=
  (fraction P j (Photon.small P) x - fraction P j (Photon.large P) x) *
    fraction P j T x

theorem frac (hp : Regulated P) (j : Fin L) (ht : Photon.admits P T) :
    Continuous (fraction P j T) ∧ ∀ x, ‖fraction P j T x‖ ≤ 7 := by
  have hc : Continuous (fun x : E L => Photon.scale P (mainLine P L x j)) :=
    (differentiable_dotC.continuous.comp ((Tube.turn_cont _).comp (continuous_apply j))).div_const _
  have he (x : E L) := Photon.no_pole (ht.pos hp) (Photon.clearance hp ht (x j))
  exact ⟨hc.div (hc.add continuous_const) (fun x => (he x).1),fun x => (he x).2⟩

theorem factor_bound (hp : Regulated P) (j : Fin L) (ht : Photon.admits P T) :
    Continuous (factor P j T) ∧ ∀ x, ‖factor P j T x‖ ≤ 98 := by
  obtain ⟨ha,hb⟩ := Photon.fixed hp
  obtain ⟨ca,na⟩ := frac hp j ha
  obtain ⟨cb,nb⟩ := frac hp j hb
  obtain ⟨ct,nt⟩ := frac hp j ht
  refine ⟨(ca.sub cb).mul ct,?_⟩
  intro x
  rw [factor,norm_mul]
  exact (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (na x) (nb x))) (nt x)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem factor_density (hp : Regulated P) (T : ℝ) (D : Ct) (p' p : Vec)
    (t : Ends) (C : Plate n r s) (x : E (s+1)) :
    Photon.density P D p' p t C.expand T x =
      Photon.alpha P * (C.first P D p' p t 0 (mainLine P (s+1) x) * factor P C.j T x) := by
  let k := mainLine P (s+1) x C.j
  have hk : Photon.momentum P p' p C.expand x = k :=
    Photon.feed_eq (S:=C.expand) (j:=C.j) P p' p x 0 rfl
  have he : dotC k k * diff P 0 k =
      fraction P C.j (Photon.small P) x - fraction P C.j (Photon.large P) x := by
    rw [diff,mul_sub,as_pole hp.hm,as_pole hp.hm]
    rfl
  unfold Photon.density Photon.ratio
  rw [hk,C.compress P D p' p t x]
  change _ * (Photon.alpha P * dotC k k * diff P 0 k) * fraction P C.j T x = _
  rw [mul_assoc (Photon.alpha P),he,factor]
  ring

theorem host (hp : Regulated P) {C : Plate n r s} (hc : Drive.Sound C) (D : Ct) (t : Ends) :
    Cover (Photon.admits P) (fun u T =>
      Photon.lineValue P D (curveMomentum P.m u) (restMomentum P.m) t C.expand T) := by
  have h := (hc.first_control D t hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero]; exact Unity.rest_band hp)
  have hi := integrate (A:=Photon.admits P) (ψ:=factor P C.j) h
    (fun _ ht => factor_bound hp C.j ht)
  refine ((hi.scalar (Photon.alpha P)).scalar (zeta^(s+1))).congr ?_
  intro v T _
  rw [Photon.lineValue]
  have he : Photon.density P D (curveMomentum P.m v) (restMomentum P.m) t C.expand T =
      fun x => Photon.alpha P * (C.first P D (curveMomentum P.m v) (restMomentum P.m)
        t 0 (mainLine P (s+1) x) * factor P C.j T x) := funext (factor_density hp T D _ _ t C)
  rw [he,integral_const_mul]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
