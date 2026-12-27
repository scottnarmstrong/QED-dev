/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardKernels
public import QED.FourLoop.SetTwo.DistinctLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The integrable density of the original six-diagram vertex
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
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

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

theorem large (hp : Regulated P) (ht : 4 ≤ T) : Photon.admits P T := by
  have h := room hp
  calc
    radius P ^ 2 ≤ P.m ^ 2 := pow_le_pow_left₀ h.1.le h.2.1 _
    _ ≤ P.m ^ 2 * T := le_mul_of_one_le_right (sq_nonneg _) (by linarith)

theorem body_int (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (D : Ct) (t : Ends) (i : Fin 6) :
    Integrable (fun x => body P D p' p t T U x i) := by
  have h := ((Photon.Distinct.control D t (Drive.raw (id₀ i)) hp).scale hb).integrable
    (le_refl (0:ℝ))
  obtain ⟨hc,hd⟩ := factor_bound hp (bare (id₀ i))
    (show allowed P (T,U) from ⟨large hp ht,large hp hu⟩)
  exact h.mul_bdd hc.aestronglyMeasurable (.of_forall hd)

def constant (P : Params) := (1/I) * zeta^2 * currentFactor P

def raw (P : Params) (T U : ℝ) (p' p : Vec) (t : Ends) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  (constant P) * (radial P T k * radial P U l) *
    series P.m p' p k l (transverse k) (transverse l) t.2.2 t.1 t.2.1

theorem original (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (D : Ct) (t : Ends) :
    Integrable (raw P T U p' p t) ∧
    (∫ x, raw P T U p' p t x) = Photon.Distinct.sample P D p' p (T,U) t.2.2 t.1 t.2.1 := by
  let f (i : Fin 6) (x : E 2) := body P D p' p t T U x i
  have hi (i : Fin 6) (_ : i ∈ Finset.univ) : Integrable (f i) := body_int hp ht hu hb D t i
  have e : raw P T U p' p t = fun x => (1/I) * (zeta^2 * ∑ i, f i x) := by
    funext x
    dsimp only [f]
    rw [six_eq]
    simp only [raw,constant,mul_assoc]
  rw [e]
  refine ⟨((integrable_finsetSum _ hi).const_mul _).const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ hi,Finset.mul_sum]
  rfl
end
end QED.ChainPilot.Twin.Ward
end
