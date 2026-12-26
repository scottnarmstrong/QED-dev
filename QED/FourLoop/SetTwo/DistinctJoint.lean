/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence simultaneously in the two photon masses and both host loops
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

def integrand (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (i : Fin 6) (x : E (pair i).s) (v : ℝ × ℝ) :=
  body P D p' p t (pair i) (plain P) x *
    (part P (argument P p' p i 0 x) v.1 * part P (argument P p' p i 1 x) v.2)

theorem point (hp : Physical P) (hd : QED.OrderNine.lower P D) (p' p : Vec)
    (t : Ends) (i : Fin 6) (x : E (pair i).s) :
    Integrable (integrand P D p' p t i x) square ∧
    (∫ v, integrand P D p' p t i x v ∂square) = body P D p' p t (pair i) (vp P) x := by
  have hu (a : Fin 2) := integrate hp.toRegulated (location hp hd p' p i a x)
  refine ⟨((hu 0).1.mul_prod (hu 1).1).const_mul _,?_⟩
  unfold integrand
  rw [integral_const_mul,integral_prod_mul,(hu 0).2,(hu 1).2]
  unfold body
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_two,argument,vp,plain,scalar]
  ring

theorem joint (hp : Physical P) (hd : QED.OrderNine.lower P D)
    (hb : band P p' p) (t : Ends) (i : Fin 6) :
    Integrable (Function.uncurry (integrand P D p' p t i)) (volume.prod square) := by
  have hv := hp.toRegulated
  have hi := base_int hv hd hb t i
  have hg (a : Fin 2) (g : ℝ × ℝ → ℝ) (hm : Measurable g) :
      Measurable (fun v : E (pair i).s × (ℝ × ℝ) =>
        part P (argument P p' p i a v.1) (g v.2)) := by
    have hq := (cont P p' p i a).measurable
    have hw := simple_meas (suitable hv)
    unfold part frac
    fun_prop
  have ha := (hg 0 Prod.fst measurable_fst).mul (hg 1 Prod.snd measurable_snd)
  refine (hi.norm.mul_prod ((integrable hv).abs.const_mul 25)).mono'
    (hi.aestronglyMeasurable.comp_fst.mul ha.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae QFT.Corner.both] with v h
  rw [Function.uncurry_apply_pair,integrand,norm_mul,norm_mul,weight,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul (bound _ (location hp hd p' p i 0 v.1) h.1)
    (bound _ (location hp hd p' p i 1 v.1) h.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
