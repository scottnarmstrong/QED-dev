/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous translation into the original loop coordinates
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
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
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}

def coordinates (C : Contraction nf na κ) :
    Times (n C) →ₗ[ℝ] (Line C → ℝ) where
  toFun := evaluate C
  map_add' x y := by
    funext e
    simp [evaluate,reading_real,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext e
    simp [evaluate,reading_real,mul_left_comm,Finset.mul_sum]

theorem recover {f : Spaces (n C) → Line C → ℝ}
    (hc : Continuous f) (h : ∀ v, drain C (f v) = 0) :
    ∃ θ : Shift (n C), Continuous θ ∧ ∀ v, evaluate C (θ v) = f v := by
  have hi : Function.Injective (coordinates C) := separate C
  obtain ⟨r,hr⟩ := (coordinates C).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨r ∘ f,r.continuous_of_finiteDimensional.comp hc,fun v => ?_⟩
  obtain ⟨x,hx⟩ := free_coordinates _ (h v)
  have he : r (evaluate C x) = x := DFunLike.congr_fun hr x
  rw [Function.comp_apply,← hx,he]

theorem drain_sign (f : Line C → ℝ) (x : Fin N) :
    drain C f x = ∑ i, sign Line.ends {x} i * f i := by
  simp [drain,sign,bit,sub_mul,ite_mul]

theorem flow_at_zero (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    (x : Fin N) :
    drain C (fun i => extPart C po pi q i 0) x = -externalMomentum C po pi q x 0 := by
  have hx := supply_origin po pi q hc hm 0 x
  simpa [residual,project] using eq_neg_of_add_eq_zero_left hx

theorem realize (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    {f : Spaces (n C) → Line C → ℝ} (hf : Continuous f)
    (h : ∀ v x, ∑ i, sign Line.ends {x} i * f v i = -externalMomentum C po pi q x 0) :
    ∃ θ : Shift (n C), Continuous θ ∧ ∀ v i,
      offset (coefficients C i) (extPart C po pi q i) θ v = f v i := by
  let w := fun i => extPart C po pi q i 0
  have hr (v : Spaces (n C)) : drain C (f v - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact funext fun x => (drain_sign (f v) x).trans ((h v x).trans (flow_at_zero hc hm x).symm)
  obtain ⟨θ,ht,he⟩ := recover (hf.sub continuous_const) hr
  refine ⟨θ,ht,fun v i => ?_⟩
  change evaluate C (θ v) i + w i = _
  rw [he]
  exact sub_add_cancel (f v i) (w i)

end
end QED.PowerCounting.Network
end
