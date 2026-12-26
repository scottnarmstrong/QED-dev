/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskIntegral
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability of the Fréchet derivative from finitely many line derivatives
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
variable {G : Z → Loops L → ℂ} {z : Z}

def jac (G : Z → Loops L → ℂ) (z : Z) (x : Loops L) : Z →L[ℂ] ℂ :=
  fderiv ℂ (fun v => G v x) z

omit [FiniteDimensional ℂ Z] in
theorem evaluate_measurable (hc : ∀ᶠ w in 𝓝 z, Continuous (G w))
    (hd : ∀ x, DifferentiableAt ℂ (fun w => G w x) z) (v : Z) :
    AEStronglyMeasurable (fun x => jac G z x v) := by
  let h (t : ℂ) := z + t • v
  have hh : HasDerivAt h v 0 := by
    simpa [h] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z
  have h0 : h 0 = z := by simp [h]
  have he (x : Loops L) :
      HasDerivAt (fun t => G (h t) x) (jac G z x v) 0 :=
    (hd x).hasFDerivAt.comp_hasDerivAt_of_eq _ hh h0.symm
  have hm := Controlled.derivative_measurable (G:=fun t => G (h t))
    ((h0 ▸ hh.continuousAt.tendsto : Tendsto h (𝓝 0) (𝓝 z)).eventually hc)
    (fun x => (he x).differentiableAt)
  rw [show (fun x => jac G z x v) = diskDeriv (fun t => G (h t)) 0 from
    funext fun x => (he x).deriv.symm]
  exact hm

theorem jac_measurable (hc : ∀ᶠ w in 𝓝 z, Continuous (G w))
    (hd : ∀ x, DifferentiableAt ℂ (fun w => G w x) z) :
    AEStronglyMeasurable (jac G z) := by
  let B := Module.finBasis ℂ Z
  let b (i : Fin (Module.finrank ℂ Z)) := (B.coord i).toContinuousLinearMap
  have he (x : Loops L) : jac G z x = ∑ i, jac G z x (B i) • b i := by
    ext v
    rw [sum_apply]
    have hh := congrArg (jac G z x) (B.sum_repr v)
    rw [map_sum] at hh
    refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    change _ = jac G z x (B i) * (B.repr v i)
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [funext he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (evaluate_measurable hc hd (B i)).smul_const (b i)

end
end QED.PowerCounting.Joint
end
