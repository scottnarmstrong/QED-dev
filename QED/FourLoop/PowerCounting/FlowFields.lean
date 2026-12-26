/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from QED/ChainProof/SetALinkIntVRot.lean and RepsIntBBIntegrand.lean at general loop count.
-/
module

public import QED.FourLoop.PowerCounting.FlowSpan
public import QED.FourLoop.SetOne.BubbleJoint
public import QED.TwoLoop.ClassLimitVP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour rotation for a finite family of integer linear forms
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
variable {L : ℕ}
/-- The loop momenta with energies `z τ s` and spatial parts `v s`. -/
def tilt (z : ℂ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) : Fin L → Fin 4 → ℂ :=
  fun s => mk (z * τ s) (v s)

theorem tilt_one (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    tilt 1 τ v = fun s => cv (Fin.cons (τ s) (v s)) := by
  funext s
  rw [cv_cons, tilt, one_mul]

theorem tilt_smul (z : ℂ) (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) (r : ℝ) :
    tilt z (r • τ) v = tilt (r * z) τ v := by
  funext s
  simp only [tilt, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  ring_nf


def reading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Fin L → ℤ) (ℓ : Fin L → E) : E := ∑ s, (r s : ℝ) • ℓ s

/-- The momentum of a line at arbitrary loop order. -/
noncomputable def momentum (r : Fin L → ℤ) (q : Fin 4 → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ∑ s, (r s : ℝ) • ℓ s + q

/-- The momentum of a line at complex loop momenta. -/
noncomputable def lc (r : Fin L → ℤ) (q : Fin 4 → ℝ) (w : Fin L → Fin 4 → ℂ) : Fin 4 → ℂ :=
  ∑ s, ((r s : ℤ) : ℂ) • w s + cv q

theorem lc_cv (r : Fin L → ℤ) (q : Fin 4 → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    lc r q (fun s => cv (ℓ s)) = cv (momentum r q ℓ) := by
  funext μ
  simp [lc, momentum, cv, Finset.sum_apply]

theorem lc_tilt (r : Fin L → ℤ) (q : Fin 4 → ℝ) (z : ℂ) (τ : Fin L → ℝ)
    (v : Fin L → Fin 3 → ℝ) :
    lc r q (tilt z τ v) =
      mk (z * ((∑ s, (r s : ℝ) * τ s : ℝ) : ℂ) + ((q 0 : ℝ) : ℂ))
        (∑ s, (r s : ℝ) • v s + Fin.tail q) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [lc, tilt, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, mk_zero, cv, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp [lc, tilt, QED.ChainProof.RepsIntBB.mk, cv, Finset.sum_apply, Fin.tail]

theorem differentiable_lc (r : Fin L → ℤ) (q : Fin 4 → ℝ) : Differentiable ℂ (lc r q) := by
  unfold lc
  refine (Differentiable.fun_sum fun s _ => ?_).add (differentiable_const _)
  exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin L => Fin 4 → ℂ) s).const_smul
    (((r s : ℤ) : ℂ))

theorem reading_real (r : Fin L → ℤ) (τ : Fin L → ℝ) : reading r τ = ∑ s, (r s : ℝ) * τ s := by
  simp [reading]

theorem reading_cons (r : Fin L → ℤ) (ℓ : Fin L → Fin 4 → ℝ) :
    reading r ℓ = Fin.cons (∑ s, (r s : ℝ) * ℓ s 0) (∑ s, (r s : ℝ) • Fin.tail (ℓ s)) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [reading, Finset.sum_apply, Fin.tail]

/-! ### Regularity of the rotated loop momenta -/

theorem differentiableAt_tilt (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => tilt w τ v) z := by
  refine differentiableAt_pi.2 fun s => ?_
  change DifferentiableAt ℂ (fun w : ℂ => (Fin.cons (w * (τ s : ℂ))
    (fun i => ((v s i : ℝ) : ℂ)) : Fin 4 → ℂ)) z
  exact differentiableAt_cons (differentiableAt_id.mul_const _) (differentiableAt_const _)

theorem continuous_tilt (z : ℂ) :
    Continuous fun ℓ : Fin L → Fin 4 → ℝ => tilt z (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s)) := by
  refine continuous_pi fun s => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [tilt, mk_zero]
    exact continuous_const.mul (continuous_ofReal.comp
      ((continuous_apply 0).comp (continuous_apply s)))
  · simp only [tilt, QED.ChainProof.RepsIntBB.mk, Fin.cons_succ, Fin.tail]
    exact continuous_ofReal.comp ((continuous_apply j.succ).comp (continuous_apply s))

theorem continuous_tilt_tau (z : ℂ) (v : Fin L → Fin 3 → ℝ) :
    Continuous fun τ : Fin L → ℝ => tilt z τ v := by
  refine continuous_pi fun s => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [tilt, mk_zero]
    exact continuous_const.mul (continuous_ofReal.comp (continuous_apply s))
  · simp only [tilt, QED.ChainProof.RepsIntBB.mk, Fin.cons_succ]
    exact continuous_const

end
end QED.PowerCounting
end
