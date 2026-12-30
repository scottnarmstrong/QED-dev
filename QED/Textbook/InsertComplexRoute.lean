/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertSubdivRoute
public import QED.FourLoop.PowerCounting.FrameAxis
import Mathlib.Tactic.Ring

/-!
# Transport of the imaginary-energy contour under insertion
-/

@[expose] public section

open Complex QED.WickModel QED.PowerCounting QED.PowerCounting.Frame
open QED.TwoLoop.Routing QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.GradedProof.X0
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {L : ℕ}

/-- The integer matrix on the loop coordinates, acting on complex four-momenta. -/
def complexAct (M : Matrix (Fin L) (Fin L) ℤ) (x : Fin L → CVec) : Fin L → CVec :=
  fun j => ∑ k, (M j k : ℂ) • x k

/-- Complexifying a real matrix change gives the same integer matrix change
on the complexified loop coordinates. -/
theorem complexAct_cv (M : Matrix (Fin L) (Fin L) ℤ) (x : Loops L) :
    complexAct M (fun j => cv (x j)) = fun j => cv (matAct M x j) := by
  funext j μ
  simp [complexAct, matAct, cv, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]

private theorem differentiable_complexAct (M : Matrix (Fin L) (Fin L) ℤ) :
    Differentiable ℂ (complexAct M) := by
  apply differentiable_pi.mpr
  intro j
  exact Differentiable.fun_sum fun k _ =>
    (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin L => CVec) k).const_smul (M j k : ℂ)

/-- A real integer-affine identity between line momenta continues to the same
identity at complex loop momenta. -/
theorem complexAffine (M : Matrix (Fin L) (Fin L) ℤ) (c : Loops L)
    (r r' : Row L) (p p' : Vec)
    (h : ∀ x : Loops L, momentum r p x = momentum r' p' (matAct M x + c))
    (z : Fin L → CVec) :
    QED.PowerCounting.lc r p z =
      QED.PowerCounting.lc r' p' (complexAct M z + fun j => cv (c j)) := by
  let axis (s : ℂ) : Fin L → CVec := fun j => liftAxis (z j) s
  have ha : Differentiable ℂ axis := differentiable_pi.mpr fun j => diff_axis (z j)
  have hl := (differentiable_lc r p).comp ha
  have hr := (differentiable_lc r' p').comp
    (((differentiable_complexAct M).comp ha).add (differentiable_const (fun j => cv (c j))))
  have he (s : ℝ) : QED.PowerCounting.lc r p (axis s) =
      QED.PowerCounting.lc r' p' (complexAct M (axis s) + fun j => cv (c j)) := by
    have hs : axis s = fun j => cv (Frame.axis (z j) s) := funext fun j => axis_real _ _
    rw [hs, QED.PowerCounting.lc_cv, complexAct_cv]
    have hh : (fun j => cv (matAct M (fun j => Frame.axis (z j) s) j)) +
        (fun j => cv (c j)) = fun j => cv ((matAct M (fun j => Frame.axis (z j) s) + c) j) :=
      funext fun j => (cv_add _ _).symm
    rw [hh, QED.PowerCounting.lc_cv, h]
  have hI : axis I = z := funext fun j => axis_end _
  funext μ
  have hl' := (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) μ).comp hl
  have hr' := (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) μ).comp hr
  have hh := QED.ChainProof.SetECtProj.eq_of_real_axis hl' hr'
    (fun s => congrFun (he s) μ) I
  simpa only [Function.comp_apply, Pi.add_apply, hI] using hh

/-- Under a real integer-affine change of loop momenta, the imaginary-energy
contour is transported by the same matrix on the real integration variables.
The affine spatial shift is real; the affine energy shift is the new real
displacement of the imaginary contour. -/
theorem imaginary_move_affine (M : Matrix (Fin L) (Fin L) ℤ) (c x : Loops L) :
    complexAct M (QED.PowerCounting.move 0 I (times x) (spaces x)) + (fun j => cv (c j)) =
      QED.PowerCounting.move (fun _ j => c j 0) I
        (times (matAct M x + fun j => Fin.cons 0 (Fin.tail (c j))))
        (spaces (matAct M x + fun j => Fin.cons 0 (Fin.tail (c j)))) := by
  funext j μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · simp only [complexAct, matAct, QED.PowerCounting.move, cv, times, spaces, Pi.add_apply,
      Finset.sum_apply,
      Pi.smul_apply, QED.ChainProof.RepsIntBB.mk_zero, Fin.cons_zero, Pi.zero_apply,
      ofReal_zero, add_zero, smul_eq_mul, zsmul_eq_mul, ofReal_sum]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Pi.mul_apply, Pi.intCast_apply, ofReal_mul, ofReal_intCast]
      ring
  · simp [complexAct, matAct, QED.PowerCounting.move, cv, times, spaces,
      QED.ChainProof.RepsIntBB.mk,
      Fin.tail, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]

end

end QED.Textbook.Insertion

end
