/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope

/-!
# The derivative of all values of a sector in the parameter of the constants

If the external square does not depend on the parameter `t`, then the derivative in `t` of the value
of a label `n` is `-∑ h, b h * n h * val (n + e_h)`, where the variable `h` has the constant
`a h + b h t`. This holds for all labels whose numerators have powers at most `0`
(`Prob.Fams.hasDerivAt_val`), so no check for a single label is needed.
-/

@[expose] public section

open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- **The derivative in the parameter**, for all labels of a sector with families for `t > 0`. -/
theorem Prob.Fams.hasDerivAt_val (h : P.Fams k) (hs : P.s₁ = 0) (hd : Irr d) (h0 : 0 < d)
    (ht : 0 < t) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : GaussForm.Off (P.sec k).lines n) :
    HasDerivAt (fun t => P.val d t k n)
      (-∑ h : Fin ((P.sec k).N + (P.sec k).M),
        (((P.sec k).var h).b * n h : ℂ) * P.val d t k (n + Pi.single h 1)) t := by
  obtain ⟨hl, A, hA⟩ := h
  have hsq (t' : ℝ) : P.sq t' = P.sq t := by simp [Prob.sq, hs]
  have hA' (t' : ℝ) (ht' : 0 < t') := (A t' ht').exists_of_eq rfl (hsq t')
  have h1 := GaussForm.hasDerivAt_val_mass (E := fun t => (P.sec k).form P.L t)
    (r := fun b => ((P.sec k).var b).b) hd h0 ht (fun t' ht' => hsq t' ▸ hl t' ht')
    (fun _ => rfl) (fun t' b => by simp only [Sec.form_m]; ring)
    (fun t' ht' => (hA' t' ht').choose)
    (fun a ha b hb =>
      (hA' a ha).choose_spec.trans ((hA a ha b hb).trans (hA' b hb).choose_spec.symm)) hn
  simp only [Prob.val, hsq]
  refine h1.congr_deriv ?_
  push_cast
  rfl

end QED.DimReg.GaussCert
