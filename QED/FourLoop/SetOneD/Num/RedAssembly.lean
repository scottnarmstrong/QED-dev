/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedZero
public import QED.FourLoop.SetOneD.Num.StartShiftMatch

/-!
# The four sums and the derivatives of the masters

`parts_of`: the four sums of the loops are combinations of the masters of `reduction ρ z`, if the
sum of the loops with two photons is known in terms of the old labels. `certificates_of`: then
`Certificates` holds, with empty lists of relations and derivatives.
-/

@[expose] public section

open Filter Topology QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- **The four sums in terms of the masters**, from the differential equations of the old labels
and the sum of the loops with two photons in terms of the old labels, up to a polynomial
`A + B s`. -/
theorem parts_of (ρ : ℝ → ℝ) (z : ℝ) (h1 : MasterEquations)
    (h2 : ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ s, 0 < s → s ^ 3 * pv wordDen s (epsAt d) *
      (48 * (s * photonTwo (only · 0) d s + A + B * s)) = masterSum wordRow d s) :
    (reduction ρ z).Parts oneTableD :=
  ((parts_zero ρ z h1 h2).and (parts_low ρ z)).mono fun _ _ h w =>
    if hw : w = 0 then hw ▸ h.1 else h.2 w hw

/-- **The certificates** from the same two hypotheses. The hypotheses of `Certificates` on the
words are not used here: `h2` contains what is needed of the words with two photons, and the rows
of the other loops are proved in `parts_low`. -/
theorem certificates_of (ρ : ℝ → ℝ) (z : ℝ) (E₂ : Fin 8 → Comb) (E₁ : List (Letter 1) → Comb)
    (F₁ F₂ : Comb) (h1 : MasterEquations)
    (h2 : ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ s, 0 < s → s ^ 3 * pv wordDen s (epsAt d) *
      (48 * (s * photonTwo (only · 0) d s + A + B * s)) = masterSum wordRow d s) :
    Certificates (reduction ρ z) oneTableD E₂ E₁ F₁ F₂ [] [] :=
  fun _ _ _ _ _ => ⟨parts_of ρ z h1 h2, slopes_reduction ρ z⟩

/-- The remainder of the reduction with the subtraction terms of the statement is small. -/
theorem smallRest_reduction : (reduction Inner.rhoInt shiftFinite).SmallRest :=
  smallRest factorLimit_rhoInt

end QED.FourLoop.QuenchedLoop.Num.Red
