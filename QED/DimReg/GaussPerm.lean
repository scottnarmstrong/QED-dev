/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussChange
public import QED.DimReg.GaussExist
public import QED.DimReg.GaussProd

/-!
# Equal values of labels without numerators

A change of the momenta which maps the lines `g` of one form to the lines `g'` of another form, with
equal constants, gives equal values for labels which are positive on the lines and `0` elsewhere, if
the powers correspond (`IsVal.eq_of_lines`). Only the lines matter: nothing is asked about the other
variables of the two forms.
-/

@[expose] public section

open Matrix Set QED.DimReg.ThreeLoop

namespace QED.DimReg.GaussForm

variable {L K K' N : ℕ} {E : GaussForm L K} {E' : GaussForm L K'} {g : Fin N ↪ Fin K}
  {g' : Fin N ↪ Fin K'} {d s : ℝ}

/-- The form with the lines `g` as its only variables. -/
def onLines (E : GaussForm L K) (g : Fin N ↪ Fin K) : GaussForm L N where
  B i := E.B (g i)
  m i := E.m (g i)

theorem gauss_onLines (x : Fin N → ℝ) :
    (E.onLines g).gauss d s x = E.gauss d s (mellinZeroExtend g x) := by
  rw [gauss, gauss, sum_extend_mul, Q_extend]
  rfl

/-- The exponential integrals agree on the lines. -/
theorem gauss_eq_of_lines {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) (h1 : M (Fin.last L) (Fin.last L) ^ 2 = 1)
    (hdet : |(loopBlock M).det| = 1) (hs : ∀ h, (E'.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = Mᵀ * E'.B (g' i) * M) (hm : ∀ i, E.m (g i) = E'.m (g' i)) (hd : 0 < d)
    (x : Fin N → ℝ) :
    E.gauss d s (mellinZeroExtend g x) = E'.gauss d s (mellinZeroExtend g' x) := by
  have C : Change (E.onLines g) (E'.onLines g') (.refl _) (.refl _) M
      (fun i b => if b = i then 1 else 0) 0 0 :=
    { last := hM
      ext := h1
      det := hdet
      form := fun h => by simp [onLines, hB]
      mass := fun h => by simp [onLines, hm]
      face := fun _ _ => rfl
      faceE := fun _ => rfl
      faceM := fun _ => rfl }
  rw [← gauss_onLines, ← gauss_onLines, C.gauss_eq (fun h => hs _) hd]
  simp

/-- **Equal values.** The labels are positive on the lines and `0` elsewhere. -/
theorem IsVal.eq_of_lines {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) (h1 : M (Fin.last L) (Fin.last L) ^ 2 = 1)
    (hdet : |(loopBlock M).det| = 1) (hs : ∀ h, (E'.B h).IsSymm)
    (hB : ∀ i, E.B (g i) = Mᵀ * E'.B (g' i) * M) (hm : ∀ i, E.m (g i) = E'.m (g' i)) (hd : 0 < d)
    {n : Fin K → ℤ} {n' : Fin K' → ℤ} (hn : ∀ i, 1 ≤ n (g i)) (hnn : ∀ i, n (g i) = n' (g' i))
    (h0 : ∀ b ∉ range g, n b = 0) (h0' : ∀ b ∉ range g', n' b = 0) {v v' : ℂ}
    (hv : E.IsVal g d s n v) (hv' : E'.IsVal g' d s n' v') : v = v' := by
  have a := hv 0 ⟨fun i => by simpa using hn i, fun b hb => by simpa using h0 b hb⟩
  have b := hv' 0 ⟨fun i => by simpa [← hnn] using hn i, fun b hb => by simpa using h0' b hb⟩
  refine a.unique (b.congr fun x _ => ?_)
  simp only [dens, Splits.insPow_zero, Pi.zero_apply, hnn]
  rw [gauss_eq_of_lines hM h1 hdet hs hB hm hd x]

end QED.DimReg.GaussForm
