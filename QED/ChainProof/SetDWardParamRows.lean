/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSlots
public import QED.ChainProof.SetDWardPower
public import QED.Integration.LoopParamAlgebra
import QED.ChainProof.SetDWardBoxIntegral

/-! # The nine affine lines of a differentiated set (d) word -/

public section

namespace QED.ChainProof.SetDWard

open SetDNest
open QED.Integration.LoopParam

/-- Group parallel rows of the exterior and inner factors. -/
@[expose] def sdParamClass (gap : Fin 3) : Fin 9 → Fin 6 :=
  Fin.addCases (motive := fun _ => _) ![0, 1, 2, 0, 2]
    (fun j => (sdSlots gap j).1.natAdd 3)

/-- The three photons, two open propagators and four closed-loop propagators. -/
@[expose] def sdParamRows (o : Bool) (gap : Fin 3) (i : Fin 9) : Fin 3 → ℤ :=
  if i = 3 ∨ i = 4 then -sdWardRows o (sdParamClass gap i)
  else sdWardRows o (sdParamClass gap i)

/-- The momentum offsets corresponding to the conserving routing. -/
@[expose] def sdParamOffsets (gap : Fin 3) (p q : Fin 4 → ℝ) : Fin 9 → Fin 4 → ℝ :=
  Fin.addCases (motive := fun _ => _) ![0, 0, -q, p + q, p + q]
    (fun i => if (sdSlots gap i).2 then q else 0)

/-- Real coefficients of the routed affine lines. -/
@[expose] def sdParamAlpha (o : Bool) (gap : Fin 3) (i : Fin 9) (j : Fin 3) : ℝ :=
  (sdParamRows o gap i j : ℝ)

/-- The three selected photon masses and the two fermion masses. -/
@[expose] def sdParamMasses (γ : Fin 3 → ℝ) (m M : ℝ) : Fin 9 → ℝ :=
  ![γ 0, γ 1, γ 2, m, m, M, M, M, M]

/-- Every loop coordinate is identified by one of the first two photons or the first box row. -/
theorem sd_paramAlpha_span (o : Bool) (gap : Fin 3) (y : Fin 3 → ℝ)
    (h : ∀ i, ∑ s, sdParamAlpha o gap i s * y s = 0) : y = 0 := by
  have hr₀ : sdParamRows o gap 0 = ![1, 0, 0] := by cases o <;> rfl
  have hr₁ : sdParamRows o gap 1 = ![0, 1, 0] := by cases o <;> rfl
  have hr₂ : sdParamRows o gap 8 = ![0, 0, 1] := by cases o <;> fin_cases gap <;> rfl
  have he₀ : y 0 = 0 := by
    simpa [sdParamAlpha, hr₀, Fin.sum_univ_three] using h (0 : Fin 9)
  have he₁ : y 1 = 0 := by
    simpa [sdParamAlpha, hr₁, Fin.sum_univ_three] using h (1 : Fin 9)
  have he₂ : y 2 = 0 := by
    simpa [sdParamAlpha, hr₂, Fin.sum_univ_three] using h (8 : Fin 9)
  funext j
  fin_cases j <;> assumption

theorem sd_param_inner_momentum (o : Bool) (gap : Fin 3) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    lineMomentum (sdParamAlpha o gap) (sdParamOffsets gap p q) (j.natAdd 5) ℓ =
      sdSlotMomentum gap (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q j := by
  rw [← sd_box_rowMomentum]
  funext μ
  have hj₃ : j.natAdd 5 ≠ (3 : Fin 9) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hj₄ : j.natAdd 5 ≠ (4 : Fin 9) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  simp [lineMomentum, sdParamAlpha, sdParamRows, sdParamOffsets, sdParamClass, hj₃, hj₄,
    QED.ChainProof.SetALinkV.rowMom3]

/-- Append a second copy of the differentiated line for a denominator derivative. -/
@[expose] def sdParamRepeat {K : Type*} (f : Fin 9 → K) (j : Fin 4) : Fin 10 → K :=
  Fin.snoc f (f (j.natAdd 5))

/-- The extra line in a denominator derivative is exactly a second reciprocal factor. -/
theorem sd_paramRepeat_prod_inv (o : Bool) (gap : Fin 3) (p q : Fin 4 → ℝ)
    (γ : Fin 3 → ℝ) (m M ε : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    (∏ i, (lineDenom (sdParamRepeat (sdParamAlpha o gap) j)
        (sdParamRepeat (sdParamOffsets gap p q) j) (sdParamRepeat (sdParamMasses γ m M) j)
        ε i ℓ)⁻¹) =
      (∏ i, (lineDenom (sdParamAlpha o gap) (sdParamOffsets gap p q)
        (sdParamMasses γ m M) ε i ℓ)⁻¹) *
        (lineDenom (sdParamAlpha o gap) (sdParamOffsets gap p q) (sdParamMasses γ m M)
          ε (j.natAdd 5) ℓ)⁻¹ := by
  rw [Fin.prod_univ_castSucc]
  unfold lineDenom lineMomentum sdParamRepeat
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end QED.ChainProof.SetDWard

end
