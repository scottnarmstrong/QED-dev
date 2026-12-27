/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramForm
public import QED.DimReg.GaussForm

/-!
# A form with one external momentum as a form with several

`ofGauss E` is the form `E : GaussForm L K` with its external momentum as the only one of a
`GramForm L 1 K`. For the matrix `G` of the scalar products, which has one entry, the Gaussian
function, the lines and the values are those of `E` with `s = G 0 0`.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussForm (Off)

namespace QED.DimReg.GramForm

/-- The number of a momentum in a `GaussForm`: the external momentum is the last one. -/
def lastExt (L : ℕ) : Fin L ⊕ Fin 1 → Fin (L + 1) := Sum.elim Fin.castSucc fun _ => Fin.last L

/-- **The same form** with the external momentum as the only one. -/
def ofGauss {L K : ℕ} (E : GaussForm L K) : GramForm L 1 K :=
  ⟨fun h => (E.B h).submatrix (lastExt L) (lastExt L), E.m⟩

variable {L K N : ℕ} {E : GaussForm L K} {g : Fin N ↪ Fin K} {d : ℝ}
  {G : Matrix (Fin 1) (Fin 1) ℝ} {n : Fin K → ℤ} {v : ℂ}

theorem ofGauss_Q (E : GaussForm L K) (y : Fin K → ℝ) :
    (ofGauss E).Q y = (E.Q y).submatrix (lastExt L) (lastExt L) := by
  ext i j
  simp [Q, GaussForm.Q, ofGauss, Matrix.sum_apply]

theorem toBlocks₁₁_lastExt (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    (Q.submatrix (lastExt L) (lastExt L)).toBlocks₁₁ = loopBlock Q := rfl

theorem schurExt_lastExt {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm) :
    schurExt (Q.submatrix (lastExt L) (lastExt L)) 0 0 = schur Q := by
  rw [schurExt, toBlocks₁₁_lastExt, schur, dotProduct_mulVec, Matrix.sub_apply, Matrix.mul_apply]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (· * _) ?_
  rw [Matrix.mul_apply, vecMul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hQ.apply i.castSucc (Fin.last L))

theorem gauss_ofGauss (hE : ∀ h, (E.B h).IsSymm) (d : ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ) :
    (ofGauss E).gauss d G = E.gauss d (G 0 0) := by
  funext y
  have hQ : (E.Q y).IsSymm := by
    simp only [GaussForm.Q, IsSymm, transpose_sum, transpose_smul]
    exact Finset.sum_congr rfl fun h _ => by rw [(hE h).eq]
  have h1 : (G * schurExt ((ofGauss E).Q y)).trace = G 0 0 * schur (E.Q y) := by
    rw [ofGauss_Q, ← schurExt_lastExt hQ]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [gauss, h1, ofGauss_Q, toBlocks₁₁_lastExt]
  rfl

/-- The lines of `E` are lines of the same form. -/
theorem lines_ofGauss {s : ℝ} (hl : E.Lines g s) : (ofGauss E).Lines g where
  symm h := (hl.symm h).submatrix _
  line i := by
    obtain ⟨u, hu, j, hj⟩ := hl.line i
    refine ⟨u ∘ lastExt L, ?_, j, hj⟩
    simp only [ofGauss, hu]
    rfl
  mass := hl.mass
  det := by
    obtain ⟨x, hx, h⟩ := hl.det
    exact ⟨x, hx, by rwa [ofGauss_Q, toBlocks₁₁_lastExt]⟩

theorem isVal_ofGauss (hE : ∀ h, (E.B h).IsSymm) :
    (ofGauss E).IsVal g d G n v ↔ E.IsVal g d (G 0 0) n v := by
  have h (k : Fin K → ℕ) : (ofGauss E).dens g d G n k = E.dens g d (G 0 0) n k := by
    funext x
    rw [dens, gauss_ofGauss hE]
    rfl
  simp only [IsVal, GaussForm.IsVal, h]

theorem valued_ofGauss (hE : ∀ h, (E.B h).IsSymm) :
    (ofGauss E).Valued g d G ↔ E.Valued g d (G 0 0) := by
  simp only [Valued, GaussForm.Valued, isVal_ofGauss hE]

/-- **The values are the same.** -/
theorem val_ofGauss (hE : ∀ h, (E.B h).IsSymm) (n : Fin K → ℤ) :
    (ofGauss E).val g d G n = E.val g d (G 0 0) n := by
  have h : (ofGauss E).IsVal g d G n = E.IsVal g d (G 0 0) n :=
    funext fun _ => propext (isVal_ofGauss hE)
  rw [val, GaussForm.val, h]

end QED.DimReg.GramForm
