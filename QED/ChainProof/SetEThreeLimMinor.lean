/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLim
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The inequality of the minors for the fifty diagrams

`limMinor_sq_le` is the hypothesis of `limV_ge`, the lower bound of `V`, for all `f` and `j`. The
minors are determinants, so that it is enough to check increasing lines.
-/

@[expose] public section

open QED.ChainProof.SetALinkV QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetEThree

/-- The inequality of the minors for increasing lines, for all fifty diagrams. -/
theorem limMinor_sorted : ∀ f j i k, i < k → ∀ l, k < l → ∀ r, l < r →
    limMinor (limRow f j) limU i k l r ^ 2 ≤ limMinor (limRow f j) (limW j) i k l r ^ 2 := by
  decide +kernel

/-- **The inequality of the minors**, for all fifty diagrams. -/
theorem limMinor_sq_le (f : Fin 10) (j : Fin 5) (i k l r : Fin 9) :
    limMinor (limRow f j) limU i k l r ^ 2 ≤ limMinor (limRow f j) (limW j) i k l r ^ 2 := by
  let N (b : Fin 9 → ℤ) (g : Fin 4 → Fin 9) : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun x => ![limRow f j (g x) 0, limRow f j (g x) 1, limRow f j (g x) 2, b (g x)]
  have hN : ∀ b g, (N b g).det = limMinor (limRow f j) b (g 0) (g 1) (g 2) (g 3) := fun b g => by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, N, limMinor, det3,
      show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 from rfl,
      show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 from rfl]
    ring
  let g : Fin 4 → Fin 9 := ![i, k, l, r]
  suffices h : (N limU g).det ^ 2 ≤ (N (limW j) g).det ^ 2 by
    simp only [hN] at h
    exact h
  by_cases hg : Function.Injective g
  · have hσ : ∀ b, (N b g).det ^ 2 = (N b (g ∘ Tuple.sort g)).det ^ 2 := fun b => by
      rw [show N b (g ∘ Tuple.sort g) = (N b g).submatrix (Tuple.sort g) id from rfl,
        Matrix.det_permute, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val]
      simp
    have hs := (Tuple.monotone_sort g).strictMono_of_injective (hg.comp (Tuple.sort g).injective)
    rw [hσ, hσ, hN, hN]
    exact limMinor_sorted f j _ _ (hs (by decide)) _ (hs (by decide)) _ (hs (by decide))
  · obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 hg
    rw [Matrix.det_zero_of_row_eq hne (by simp only [N]; funext z; simp [hxy])]
    positivity

end QED.ChainProof.SetEThree

end
