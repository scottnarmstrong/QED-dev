/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetECrossBG
import QED.ThreeLoopE.SetEF3bDataBare
import QED.ThreeLoopE.SetEF3iDatEq

/-!
# f3b and f3i from the terms of their data

`famB_of_letters` and `famI_of_letters` reduce `FamB` and `FamI` to the values of the letters, as
`famH_of_letters` does for f3h. The terms of the data are divided into groups; the convergence of
the electron integral is needed for each group only.
-/

public section

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- **f3b from the terms of its data**: nothing but the values of the letters is left. -/
theorem famB_of_letters {W : LetterVals} (G : List (List ℕ × List LVal))
    (hW : W.b = G.flatMap Prod.snd)
    (hG : (0 :: G.flatMap Prod.fst).Perm (List.range SetEF3b.R.data.terms.length))
    (hL : ∀ l ∈ G, LetterEq (q := 4) (fun d α => (1 / 4 : ℂ) / 1 *
      (l.1.map fun k => dterm SetEF3b.R.data k d α).sum) l.2) : FamB termB W := by
  rw [FamB, hW]
  refine FamEq.of_data (c := fun _ => 1 / 4) (by norm_num) G
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3b.R.data_le) (fun d α h => ?_) hG hL
  have := SetEF3b.R.bare_eq d h
  rw [dterm_eq]
  linear_combination 1 / 4 * this

/-- **f3i from the terms of its data**: nothing but the values of the letters is left. -/
theorem famI_of_letters {W : LetterVals} (G : List (List ℕ × List LVal))
    (hW : W.i = G.flatMap Prod.snd)
    (hG : (0 :: G.flatMap Prod.fst).Perm (List.range SetEF3i.R.data.terms.length))
    (hL : ∀ l ∈ G, LetterEq (q := 4) (fun d α => (1 / 4 : ℂ) / (1 / 2) *
      (l.1.map fun k => dterm SetEF3i.R.data k d α).sum) l.2) : FamI W := by
  rw [FamI, hW]
  refine FamEq.of_data (c := fun _ => 1 / 4) (by norm_num) G
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3i.R.data_le) (fun d α h => ?_) hG hL
  have := SetEF3i.R.bare_eq d α
  rw [dterm_eq]
  linear_combination 1 / 4 * this

end QED.ChainProof.SetECrossMaj
