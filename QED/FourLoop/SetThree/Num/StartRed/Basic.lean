/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Compact
public import QED.FourLoop.SetThree.Num.StartLabels

/-!
# Reductions on the mass shell: labels as index vectors
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- The value of a list of powers in the first sector of `shell`, with the sign of the tables. -/
theorem secVal_shell {d t : ℝ} {l : List ℤ} {κ : ℕ} {s : ℤ} (hκ : κ / 16 ^ 9 = 0)
    (h : ∀ j : Fin 9, vec 9 l j = idx 9 κ j) (h8 : idx 9 κ 8 ≤ 0) (hs : ∑ j, idx 9 κ j = s) :
    secVal shell d t 0 (vec 9 l) = (-1) ^ s * shell.value d t κ := by
  rw [show vec 9 l = idx 9 κ from funext h, secVal_idx rfl hκ ?_, hs]
  intro j hj
  have h1 : j = 8 := by
    have : (shell.sec 0).N = 8 := rfl
    omega
  rwa [h1]

end QED.FourLoop.SetThree.Num

end
