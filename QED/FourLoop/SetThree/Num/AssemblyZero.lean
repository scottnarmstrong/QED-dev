/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblySystem
public import QED.FourLoop.SetThree.Num.AssemblyOrders

/-!
# The finite check for terms with the coefficient zero

`reduces_of_zero` is the check `Reduces` for a combination in which all coefficients are zero. The
first master is an example: its derivative is zero.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (data)

/-- The coefficients of a combination in which all coefficients are zero. -/
theorem Comb.coef_of_zero {E : Comb} (h : ∀ t ∈ E, ∀ d T, t.1 d T = 0) (κ : ℕ) (d T : ℝ) :
    E.coef κ d T = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact h t ht d T
  · rfl

/-- **The check for a combination in which all coefficients are zero**, with every list `O`. -/
theorem reduces_of_zero {S : Finset ℝ} {O : List (ℕ × ℕ)} {k : ℤ} {E : Comb}
    (h : ∀ t ∈ E, ∀ d T, t.1 d T = 0) : Reduces S O k E [] := by
  have h1 : reduce E [] = E := by simp [reduce]
  refine ⟨by simp, fun t _ => .inr (Near.of_forall fun d _ T _ => ?_), fun u _ => ?_⟩
  · rw [h1]; exact Comb.coef_of_zero h _ d T
  · rw [h1]; exact BigO.zero.congr (Near.of_forall fun d _ T _ => (Comb.coef_of_zero h _ d T).symm)

/-- The check for the first master, whose derivative is zero. -/
theorem reduces_slope_zero (S : Finset ℝ) : Reduces S poleList 1
    (masterSlope 0 ++ ((system S).derivComb (0 : Fin 91)).scale fun _ _ => -1) [] := by
  refine reduces_of_zero fun t ht d T => ?_
  rcases List.mem_append.1 ht with ht | ht
  · have h1 : masterSlope 0 = slopeOf (.inl (8, 1745525249638)) := rfl
    have h2 : Algebra.CompactCert.dgt 1745525249638 (massLine 1745525249638) = 6 := by
      decide +kernel
    rw [h1, slopeOf, List.mem_singleton] at ht
    subst ht
    simp [h2]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.1 hu
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hb
    have h3 : (system S).D d T (0 : Fin 91) b = 0 := by
      change ((data.dm.getD 0 []).getD (b : ℕ) .o).val _ _ _ = 0
      rw [show data.dm.getD 0 [] = [] from rfl]
      simp [QED.FourLoop.QuenchedLoop.Num.Red.Ent.val, QED.FourLoop.QuenchedLoop.Num.Red.Ent.o]
    simp [h3]

end QED.FourLoop.SetThree.Num

end
