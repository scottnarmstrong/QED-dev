/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLShuffle
public import Mathlib.Data.Rat.Cast.Defs

/-!
# Removing initial ones from iterated integrals

The shuffle identity expresses every word as a polynomial in the integral
of the pole at one. Each coefficient is a linear combination of words
convergent at one. Multiplicities are retained throughout.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Number of consecutive fixed poles at one at the beginning of a word. -/
@[expose] def leadingOnes : List I5C2Pole → ℕ
  | [] => 0
  | a :: w => if a = .one then leadingOnes w + 1 else 0

/-- Terms of the shuffle with one that insert the letter after the first non-one letter. -/
@[expose] def insertOneAfterPrefix : List I5C2Pole → List (List I5C2Pole)
  | [] => []
  | a :: w => if a = .one then (insertOneAfterPrefix w).map (.one :: ·)
    else (shuffle [I5C2Pole.one] w).map (a :: ·)

private theorem shuffle_one_eq (w : List I5C2Pole) :
    shuffle [I5C2Pole.one] w =
      List.replicate (leadingOnes w + 1) (.one :: w) ++ insertOneAfterPrefix w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [shuffle_cons_cons]
    simp only [shuffle_nil_left, List.map_cons, List.map_nil, List.singleton_append]
    by_cases h : a = .one
    · subst a
      rw [ih]
      simp only [leadingOnes, insertOneAfterPrefix, ↓reduceIte, List.replicate_succ,
        List.cons_append, List.map_cons, List.map_append, List.map_replicate]
    · simp [leadingOnes, insertOneAfterPrefix, h]

theorem leadingOnes_of_mem_insertOneAfterPrefix {w u : List I5C2Pole}
    (h : u ∈ insertOneAfterPrefix w) : leadingOnes u = leadingOnes w := by
  induction w generalizing u with
  | nil => simp [insertOneAfterPrefix] at h
  | cons a w ih =>
    by_cases ha : a = .one
    · subst a
      simp only [insertOneAfterPrefix, ↓reduceIte, List.mem_map] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp only [leadingOnes, ↓reduceIte, ih hv]
    · simp only [insertOneAfterPrefix, ha, ↓reduceIte, List.mem_map] at h
      obtain ⟨v, _, rfl⟩ := h
      simp only [leadingOnes, ha, ↓reduceIte]

/-- A monomial coefficient with its exponent of the singleton integral and a convergent word. -/
abbrev EndpointTerm := ℕ × ℚ × List I5C2Pole

/-- Coefficients of a word after shuffling its initial letters at one. -/
@[expose] def endpointTerms : (w : List I5C2Pole) → List EndpointTerm
  | [] => [(0, 1, [])]
  | a :: w => if h : a = .one then
      let n : ℚ := leadingOnes w + 1
      ((endpointTerms w).map fun p => (p.1 + 1, p.2.1 * n⁻¹, p.2.2)) ++
        (insertOneAfterPrefix w).attach.flatMap fun u =>
          have := leadingOnes_of_mem_insertOneAfterPrefix u.property
          (endpointTerms u.val).map fun p => (p.1, p.2.1 * (-n⁻¹), p.2.2)
    else [(0, 1, a :: w)]
termination_by w => leadingOnes w
decreasing_by all_goals simp [leadingOnes, *]

/-- Evaluate a polynomial whose coefficients are indexed by words. -/
@[expose] noncomputable def evalEndpointTerms (z : ℂ) (V : List I5C2Pole → ℂ)
    (L : List EndpointTerm) : ℂ :=
  (L.map fun p => (p.2.1 : ℂ) * z ^ p.1 * V p.2.2).sum

private theorem evalEndpointTerms_append (z : ℂ) (V : List I5C2Pole → ℂ)
    (L M : List EndpointTerm) :
    evalEndpointTerms z V (L ++ M) = evalEndpointTerms z V L + evalEndpointTerms z V M := by
  simp only [evalEndpointTerms, List.map_append, List.sum_append]

private theorem evalEndpointTerms_flatMap (z : ℂ) (V : List I5C2Pole → ℂ)
    {α : Type} (L : List α) (F : α → List EndpointTerm) :
    evalEndpointTerms z V (L.flatMap F) = (L.map fun p => evalEndpointTerms z V (F p)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, evalEndpointTerms_append, ih,
      List.map_cons, List.sum_cons]

private theorem endpointList_sum_mul {α : Type} (L : List α) (F : α → ℂ) (c : ℂ) :
    (L.map fun p => c * F p).sum = c * (L.map F).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem evalEndpointTerms_scale (z : ℂ) (V : List I5C2Pole → ℂ)
    (L : List EndpointTerm) (c : ℚ) (m : ℕ) :
    evalEndpointTerms z V (L.map fun p => (p.1 + m, p.2.1 * c, p.2.2)) =
      (c : ℂ) * z ^ m * evalEndpointTerms z V L := by
  unfold evalEndpointTerms
  simp only [List.map_map, Function.comp_def, Rat.cast_mul, pow_add]
  rw [← endpointList_sum_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  ring

private theorem evalEndpointTerms_single (z : ℂ) (V : List I5C2Pole → ℂ)
    (w : List I5C2Pole) : evalEndpointTerms z V [(0, 1, w)] = V w := by
  simp only [evalEndpointTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.cast_one, pow_zero, one_mul, add_zero]

theorem endpointTerms_convergent (w : List I5C2Pole) {p : EndpointTerm}
    (hp : p ∈ endpointTerms w) : ∀ u, p.2.2 ≠ .one :: u := by
  induction hcount : leadingOnes w using Nat.strong_induction_on generalizing w p with
  | h n ih =>
    cases w with
    | nil =>
      rw [endpointTerms] at hp
      obtain rfl := List.mem_singleton.1 hp
      intro u he
      cases he
    | cons a w =>
      rw [endpointTerms] at hp
      by_cases ha : a = .one
      · subst a
        simp only [↓reduceDIte, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_attach, true_and] at hp
        have hn : n = leadingOnes w + 1 := by simpa [leadingOnes] using hcount.symm
        rcases hp with ⟨q, hq, rfl⟩ | ⟨u, q, hq, rfl⟩
        · exact ih _ (by omega) w (p := q) hq rfl
        · have hu := leadingOnes_of_mem_insertOneAfterPrefix u.property
          exact ih _ (by omega) u.val (p := q) hq rfl
      · simp only [ha, ↓reduceDIte, List.mem_singleton] at hp
        subst p
        exact fun _ h => ha (List.cons.inj h).1

theorem evalEndpointTerms_endpointTerms (w : List I5C2Pole) {s x : ℝ}
    (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    evalEndpointTerms (iterated s [I5C2Pole.one] x) (fun u => iterated s u x)
      (endpointTerms w) = iterated s w x := by
  let z := iterated s [I5C2Pole.one] x
  let V := fun u => iterated s u x
  change evalEndpointTerms z V (endpointTerms w) = V w
  induction hcount : leadingOnes w using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => rw [endpointTerms, evalEndpointTerms_single]
    | cons a w =>
      rw [endpointTerms]
      by_cases ha : a = .one
      · subst a
        simp only [↓reduceDIte]
        let N : ℚ := leadingOnes w + 1
        have hn : n = leadingOnes w + 1 := by simpa [leadingOnes] using hcount.symm
        have hN : (N : ℂ) ≠ 0 := by
          unfold N
          push_cast
          exact_mod_cast (Nat.succ_ne_zero (leadingOnes w))
        rw [evalEndpointTerms_append, evalEndpointTerms_scale, evalEndpointTerms_flatMap,
          ih _ (by omega) w rfl]
        have hrest :
            ((insertOneAfterPrefix w).attach.map fun u =>
              evalEndpointTerms z V ((endpointTerms u.val).map
                fun p => (p.1, p.2.1 * (-N⁻¹), p.2.2))).sum =
              ((insertOneAfterPrefix w).map fun u => ((-N⁻¹ : ℚ) : ℂ) * V u).sum := by
          rw [← List.attach_map_val (l := insertOneAfterPrefix w)
            (f := fun u => ((-N⁻¹ : ℚ) : ℂ) * V u)]
          apply congrArg List.sum
          apply List.map_congr_left
          intro u _
          have hu := leadingOnes_of_mem_insertOneAfterPrefix u.property
          have he : (fun p : EndpointTerm => (p.1, p.2.1 * (-N⁻¹), p.2.2)) =
              (fun p : EndpointTerm => (p.1 + 0, p.2.1 * (-N⁻¹), p.2.2)) := rfl
          rw [he, evalEndpointTerms_scale, ih _ (by omega) u.val rfl, pow_zero, mul_one]
        rw [hrest, endpointList_sum_mul]
        have hsh := iterated_mul_iterated hs hx [I5C2Pole.one] w
        rw [shuffle_one_eq] at hsh
        change z * V w = ((List.replicate _ _ ++ insertOneAfterPrefix w).map V).sum at hsh
        rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul] at hsh
        simp only [Rat.cast_inv, Rat.cast_neg, pow_one]
        have hcast : ((leadingOnes w + 1 : ℕ) : ℂ) = (N : ℂ) := by
          unfold N
          push_cast
          rfl
        rw [hcast] at hsh
        rw [neg_mul, ← sub_eq_add_neg]
        rw [show (N : ℂ)⁻¹ * z * V w - (N : ℂ)⁻¹ *
            (List.map V (insertOneAfterPrefix w)).sum =
              (N : ℂ)⁻¹ * (z * V w - (List.map V (insertOneAfterPrefix w)).sum) by ring]
        rw [hsh, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
      · simp only [ha, ↓reduceDIte, evalEndpointTerms_single]

end QED.ThreeLoopD.I5C2Pole
