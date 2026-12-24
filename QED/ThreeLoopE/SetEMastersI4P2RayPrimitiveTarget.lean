/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveGroup
public import QED.ThreeLoopE.SetEMastersI4P2OuterHPL

/-!
# Set (e), master I₄: the harmonic density in the collected form

The quadratic final-coordinate density is written with polynomial
coefficients in the ray variable `z = x / (1 + x)`, over the common
denominator, by weight and power.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Harmonic words with their coefficients: weight of the zeta constant, polynomial in `z`. -/
def i4P2RayTargetTerms : List (List Letter × List (ℕ × List ℤ)) := [
  ([], [(2, [0, 18, 28, -112]), (3, [0, 0, 6, -24]), (4, [0, 0, 76, -76])]),
  ([.zero], [(3, [0, 0, -48, 48])]), ([.zero, .zero], [(0, [0, 0, 34, -52]), (2, [0, 0, 4, -4])]),
  ([.zero, .zero, .zero], [(0, [0, 0, 36, -36])]),
  ([.zero, .zero, .zero, .zero], [(0, [0, 0, 28, -28])]),
  ([.zero, .zero, .zero, .negOne], [(0, [0, -48, 156, -108])]),
  ([.zero, .zero, .negOne], [(0, [0, 12, -18, -36])]),
  ([.zero, .zero, .negOne, .zero], [(0, [0, -20, 8, 12])]),
  ([.zero, .zero, .negOne, .negOne], [(0, [0, 40, -64, 24])]),
  ([.zero, .zero, .one, .zero], [(0, [0, -12, 108, -96])]),
  ([.zero, .negOne], [(0, [0, 98, -212]), (2, [0, 8, 40, -48])]),
  ([.zero, .negOne, .zero], [(0, [18, -36, -54, 60])]),
  ([.zero, .negOne, .zero, .zero], [(0, [0, -16, 16])]),
  ([.zero, .negOne, .zero, .negOne], [(0, [0, 68, -116, 48])]),
  ([.zero, .negOne, .negOne], [(0, [-36, 132, -72])]),
  ([.zero, .negOne, .negOne, .zero], [(0, [0, 20, 28, -48])]),
  ([.zero, .negOne, .negOne, .negOne], [(0, [0, -88, 88])]),
  ([.zero, .one], [(2, [0, -56, 176, -120])]), ([.zero, .one, .zero], [(0, [-18, 60, -24, -48])]),
  ([.zero, .one, .zero, .zero], [(0, [0, -8, 32, -24])]),
  ([.zero, .one, .zero, .negOne], [(0, [0, -80, 224, -144])]),
  ([.zero, .one, .one, .zero], [(0, [0, -96, 288, -192])]), ([.negOne], [(2, [6, -12])]),
  ([.negOne, .zero], [(0, [66, -150, 36])]), ([.negOne, .zero, .negOne], [(0, [-30, 60])]),
  ([.negOne, .negOne], [(0, [-114, 228])]), ([.negOne, .negOne, .zero], [(0, [-30, 60])]),
  ([.negOne, .negOne, .negOne], [(0, [60, -120])]),
  ([.one], [(2, [-24, 84, -84]), (3, [0, 4, -4])]), ([.one, .zero], [(0, [-66, 264, -264])]),
  ([.one, .zero, .zero], [(0, [0, -12, 12])]), ([.one, .zero, .zero, .zero], [(0, [0, -12, 12])]),
  ([.one, .zero, .zero, .negOne], [(0, [0, 8, -8])]),
  ([.one, .zero, .negOne], [(0, [-48, 216, -216])]),
  ([.one, .zero, .negOne, .zero], [(0, [0, 16, -16])]),
  ([.one, .zero, .negOne, .negOne], [(0, [0, -32, 32])]), ([.one, .one], [(2, [0, 8, -8])]),
  ([.one, .one, .zero], [(0, [-48, 192, -192])]), ([.one, .one, .zero, .zero], [(0, [0, 8, -8])]),
  ([.one, .one, .zero, .negOne], [(0, [0, -16, 16])])]

/-- The collected form of a list of terms, by weight from four downwards. -/
def i4P2RayTarget (L : List (List Letter × List (ℕ × List ℤ))) : I4P2RayGraded :=
  L.foldr (fun q G => q.2.foldr (fun r G =>
    (I4P2RayGraded.pad (4 - (q.1.length + r.1))
      [.ofInt r.2 (.leaf 1 (q.1.map .harmonic))]).add G) G) []

private theorem i4_p2_ray_target_value (z x : ℝ) (L : List (List Letter × List (ℕ × List ℤ)))
    (h : (L.all fun q => q.2.all fun r => Nat.ble (q.1.length + r.1) 4) = true) :
    (i4P2RayTarget L).value z x 4 = (L.map fun q =>
      (q.2.map fun r => I4P2RayPoly.intValue z r.2 * i4P2RayZeta r.1).sum * hpl q.1 x).sum := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    obtain ⟨w, R⟩ := q
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.sum_cons, ← ih h.2]
    have hR := h.1
    clear ih h
    change I4P2RayGraded.value z x 4 (R.foldr _ (i4P2RayTarget L)) = _
    induction R with
    | nil => simp
    | cons r R ih =>
      simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hR
      have hp := I4P2RayGraded.value_pad z x (4 - (w.length + r.1)) (w.length + r.1)
        [.ofInt r.2 (.leaf 1 (w.map .harmonic))]
      rw [Nat.add_sub_cancel' hR.1] at hp
      have hl := I4P2RayTree.value_leaf 1 r.1 (w.map .harmonic) x
      rw [List.length_map, i4_ray_word_harmonic] at hl
      rw [List.foldr_cons, I4P2RayGraded.value_add, ih hR.2, hp, List.map_cons, List.sum_cons]
      simp only [I4P2RayGraded.value, I4P2RayPoly.value_ofInt, hl]
      push_cast
      ring

/-- The collected form is the harmonic density times the common denominator. -/
theorem i4_p2_ray_target_density {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (i4P2RayTarget i4P2RayTargetTerms).value (i4OuterHalfMap x) x 4 =
      x ^ 2 * (1 - x) / (1 + x) ^ 3 * i4P2HPLDensity x := by
  have h₀ : x ≠ 0 := hx.1.ne'
  have h₁ : x - 1 ≠ 0 := by linarith [hx.2]
  have h₂ : 1 + x ≠ 0 := by linarith [hx.1]
  rw [i4_p2_ray_target_value _ _ _ (by decide +kernel)]
  simp only [i4P2RayTargetTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, I4P2RayPoly.intValue, i4P2RayZeta, i4OuterHalfMap, i4P2HPLDensity, add_assoc,
    mul_add (x ^ 2 * (1 - x) / (1 + x) ^ 3)]
  iterate 39 (refine congrArg₂ (HAdd.hAdd : ℝ → ℝ → ℝ) ?_ ?_; swap)
  all_goals
    rw [← mul_assoc]
    refine congrArg (fun c : ℝ => c * _) ?_
    push_cast
    field_simp
    ring

end QED.ThreeLoopE

end
