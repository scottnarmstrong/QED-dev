/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensity
public import QED.ThreeLoopE.SetEMastersI4P2RayDensityTree
public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveGroup

/-!
# Set (e), master I₄: sector integrals of a word density

A word density of the closed scale integral is converted to groups with
integer coefficients over the common denominator in `z`. Its integral over
the sector is then a computable combination of ray words.
-/

@[expose] public section

open Set Real MeasureTheory QED.Polylog

namespace QED.ThreeLoopE

/-- The common denominator in `z`. -/
noncomputable def i4P2RayDenom (z : ℝ) : ℝ := z ^ 2 * (1 - z) ^ 2 * (1 - 2 * z)

/-- Numerator of a rational factor over the common denominator. -/
def I4P2ZPart.numer : I4P2ZPart → List ℤ
  | .z1 => [0, 1, -4, 5, -2]
  | .z2 => [1, -4, 5, -2]
  | .c1 => [0, 0, 1, -3, 2]
  | .c2 => [0, 0, 1, -2]
  | .q1 => [0, 0, 1, -2, 1]

private theorem i4_p2_ray_numer (q : I4P2ZPart) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    I4P2RayPoly.intValue z q.numer = i4P2RayDenom z * q.value z := by
  have h₀ : z ≠ 0 := hz.1.ne'
  have h₁ : 1 - z ≠ 0 := by linarith [hz.2]
  have h₂ : 1 - 2 * z ≠ 0 := by linarith [hz.2]
  cases q <;> simp only [I4P2ZPart.numer, I4P2RayPoly.intValue, i4P2RayDenom, I4P2ZPart.value]
  all_goals
    generalize hs : 1 - 2 * z = s at h₂ ⊢
    push_cast
    field_simp
    subst hs
    ring

/-- The outer part of a density factor in `p`. -/
def I4P2PPart.toPart : I4P2PPart → I4P2RayPart
  | .one => .one
  | .lin => .lin
  | .left => .pole .left
  | .right => .pole .right
  | .unit => .pole .one

private theorem i4_p2_ray_part_value (q : I4P2PPart) (z p : ℝ) :
    q.toPart.value z p = q.value z p := by
  cases q <;> simp [I4P2PPart.toPart, I4P2RayPart.value, I4P2PPart.value, I4OuterRoot.value]

namespace I4P2Key

/-- Multiple of the zeta constant given by powers of `π ^ 2` and `ζ(3)`. -/
def const (k : I4P2Key) : ℤ :=
  match k.pi, k.zeta with
  | 0, 0 => 1
  | 1, 0 => 6
  | 2, 0 => 360
  | 0, 1 => 1
  | _, _ => 0

/-- Weight of the zeta constant. -/
def constWeight (k : I4P2Key) : ℕ := 2 * k.pi + 3 * k.zeta

/-- Numerator of an integral coefficient, including the constant and the signs. -/
def coeff (k : I4P2Key) (q : ℚ) : ℤ :=
  i4P2RaySign k.ray * (k.const * q.num / q.den)

/-- The constant is in the table and the coefficient is integral. -/
def valid (k : I4P2Key) (q : ℚ) : Bool :=
  !decide (k.const = 0) && decide (k.const * q.num % q.den = 0)

private theorem const_value {k : I4P2Key} (h : k.const ≠ 0) :
    k.const * i4P2RayZeta k.constWeight = (π ^ 2) ^ k.pi * zeta3 ^ k.zeta := by
  obtain ⟨a, b, u, w⟩ := k
  unfold const at h ⊢
  dsimp only at h ⊢
  split at h
  all_goals simp only [ne_eq, not_true_eq_false] at h
  all_goals simp [constWeight, i4P2RayZeta]
  all_goals ring

private theorem coeff_value {k : I4P2Key} {q : ℚ} (h : k.valid q = true) :
    (k.coeff q : ℝ) * i4P2RayZeta k.constWeight =
      i4P2RaySign k.ray *
        (q * ((π ^ 2) ^ k.pi * zeta3 ^ k.zeta)) := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  have hd : ((k.const * q.num / q.den : ℤ) : ℝ) = k.const * q := by
    have hq : ((q.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero h.2) hq, Rat.cast_def]
    push_cast
    ring
  rw [coeff, Int.cast_mul, hd, ← const_value h.1]
  ring

/-- The group of one density term. -/
def group (a : I4P2PPart × I4P2ZPart) (k : I4P2Key) (q : ℚ) : I4P2RayGroup where
  part := a.1.toPart
  word := k.word
  weight := k.ray.length + k.constWeight
  coeff := .ofInt a.2.numer (.leaf (k.coeff q) (k.ray.map I4P2RayLetter.toRay))

private theorem group_value (a : I4P2PPart × I4P2ZPart) {k : I4P2Key} {q : ℚ}
    (h : k.valid q = true) {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (x : ℝ) :
    (group a k q).coeff.value (group a k q).weight z x = i4P2RayDenom z * a.2.value z *
      (q * ((π ^ 2) ^ k.pi * zeta3 ^ k.zeta * i4OuterWord i4P2RayKernel .zero k.ray x)) := by
  have hl := I4P2RayTree.value_leaf (k.coeff q) k.constWeight (k.ray.map I4P2RayLetter.toRay) x
  rw [List.length_map, coeff_value h] at hl
  simp only [group, I4P2RayPoly.value_ofInt, hl, i4_p2_ray_numer _ hz, i4_p2_ray_word_toRay]
  ring

end I4P2Key

namespace I4P2Density

/-- All coefficients of a density are integral over the zeta constants. -/
def integral (D : I4P2Density) : Bool := D.all fun e => e.2.all fun q => q.1.valid q.2

/-- The groups of a word density. -/
def groups (D : I4P2Density) : List I4P2RayGroup :=
  D.foldr (fun e L => e.2.foldr (fun q L => (q.1.group e.1 q.2).insert L) L) []

private theorem pair_groups {D : I4P2Density} (h : D.integral = true) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (x : ℝ) (Φ : I4P2RayPart → List I4OuterRoot → ℝ) :
    I4P2RayGroup.pair z x Φ D.groups = i4P2RayDenom z * (D.map fun e => e.1.2.value z *
      (e.2.map fun q => q.2 * ((π ^ 2) ^ q.1.pi * zeta3 ^ q.1.zeta *
        i4OuterWord i4P2RayKernel .zero q.1.ray x) * Φ e.1.1.toPart q.1.word).sum).sum := by
  induction D with
  | nil => simp [groups, I4P2RayGroup.pair]
  | cons e D ih =>
    obtain ⟨a, E⟩ := e
    simp only [integral, List.all_cons, Bool.and_eq_true] at h
    have hD := ih h.2
    have hE := h.1
    rw [List.map_cons, List.sum_cons, mul_add, ← hD]
    clear ih hD h
    change I4P2RayGroup.pair z x Φ (E.foldr _ (groups D)) = _
    induction E with
    | nil => simp
    | cons q E ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hE
      rw [List.foldr_cons, I4P2RayGroup.pair_insert, ih hE.2, I4P2Key.group_value a hE.1 hz,
        List.map_cons, List.sum_cons]
      simp only [I4P2Key.group]
      ring

/-- **Sector integral of a word density.** Sixteen times the common denominator times the
integral over a sector is the value of the computed combination of ray words. -/
theorem sector_integral (j : I4ReciprocalSector) {D : I4P2Density} (hD : D.integral = true)
    (hg : D.groups.all I4P2RayGroup.valid = true) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hz : i4OuterHalfMap x ∈ Ioo 0 (1 / 2)) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (j.start.value (i4OuterHalfMap x))
      (j.finish.value (i4OuterHalfMap x)))
    (hf : ∀ p ∈ Ioo (j.start.value (i4OuterHalfMap x)) (j.finish.value (i4OuterHalfMap x)),
      f p = D.value j (i4OuterHalfMap x) p) :
    (I4P2RayGroup.total j D.groups).value (i4OuterHalfMap x) x 4 =
      16 * (i4P2RayDenom (i4OuterHalfMap x) *
        ∫ p in (j.start.value (i4OuterHalfMap x))..(j.finish.value (i4OuterHalfMap x)), f p) := by
  rw [I4P2RayGroup.total_value j hg hx]
  have hX : i4OuterHalfMap x / (1 - i4OuterHalfMap x) = x := by
    have : 1 + x ≠ 0 := by linarith [hx.1]
    unfold i4OuterHalfMap
    field_simp
    ring
  generalize i4OuterHalfMap x = z at *
  have hL := i4_outer_sector_start_lt_finish j hz
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  let T : I4P2RayTerms := D.groups.map fun g => (g.part, g.coeff.value g.weight z x, g.word)
  have hT := i4_p2_ray_terms_integral j hz T (hi.const_mul (i4P2RayDenom z)) fun t ht => by
    set p := j.start.value z + (j.finish.value z - j.start.value z) * t with hp
    have hm : p ∈ Ioo (j.start.value z) (j.finish.value z) := by
      constructor <;> nlinarith [ht.1, ht.2]
    have ht' : j.point z p = t := by
      rw [I4ReciprocalSector.point, hp, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (sub_pos.mpr hL).ne']
    have h := pair_groups hD hz x fun k w =>
      k.value z p * i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish w t
    simp only [T, I4P2RayTerms.value, List.map_map, Function.comp_def, ← hp]
    simp only [I4P2RayGroup.pair, ← mul_assoc] at h
    rw [h, hf p hm]
    congr 1
    simp only [value, I4P2Words.eval, I4P2Words.value, I4P2Key.value, hX, ht',
      i4_p2_ray_part_value]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    ring
  rw [hT]
  simp only [T, List.map_map, Function.comp_def]

end I4P2Density

end QED.ThreeLoopE

end
