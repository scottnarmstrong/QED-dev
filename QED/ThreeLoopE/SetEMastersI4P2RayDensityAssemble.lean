/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityGroup
public import QED.ThreeLoopE.SetEMastersI4P2OuterScalePoly
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues

/-!
# Set (e), master I₄: the closed scale integral as a word combination

The section moments are linear in `1`, `z / p` and `(1 - z) / p` with word
coefficients. Partial fractions in `p` and `z` then collect the closed
scale integral into finitely many rational prefactors, each multiplying a
computable combination of words.
-/

@[expose] public section

open Set Real QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- Rational factors in `p`: `1`, `p`, `1 / (p - z)`, `1 / (p - (1 - z))`, `1 / (p - 1)`. -/
inductive I4P2PPart where
  | one
  | lin
  | left
  | right
  | unit
  deriving DecidableEq

/-- Rational factors in `z`: `1 / z`, `1 / z ^ 2`, `1 / (1 - z)`, `1 / (1 - z) ^ 2`,
`1 / (1 - 2 z)`. -/
inductive I4P2ZPart where
  | z1
  | z2
  | c1
  | c2
  | q1
  deriving DecidableEq

/-- Evaluate a factor in `p`. -/
noncomputable def I4P2PPart.value (z p : ℝ) : I4P2PPart → ℝ
  | .one => 1
  | .lin => p
  | .left => 1 / (p - z)
  | .right => 1 / (p - (1 - z))
  | .unit => 1 / (p - 1)

/-- Evaluate a factor in `z`. -/
noncomputable def I4P2ZPart.value (z : ℝ) : I4P2ZPart → ℝ
  | .z1 => 1 / z
  | .z2 => 1 / z ^ 2
  | .c1 => 1 / (1 - z)
  | .c2 => 1 / (1 - z) ^ 2
  | .q1 => 1 / (1 - 2 * z)

/-- Position of a factor in `p`. -/
def I4P2PPart.index : I4P2PPart → ℕ
  | .one => 0
  | .lin => 1
  | .left => 2
  | .right => 3
  | .unit => 4

/-- Position of a factor in `z`. -/
def I4P2ZPart.index : I4P2ZPart → ℕ
  | .z1 => 0
  | .z2 => 1
  | .c1 => 2
  | .c2 => 3
  | .q1 => 4

/-- Word combinations with rational prefactors. -/
abbrev I4P2Density := List ((I4P2PPart × I4P2ZPart) × I4P2Words)

/-- A literal term with coefficient `n / d`. -/
def i4P2Term (pi zeta : ℕ) (ray : List I4P2RayLetter) (word : List I4OuterRoot) (n : ℤ)
    (d : ℕ) : I4P2Key × ℚ :=
  (⟨pi, zeta, ray, word⟩, mkRat n d)

/-- The three coordinates of the section moments: `1`, `z / p` and `(1 - z) / p`. -/
inductive I4P2Coordinate where
  | one
  | left
  | right

/-- Evaluate a section coordinate. -/
noncomputable def I4P2Coordinate.value (z p : ℝ) : I4P2Coordinate → ℝ
  | .one => 1
  | .left => z / p
  | .right => (1 - z) / p

/-- Partial fractions of a group prefactor times a section coordinate. -/
def i4P2PartialFractions : I4P2Group → I4P2Coordinate → List ((I4P2PPart × I4P2ZPart) × ℚ)
  | .main, .one => [((.left, .c1), 1), ((.left, .q1), -2), ((.right, .q1), 2), ((.right, .z1), 1)]
  | .main, .left =>
    [((.left, .c1), 1), ((.left, .q1), -2), ((.right, .c1), -1), ((.right, .q1), 2)]
  | .main, .right =>
    [((.left, .q1), -2), ((.left, .z1), -1), ((.right, .q1), 2), ((.right, .z1), 1)]
  | .pole, .one => [((.lin, .c1), 12), ((.lin, .c2), 6), ((.lin, .z1), 12), ((.lin, .z2), 6)]
  | .pole, .left => [((.one, .c1), 6), ((.one, .c2), 6), ((.one, .z1), 6)]
  | .pole, .right => [((.one, .c1), 6), ((.one, .z1), 6), ((.one, .z2), 6)]
  | .unit, .one =>
    [((.one, .c1), -12), ((.one, .c2), -6), ((.one, .z1), -12), ((.one, .z2), -6),
      ((.unit, .c1), -12), ((.unit, .c2), -6), ((.unit, .z1), -12), ((.unit, .z2), -6)]
  | .unit, .left => [((.unit, .c1), -6), ((.unit, .c2), -6), ((.unit, .z1), -6)]
  | .unit, .right => [((.unit, .c1), -6), ((.unit, .z1), -6), ((.unit, .z2), -6)]
  | .prod, .one =>
    [((.left, .c1), 6), ((.left, .c2), 6), ((.left, .q1), -12), ((.one, .c1), 12),
      ((.one, .c2), 6), ((.one, .z1), 12), ((.one, .z2), 6), ((.right, .q1), 12),
      ((.right, .z1), 6), ((.right, .z2), 6)]
  | .prod, .left =>
    [((.left, .c1), 6), ((.left, .c2), 6), ((.left, .q1), -12), ((.right, .q1), 12),
      ((.right, .z1), 6)]
  | .prod, .right =>
    [((.left, .c1), 6), ((.left, .q1), -12), ((.right, .q1), 12), ((.right, .z1), 6),
      ((.right, .z2), 6)]
  | .left, .one => [((.left, .c2), 6), ((.one, .c1), 6), ((.one, .c2), 6), ((.one, .z1), 6)]
  | .left, .left => [((.left, .c2), 6)]
  | .left, .right => [((.left, .c1), 6), ((.left, .z1), 6)]
  | .right, .one => [((.one, .c1), 6), ((.one, .z1), 6), ((.one, .z2), 6), ((.right, .z2), 6)]
  | .right, .left => [((.right, .c1), 6), ((.right, .z1), 6)]
  | .right, .right => [((.right, .z2), 6)]

private theorem partial_fractions (m : I4P2Group) (k : I4P2Coordinate) {z p : ℝ} (hz : z ≠ 0)
    (hc : 1 - z ≠ 0) (hq : 1 - 2 * z ≠ 0) (hp : p ≠ 0) (hL : p - z ≠ 0) (hR : p - (1 - z) ≠ 0)
    (h1 : p - 1 ≠ 0) :
    m.factor z p * k.value z p =
      ((i4P2PartialFractions m k).map fun q =>
        (q.2 : ℝ) * (q.1.1.value z p * q.1.2.value z)).sum := by
  have h1' : 1 - p ≠ 0 := by
    intro h
    exact h1 (by linear_combination -h)
  cases m <;> cases k <;>
    simp only [I4P2Group.factor, I4P2Coordinate.value, i4P2PartialFractions, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, I4P2PPart.value, I4P2ZPart.value] <;>
    generalize hq' : 1 - 2 * z = q at hq ⊢ <;> push_cast <;> field_simp <;> subst hq' <;> ring

namespace I4P2Words

/-- The argument `z / p`. -/
def upper : I4P2Argument := ⟨⟨false, 1, 0, 0, 0⟩, -1, 0, 0, 0, 0⟩

/-- The argument `1 - z / p`. -/
def upperComp : I4P2Argument := ⟨⟨false, 0, 0, 0, 0⟩, -1, 0, 1, 0, 0⟩

/-- The argument `(1 - z) / p`. -/
def lower : I4P2Argument := ⟨⟨false, 0, 1, 0, 0⟩, -1, 0, 0, 0, 0⟩

/-- The argument `1 - (1 - z) / p`. -/
def lowerComp : I4P2Argument := ⟨⟨false, 0, 0, 0, 0⟩, -1, 0, 0, 1, 0⟩

section Sections

variable (j : I4ReciprocalSector)

/-- Coefficient of a coordinate in the first section moment. -/
def logCoefficient (x y : I4P2Argument) : I4P2Words :=
  add (add (argLog j x) (argLog j y)) (const (-2))

/-- Coefficient of a coordinate in the second section moment. -/
def squareCoefficient (x y : I4P2Argument) : I4P2Words :=
  let l := argLog j x
  let m := argLog j y
  add (add (mul l l) (add (smul (-4) l) (const 8)))
    (add (mul m m) (add (smul (-4) m) (smul 2 (mul l m))))

/-- Endpoint part of the second section moment. -/
def squareEndpoint (x y : I4P2Argument) : I4P2Words :=
  let m := argLog j y
  add (add (smul (-1) (mul m m)) (smul 4 m)) (add (const (-2)) (smul 2 (argDilog j y x)))

/-- Coordinates of the section width. -/
def sectionWidth : I4P2Coordinate → I4P2Words
  | .one => match j with
    | .zeroProd | .prodLeft => const 1
    | .leftRight => []
    | .rightOne => const (-1)
  | .left => match j with
    | .zeroProd | .prodLeft => []
    | .leftRight | .rightOne => const 1
  | .right => match j with
    | .rightOne => const 1
    | _ => []

/-- Coordinates of the first section moment. -/
def sectionLog : I4P2Coordinate → I4P2Words
  | .one => match j with
    | .zeroProd | .prodLeft => const (-2)
    | .leftRight => smul (-1) (argLog j upperComp)
    | .rightOne => add (smul (-1) (add (argLog j upperComp) (argLog j lowerComp))) (const 2)
  | .left => match j with
    | .zeroProd | .prodLeft => []
    | .leftRight | .rightOne => logCoefficient j upper upperComp
  | .right => match j with
    | .rightOne => logCoefficient j lower lowerComp
    | _ => []

/-- Coordinates of the second section moment. -/
def sectionSquare : I4P2Coordinate → I4P2Words
  | .one => match j with
    | .zeroProd | .prodLeft => add (const 8) (piSq (-1 / 3))
    | .leftRight => add (squareEndpoint j upper upperComp) (add (const 2) (piSq (-1 / 3)))
    | .rightOne => sub (squareEndpoint j upper upperComp)
        (add (squareCoefficient j lower lowerComp) (squareEndpoint j lowerComp lower))
  | .left => match j with
    | .zeroProd | .prodLeft => []
    | .leftRight | .rightOne => squareCoefficient j upper upperComp
  | .right => match j with
    | .rightOne => squareCoefficient j lower lowerComp
    | _ => []

/-- Coordinate of a paired word triple. -/
def sectionTerm (T : I4P2Triple) (k : I4P2Coordinate) : I4P2Words :=
  add (sub (mul (sectionWidth j k) T.width) (mul (sectionLog j k) T.moment))
    (mul (sectionSquare j k) T.square)

end Sections

private theorem dilog_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Li₂ x = i4RealDilog x := by
  rw [i4RealDilog, ite_eq_left hx.2, dilogI_eq_Li₂ ⟨by linarith [hx.1], hx.2⟩]

section Sound

variable {j : I4ReciprocalSector} {z p : ℝ}

private theorem argument_values (hp : p ≠ 0) :
    upper.value z p = z / p ∧ upperComp.value z p = 1 - z / p ∧
      lower.value z p = (1 - z) / p ∧ lowerComp.value z p = 1 - (1 - z) / p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [upper, upperComp, lower, lowerComp, I4P2Argument.value, I4P2RayMonomial.value,
      I4P2RayMonomial.sign] <;> field_simp

private theorem upper_complement : Complement j upperComp upper := by
  intro z p hz hp
  obtain ⟨h1, h2, -, -⟩ := argument_values (z := z) (I4P2Argument.factors_ne j hz hp).1
  rw [h1, h2]
  ring

private theorem lower_complement : Complement j lower lowerComp := by
  intro z p hz hp
  obtain ⟨-, -, h1, h2⟩ := argument_values (z := z) (I4P2Argument.factors_ne j hz hp).1
  rw [h1, h2]

variable (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))

include hz hp

private theorem section_values :
    i4ScaleWidth z p = eval j z p (sectionWidth j .one) +
        z / p * eval j z p (sectionWidth j .left) +
        (1 - z) / p * eval j z p (sectionWidth j .right) ∧
      i4ScaleJ z p = eval j z p (sectionLog j .one) +
        z / p * eval j z p (sectionLog j .left) +
        (1 - z) / p * eval j z p (sectionLog j .right) ∧
      i4ScaleJ₂ z p = eval j z p (sectionSquare j .one) +
        z / p * eval j z p (sectionSquare j .left) +
        (1 - z) / p * eval j z p (sectionSquare j .right) := by
  have h0 := (i4_outer_sector_point_mem_unit j hz hp).1
  obtain ⟨u1, u2, v1, v2⟩ := argument_values (z := z) h0.ne'
  have hmom := i4_p2_outer_section_moments j hz hp
  have hlow := i4_p2_outer_low_section_moments j (hz := hz) (hp := hp)
  have eU := eval_dilog hz hp (upper_complement (j := j))
  have eL := eval_dilog hz hp (lower_complement (j := j))
  rw [u2] at eU
  rw [v1] at eL
  cases j
  · obtain ⟨h1, h2, h3⟩ := hlow (Or.inl rfl)
    simp only [h1, h2, h3, sectionWidth, sectionLog, sectionSquare, eval_add, eval_const,
      eval_piSq, eval_nil]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · obtain ⟨h1, h2, h3⟩ := hlow (Or.inr rfl)
    simp only [h1, h2, h3, sectionWidth, sectionLog, sectionSquare, eval_add, eval_const,
      eval_piSq, eval_nil]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · have ht : 1 - z / p ∈ Ioo (0 : ℝ) 1 := by
      have : z / p < 1 := (div_lt_one₀ h0).2 hp.1
      exact ⟨by linarith, by linarith [div_pos hz.1 h0]⟩
    obtain ⟨h1, h2, h3⟩ := hmom
    rw [h1, h2, h3]
    simp only [I4ReciprocalSector.sectionLower, I4ReciprocalSector.sectionUpper, sectionWidth,
      sectionLog, sectionSquare, logCoefficient, squareCoefficient, squareEndpoint, eval_add,
      eval_smul, eval_const, eval_piSq, eval_nil, eval_mul hz hp, eval_log hz hp, eU, u1, u2,
      i4P2SectionLog, i4P2SectionLogSq, i4P2LogPrim, i4P2LogSqPrim, i4P2ReflectedMixedPrim,
      dilog_eq ht, sub_zero, log_one, Li₂_one, log_zero]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · have ht : 1 - z / p ∈ Ioo (0 : ℝ) 1 := by
      have : z < p := lt_trans (by change z < 1 - z; linarith [hz.2]) hp.1
      have : z / p < 1 := (div_lt_one₀ h0).2 this
      exact ⟨by linarith, by linarith [div_pos hz.1 h0]⟩
    have hu : (1 - z) / p ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hz.2]) h0, (div_lt_one₀ h0).2 hp.1⟩
    obtain ⟨h1, h2, h3⟩ := hmom
    rw [h1, h2, h3]
    simp only [I4ReciprocalSector.sectionLower, I4ReciprocalSector.sectionUpper, sectionWidth,
      sectionLog, sectionSquare, logCoefficient, squareCoefficient, squareEndpoint, eval_add,
      eval_sub, eval_smul, eval_const, eval_mul hz hp, eval_log hz hp, eU, eL, u1, u2, v1, v2,
      i4P2SectionLog, i4P2SectionLogSq, i4P2LogPrim, i4P2LogSqPrim, i4P2ReflectedMixedPrim,
      sub_sub_cancel, dilog_eq ht, dilog_eq hu]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem eval_sectionTerm (T : I4P2Triple) :
    T.eval j z p = I4P2Coordinate.one.value z p * eval j z p (sectionTerm j T .one) +
      I4P2Coordinate.left.value z p * eval j z p (sectionTerm j T .left) +
      I4P2Coordinate.right.value z p * eval j z p (sectionTerm j T .right) := by
  obtain ⟨h1, h2, h3⟩ := section_values hz hp
  rw [I4P2Triple.eval, h1, h2, h3]
  simp only [sectionTerm, eval_add, eval_sub, eval_mul hz hp, I4P2Coordinate.value]
  ring

end Sound

end I4P2Words

namespace I4P2Density

/-- Evaluate a word density at a physical point of a sector. -/
noncomputable def value (j : I4ReciprocalSector) (z p : ℝ) (D : I4P2Density) : ℝ :=
  (D.map fun q => (q.1.1.value z p * q.1.2.value z) * I4P2Words.eval j z p q.2).sum

/-- Add a word combination to the group of a rational prefactor. -/
def insert (a : I4P2PPart × I4P2ZPart) (E : I4P2Words) : I4P2Density → I4P2Density
  | [] => [(a, E)]
  | q :: D =>
    bif Nat.beq a.1.index q.1.1.index && Nat.beq a.2.index q.1.2.index then
      (q.1, I4P2Words.add E q.2) :: D
    else bif Nat.blt (5 * a.1.index + a.2.index) (5 * q.1.1.index + q.1.2.index) then
      (a, E) :: q :: D
    else q :: insert a E D

/-- Add a word combination multiplied by a sum of rational prefactors. -/
def addTerm (r : List ((I4P2PPart × I4P2ZPart) × ℚ)) (E : I4P2Words) (D : I4P2Density) :
    I4P2Density :=
  r.foldr (fun q D => insert q.1 (I4P2Words.smul q.2 E) D) D

/-- Add the three section coordinates of a group. -/
def addGroup (j : I4ReciprocalSector) (m : I4P2Group) (D : I4P2Density) : I4P2Density :=
  let T := m.triple j
  addTerm (i4P2PartialFractions m .one) (I4P2Words.sectionTerm j T .one)
    (addTerm (i4P2PartialFractions m .left) (I4P2Words.sectionTerm j T .left)
      (addTerm (i4P2PartialFractions m .right) (I4P2Words.sectionTerm j T .right) D))

/-- Remove the rational prefactors without terms. -/
def prune : I4P2Density → I4P2Density
  | [] => []
  | (_, []) :: D => prune D
  | (a, e :: E) :: D => (a, e :: E) :: prune D

/-- The word density of the closed scale integral, computed from the scale moments. -/
def compute (j : I4ReciprocalSector) : I4P2Density :=
  prune (addGroup j .main (addGroup j .pole (addGroup j .unit (addGroup j .prod
    (addGroup j .left (addGroup j .right []))))))

section Value

variable (j : I4ReciprocalSector) (z p : ℝ)

private theorem index_eq {a b : I4P2PPart × I4P2ZPart}
    (h : (Nat.beq a.1.index b.1.index && Nat.beq a.2.index b.2.index) = true) : a = b := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  revert h
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide

theorem value_insert (a : I4P2PPart × I4P2ZPart) (E : I4P2Words) (D : I4P2Density) :
    value j z p (insert a E D) =
      (a.1.value z p * a.2.value z) * I4P2Words.eval j z p E + value j z p D := by
  induction D with
  | nil => rfl
  | cons q D ih =>
    have hc (r : (I4P2PPart × I4P2ZPart) × I4P2Words) (D : I4P2Density) :
        value j z p (r :: D) =
          (r.1.1.value z p * r.1.2.value z) * I4P2Words.eval j z p r.2 + value j z p D := rfl
    unfold insert
    cases h : Nat.beq a.1.index q.1.1.index && Nat.beq a.2.index q.1.2.index
    · cases Nat.blt (5 * a.1.index + a.2.index) (5 * q.1.1.index + q.1.2.index)
      · simp only [Bool.cond_false, hc, ih]
        ring
      · rfl
    · simp only [Bool.cond_true, hc, I4P2Words.eval_add, index_eq h]
      ring

theorem value_addTerm (r : List ((I4P2PPart × I4P2ZPart) × ℚ)) (E : I4P2Words)
    (D : I4P2Density) :
    value j z p (addTerm r E D) =
      (r.map fun q => (q.2 : ℝ) * (q.1.1.value z p * q.1.2.value z)).sum *
        I4P2Words.eval j z p E + value j z p D := by
  induction r with
  | nil => simp [addTerm]
  | cons q r ih =>
    change value j z p (insert q.1 (I4P2Words.smul q.2 E) (addTerm r E D)) = _
    rw [value_insert, ih, I4P2Words.eval_smul, List.map_cons, List.sum_cons]
    ring

theorem value_prune : ∀ D : I4P2Density, value j z p (prune D) = value j z p D
  | [] => rfl
  | (a, []) :: D => by
    have h : value j z p ((a, []) :: D) =
        (a.1.value z p * a.2.value z) * I4P2Words.eval j z p [] + value j z p D := rfl
    rw [prune, value_prune D, h, I4P2Words.eval_nil, mul_zero, zero_add]
  | (a, e :: E) :: D => congrArg
      ((a.1.value z p * a.2.value z) * I4P2Words.eval j z p (e :: E) + ·) (value_prune D)

variable {j z p} (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))

include hz hp

theorem value_addGroup (m : I4P2Group) (D : I4P2Density) :
    value j z p (addGroup j m D) =
      m.factor z p * (m.triple j).eval j z p + value j z p D := by
  obtain ⟨h0, -, hL, hR, h1⟩ := I4P2Argument.factors_ne j hz hp
  have H (k : I4P2Coordinate) := partial_fractions m k hz.1.ne' (by linarith [hz.2])
    (by linarith [hz.2]) h0 hL hR h1
  rw [I4P2Words.eval_sectionTerm hz hp, addGroup]
  rw [value_addTerm, value_addTerm, value_addTerm, ← H, ← H, ← H]
  ring

theorem value_compute : value j z p (compute j) = i4P2ScaleClosed z p := by
  rw [i4_p2_closed_eq_groups j hz hp, compute, value_prune]
  simp only [value_addGroup hz hp]
  rw [show value j z p [] = 0 from rfl]
  ring

end Value

/-- Equality test for word combinations. -/
def sameWords : I4P2Words → I4P2Words → Bool
  | [], [] => true
  | a :: E, b :: F => a.1.same b.1 && (decide (a.2 = b.2) && sameWords E F)
  | _, _ => false

/-- Equality test for word densities. -/
def same : I4P2Density → I4P2Density → Bool
  | [], [] => true
  | a :: D, b :: G => (Nat.beq a.1.1.index b.1.1.index && Nat.beq a.1.2.index b.1.2.index) &&
      (sameWords a.2 b.2 && same D G)
  | _, _ => false

theorem eq_of_sameWords : ∀ {E F : I4P2Words}, sameWords E F = true → E = F
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameWords] at h
  | _ :: _, [], h => by simp [sameWords] at h
  | a :: E, b :: F, h => by
    simp only [sameWords, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Prod.ext (I4P2Key.eq_of_same h.1) h.2.1, eq_of_sameWords h.2.2]

theorem eq_of_same : ∀ {D G : I4P2Density}, same D G = true → D = G
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [same] at h
  | _ :: _, [], h => by simp [same] at h
  | a :: D, b :: G, h => by
    simp only [same, Bool.and_eq_true] at h
    rw [Prod.ext (index_eq (by simpa using h.1)) (eq_of_sameWords h.2.1), eq_of_same h.2.2]

end I4P2Density

end QED.ThreeLoopE

end
