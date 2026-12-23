/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityArgument
public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafSign
import QED.ThreeLoopE.SetEMastersI4OuterExactSpecialValues
import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog

/-!
# Set (e), master I₄: computable word combinations on a sector

A term is a rational multiple of powers of `π ^ 2` and `ζ(3)`, a ray word
at `x = z / (1 - z)` and a reciprocal word of the outer sector. The
operations keep the terms sorted, so that a finite identity between
polylogarithms of monomial arguments reduces to a computation.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Transcendental part of a term: powers of `π ^ 2` and `ζ(3)`, a ray word, a sector word. -/
structure I4P2Key where
  pi : ℕ
  zeta : ℕ
  ray : List I4P2RayLetter
  word : List I4OuterRoot

/-- Finite rational combinations of transcendental terms. -/
abbrev I4P2Words := List (I4P2Key × ℚ)

/-- Position of a ray letter in the ordering of terms. -/
def I4P2RayLetter.index : I4P2RayLetter → ℕ
  | .zero => 0
  | .plus => 1
  | .minus => 2
  | .quad => 3

/-- Value of the transcendental part: ray words at `x`, sector words at the chart point `t`. -/
noncomputable def I4P2Key.value (j : I4ReciprocalSector) (z x t : ℝ) (k : I4P2Key) : ℝ :=
  (π ^ 2) ^ k.pi * zeta3 ^ k.zeta * i4OuterWord i4P2RayKernel .zero k.ray x *
    i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish k.word t

/-- Value of a finite combination. -/
noncomputable def I4P2Words.value (j : I4ReciprocalSector) (z x t : ℝ) (E : I4P2Words) : ℝ :=
  (E.map fun q => (q.2 : ℝ) * q.1.value j z x t).sum

/-- Equality of words through letter positions. -/
def i4P2ListEq {α : Type*} (f : α → ℕ) : List α → List α → Bool
  | [], [] => true
  | a :: u, b :: v => Nat.beq (f a) (f b) && i4P2ListEq f u v
  | _, _ => false

/-- Lexicographic order of words through letter positions. -/
def i4P2ListLt {α : Type*} (f : α → ℕ) : List α → List α → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: u, b :: v => bif Nat.beq (f a) (f b) then i4P2ListLt f u v else Nat.blt (f a) (f b)

theorem i4_p2_list_eq {α : Type*} {f : α → ℕ} (hf : Function.Injective f) :
    ∀ {u v : List α}, i4P2ListEq f u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [i4P2ListEq] at h
  | _ :: _, [], h => by simp [i4P2ListEq] at h
  | a :: u, b :: v, h => by
    simp only [i4P2ListEq, Bool.and_eq_true] at h
    rw [hf (Nat.eq_of_beq_eq_true h.1), i4_p2_list_eq hf h.2]

/-- Equality test for transcendental parts. -/
def I4P2Key.same (k l : I4P2Key) : Bool :=
  i4P2ListEq I4OuterRoot.index k.word l.word && (i4P2ListEq I4P2RayLetter.index k.ray l.ray &&
    (Nat.beq k.pi l.pi && Nat.beq k.zeta l.zeta))

/-- Order of transcendental parts: sector word, ray word, `π ^ 2`, `ζ(3)`. -/
def I4P2Key.before (k l : I4P2Key) : Bool :=
  bif i4P2ListEq I4OuterRoot.index k.word l.word then
    bif i4P2ListEq I4P2RayLetter.index k.ray l.ray then
      bif Nat.beq k.pi l.pi then Nat.blt k.zeta l.zeta else Nat.blt k.pi l.pi
    else i4P2ListLt I4P2RayLetter.index k.ray l.ray
  else i4P2ListLt I4OuterRoot.index k.word l.word

theorem I4P2Key.eq_of_same {k l : I4P2Key} (h : k.same l = true) : k = l := by
  have hr : Function.Injective I4P2RayLetter.index := by
    intro a b
    cases a <;> cases b <;> simp [I4P2RayLetter.index]
  have ho : Function.Injective I4OuterRoot.index := by
    intro a b
    cases a <;> cases b <;> simp [I4OuterRoot.index]
  obtain ⟨a, b, u, v⟩ := k
  obtain ⟨a', b', u', v'⟩ := l
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, i4_p2_list_eq hr h2,
    i4_p2_list_eq ho h1⟩

namespace I4P2Words

/-- Insert a term into a sorted combination. -/
def insert (k : I4P2Key) (c : ℚ) : I4P2Words → I4P2Words
  | [] => [(k, c)]
  | q :: E =>
    bif k.same q.1 then
      let s := c + q.2
      bif decide (s.num = 0) then E else (k, s) :: E
    else bif k.before q.1 then (k, c) :: q :: E else q :: insert k c E

/-- Sum of combinations. -/
def add (E F : I4P2Words) : I4P2Words := E.foldr (fun q r => insert q.1 q.2 r) F

/-- Rational multiple of a combination. -/
def smul (c : ℚ) (E : I4P2Words) : I4P2Words := E.map fun q => (q.1, c * q.2)

/-- Add the product of two terms. -/
def mulTerm (p q : I4P2Key × ℚ) (R : I4P2Words) : I4P2Words :=
  (shuffle p.1.word q.1.word).foldr (fun w r => (shuffle p.1.ray q.1.ray).foldr
    (fun u r => insert ⟨p.1.pi + q.1.pi, p.1.zeta + q.1.zeta, u, w⟩ (p.2 * q.2) r) r) R

/-- Product of combinations. -/
def mul (E F : I4P2Words) : I4P2Words :=
  E.foldr (fun p r => F.foldr (fun q r => mulTerm p q r) r) []

/-- Prefix weighted ray letters. -/
def prefixRay (u : List (ℤ × I4P2RayLetter)) (E : I4P2Words) : I4P2Words :=
  u.foldr (fun q r => bif decide (q.1 = 0) then r else
    E.foldr (fun p r => insert ⟨p.1.pi, p.1.zeta, q.2 :: p.1.ray, p.1.word⟩ (q.1 * p.2) r) r) []

/-- Prefix weighted sector letters. -/
def prefixWord (u : List (ℤ × I4OuterRoot)) (E : I4P2Words) : I4P2Words :=
  u.foldr (fun q r => bif decide (q.1 = 0) then r else
    E.foldr (fun p r => insert ⟨p.1.pi, p.1.zeta, p.1.ray, q.2 :: p.1.word⟩ (q.1 * p.2) r) r) []

section Value

variable (j : I4ReciprocalSector) (z x t : ℝ)

theorem value_nil : value j z x t [] = 0 := rfl

theorem value_cons (q : I4P2Key × ℚ) (E : I4P2Words) :
    value j z x t (q :: E) = q.2 * q.1.value j z x t + value j z x t E := rfl

theorem value_insert (k : I4P2Key) (c : ℚ) (E : I4P2Words) :
    value j z x t (insert k c E) = c * k.value j z x t + value j z x t E := by
  induction E with
  | nil => rfl
  | cons q E ih =>
    unfold insert
    cases hs : k.same q.1
    · cases k.before q.1
      · simp only [Bool.cond_false, value_cons, ih]
        ring
      · rfl
    · have hk := I4P2Key.eq_of_same hs
      simp only [Bool.cond_true, value_cons]
      by_cases h : (c + q.2).num = 0
      · have h0 : (c : ℝ) + q.2 = 0 := by exact_mod_cast Rat.num_eq_zero.mp h
        simp only [h, decide_true, Bool.cond_true, ← hk]
        linear_combination (-k.value j z x t) * h0
      · simp only [h, decide_false, Bool.cond_false, value_cons, ← hk]
        push_cast
        ring

theorem value_add (E F : I4P2Words) :
    value j z x t (add E F) = value j z x t E + value j z x t F := by
  induction E with
  | nil => simp [add, value_nil]
  | cons q E ih =>
    change value j z x t (insert q.1 q.2 (add E F)) = _
    rw [value_insert, ih, value_cons]
    ring

theorem value_smul (c : ℚ) (E : I4P2Words) :
    value j z x t (smul c E) = c * value j z x t E := by
  induction E with
  | nil => simp [smul, value_nil]
  | cons q E ih =>
    change ((c * q.2 : ℚ) : ℝ) * q.1.value j z x t + value j z x t (smul c E) = _
    rw [ih, value_cons]
    push_cast
    ring

private theorem value_foldr_insert {β : Type*} (L : List β) (f : β → I4P2Key) (g : β → ℚ)
    (R : I4P2Words) :
    value j z x t (L.foldr (fun b r => insert (f b) (g b) r) R) =
      (L.map fun b => (g b : ℝ) * (f b).value j z x t).sum + value j z x t R := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldr_cons, value_insert, ih, List.map_cons, List.sum_cons]
    ring

/-- Coefficients of the ray words for a fixed sector point. -/
noncomputable def raySum (E : I4P2Words) : I4ReciprocalSum I4P2RayLetter :=
  E.map fun q => ((q.2 : ℝ) * ((π ^ 2) ^ q.1.pi * zeta3 ^ q.1.zeta *
    i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish q.1.word t), q.1.ray)

/-- Coefficients of the sector words for a fixed ray point. -/
noncomputable def wordSum (E : I4P2Words) : I4ReciprocalSum I4OuterRoot :=
  E.map fun q => ((q.2 : ℝ) * ((π ^ 2) ^ q.1.pi * zeta3 ^ q.1.zeta *
    i4OuterWord i4P2RayKernel .zero q.1.ray x), q.1.word)

theorem value_raySum (E : I4P2Words) :
    value j z x t E = i4P2WordValue i4P2RayKernel .zero (raySum j z t E) x := by
  simp only [value, i4P2WordValue, raySum, List.map_map, Function.comp_def, I4P2Key.value]
  congr 1
  exact List.map_congr_left fun q _ => by ring

theorem value_wordSum (E : I4P2Words) :
    value j z x t E = i4P2WordValue
      (i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish) j.start (wordSum x E) t := by
  simp only [value, i4P2WordValue, wordSum, List.map_map, Function.comp_def, I4P2Key.value]
  congr 1
  exact List.map_congr_left fun q _ => by unfold i4ReciprocalWord; ring

theorem value_prefixRay (u : List (ℤ × I4P2RayLetter)) (E : I4P2Words) :
    value j z x t (prefixRay u E) =
      i4P2WordValue i4P2RayKernel .zero (i4P2Prefix u (raySum j z t E)) x := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    have he : i4P2Prefix (q :: u) (raySum j z t E) =
        (raySum j z t E).map (fun r => ((q.1 : ℝ) * r.1, q.2 :: r.2)) ++
          i4P2Prefix u (raySum j z t E) := rfl
    rw [he, i4_p2_word_value_append, ← ih]
    have hp : prefixRay (q :: u) E = bif decide (q.1 = 0) then prefixRay u E else
      E.foldr (fun p r => insert ⟨p.1.pi, p.1.zeta, q.2 :: p.1.ray, p.1.word⟩ (q.1 * p.2) r)
        (prefixRay u E) := rfl
    have hv : (E.map fun p => ((q.1 * p.2 : ℚ) : ℝ) *
        I4P2Key.value j z x t ⟨p.1.pi, p.1.zeta, q.2 :: p.1.ray, p.1.word⟩).sum =
        i4P2WordValue i4P2RayKernel .zero
          ((raySum j z t E).map fun r => ((q.1 : ℝ) * r.1, q.2 :: r.2)) x := by
      simp only [i4P2WordValue, raySum, List.map_map, Function.comp_def, I4P2Key.value]
      congr 1
      exact List.map_congr_left fun p _ => by push_cast; ring
    by_cases h : q.1 = 0
    · rw [hp, ← hv]
      simp [h]
    · rw [hp, ← hv]
      simp only [h, decide_false, Bool.cond_false, value_foldr_insert]

theorem value_prefixWord (u : List (ℤ × I4OuterRoot)) (E : I4P2Words) :
    value j z x t (prefixWord u E) =
      i4P2WordValue (i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish) j.start
        (i4P2Prefix u (wordSum x E)) t := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    have he : i4P2Prefix (q :: u) (wordSum x E) =
        (wordSum x E).map (fun r => ((q.1 : ℝ) * r.1, q.2 :: r.2)) ++
          i4P2Prefix u (wordSum x E) := rfl
    rw [he, i4_p2_word_value_append, ← ih]
    have hp : prefixWord (q :: u) E = bif decide (q.1 = 0) then prefixWord u E else
      E.foldr (fun p r => insert ⟨p.1.pi, p.1.zeta, p.1.ray, q.2 :: p.1.word⟩ (q.1 * p.2) r)
        (prefixWord u E) := rfl
    have hv : (E.map fun p => ((q.1 * p.2 : ℚ) : ℝ) *
        I4P2Key.value j z x t ⟨p.1.pi, p.1.zeta, p.1.ray, q.2 :: p.1.word⟩).sum =
        i4P2WordValue (i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish) j.start
          ((wordSum x E).map fun r => ((q.1 : ℝ) * r.1, q.2 :: r.2)) t := by
      simp only [i4P2WordValue, wordSum, List.map_map, Function.comp_def, I4P2Key.value]
      congr 1
      exact List.map_congr_left fun p _ => by unfold i4ReciprocalWord; push_cast; ring
    by_cases h : q.1 = 0
    · rw [hp, ← hv]
      simp [h]
    · rw [hp, ← hv]
      simp only [h, decide_false, Bool.cond_false, value_foldr_insert]

end Value

section Product

variable (j : I4ReciprocalSector) {z x t : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (hx : x ∈ Ioo 0 1)
  (ht : t ∈ Ioo 0 1)

include hz hx ht

private theorem value_mulTerm (p q : I4P2Key × ℚ) (R : I4P2Words) :
    value j z x t (mulTerm p q R) =
      (p.2 * p.1.value j z x t) * (q.2 * q.1.value j z x t) + value j z x t R := by
  have A := i4_p2_ray_alphabet
  have B := i4_p2_sector_alphabet j hz
  have hr := i4_outer_word_shuffle A.base A.cont A.bound p.1.ray q.1.ray hx
  have hw := i4_outer_word_shuffle B.base B.cont B.bound p.1.word q.1.word ht
  let F (w : List I4OuterRoot) : ℝ :=
    i4ReciprocalWord (I4OuterRoot.value z) j.start j.finish w t
  let G (u : List I4P2RayLetter) : ℝ := i4OuterWord i4P2RayKernel .zero u x
  let c : ℝ := p.2 * q.2 * ((π ^ 2) ^ (p.1.pi + q.1.pi) * zeta3 ^ (p.1.zeta + q.1.zeta))
  have hin (w : List I4OuterRoot) (R : I4P2Words) :
      value j z x t ((shuffle p.1.ray q.1.ray).foldr
        (fun u r => insert ⟨p.1.pi + q.1.pi, p.1.zeta + q.1.zeta, u, w⟩ (p.2 * q.2) r) R) =
      (c * ((shuffle p.1.ray q.1.ray).map G).sum) * F w + value j z x t R := by
    rw [value_foldr_insert]
    congr 1
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp only [I4P2Key.value, c, F, G]
    push_cast
    ring
  have hout (L : List (List I4OuterRoot)) (R : I4P2Words) :
      value j z x t (L.foldr (fun w r => (shuffle p.1.ray q.1.ray).foldr
        (fun u r => insert ⟨p.1.pi + q.1.pi, p.1.zeta + q.1.zeta, u, w⟩ (p.2 * q.2) r) r) R) =
      (c * ((shuffle p.1.ray q.1.ray).map G).sum) * (L.map F).sum + value j z x t R := by
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.foldr_cons, hin, ih, List.map_cons, List.sum_cons]
      ring
  rw [mulTerm, hout]
  have hG : ((shuffle p.1.ray q.1.ray).map G).sum = G p.1.ray * G q.1.ray := hr.symm
  have hF : ((shuffle p.1.word q.1.word).map F).sum = F p.1.word * F q.1.word := hw.symm
  rw [hG, hF]
  simp only [I4P2Key.value, c, F, G, pow_add]
  ring

theorem value_mul (E F : I4P2Words) :
    value j z x t (mul E F) = value j z x t E * value j z x t F := by
  have hin (p : I4P2Key × ℚ) (R : I4P2Words) :
      value j z x t (F.foldr (fun q r => mulTerm p q r) R) =
        (p.2 * p.1.value j z x t) * value j z x t F + value j z x t R := by
    induction F with
    | nil => simp [value_nil]
    | cons q F ih =>
      rw [List.foldr_cons, value_mulTerm j hz hx ht, ih, value_cons]
      ring
  induction E with
  | nil => simp [mul, value_nil]
  | cons p E ih =>
    change value j z x t (F.foldr (fun q r => mulTerm p q r) (mul E F)) = _
    rw [hin, ih, value_cons]
    ring

end Product

/-- The constant `c π²`. -/
def piSq (c : ℚ) : I4P2Words := [(⟨1, 0, [], []⟩, c)]

/-- The constant `c ζ(3)`. -/
def zetaThree (c : ℚ) : I4P2Words := [(⟨0, 1, [], []⟩, c)]

/-- A rational constant. -/
def const (c : ℚ) : I4P2Words := [(⟨0, 0, [], []⟩, c)]

theorem value_piSq (j : I4ReciprocalSector) (z x t : ℝ) (c : ℚ) :
    value j z x t (piSq c) = c * π ^ 2 := by
  simp [value, piSq, I4P2Key.value, i4OuterWord, i4ReciprocalWord]

theorem value_zetaThree (j : I4ReciprocalSector) (z x t : ℝ) (c : ℚ) :
    value j z x t (zetaThree c) = c * zeta3 := by
  simp [value, zetaThree, I4P2Key.value, i4OuterWord, i4ReciprocalWord]

theorem value_const (j : I4ReciprocalSector) (z x t : ℝ) (c : ℚ) :
    value j z x t (const c) = c := by
  simp [value, const, I4P2Key.value, i4OuterWord, i4ReciprocalWord]

/-- Logarithm of a ray monomial. -/
def rayLog (m : I4P2RayMonomial) : I4P2Words := prefixRay m.letters (const 1)

/-- Coefficient of `π ^ 2` in the finite part of a dilogarithm at infinity. -/
def signCoeff (m : I4P2RayMonomial) : ℚ := bif m.neg then -1 / 6 else 1 / 3

/-- Dilogarithm of a ray monomial with a monomial complement. -/
def rayDilog (m n : I4P2RayMonomial) : I4P2Words :=
  add (bif decide (m.a = 0) then piSq (bif m.neg then -1 / 12 else 1 / 6)
    else bif decide (m.a < 0) then piSq (signCoeff m) else [])
    (prefixRay (i4P2NegWeights m.letters) (rayLog n))

/-- Real trilogarithm of a ray monomial with a monomial complement. -/
def rayTrilog (m n : I4P2RayMonomial) : I4P2Words :=
  add (bif decide (m.a = 0) then zetaThree (bif m.neg then -3 / 4 else 1) else [])
    (prefixRay m.letters (rayDilog m n))

/-- Logarithm of an argument on a sector. -/
def argLog (j : I4ReciprocalSector) (a : I4P2Argument) : I4P2Words :=
  add (rayLog (a.lead j)) (prefixWord a.roots (const 1))

/-- Finite part of the dilogarithm of an argument at the start of a sector. -/
def argDilogStart (j : I4ReciprocalSector) (a b : I4P2Argument) : I4P2Words :=
  let m := a.lead j
  bif decide (a.order j.start = 0) then
    bif decide (b.order j.start = 0) then rayDilog m (b.lead j) else piSq (1 / 6)
  else bif decide (a.order j.start < 0) then
    let L := rayLog m
    add (piSq (signCoeff m)) (smul (-1 / 2) (mul L L))
  else []

/-- Dilogarithm of an argument with complement `b`. -/
def argDilog (j : I4ReciprocalSector) (a b : I4P2Argument) : I4P2Words :=
  add (argDilogStart j a b) (prefixWord (i4P2NegWeights a.roots) (argLog j b))

/-- Finite part of the real trilogarithm of an argument at the start of a sector. -/
def argTrilogStart (j : I4ReciprocalSector) (a b : I4P2Argument) : I4P2Words :=
  let m := a.lead j
  bif decide (a.order j.start = 0) then
    bif decide (b.order j.start = 0) then rayTrilog m (b.lead j) else zetaThree 1
  else bif decide (a.order j.start < 0) then
    let L := rayLog m
    add (mul (piSq (signCoeff m)) L) (smul (-1 / 6) (mul L (mul L L)))
  else []

/-- Real trilogarithm of an argument with complement `b`. -/
def argTrilog (j : I4ReciprocalSector) (a b : I4P2Argument) : I4P2Words :=
  add (argTrilogStart j a b) (prefixWord a.roots (argDilog j a b))

private theorem value_initial_ray (j : I4ReciprocalSector) (z x t c : ℝ)
    (u : List (ℤ × I4P2RayLetter)) (E : I4P2Words) :
    i4P2WordValue i4P2RayKernel .zero ((c, []) :: i4P2Prefix u (raySum j z t E)) x =
      c + value j z x t (prefixRay u E) := by
  rw [value_prefixRay]
  change i4P2WordValue i4P2RayKernel .zero ([(c, [])] ++ _) x = _
  rw [i4_p2_word_value_append, i4_p2_word_value_const]
  rfl

private theorem value_initial_word (j : I4ReciprocalSector) (z x t c : ℝ)
    (u : List (ℤ × I4OuterRoot)) (E : I4P2Words) :
    i4P2WordValue (i4ReciprocalKernel (I4OuterRoot.value z) j.start j.finish) j.start
      ((c, []) :: i4P2Prefix u (wordSum x E)) t = c + value j z x t (prefixWord u E) := by
  rw [value_prefixWord]
  change i4P2WordValue _ _ ([(c, [])] ++ _) t = _
  rw [i4_p2_word_value_append, i4_p2_word_value_const]
  rfl

private theorem log_sign (m : I4P2RayMonomial) : log m.sign = 0 := by
  unfold I4P2RayMonomial.sign
  split <;> simp

private theorem half_mem {x : ℝ} (hx : x ∈ Ioo 0 1) : x / (1 + x) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h : 0 < 1 + x := by linarith [hx.1]
  exact ⟨div_pos hx.1 h, (div_lt_iff₀ h).2 (by linarith [hx.2])⟩

private theorem i4_p2_ray_order (m : I4P2RayMonomial) :
    i4P2BaseOrder I4P2RayLetter.zero m.letters = m.a := by
  simp [i4P2BaseOrder, I4P2RayMonomial.letters]

theorem value_rayLog (j : I4ReciprocalSector) (z t : ℝ) (m : I4P2RayMonomial) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : value j z x t (rayLog m) = log (m.value (x / (1 + x))) := by
  rw [m.value_letters hx, i4_p2_log_monomial i4_p2_ray_alphabet m.sign_ne _ hx, log_sign]
  have h : [((1 : ℝ), ([] : List I4P2RayLetter))] = raySum j z t
      [(⟨0, 0, [], []⟩, 1)] := by
    simp [raySum, i4ReciprocalWord, i4OuterWord]
  rw [h, value_initial_ray, zero_add]
  rfl

private theorem ray_ne_one {m n : I4P2RayMonomial}
    (h : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), 1 - m.value z = n.value z) :
    ∀ s ∈ Ioo (0 : ℝ) 1, i4P2Monomial i4P2RayFun m.sign m.letters s ≠ 1 := by
  intro s hs h1
  rw [← m.value_letters hs] at h1
  exact n.value_ne (half_mem hs) (by rw [← h _ (half_mem hs), h1, sub_self])

theorem value_rayDilog (j : I4ReciprocalSector) (z t : ℝ) (m n : I4P2RayMonomial)
    (h : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), 1 - m.value z = n.value z) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    value j z x t (rayDilog m n) = i4RealDilog (m.value (x / (1 + x))) := by
  rw [m.value_letters hx, i4_p2_dilog_monomial i4_p2_ray_alphabet m.sign_ne _
    (raySum j z t (rayLog n)) (ray_ne_one h) (fun s hs => ?_)
    (i4_p2_word_expansion i4_p2_ray_alphabet _) hx, value_initial_ray, rayDilog, value_add]
  · congr 1
    rw [i4_p2_ray_order, i4P2DilogFinite, log_sign]
    rcases lt_trichotomy m.a 0 with ha | ha | ha
    · simp only [ha, ha.ne, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ite_true,
        value_piSq]
      unfold signCoeff I4P2RayMonomial.sign
      cases m.neg <;> norm_num <;> ring
    · simp only [ha, decide_true, Bool.cond_true, lt_irrefl, ite_false, zpow_zero, one_mul,
        value_piSq]
      unfold I4P2RayMonomial.sign
      cases m.neg <;> norm_num [i4_outer_real_dilog_at_one, i4_outer_real_dilog_at_neg_one] <;>
        ring
    · simp only [ha.ne', ha.not_gt, decide_false, Bool.cond_false, ite_false, value_nil,
        zero_zpow _ ha.ne', zero_mul, i4_outer_real_dilog_at_zero]
  · rw [← m.value_letters hs, h _ (half_mem hs), ← value_raySum, value_rayLog j z t n hs]

theorem value_rayTrilog (j : I4ReciprocalSector) (z t : ℝ) (m n : I4P2RayMonomial)
    (h : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), 1 - m.value z = n.value z) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    value j z x t (rayTrilog m n) = i4RealTrilog (m.value (x / (1 + x))) := by
  rw [m.value_letters hx, i4_p2_trilog_monomial i4_p2_ray_alphabet m.sign_ne _
    (raySum j z t (rayDilog m n)) (ray_ne_one h) (fun s hs => ?_) hx, value_initial_ray,
    rayTrilog, value_add]
  · congr 1
    rw [i4_p2_ray_order, i4P2TrilogFinite, log_sign]
    rcases lt_trichotomy m.a 0 with ha | ha | ha
    · simp [ha, ha.ne, value_nil]
    · simp only [ha, decide_true, Bool.cond_true, lt_irrefl, ite_false, zpow_zero, one_mul,
        value_zetaThree]
      unfold I4P2RayMonomial.sign
      cases m.neg <;> norm_num [i4_real_trilog_one, i4_real_trilog_neg_one]
    · simp only [ha.ne', ha.not_gt, decide_false, Bool.cond_false, ite_false, value_nil,
        zero_zpow _ ha.ne', zero_mul, i4_real_trilog_zero]
  · rw [← m.value_letters hs, ← value_raySum, value_rayDilog j z t m n h hs]

section Argument

variable (j : I4ReciprocalSector) {x : ℝ} (hx : x ∈ Ioo 0 1)

include hx

theorem value_argLog (a : I4P2Argument) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    value j (x / (1 + x)) x t (argLog j a) = log (i4P2Monomial (i4P2SectorFun j (x / (1 + x)))
      ((a.lead j).value (x / (1 + x))) a.roots t) := by
  have hz := half_mem hx
  rw [i4_p2_log_monomial (i4_p2_sector_alphabet j hz) ((a.lead j).value_ne hz) _ ht,
    show [((1 : ℝ), ([] : List I4OuterRoot))] = wordSum x [(⟨0, 0, [], []⟩, 1)] by
      simp [wordSum, i4OuterWord], value_initial_word, argLog, value_add, value_rayLog _ _ _ _ hx]
  rfl

variable (a b : I4P2Argument)
  (h : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Ioo (0 : ℝ) 1,
    1 - i4P2Monomial (i4P2SectorFun j z) ((a.lead j).value z) a.roots t =
      i4P2Monomial (i4P2SectorFun j z) ((b.lead j).value z) b.roots t)

include h

omit hx in
private theorem lead_complement (ha : a.order j.start = 0) :
    if b.order j.start = 0 then
      ∀ z ∈ Ioo (0 : ℝ) (1 / 2), 1 - (a.lead j).value z = (b.lead j).value z
    else ∀ z ∈ Ioo (0 : ℝ) (1 / 2), (a.lead j).value z = 1 := by
  have H (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :=
    i4_p2_monomial_complement (i4_p2_sector_alphabet j hz) a.roots ((b.lead j).value_ne hz)
      b.roots (h z hz) (by rw [a.base_order, ha])
  simp only [b.base_order] at H
  split
  · next hb => simpa only [hb, ite_true] using H
  · next hb => simpa only [hb, ite_false] using H

omit hx in
private theorem arg_ne_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) : ∀ s ∈ Ioo (0 : ℝ) 1,
    i4P2Monomial (i4P2SectorFun j z) ((a.lead j).value z) a.roots s ≠ 1 := by
  intro s hs h1
  exact i4_p2_monomial_ne (i4_p2_sector_alphabet j hz) ((b.lead j).value_ne hz) b.roots hs
    (by rw [← h z hz s hs, h1, sub_self])

omit h in
private theorem value_sign_pos (m : I4P2RayMonomial) :
    (if 0 < m.value (x / (1 + x)) then π ^ 2 / 3 else -π ^ 2 / 6) = signCoeff m * π ^ 2 := by
  have hz := half_mem hx
  obtain ⟨h0, h1⟩ := hz
  have hp : 0 < (x / (1 + x)) ^ m.a * (1 - x / (1 + x)) ^ m.b * (1 - 2 * (x / (1 + x))) ^ m.c *
      (1 - x / (1 + x) * (1 - x / (1 + x))) ^ m.d := by
    have h2 : 0 < 1 - x / (1 + x) := by linarith
    have h3 : 0 < 1 - 2 * (x / (1 + x)) := by linarith
    have h4 : 0 < 1 - x / (1 + x) * (1 - x / (1 + x)) := by nlinarith
    positivity
  unfold I4P2RayMonomial.value I4P2RayMonomial.sign signCoeff
  cases m.neg
  · simp only [Bool.false_eq_true, ite_false, one_mul, hp, ite_true, Bool.cond_false]
    push_cast
    ring
  · simp only [ite_true, neg_one_mul, Bool.cond_true, neg_pos, hp.not_gt, ite_false]
    push_cast
    ring

theorem value_argDilog {t : ℝ} (ht : t ∈ Ioo 0 1) :
    value j (x / (1 + x)) x t (argDilog j a b) =
      i4RealDilog (i4P2Monomial (i4P2SectorFun j (x / (1 + x)))
        ((a.lead j).value (x / (1 + x))) a.roots t) := by
  have hz := half_mem hx
  have A := i4_p2_sector_alphabet j hz
  rw [i4_p2_dilog_monomial A ((a.lead j).value_ne hz) _ (wordSum x (argLog j b))
    (arg_ne_one j a b h hz) (fun s hs => ?_) (i4_p2_word_expansion A _) ht, value_initial_word,
    argDilog, value_add]
  · congr 1
    rw [a.base_order, i4P2DilogFinite, argDilogStart]
    rcases lt_trichotomy (a.order j.start) 0 with ha | ha | ha
    · simp only [ha, ha.ne, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ite_true,
        value_add, value_smul, value_mul j hz hx ht, value_rayLog _ _ _ _ hx, value_piSq,
        value_sign_pos hx]
      push_cast
      ring
    · have H := lead_complement j a b h ha
      simp only [ha, decide_true, Bool.cond_true, lt_irrefl, ite_false, zpow_zero, one_mul]
      by_cases hb : b.order j.start = 0
      · simp only [hb, ite_true] at H
        simp only [hb, decide_true, Bool.cond_true, value_rayDilog _ _ _ _ _ H hx]
      · simp only [hb, ite_false] at H
        simp only [hb, decide_false, Bool.cond_false, value_piSq, H _ hz,
          i4_outer_real_dilog_at_one]
        push_cast
        ring
    · simp only [ha.ne', ha.not_gt, decide_false, Bool.cond_false, ite_false, value_nil,
        zero_zpow _ ha.ne', zero_mul, i4_outer_real_dilog_at_zero]
  · rw [h _ hz s hs, ← value_wordSum, value_argLog j hx b hs]

theorem value_argTrilog {t : ℝ} (ht : t ∈ Ioo 0 1) :
    value j (x / (1 + x)) x t (argTrilog j a b) =
      i4RealTrilog (i4P2Monomial (i4P2SectorFun j (x / (1 + x)))
        ((a.lead j).value (x / (1 + x))) a.roots t) := by
  have hz := half_mem hx
  have A := i4_p2_sector_alphabet j hz
  rw [i4_p2_trilog_monomial A ((a.lead j).value_ne hz) _ (wordSum x (argDilog j a b))
    (arg_ne_one j a b h hz) (fun s hs => ?_) ht, value_initial_word, argTrilog, value_add]
  · congr 1
    rw [a.base_order, i4P2TrilogFinite, argTrilogStart]
    rcases lt_trichotomy (a.order j.start) 0 with ha | ha | ha
    · simp only [ha, ha.ne, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ite_true,
        value_add, value_smul, value_mul j hz hx ht, value_rayLog _ _ _ _ hx, value_piSq,
        value_sign_pos hx]
      push_cast
      ring
    · have H := lead_complement j a b h ha
      simp only [ha, decide_true, Bool.cond_true, lt_irrefl, ite_false, zpow_zero, one_mul]
      by_cases hb : b.order j.start = 0
      · simp only [hb, ite_true] at H
        simp only [hb, decide_true, Bool.cond_true, value_rayTrilog _ _ _ _ _ H hx]
      · simp only [hb, ite_false] at H
        simp only [hb, decide_false, Bool.cond_false, value_zetaThree, H _ hz, i4_real_trilog_one]
        push_cast
        ring
    · simp only [ha.ne', ha.not_gt, decide_false, Bool.cond_false, ite_false, value_nil,
        zero_zpow _ ha.ne', zero_mul, i4_real_trilog_zero]
  · rw [← value_wordSum, value_argDilog j hx a b h hs]

end Argument

end I4P2Words

end QED.ThreeLoopE

end
