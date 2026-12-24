/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitive
public import QED.ThreeLoopE.SetEMastersI4P2RayWord

/-!
# Set (e), master I₄: sector integrals as polynomials over ray words

The integral of a density term over a sector is a polynomial in `z` whose
coefficients are combinations of ray words. These combinations are collected
by weight and by power of `z`, with integer coefficients, so that a sum of
sector integrals is computed and compared by evaluation.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- A polynomial in `z` with combinations of ray words as coefficients. -/
abbrev I4P2RayPoly := List I4P2RayTree

namespace I4P2RayPoly

/-- Value of a polynomial of weight `n`. -/
noncomputable def value (n : ℕ) (z x : ℝ) : I4P2RayPoly → ℝ
  | [] => 0
  | T :: P => T.value n x + z * value n z x P

/-- Sum of polynomials. -/
def add : I4P2RayPoly → I4P2RayPoly → I4P2RayPoly
  | [], Q => Q
  | P, [] => P
  | T :: P, U :: Q => T.add U :: add P Q

/-- Integer multiple of a polynomial. -/
def smul (k : ℤ) (P : I4P2RayPoly) : I4P2RayPoly := P.map fun T => T.smul k

/-- Product of an integer polynomial and a combination. -/
def ofInt (p : List ℤ) (T : I4P2RayTree) : I4P2RayPoly := p.map fun c => T.smul c

/-- Product of an integer polynomial and a polynomial. -/
def imul : List ℤ → I4P2RayPoly → I4P2RayPoly
  | [], _ => []
  | c :: p, Q => add (smul c Q) (.nil :: imul p Q)

/-- Product of a polynomial of weight `n` and one of weight `k`. -/
def mul (n k : ℕ) : I4P2RayPoly → I4P2RayPoly → I4P2RayPoly
  | [], _ => []
  | T :: P, Q => bif T.isZero then .nil :: mul n k P Q else
      add (Q.map fun U => I4P2RayTree.mul n T k U) (.nil :: mul n k P Q)

/-- Value of an integer polynomial. -/
noncomputable def intValue (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: p => c + z * intValue z p

variable (n k : ℕ) (z x : ℝ)

theorem value_nil_tree : I4P2RayTree.nil.value n x = 0 :=
  I4P2RayTree.value_of_isZero n rfl x

theorem value_add (P Q : I4P2RayPoly) :
    (add P Q).value n z x = P.value n z x + Q.value n z x := by
  induction P generalizing Q with
  | nil => simp only [add, value, zero_add]
  | cons T P ih =>
    cases Q with
    | nil => simp only [add, value, add_zero]
    | cons U Q =>
      simp only [add, value, I4P2RayTree.value_add, ih]
      ring

theorem value_smul (c : ℤ) (P : I4P2RayPoly) : (smul c P).value n z x = c * P.value n z x := by
  induction P with
  | nil => simp [smul, value]
  | cons T P ih =>
    change (T.smul c).value n x + z * (smul c P).value n z x = _
    rw [ih, I4P2RayTree.value_smul, value]
    ring

theorem value_ofInt (p : List ℤ) (T : I4P2RayTree) :
    (ofInt p T).value n z x = intValue z p * T.value n x := by
  induction p with
  | nil => simp [ofInt, value, intValue]
  | cons c p ih =>
    change (T.smul c).value n x + z * (ofInt p T).value n z x = _
    rw [ih, I4P2RayTree.value_smul, intValue]
    ring

theorem value_imul (p : List ℤ) (Q : I4P2RayPoly) :
    (imul p Q).value n z x = intValue z p * Q.value n z x := by
  induction p with
  | nil => simp [imul, value, intValue]
  | cons c p ih =>
    simp only [imul, value_add, value_smul, value, value_nil_tree, ih, intValue]
    ring

theorem value_mul (P Q : I4P2RayPoly) (h : n + k ≤ 4) (hx : x ∈ Ioo 0 1) :
    (mul n k P Q).value (n + k) z x = P.value n z x * Q.value k z x := by
  have hm (T : I4P2RayTree) : value (n + k) z x (Q.map fun U => I4P2RayTree.mul n T k U) =
      T.value n x * Q.value k z x := by
    induction Q with
    | nil => simp [value]
    | cons U Q ih =>
      simp only [List.map_cons, value, ih, I4P2RayTree.value_mul T U h hx]
      ring
  induction P with
  | nil => simp [mul, value]
  | cons T P ih =>
    unfold mul
    cases hT : T.isZero
    · simp only [Bool.cond_false, value_add, hm, value, value_nil_tree, ih]
      ring
    · simp only [Bool.cond_true, value, value_nil_tree, ih,
        I4P2RayTree.value_of_isZero n hT x]
      ring

end I4P2RayPoly

/-- Polynomials of decreasing weight. -/
abbrev I4P2RayGraded := List I4P2RayPoly

namespace I4P2RayGraded

/-- Value of polynomials of weights `n`, `n - 1`, and so on. -/
noncomputable def value (z x : ℝ) : ℕ → I4P2RayGraded → ℝ
  | _, [] => 0
  | n, P :: G => P.value n z x + value z x (n - 1) G

/-- Sum in each weight. -/
def add : I4P2RayGraded → I4P2RayGraded → I4P2RayGraded
  | [], H => H
  | G, [] => G
  | P :: G, Q :: H => P.add Q :: add G H

/-- Integer polynomial multiple. -/
def imul (p : List ℤ) (G : I4P2RayGraded) : I4P2RayGraded := G.map (I4P2RayPoly.imul p)

/-- Product of a polynomial of weight `m` and polynomials of decreasing weight. -/
def mul (m : ℕ) (P : I4P2RayPoly) : ℕ → I4P2RayGraded → I4P2RayGraded
  | _, [] => []
  | n, Q :: G => I4P2RayPoly.mul m n P Q :: mul m P (n - 1) G

/-- Add empty polynomials in the `k` highest weights. -/
def pad : ℕ → I4P2RayGraded → I4P2RayGraded
  | 0, G => G
  | k + 1, G => [] :: pad k G

/-- All collected coefficients vanish. -/
def isZero (G : I4P2RayGraded) : Bool := G.all fun P => P.all I4P2RayTree.isZero

variable (z x : ℝ)

theorem value_add (n : ℕ) (G H : I4P2RayGraded) :
    (add G H).value z x n = G.value z x n + H.value z x n := by
  induction G generalizing n H with
  | nil => simp only [add, value, zero_add]
  | cons P G ih =>
    cases H with
    | nil => simp only [add, value, add_zero]
    | cons Q H =>
      simp only [add, value, I4P2RayPoly.value_add, ih]
      ring

theorem value_imul (n : ℕ) (p : List ℤ) (G : I4P2RayGraded) :
    (imul p G).value z x n = I4P2RayPoly.intValue z p * G.value z x n := by
  induction G generalizing n with
  | nil => simp [imul, value]
  | cons P G ih =>
    change (I4P2RayPoly.imul p P).value n z x + (imul p G).value z x (n - 1) = _
    rw [ih, I4P2RayPoly.value_imul, value]
    ring

theorem value_mul {m n : ℕ} (P : I4P2RayPoly) (G : I4P2RayGraded) (hG : G.length ≤ n + 1)
    (h : m + n ≤ 4) (hx : x ∈ Ioo 0 1) :
    (mul m P n G).value z x (m + n) = P.value m z x * G.value z x n := by
  induction G generalizing n with
  | nil => simp [mul, value]
  | cons Q G ih =>
    simp only [mul, value, I4P2RayPoly.value_mul m n z x P Q h hx]
    cases n with
    | zero =>
      have hG' : G = [] := by simpa using hG
      simp [hG', mul, value]
    | succ n =>
      have hi := ih (n := n) (by simpa using hG) (by omega)
      rw [show m + (n + 1) - 1 = m + n by omega, Nat.add_sub_cancel, hi]
      ring

theorem value_pad (k n : ℕ) (G : I4P2RayGraded) :
    (pad k G).value z x (n + k) = G.value z x n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pad, value, I4P2RayPoly.value, zero_add]
    exact ih

theorem value_of_isZero (n : ℕ) {G : I4P2RayGraded} (h : G.isZero = true) :
    G.value z x n = 0 := by
  induction G generalizing n with
  | nil => rfl
  | cons P G ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    have hP : P.value n z x = 0 := by
      have hh := h.1
      clear h ih
      induction P with
      | nil => rfl
      | cons T P ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hh
        simp only [I4P2RayPoly.value, I4P2RayTree.value_of_isZero n hh.1, ih hh.2, mul_zero,
          add_zero]
    rw [value, hP, ih (n - 1) h.2, add_zero]

/-- Equal values by collection of the difference. -/
theorem value_eq_of_isZero (n : ℕ) {G H : I4P2RayGraded}
    (h : (add G (imul [-1] H)).isZero = true) : G.value z x n = H.value z x n := by
  have h' := value_of_isZero z x n h
  rw [value_add, value_imul] at h'
  simp only [I4P2RayPoly.intValue, mul_zero, add_zero] at h'
  push_cast at h'
  linarith

end I4P2RayGraded

/-- The root values as polynomials in `z`. -/
def I4OuterRoot.intPoly : I4OuterRoot → List ℤ
  | .zero => []
  | .left => [0, 1]
  | .right => [1, -1]
  | .one => [1]
  | .prod => [0, 1, -1]

/-- The difference `f - e` of root values. -/
def i4P2RayRootSub : I4OuterRoot → I4OuterRoot → List ℤ
  | f, e => List.zipWith (· - ·) (f.intPoly ++ List.replicate (3 - f.intPoly.length) 0)
      (e.intPoly ++ List.replicate (3 - e.intPoly.length) 0)

/-- The squares of the root values as polynomials in `z`. -/
def I4OuterRoot.intSq : I4OuterRoot → List ℤ
  | .zero => [0, 0, 0, 0, 0]
  | .left => [0, 0, 1, 0, 0]
  | .right => [1, -2, 1, 0, 0]
  | .one => [1, 0, 0, 0, 0]
  | .prod => [0, 0, 1, -2, 1]

private theorem i4_p2_ray_root_poly (e : I4OuterRoot) (z : ℝ) :
    I4P2RayPoly.intValue z e.intPoly = e.value z := by
  cases e <;> simp [I4OuterRoot.intPoly, I4P2RayPoly.intValue, I4OuterRoot.value,
    -mul_eq_mul_left_iff]
  all_goals ring

private theorem i4_p2_ray_root_sub (f e : I4OuterRoot) (z : ℝ) :
    I4P2RayPoly.intValue z (i4P2RayRootSub f e) = f.value z - e.value z := by
  cases f <;> cases e <;>
    simp [i4P2RayRootSub, I4OuterRoot.intPoly, I4P2RayPoly.intValue, I4OuterRoot.value,
      -mul_eq_mul_left_iff] <;> ring

private theorem i4_p2_ray_root_sq (f e : I4OuterRoot) (z : ℝ) :
    I4P2RayPoly.intValue z (List.zipWith (· - ·) f.intSq e.intSq) =
      f.value z ^ 2 - e.value z ^ 2 := by
  cases f <;> cases e <;>
    simp [I4OuterRoot.intSq, I4P2RayPoly.intValue, I4OuterRoot.value] <;> ring

/-- The unit combination. -/
def i4P2RayUnit : I4P2RayTree := .node 1 .nil .nil .nil .nil

/-- The sector integral of a word, by decreasing weight. -/
def i4P2RayOneTree (j : I4ReciprocalSector) : List I4OuterRoot → I4P2RayGraded
  | [] => [.ofInt (i4P2RayRootSub j.finish j.start) i4P2RayUnit]
  | e :: w => .ofInt (i4P2RayRootSub j.finish e) (i4P2RayWord j (e :: w)) ::
      (i4P2RayOneTree j w).imul [-1]

/-- The sector integral of the outer variable times a word, times `2 ^ (w.length + 1)`. -/
def i4P2RayLinTree (j : I4ReciprocalSector) : List I4OuterRoot → I4P2RayGraded
  | [] => [.ofInt (List.zipWith (· - ·) j.finish.intSq j.start.intSq) i4P2RayUnit]
  | e :: w => .ofInt (List.zipWith (· - ·) j.finish.intSq e.intSq)
        ((i4P2RayWord j (e :: w)).smul (2 ^ (w.length + 1))) ::
      ((i4P2RayOneTree j w).imul (e.intPoly.map (-2 ^ (w.length + 1) * ·))).add
        ((i4P2RayLinTree j w).imul [-1])

/-- A group of density terms: outer part, reciprocal word, weight and coefficient. -/
structure I4P2RayGroup where
  part : I4P2RayPart
  word : List I4OuterRoot
  weight : ℕ
  coeff : I4P2RayPoly

namespace I4P2RayGroup

/-- The total weight is at most four. -/
def valid (g : I4P2RayGroup) : Bool :=
  match g.part with
  | .pole _ => Nat.ble (g.weight + g.word.length + 1) 4
  | _ => Nat.ble (g.weight + g.word.length) 4 && Nat.ble g.word.length 3

/-- Sixteen times the sector integral of a group, by weight from four downwards. -/
def integral (j : I4ReciprocalSector) (g : I4P2RayGroup) : I4P2RayGraded :=
  match g.part with
  | .one => .pad (4 - (g.weight + g.word.length))
      (.mul g.weight g.coeff g.word.length ((i4P2RayOneTree j g.word).imul [16]))
  | .lin => .pad (4 - (g.weight + g.word.length)) (.mul g.weight g.coeff g.word.length
      ((i4P2RayLinTree j g.word).imul [2 ^ (3 - g.word.length)]))
  | .pole e => .pad (4 - (g.weight + (g.word.length + 1)))
      [I4P2RayPoly.mul g.weight (g.word.length + 1) g.coeff
        [(i4P2RayWord j (e :: g.word)).smul 16]]

/-- Sixteen times the sector integral of a list of groups. -/
def total (j : I4ReciprocalSector) (L : List I4P2RayGroup) : I4P2RayGraded :=
  L.foldr (fun g G => (g.integral j).add G) []

end I4P2RayGroup

private theorem i4_p2_ray_one_tree_length (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    (i4P2RayOneTree j w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons e w ih => simp [i4P2RayOneTree, I4P2RayGraded.imul, ih]

private theorem i4_p2_ray_graded_add_length (G H : I4P2RayGraded) :
    (G.add H).length = max G.length H.length := by
  induction G generalizing H with
  | nil => simp [I4P2RayGraded.add]
  | cons P G ih => cases H <;> simp [I4P2RayGraded.add, ih]

private theorem i4_p2_ray_lin_tree_length (j : I4ReciprocalSector) (w : List I4OuterRoot) :
    (i4P2RayLinTree j w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp [i4P2RayLinTree, I4P2RayGraded.imul, i4_p2_ray_graded_add_length, ih,
      i4_p2_ray_one_tree_length]

private theorem i4_p2_ray_unit_value (x : ℝ) : i4P2RayUnit.value 0 x = 1 :=
  I4P2RayTree.value_ofWord [] x |>.trans (by simp [i4RayWord, i4OuterWord])

private theorem i4_p2_ray_one_tree_value (j : I4ReciprocalSector) {w : List I4OuterRoot}
    (hw : w.length ≤ 4) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (i4P2RayOneTree j w).value (i4OuterHalfMap x) x w.length =
      i4P2RayOneEnd j (i4OuterHalfMap x) w := by
  induction w with
  | nil =>
    simp only [i4P2RayOneTree, I4P2RayGraded.value, I4P2RayPoly.value_ofInt, List.length_nil,
      i4_p2_ray_unit_value, i4_p2_ray_root_sub, i4P2RayOneEnd, mul_one, add_zero]
  | cons e w ih =>
    have h := ih (Nat.le_of_succ_le hw)
    simp only [i4P2RayOneTree, I4P2RayGraded.value, I4P2RayPoly.value_ofInt,
      i4_p2_ray_root_sub, i4P2RayOneEnd, I4P2RayGraded.value_imul, I4P2RayPoly.intValue,
      ← i4_p2_ray_word_value j hw hx]
    rw [List.length_cons, Nat.add_sub_cancel, h]
    push_cast
    ring

private theorem i4_p2_ray_int_scale (z : ℝ) (c : ℤ) (p : List ℤ) :
    I4P2RayPoly.intValue z (p.map (c * ·)) = c * I4P2RayPoly.intValue z p := by
  induction p with
  | nil => simp [I4P2RayPoly.intValue]
  | cons a p ih =>
    simp only [List.map_cons, I4P2RayPoly.intValue, ih, Int.cast_mul]
    ring

private theorem i4_p2_ray_lin_tree_value (j : I4ReciprocalSector) {w : List I4OuterRoot}
    (hw : w.length ≤ 4) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (i4P2RayLinTree j w).value (i4OuterHalfMap x) x w.length =
      2 ^ (w.length + 1) * i4P2RayLinEnd j (i4OuterHalfMap x) w := by
  induction w with
  | nil =>
    simp only [i4P2RayLinTree, I4P2RayGraded.value, I4P2RayPoly.value_ofInt, List.length_nil,
      i4_p2_ray_unit_value, i4_p2_ray_root_sq, i4P2RayLinEnd]
    ring
  | cons e w ih =>
    have h := ih (Nat.le_of_succ_le hw)
    have h₁ := i4_p2_ray_one_tree_value j (Nat.le_of_succ_le hw) hx
    simp only [i4P2RayLinTree, I4P2RayGraded.value, I4P2RayPoly.value_ofInt,
      I4P2RayTree.value_smul, i4_p2_ray_root_sq, i4P2RayLinEnd, I4P2RayGraded.value_imul,
      I4P2RayGraded.value_add, i4_p2_ray_int_scale, i4_p2_ray_root_poly,
      ← i4_p2_ray_word_value j hw hx]
    rw [List.length_cons, Nat.add_sub_cancel, h, h₁]
    simp only [I4P2RayPoly.intValue]
    push_cast
    ring

/-- Value of the sector integral of a group. -/
theorem I4P2RayGroup.integral_value (j : I4ReciprocalSector) (g : I4P2RayGroup)
    (h : g.valid = true) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (g.integral j).value (i4OuterHalfMap x) x 4 = 16 *
      (g.coeff.value g.weight (i4OuterHalfMap x) x *
        g.part.integral j (i4OuterHalfMap x) g.word) := by
  obtain ⟨k, w, m, P⟩ := g
  have hp {n : ℕ} (hn : n ≤ 4) (G : I4P2RayGraded) :
      (I4P2RayGraded.pad (4 - n) G).value (i4OuterHalfMap x) x 4 =
        G.value (i4OuterHalfMap x) x n := by
    have := I4P2RayGraded.value_pad (i4OuterHalfMap x) x (4 - n) n G
    rwa [Nat.add_sub_cancel' hn] at this
  cases k with
  | one =>
    simp only [valid, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [integral]
    rw [hp h.1, I4P2RayGraded.value_mul _ _ _ _
      (by simp [I4P2RayGraded.imul, i4_p2_ray_one_tree_length]) h.1 hx,
      I4P2RayGraded.value_imul, i4_p2_ray_one_tree_value j (by omega) hx]
    simp only [I4P2RayPoly.intValue, I4P2RayPart.integral]
    push_cast
    ring
  | lin =>
    simp only [valid, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [integral]
    rw [hp h.1, I4P2RayGraded.value_mul _ _ _ _
      (by simp [I4P2RayGraded.imul, i4_p2_ray_lin_tree_length]) h.1 hx,
      I4P2RayGraded.value_imul, i4_p2_ray_lin_tree_value j (by omega) hx]
    have h₂ : (2 : ℝ) ^ (3 - w.length) * 2 ^ (w.length + 1) = 16 := by
      rw [← pow_add, show 3 - w.length + (w.length + 1) = 4 by omega]
      norm_num
    simp only [I4P2RayPoly.intValue, I4P2RayPart.integral]
    push_cast
    linear_combination (P.value m (i4OuterHalfMap x) x *
      i4P2RayLinEnd j (i4OuterHalfMap x) w) * h₂
  | pole e =>
    simp only [valid, Nat.ble_eq] at h
    simp only [integral]
    rw [hp (by omega)]
    simp only [I4P2RayGraded.value, add_zero]
    rw [I4P2RayPoly.value_mul _ _ _ _ _ _ (by omega) hx]
    simp only [I4P2RayPoly.value, mul_zero, add_zero, I4P2RayTree.value_smul,
      I4P2RayPart.integral]
    have hS := i4_p2_ray_word_value j (w := e :: w) (by simp only [List.length_cons]; omega) hx
    rw [List.length_cons] at hS
    rw [hS]
    push_cast
    ring

/-- Value of the sector integral of a list of groups. -/
theorem I4P2RayGroup.total_value (j : I4ReciprocalSector) {L : List I4P2RayGroup}
    (h : L.all I4P2RayGroup.valid = true) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (total j L).value (i4OuterHalfMap x) x 4 = 16 *
      (L.map fun g => g.coeff.value g.weight (i4OuterHalfMap x) x *
        g.part.integral j (i4OuterHalfMap x) g.word).sum := by
  induction L with
  | nil => simp [total, I4P2RayGraded.value]
  | cons g L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change (I4P2RayGraded.add (g.integral j) (total j L)).value _ _ _ = _
    rw [I4P2RayGraded.value_add, ih h.2, g.integral_value j h.1 hx, List.map_cons,
      List.sum_cons, mul_add]

end QED.ThreeLoopE

end
