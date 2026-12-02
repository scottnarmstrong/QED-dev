/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxKernel
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Multiplicities in the signed shuffle power of master I15

Summing the shuffle of a singleton with a word counts each resulting weighted
word once per insertion position. The fourth power therefore needs only one
evaluation of each word at each length.
-/

public section

open Real QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Sum of the four weighted prefixes of a slice word. -/
@[expose] noncomputable def i15Hx4Prepend (m : ℝ) (F : List I15Hx4Letter → ℝ)
    (w : List I15Hx4Letter) : ℝ :=
  F (.zero :: w) + F (.one :: w) + m * F (.pos :: w) + m * F (.neg :: w)

/-- Sum over all signed words of the given length, weighted by their letters. -/
@[expose] noncomputable def i15Hx4Moment (m : ℝ) :
    ℕ → (List I15Hx4Letter → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => i15Hx4Moment m n (i15Hx4Prepend m F)

private noncomputable def i15Hx4ShuffleLetter (m : ℝ) (F : List I15Hx4Letter → ℝ)
    (w : List I15Hx4Letter) : ℝ :=
  ((shuffle [.zero] w).map F).sum + ((shuffle [.one] w).map F).sum +
    m * ((shuffle [.pos] w).map F).sum + m * ((shuffle [.neg] w).map F).sum

private theorem i15Hx4Prepend_split (m c : ℝ) (F G : List I15Hx4Letter → ℝ) :
    i15Hx4Prepend m (fun w => c * F w + G w) =
      fun w => c * i15Hx4Prepend m F w + i15Hx4Prepend m G w := by
  funext w
  unfold i15Hx4Prepend
  ring

private theorem i15Hx4Moment_split (m c : ℝ) (n : ℕ) (F G : List I15Hx4Letter → ℝ) :
    i15Hx4Moment m n (fun w => c * F w + G w) =
      c * i15Hx4Moment m n F + i15Hx4Moment m n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [i15Hx4Moment, i15Hx4Prepend_split]
    exact ih _ _

private theorem i15Hx4Prepend_shuffle (m : ℝ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Prepend m (i15Hx4ShuffleLetter m F) =
      fun w => i15Hx4Prepend m (i15Hx4Prepend m F) w +
        i15Hx4ShuffleLetter m (i15Hx4Prepend m F) w := by
  funext w
  have he (a b : I15Hx4Letter) :
      ((shuffle [a] (b :: w)).map F).sum =
        F (a :: b :: w) + ((shuffle [a] w).map fun v => F (b :: v)).sum := by
    simp [shuffle_cons_cons, Function.comp_def]
  have hs (a : I15Hx4Letter) :
      ((shuffle [a] w).map (i15Hx4Prepend m F)).sum =
        ((shuffle [a] w).map fun v => F (.zero :: v)).sum +
          ((shuffle [a] w).map fun v => F (.one :: v)).sum +
          m * ((shuffle [a] w).map fun v => F (.pos :: v)).sum +
          m * ((shuffle [a] w).map fun v => F (.neg :: v)).sum := by
    change ((shuffle [a] w).map fun v =>
      F (.zero :: v) + F (.one :: v) + m * F (.pos :: v) + m * F (.neg :: v)).sum = _
    simp only [List.sum_map_add, List.sum_map_mul_left]
  change i15Hx4ShuffleLetter m F (.zero :: w) + i15Hx4ShuffleLetter m F (.one :: w) +
    m * i15Hx4ShuffleLetter m F (.pos :: w) + m * i15Hx4ShuffleLetter m F (.neg :: w) = _
  simp only [i15Hx4ShuffleLetter, he, hs, i15Hx4Prepend]
  ring

private theorem i15Hx4Moment_shuffle (m : ℝ) (n : ℕ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Moment m n (i15Hx4ShuffleLetter m F) =
      (n + 1 : ℝ) * i15Hx4Moment m (n + 1) F := by
  induction n generalizing F with
  | zero => simp [i15Hx4Moment, i15Hx4ShuffleLetter, i15Hx4Prepend]
  | succ n ih =>
    rw [i15Hx4Moment, i15Hx4Prepend_shuffle,
      show (fun w => i15Hx4Prepend m (i15Hx4Prepend m F) w +
        i15Hx4ShuffleLetter m (i15Hx4Prepend m F) w) =
        (fun w => 1 * i15Hx4Prepend m (i15Hx4Prepend m F) w +
          i15Hx4ShuffleLetter m (i15Hx4Prepend m F) w) by simp]
    rw [i15Hx4Moment_split, ih]
    simp only [i15Hx4Moment, Nat.cast_succ]
    ring

private theorem i15Hx4Moment_step (m c : ℝ) (n : ℕ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Moment m n (fun w => c * F w + i15Hx4ShuffleLetter m F w) =
      c * i15Hx4Moment m n F + (n + 1 : ℝ) * i15Hx4Moment m (n + 1) F := by
  rw [i15Hx4Moment_split, i15Hx4Moment_shuffle]

private theorem i15Hx4Eval_sum (G H : List I15Hx4Letter → ℝ) (c : ℝ)
    (L : List (ℝ × List I15Hx4Letter)) :
    i15Hx4Eval (fun w _ => c * G w + H w) L 1 =
      c * i15Hx4Eval (fun w _ => G w) L 1 + i15Hx4Eval (fun w _ => H w) L 1 := by
  induction L with
  | nil => simp [i15Hx4Eval]
  | cons h L ih =>
    simp only [i15Hx4Eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem i15Hx4Eval_product_cons (F : List I15Hx4Letter → ℝ) (s : ℝ × List I15Hx4Letter)
    (L M : List (ℝ × List I15Hx4Letter)) :
    i15Hx4Eval (fun w _ => F w) (i15Hx4Product (s :: L) M) 1 =
      s.1 * i15Hx4Eval (fun v _ => ((shuffle s.2 v).map F).sum) M 1 +
        i15Hx4Eval (fun w _ => F w) (i15Hx4Product L M) 1 := by
  have he : i15Hx4Eval (fun w _ => F w)
        (M.flatMap fun t => (shuffle s.2 t.2).map fun w => (s.1 * t.1, w)) 1 =
      s.1 * i15Hx4Eval (fun v _ => ((shuffle s.2 v).map F).sum) M 1 := by
    induction M with
    | nil => simp [i15Hx4Eval]
    | cons t M ih =>
      simp only [i15Hx4Eval, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at ih ⊢
      rw [ih, List.sum_map_mul_left]
      ring
  change i15Hx4Eval (fun w _ => F w)
      (_ ++ i15Hx4Product L M) 1 = _
  have happ (A B : List (ℝ × List I15Hx4Letter)) :
      i15Hx4Eval (fun w _ => F w) (A ++ B) 1 =
      i15Hx4Eval (fun w _ => F w) A 1 + i15Hx4Eval (fun w _ => F w) B 1 := by
    simp only [i15Hx4Eval, List.map_append, List.sum_append]
  rw [happ, he]

private theorem i15Hx4Eval_power_step (u m : ℝ) (n : ℕ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Eval (fun w _ => F w) (i15Hx4Power (i15Hx4Linear u m) (n + 1)) 1 =
      i15Hx4Eval (fun w _ => -log u * F w + i15Hx4ShuffleLetter m F w)
        (i15Hx4Power (i15Hx4Linear u m) n) 1 := by
  simp only [i15Hx4Power, i15Hx4Linear, i15Hx4Eval_product_cons]
  rw [i15Hx4Eval_sum]
  have hh (G H : List I15Hx4Letter → ℝ) (L : List (ℝ × List I15Hx4Letter)) :
      i15Hx4Eval (fun w _ => G w + H w) L 1 =
        i15Hx4Eval (fun w _ => G w) L 1 + i15Hx4Eval (fun w _ => H w) L 1 := by
    simpa only [one_mul] using i15Hx4Eval_sum G H 1 L
  simp only [i15Hx4ShuffleLetter, hh, shuffle_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  have hm (L : List (ℝ × List I15Hx4Letter)) (G : List I15Hx4Letter → ℝ) :
      (L.map fun cw => cw.1 * (m * G cw.2)).sum =
        m * (L.map fun cw => cw.1 * G cw.2).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro cw _
    ring
  simp only [i15Hx4Product, List.flatMap_nil, i15Hx4Eval, List.map_nil, List.sum_nil]
  rw [hm _ (fun w => ((shuffle [.pos] w).map F).sum),
    hm _ (fun w => ((shuffle [.neg] w).map F).sum)]
  ring

/-- Fourth powers have insertion multiplicities 1, 4, 12, 24 and 24. -/
theorem i15Hx4Fourth_moments (u m : ℝ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Eval (fun w _ => F w) (i15Hx4Power (i15Hx4Linear u m) 4) 1 =
      (-log u) ^ 4 * i15Hx4Moment m 0 F + 4 * (-log u) ^ 3 * i15Hx4Moment m 1 F +
        12 * (-log u) ^ 2 * i15Hx4Moment m 2 F + 24 * (-log u) * i15Hx4Moment m 3 F +
        24 * i15Hx4Moment m 4 F := by
  rw [i15Hx4Eval_power_step u m 3, i15Hx4Eval_power_step u m 2,
    i15Hx4Eval_power_step u m 1, i15Hx4Eval_power_step u m 0, i15Hx4Power]
  have hzero (G : List I15Hx4Letter → ℝ) :
      i15Hx4Eval (fun w _ => G w) [(1, [])] 1 = i15Hx4Moment m 0 G := by
    simp [i15Hx4Eval, i15Hx4Moment]
  rw [hzero]
  simp only [i15Hx4Moment_step]
  norm_num
  ring

/-- The order-independent enumeration of moments can prepend one fixed letter at a time. -/
theorem i15Hx4Moment_cons (m : ℝ) (n : ℕ) (F : List I15Hx4Letter → ℝ) :
    i15Hx4Moment m (n + 1) F =
      i15Hx4Moment m n (fun w => F (.zero :: w)) +
        i15Hx4Moment m n (fun w => F (.one :: w)) +
        m * i15Hx4Moment m n (fun w => F (.pos :: w)) +
        m * i15Hx4Moment m n (fun w => F (.neg :: w)) := by
  have hadd (G H : List I15Hx4Letter → ℝ) :
      i15Hx4Moment m n (fun w => G w + H w) =
        i15Hx4Moment m n G + i15Hx4Moment m n H := by
    simpa only [one_mul] using i15Hx4Moment_split m 1 n G H
  have hmul (G : List I15Hx4Letter → ℝ) :
      i15Hx4Moment m n (fun w => m * G w) = m * i15Hx4Moment m n G := by
    have hz : i15Hx4Moment m n (fun _ => 0) = 0 := by
      clear hadd
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [i15Hx4Moment, show i15Hx4Prepend m (fun _ => 0) = (fun _ => 0) by
          funext v
          simp [i15Hx4Prepend]]
        exact ih
    simpa only [add_zero, hz] using i15Hx4Moment_split m m n G (fun _ => 0)
  rw [i15Hx4Moment]
  change i15Hx4Moment m n (fun w => _ + _ + m * _ + m * _) = _
  rw [hadd, hadd, hadd, hmul, hmul]

end QED.ThreeLoopD
