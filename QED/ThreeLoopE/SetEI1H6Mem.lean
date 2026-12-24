/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H6Tools
public import QED.ThreeLoopE.SetEI1UStep
import Mathlib.Tactic.FieldSimp

/-!
# Expansions of `i1uF` in `p` and `t` at fixed `q`

`h6F_mem_top`, `h6F_mem_zero`: in the coordinates `log p`, `|log t|` the function `i1uF p q t` is of
class `WexpMem {0, 1}` for `t ≥ 1` and of class `WexpMem {0}` for `t ≤ 1`.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The root of the denominator of the prefactors, in `p`. -/
noncomputable def h6Root (q t : ℝ) : ℝ := q / (q * t + q + t)

/-- The five prefactors in terms of kernels. -/
theorem h6F_eq {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) : i1uF p q t =
    1 / 2 * ((1 - t * (t + 1)⁻¹) * (1 - p * (p + h6Root q t)⁻¹)) * i1uSum i1uWords1 p q t +
    1 / 2 * (t * (t + 1)⁻¹ * (p * (p + h6Root q t)⁻¹ * (q⁻¹ * (1 - t * (t + q / (q + 1))⁻¹))) *
      (1 - p * (p + h6Root q t)⁻¹)) * i1uSum i1uWords2 p q t +
    1 / 2 * (t * (t + 1)⁻¹ * (1 - p * (p + h6Root q t)⁻¹)) * i1uSum i1uWords3 p q t +
    1 / 2 * ((1 - t * (t + q / (q + 1))⁻¹) * (p * (p + h6Root q t)⁻¹)) * i1uSum i1uWords4 p q t +
    1 / 2 * (t * (t + 1)⁻¹ * (p * (p + h6Root q t)⁻¹ *
      (1 + p * (p + h6Root q t)⁻¹ * (q⁻¹ * (1 - t * (t + q / (q + 1))⁻¹))))) *
        i1uSum i1uWords5 p q t := by
  have hD : 0 < i1UDen p q t := by unfold i1UDen; positivity
  have k : p * (p + h6Root q t)⁻¹ = p * (q * t + q + t) / i1UDen p q t := by
    unfold h6Root i1UDen; field_simp
  have k' : 1 - p * (p + h6Root q t)⁻¹ = q / i1UDen p q t := by
    rw [k, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']; unfold i1UDen; ring
  have r : 1 - t * (t + q / (q + 1))⁻¹ = q / (q * t + q + t) := by field_simp; ring
  have s : 1 - t * (t + 1)⁻¹ = 1 / (t + 1) := by field_simp; ring
  have e : p * q * t + p * q + p * t + p + q = i1UDen p q t + p := by unfold i1UDen; ring
  rw [k', r, s, k, i1uF, e]
  generalize i1UDen p q t = D at hD
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · field_simp
        · congr 1; field_simp
      · congr 1; field_simp
    · congr 1; field_simp
  · congr 1; field_simp

variable {M : Set ℝ} {ς m q : ℝ}

/-- The letters in `p` and `q` as functions of `t = exp (ς Y)`. -/
structure H6Letters (q ς m m' : ℝ) : Prop where
  l6 : WexpLetter m fun Y => i1uLetP q (exp (ς * Y)) 6
  l7 : WexpLetter m fun Y => i1uLetP q (exp (ς * Y)) 7
  l8 : WexpLetter m fun Y => i1uLetP q (exp (ς * Y)) 8
  root : WexpLetter m fun Y => h6Root q (exp (ς * Y))
  l5 : WexpLetter m' fun Y => i1uLetQ (exp (ς * Y)) 5

theorem h6Sum_mem (h0 : 0 ∈ M) (hς : ς = 1 ∨ ς = -1) (hm : m ∈ M) {m' : ℝ} (hm' : m' = 0 ∨ m' = 1)
    (hq : 0 < q) (H : H6Letters q ς m m') (L : List (List ℕ × ℤ × ℤ × ℤ)) :
    WexpMem M fun X Y => i1uSum L (exp X) q (exp (ς * Y)) := by
  have hP (w : List ℕ) : WexpMem M fun X Y => i1uInP (exp X) q (exp (ς * Y)) w := by
    unfold i1uInP
    split_ifs with hw
    · have := wexp_word h0 (w := w.map fun i Y => i1uLetP q (exp (ς * Y)) i) fun c h => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        have hi := hw i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        exacts [.inl fun _ _ => by simp [i1uLetP], .inr ⟨m, hm, H.l6⟩, .inr ⟨m, hm, H.l7⟩,
          .inr ⟨m, hm, H.l8⟩]
      simpa only [List.map_map, Function.comp_def] using this
    · exact .const h0 0
  have hQ (w : List ℕ) : WexpMem M fun _ Y => i1uInQ q (exp (ς * Y)) w := by
    unfold i1uInQ
    split_ifs with hw
    · have h01 : m' ∈ ({0, 1} : Set ℝ) := by simpa using hm'
      have := wexp_word (M := {0, 1}) (by simp)
        (w := w.map fun i Y => i1uLetQ (exp (ς * Y)) i) fun c h => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
          have hi := hw i hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          have h5 := H.l5
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact .inl fun _ _ => by simp [i1uLetQ]
          · exact .inr ⟨0, by simp, by simpa [i1uLetQ] using wexpLetter_one⟩
          · exact .inr ⟨m', h01, h5⟩
          · exact .inl fun _ _ => by simp [i1uLetQ]
          · exact .inr ⟨m', h01, by simpa [i1uLetQ] using h5⟩
      have := h6_slice this (log q) h0
      simpa only [List.map_map, Function.comp_def, exp_log hq] using this
    · exact .const h0 0
  have hT (w : List ℕ) : WexpMem M fun _ Y => i1uInT (exp (ς * Y)) w := by
    refine WexpMem.right_var h0 (h := fun T => i1uInT (exp T) w) ?_ hς
    unfold i1uInT
    split_ifs
    · have := (wexp_word (M := {0}) rfl (w := w.map fun i _ => i1uLetT i) fun c h => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        unfold i1uLetT
        split_ifs
        exacts [.inr ⟨0, rfl, wexpLetter_one⟩, .inl fun _ _ => rfl]).restrict
      simpa only [List.map_map, Function.comp_def] using this
    · exact .const 0
  refine WexpMem.list_sum h0 L fun a _ => .mul_const ?_ _
  refine mwordConv_rec (β := ℝ × ℝ) (P := fun G => WexpMem M fun X Y => G (X, Y))
    (fun _ _ => WexpMem.add) (F := fun z u => i1uInP (exp z.1) q (exp (ς * z.2)) u)
    (G := fun z v => mwordConv (i1uInQ q (exp (ς * z.2))) (i1uInT (exp (ς * z.2))) v)
    fun u v _ => (hP u).mul ?_
  exact mwordConv_rec (β := ℝ × ℝ) (P := fun G => WexpMem M fun X Y => G (X, Y))
    (fun _ _ => WexpMem.add) (F := fun z u => i1uInQ q (exp (ς * z.2)) u)
    (G := fun z v => i1uInT (exp (ς * z.2)) v) fun u v _ => (hQ u).mul (hT v)

theorem h6F_mem (h0 : 0 ∈ M) (hς : ς = 1 ∨ ς = -1) (hm : m ∈ M) {m' : ℝ} (hm' : m' = 0 ∨ m' = 1)
    (hq : 0 < q) (H : H6Letters q ς m m') : WexpMem M fun X Y => i1uF (exp X) q (exp (ς * Y)) := by
  have k := H.root.kernel hm
  have t1 := WexpMem.right_var h0 (wexpE_kernel one_pos) hς
  have t2 := WexpMem.right_var h0 (wexpE_kernel (show 0 < q / (q + 1) by positivity)) hς
  have one := WexpMem.const h0 1
  have b := (one.sub t2).mul_const q⁻¹
  have S := h6Sum_mem h0 hς hm hm' hq H
  exact (((((((one.sub t1).mul (one.sub k)).mul_const (1 / 2)).mul (S i1uWords1)).add
    (((((t1.mul (k.mul b)).mul (one.sub k)).mul_const (1 / 2)).mul (S i1uWords2)))).add
    (((t1.mul (one.sub k)).mul_const (1 / 2)).mul (S i1uWords3))).add
    ((((one.sub t2).mul k).mul_const (1 / 2)).mul (S i1uWords4))).add
    (((t1.mul (k.mul (one.add (k.mul b)))).mul_const (1 / 2)).mul (S i1uWords5)) |>.congr
    fun X Y _ => (h6F_eq (exp_pos X) hq (exp_pos _)).symm

/-! ### The letters -/

/-- The letters in `p`, divided by `y`, at `t = 1 / y`. -/
noncomputable def h6LetY (q : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  if i = 6 then 1 / (1 + y) else if i = 7 then q / ((q + 1) * (1 + y)) else
    if i = 8 then (q + 1 + q * y) / ((q + 1) * (1 + y) ^ 2) else 0

theorem h6LetP_top (q : ℝ) (i : ℕ) (Y : ℝ) :
    i1uLetP q (exp Y) i = exp (-Y) * h6LetY q i (exp (-Y)) := by
  have e : exp Y = (exp (-Y))⁻¹ := by rw [exp_neg, inv_inv]
  rw [e]
  have h := exp_pos (-Y)
  generalize exp (-Y) = y at h
  unfold i1uLetP h6LetY
  split_ifs
  · field_simp
  · rcases eq_or_ne (q + 1) 0 with h1 | h1
    · simp [h1]
    · field_simp
  · rcases eq_or_ne (q + 1) 0 with h1 | h1
    · simp [h1]
    · field_simp; try ring
  · simp

theorem h6LetQ_top (Y : ℝ) : i1uLetQ (exp Y) 5 = 1 / (1 + exp (-Y)) := by
  simp only [i1uLetQ, exp_neg]
  have := exp_pos Y
  simp
  field_simp

theorem h6Root_top (hq : 0 < q) (Y : ℝ) :
    h6Root q (exp Y) = exp (-Y) * (q / (q + 1 + q * exp (-Y))) := by
  have := exp_pos Y
  rw [h6Root, exp_neg]
  field_simp
  try ring

theorem h6Letters_top (hq : 0 < q) : H6Letters q 1 1 0 := by
  have hp {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ y := hy.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine h6_letter_of_diff (d := fun y => 1 / (1 + y)) (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)) (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp only [one_mul, h6LetP_top]; simp [h6LetY]
  · refine h6_letter_of_diff (d := fun y => q / ((q + 1) * (1 + y)))
      (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp only [one_mul, h6LetP_top]; simp [h6LetY]
  · refine h6_letter_of_diff (d := fun y => (q + 1 + q * y) / ((q + 1) * (1 + y) ^ 2))
      (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp only [one_mul, h6LetP_top]; simp [h6LetY]
  · refine h6_letter_of_diff (d := fun y => q / (q + 1 + q * y)) (by unfold h6Root; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp only [one_mul, h6Root_top hq]
  · refine h6_letter_of_diff (d := fun y => 1 / (1 + y)) (by simp only [i1uLetQ]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)) (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp only [one_mul, h6LetQ_top]; simp

theorem h6Letters_zero (hq : 0 < q) : H6Letters q (-1) 0 1 := by
  have hp {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ y := hy.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine h6_letter_of_diff (d := fun y => 1 / (y + 1)) (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)) (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp [i1uLetP]
  · refine h6_letter_of_diff (d := fun y => q / ((q + 1) * (y + 1)))
      (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp [i1uLetP]
  · refine h6_letter_of_diff (d := fun y => (q * y + q + y) / ((q + 1) * (y + 1) ^ 2))
      (by simp only [i1uLetP]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp [i1uLetP]
  · refine h6_letter_of_diff (d := fun y => q / (q * y + q + y)) (by unfold h6Root; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp; positivity))
      (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp [h6Root]
  · refine h6_letter_of_diff (d := fun y => 1 / (y + 1)) (by simp only [i1uLetQ]; fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)) (fun y hy => ?_) fun Y => ?_
    · have := hp hy; positivity
    · have := hp hy; positivity
    · simp [i1uLetQ, div_eq_mul_inv]

/-- **The side `t ≥ 1`.** -/
theorem h6F_mem_top (hq : 0 < q) :
    WexpMem {0, 1} fun X Y => i1uF (exp X) q (exp (1 * Y)) :=
  h6F_mem (by simp) (.inl rfl) (by simp) (.inl rfl) hq (h6Letters_top hq)

/-- **The side `t ≤ 1`.** -/
theorem h6F_mem_zero (hq : 0 < q) :
    WexpMem {0} fun X Y => i1uF (exp X) q (exp (-1 * Y)) :=
  h6F_mem rfl (.inr rfl) rfl (.inr rfl) hq (h6Letters_zero hq)

end QED.ThreeLoopE

end
