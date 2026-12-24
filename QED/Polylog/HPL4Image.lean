/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Letter
public import QED.Polylog.HPLRegular
public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Letterwise images of words in five letters

Tools for substitution theorems on the words `hpl4`: a finite combination of words is a list
`List (ℤ × List Letter4)` with the value `hpl4Eval`, and `wordImage tab w` is the combination
obtained from the word `w` when each letter `c` is replaced by the signed list of letters `tab c`.

## Main definitions

* `QED.Polylog.HPL4.to4`: the letters `0, 1, -1` as letters of the larger alphabet.
* `QED.Polylog.HPL4.wordImage`, `QED.Polylog.HPL4.hpl4Eval`.

## Main results

* `QED.Polylog.HPL4.hpl_eq_hpl4`: the letters `0, 1, -1` give `hpl`.
* `QED.Polylog.HPL4.hpl4_one_mul_hpl4_one`: the shuffle product at `1`.
* `QED.Polylog.HPL4.hasDerivAt_hpl4Eval_wordImage`: the derivative of the image of a word.
-/

@[expose] public section

open Real Set Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-- A letter `0`, `1`, `-1` as a letter of the larger alphabet. -/
def to4 : Letter → Letter4
  | .zero => .zero
  | .one => .one
  | .negOne => .negOne

/-- The letters `0`, `1`, `-1` give the harmonic polylogarithms. -/
theorem hpl_eq_hpl4 (w : List Letter) (x : ℝ) : hpl w x = hpl4 (w.map to4) x := by
  induction w generalizing x with
  | nil => simp
  | cons c w ih =>
    have h0 (d : Letter) : to4 d = Letter4.zero ↔ d = Letter.zero := by cases d <;> decide
    have h : AllZero (c :: w) ↔ MwordZeros Letter4.zero ((c :: w).map to4) := by
      simp only [AllZero, MwordZeros, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, h0]
    by_cases hz : AllZero (c :: w)
    · rw [hpl_of_allZero hz, hpl4, mwordK_of_zeros (h.1 hz), List.length_map]
    · rw [hpl_cons_of_not_allZero hz, List.map_cons, hpl4_cons fun hh => hz (h.2 hh)]
      simp only [ih]
      cases c <;> rfl

/-- The value at `1` of a word that does not start with `1` (the empty word included). -/
theorem tendsto_hpl4_of_head_ne_one {w : List Letter4} (hw : w.head? ≠ some .one) :
    Tendsto (hpl4 w) (𝓝[<] 1) (𝓝 (hpl4 w 1)) := by
  cases w with
  | nil =>
    rw [show hpl4 [] = fun _ => (1 : ℝ) from funext hpl4_nil]
    exact tendsto_const_nhds
  | cons a w => exact tendsto_hpl4_one (by simpa using hw) w

/-- Shuffles of two words that do not start with `c` do not start with `c`. -/
theorem head_ne_of_mem_shuffle4 {c : Letter4} {u v w : List Letter4} (hw : w ∈ shuffle u v)
    (hu : u.head? ≠ some c) (hv : v.head? ≠ some c) : w.head? ≠ some c := by
  match u, v with
  | [], v => simp only [shuffle_nil_left, List.mem_singleton] at hw; rwa [hw]
  | d :: u, [] => simp only [shuffle_nil_right, List.mem_singleton] at hw; rwa [hw]
  | d :: u, e :: v =>
    simp only [shuffle_cons_cons, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', -, rfl⟩ | ⟨w', -, rfl⟩
    · simpa using hu
    · simpa using hv

/-- **The shuffle product at `1`** for words in five letters that do not start with `1`
(trailing zeros are allowed). -/
theorem hpl4_one_mul_hpl4_one {u v : List Letter4} (hu : u.head? ≠ some .one)
    (hv : v.head? ≠ some .one) :
    hpl4 u 1 * hpl4 v 1 = ((shuffle u v).map fun w => hpl4 w 1).sum := by
  have h1 := (tendsto_hpl4_of_head_ne_one hu).mul (tendsto_hpl4_of_head_ne_one hv)
  have h2 : Tendsto (fun x => ((shuffle u v).map fun w => hpl4 w x).sum) (𝓝[<] 1)
      (𝓝 ((shuffle u v).map fun w => hpl4 w 1).sum) :=
    tendsto_list_sum _ fun w hw => tendsto_hpl4_of_head_ne_one (head_ne_of_mem_shuffle4 hw hu hv)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact (mwordK_mul u v (fun c _ => good_kernel c)
    (fun c _ => good_kernel c) x hx).symm

/-! ### Signed lists of words and letterwise images -/

/-- The value `∑ k H(w; y)` of a signed list of words. -/
noncomputable def hpl4Eval (L : List (ℤ × List Letter4)) (y : ℝ) : ℝ :=
  (L.map fun r => (r.1 : ℝ) * hpl4 r.2 y).sum

/-- The image of a word when each letter is replaced by a signed list of letters. -/
def wordImage {α β : Type*} (tab : α → List (ℤ × β)) : List α → List (ℤ × List β)
  | [] => [(1, [])]
  | c :: q => (tab c).flatMap fun p => (wordImage tab q).map fun r => (p.1 * r.1, p.2 :: r.2)

theorem mem_wordImage_cons {α β : Type*} {tab : α → List (ℤ × β)} {c : α} {q : List α}
    {r : ℤ × List β} (hr : r ∈ wordImage tab (c :: q)) :
    ∃ p ∈ tab c, ∃ r' ∈ wordImage tab q, r = (p.1 * r'.1, p.2 :: r'.2) := by
  simp only [wordImage, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨p, hp, r', hr', rfl⟩ := hr
  exact ⟨p, hp, r', hr', rfl⟩

@[simp] theorem hpl4Eval_nil (y : ℝ) : hpl4Eval [] y = 0 := rfl

@[simp] theorem hpl4Eval_cons (r : ℤ × List Letter4) (L : List (ℤ × List Letter4)) (y : ℝ) :
    hpl4Eval (r :: L) y = r.1 * hpl4 r.2 y + hpl4Eval L y := by
  simp [hpl4Eval]

theorem hpl4Eval_append (L M : List (ℤ × List Letter4)) (y : ℝ) :
    hpl4Eval (L ++ M) y = hpl4Eval L y + hpl4Eval M y := by
  simp [hpl4Eval]

theorem tendsto_hpl4Eval_one (L : List (ℤ × List Letter4))
    (hL : ∀ r ∈ L, r.2.head? ≠ some .one) :
    Tendsto (hpl4Eval L) (𝓝[<] 1) (𝓝 (hpl4Eval L 1)) :=
  tendsto_list_sum _ fun r hr => (tendsto_hpl4_of_head_ne_one (hL r hr)).const_mul _

theorem tendsto_hpl4Eval_zero (L : List (ℤ × List Letter4))
    (hL : ∀ r ∈ L, ¬MwordZeros .zero r.2) :
    Tendsto (hpl4Eval L) (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_list_sum (f := fun (r : ℤ × List Letter4) y => (r.1 : ℝ) * hpl4 r.2 y)
    (a := fun _ => (0 : ℝ)) (x := 𝓝[>] (0 : ℝ)) L fun r hr => by
      simpa using (hpl4_tendsto_zero (hL r hr)).const_mul (r.1 : ℝ)
  simp only [List.map_const', List.sum_replicate, smul_zero] at this
  exact this

/-- The derivative of a signed list with a letter prepended to every word. -/
theorem hasDerivAt_hpl4Eval_map (e : ℤ) (d : Letter4) (L : List (ℤ × List Letter4)) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hpl4Eval (L.map fun r => (e * r.1, d :: r.2)))
      (e * d.kernel y * hpl4Eval L y) y := by
  induction L with
  | nil =>
    rw [hpl4Eval_nil, mul_zero]
    exact hasDerivAt_const y (0 : ℝ)
  | cons r L ih =>
    have h := ((hpl4_hasDerivAt d r.2 hy).const_mul ((e * r.1 : ℤ) : ℝ)).add ih
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · simp
    · rw [hpl4Eval_cons]
      push_cast
      ring

/-- **The derivative of the image of a word**: the image of the first letter as a kernel times
the image of the rest. -/
theorem hasDerivAt_hpl4Eval_wordImage {α : Type*} (tab : α → List (ℤ × Letter4)) (c : α)
    (q : List α) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hpl4Eval (wordImage tab (c :: q)))
      (((tab c).map fun p => (p.1 : ℝ) * p.2.kernel y).sum * hpl4Eval (wordImage tab q) y) y := by
  simp only [wordImage]
  induction tab c with
  | nil =>
    rw [List.map_nil, List.sum_nil, zero_mul]
    exact hasDerivAt_const y (0 : ℝ)
  | cons p l ih =>
    have h := (hasDerivAt_hpl4Eval_map p.1 p.2 (wordImage tab q) hy).add ih
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · simp [List.flatMap_cons, hpl4Eval_append]
    · rw [List.map_cons, List.sum_cons]
      ring

end QED.Polylog.HPL4

end
