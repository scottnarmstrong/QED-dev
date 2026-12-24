/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordCross
public import QED.ThreeLoopE.SetEI1USlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The 37 words of the slice as words at infinity

`lk_slW`: for `s, g, u > 0` off the root `b` of `u (g + 1)² (s g² + 2 g + 1) - s g⁴`, the function
`slW` of the slice is a sum of words at infinity of length two whose letters move with `u`. The
words are expanded in `u` across `b` (`mwordCross_glue`), then in `s` and in `g`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordSum QED.Polylog.MwordTable

namespace QED.ThreeLoopE

/-! ### Three fibrations in a row across a root -/

section Chain

variable {T₁ T₂ T₃ : MwordTable} {B₂ B₃ s x y z : ℝ} {c₁ c₂ c₂' K₂ c₃ c₃' K₃ : ℕ → ℝ → ℝ}
  {Λ : ℕ → ℝ} {U V : List (List ℕ)} {F : MwordTable.Input} {E : MwordTarget} {Y : List ℕ → ℝ}

/-- `mwordChain_sound` with any words `Y` in the first variable. -/
theorem mwordChain_sound_of (hY : Mult Y)
    (h₁ : ∀ w : List ℕ, (∀ i ∈ w, i < T₁.lead.length) → okWord T₁ (w ++ [0]) = true →
      mwordInf (w.map (c₁ · x)) = (fib T₁ w.length w).value s (c₂ · y) Y)
    (h₂ : MwordFamily T₂ B₂ s c₂ c₂' K₂ (c₃ · z)) (h₃ : MwordFamily T₃ B₃ s c₃ c₃' K₃ Λ)
    (o₂ : T₂.ok = true) (o₃ : T₃.ok = true)
    (hy : y ∈ Ioo 0 B₂) (hz : z ∈ Ioo 0 B₃) (hU : U.Nodup) (hV : V.Nodup)
    (h : mwordChain T₁ T₂ T₃ U V F E = true) :
    (F.map fun q => poly s q.1 * ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod *
      Y q.2.2)).sum = (E.map fun e => Y e.1 * (mwordK K₂ 0 e.2.1 y *
        (poly s e.2.2.2 * keyValue Λ (fun w => mwordK K₃ 0 w z) e.2.2.1))).sum := by
  simp only [mwordChain, forceTarget_eq, forceSum_eq, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h
  have hterm (q : List ℤ × List (List ℕ) × List ℕ) (hq : ∀ w ∈ q.2.1,
      (∀ i ∈ w, i < T₁.lead.length) ∧ okWord T₁ (w ++ [0]) = true) :
      (expandTerm T₁ q).value s (c₂ · y) Y = poly s q.1 *
        ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod * Y q.2.2) := by
    obtain ⟨a, L, v⟩ := q
    rw [expandTerm]
    induction L with
    | nil => simp [keyValue]
    | cons w L ih =>
      have h3 := hq w List.mem_cons_self
      simp only [List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
      rw [mul_value s _ hY, ih fun w hw => hq w (List.mem_cons_of_mem _ hw), ← h₁ w h3.1 h3.2]
      ring
  have h6 : (F.map fun q => poly s q.1 * ((q.2.1.map fun w => mwordInf (w.map (c₁ · x))).prod *
      Y q.2.2)).sum = (T₁.expand F).value s (c₂ · y) Y := by
    rw [expand, collect_value, value, sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun q hq => ((hterm q fun w hw => ?_).symm))
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 q hq) w hw
    rw [Bool.and_eq_true, List.all_eq_true] at h3
    exact ⟨fun i hi => by simpa using h3.1 i hi, h3.2⟩
  rw [h6, value_eq_wordCoeff (K₂ := K₂) hU _ h3,
    wordSel_sum (fun e : List ℕ × List ℕ × (MwordKey × List ℤ) => e.1) _ hU h4]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  rw [mwordChain₂_sound h₂ h₃ o₂ o₃ hy hz hV (List.all_eq_true.1 h5 u hu),
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  rw [mem_wordSel he]

end Chain

/-! ### Letters and tables -/

/-- The letters in `u`. -/
def lkRatU (s g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [g ^ 2 * s * (g ^ 2 * s + (g + 1) ^ 2), g ^ 2 * s * (g + 1) ^ 2],
      [g ^ 2 * s * (g ^ 2 * s + (g + 1) ^ 2), (g + 1) ^ 2 * (g ^ 2 * s + (g + 1) ^ 2)]⟩
  | 2 => ⟨0, 0, [g ^ 2 * s], [g ^ 2 * s, (g + 1) ^ 2]⟩
  | 3 => ⟨0, 0, [g ^ 2 * s + 2 * g + 1], [g ^ 2 * s + (g + 1) ^ 2]⟩
  | 4 => ⟨0, 0, [1], [1]⟩
  | 5 => ⟨0, 0, [(g ^ 2 * s + g + 1) * (g ^ 2 * s + (g + 1) * (2 * g + 1))],
      [(g ^ 2 * s + (g + 1) ^ 2) ^ 2]⟩
  | 6 => ⟨0, 0, [g ^ 4 * s], [(g ^ 2 * s + g + 1) * (g ^ 2 * s + (g + 1) * (2 * g + 1))]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- The letters in `s`. -/
def lkRatS (g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [2 * g + 1, g ^ 2], [(g + 1) ^ 2, g ^ 2]⟩
  | 3 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4],
      [(g + 1) ^ 4, 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | 4 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- Table for the letters in `u`. -/
def lkTabU : MwordTable where
  gaps := [(0, 1, [(3, 1), (2, -1)]), (0, 2, [(2, -1)]), (0, 3, []), (0, 4, []), (0, 5, []),
    (0, 6, []), (1, 4, [(0, 1), (2, -1)]), (1, 2, [(0, 1), (2, -1)]), (1, 5, [(1, 1), (2, -1)]),
    (3, 4, []), (3, 2, [(1, 1), (2, -1)]), (3, 5, [])]
  lead := [(0, 0), (0, 1), (0, 1), (0, 2), (0, 1), (0, 3), (0, 4)]
  scales := [0]
  atoms := []

/-- Table for the letters in `s`. -/
def lkTabS : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(3, 1), (4, -1)]), (0, 3, [(1, 1), (2, 1), (4, -2)]),
    (0, 4, [(0, 1), (1, -1), (2, -1)]), (1, 2, [(4, -1)]), (1, 3, [(4, -2)]),
    (2, 3, [(0, 1), (4, -2)])]
  lead := [(0, 0), (0, 1), (0, 7), (0, 7), (1, 8)]
  scales := [0, 1]
  atoms := []

/-- The kernels in `u` are `1 / (u + lkRootsU s g k)`; root `1` is `-b`. -/
noncomputable def lkRootsU (s g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(g ^ 4 * s / ((g + 1) ^ 2 * (g ^ 2 * s + 2 * g + 1)))
  | 2 => g ^ 2 * s / (g + 1) ^ 2
  | 3 => (g ^ 2 * s + (g + 1) ^ 2) / (g + 1) ^ 2
  | _ => 1

/-- The poles in `u` of the letters of the slice, as numbers of kernels. -/
def lkCodeU : ℕ → List ℕ
  | 8 => [0] | 9 => [1] | 10 => [2] | 11 => [3] | _ => []

/-- The sum of words at infinity. -/
def lkInput : MwordTable.Input :=
  [([1], [[6], [1]], []), ([-1], [[6], [3]], []), ([-1], [[1]], [1]), ([1], [[3]], [1]),
    ([-1], [[1, 4]], []), ([1], [[1, 2]], []), ([1], [[1, 5]], []), ([1], [[3, 4]], []),
    ([-1], [[3, 2]], []), ([-1], [[3, 5]], [])]

/-- The 37 words of the slice, cut along the path. -/
def lkTarget : MwordTarget :=
  slWords.flatMap fun a => (splits a.1.reverse).flatMap fun p =>
    (pathWords lkCodeU p.1).flatMap fun x => (splits p.2).flatMap fun q =>
      (pathWords slCodeS q.1).flatMap fun y => (pathWords (slCodeG 0 1 2) q.2).map fun z =>
        (x, y, ([z], [a.2]))

/-- Words of length at most two in the letters `0, …, n - 1`. -/
def lkShort (n : ℕ) : List (List ℕ) :=
  [] :: (List.range n).map (fun i => [i]) ++
    (List.range n).flatMap fun i => (List.range n).map fun j => [i, j]

theorem lk_check :
    mwordChain lkTabU lkTabS slTabG (lkShort 4) (lkShort 5) lkInput lkTarget = true := by
  decide +kernel

end QED.ThreeLoopE
