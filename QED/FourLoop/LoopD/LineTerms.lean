/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineReduce
public import QED.FourLoop.LoopD.LineTable

/-!
# Group IV(d): the words of the open line as numbers

* `startP`, `startE`, `startM`: the words of the open line as lists of numbers, read from the
  photon `0`; `wordsP_eq`, `wordsE_eq`, `wordsM_eq`: they are the words of `bareAt`;
* `startTerms`: the words with their weights and the lines that are missing;
* `lineTotal_eq`: **the combination of the diagrams is the sum over these terms**;
* `reducedTerms`, `lineTerms`: the reduced words, and the words of letters;
* `sum_lineTerms`: **the combination of the diagrams is the sum over the words of letters.**
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom)

namespace QED.FourLoop.LoopD.LineRun

/-- The vectors `0, 1, 2, 3`: the momenta of the electron lines and the external momentum. -/
def vec (c : ℕ) : Mom := lineVec (2 * c + 1)

/-- The words with one insertion along the external momentum, read from the photon `0`. -/
def startP : List (List ℕ) := [
  [4, 16, 3, 16, 5, 17, 6, 18, 7, 19],
  [4, 16, 5, 17, 3, 17, 6, 18, 7, 19],
  [4, 16, 5, 17, 6, 18, 3, 18, 7, 19]]

/-- The words with one spatial insertion, read from the photon `0`. -/
def startE : List (List ℕ) := [
  [4, 16, 8, 16, 5, 17, 6, 18, 7, 8],
  [4, 16, 5, 17, 8, 17, 6, 18, 7, 8],
  [4, 16, 5, 17, 6, 18, 8, 18, 7, 8],
  [4, 16, 3, 16, 5, 17, 6, 18, 7, 3],
  [4, 16, 5, 17, 3, 17, 6, 18, 7, 3],
  [4, 16, 5, 17, 6, 18, 3, 18, 7, 3]]

/-- The words with two spatial insertions, read from the photon `0`. -/
def startM : List (List ℕ) := [
  [4, 16, 8, 16, 9, 16, 5, 17, 6, 18, 7, 19, 8, 9],
  [4, 16, 8, 16, 5, 17, 9, 17, 6, 18, 7, 19, 8, 9],
  [4, 16, 8, 16, 5, 17, 6, 18, 9, 18, 7, 19, 8, 9],
  [4, 16, 5, 17, 8, 17, 9, 17, 6, 18, 7, 19, 8, 9],
  [4, 16, 5, 17, 8, 17, 6, 18, 9, 18, 7, 19, 8, 9],
  [4, 16, 5, 17, 6, 18, 8, 18, 9, 18, 7, 19, 8, 9],
  [4, 16, 8, 16, 3, 16, 5, 17, 6, 18, 7, 19, 8, 3],
  [4, 16, 8, 16, 5, 17, 3, 17, 6, 18, 7, 19, 8, 3],
  [4, 16, 8, 16, 5, 17, 6, 18, 3, 18, 7, 19, 8, 3],
  [4, 16, 5, 17, 8, 17, 3, 17, 6, 18, 7, 19, 8, 3],
  [4, 16, 5, 17, 8, 17, 6, 18, 3, 18, 7, 19, 8, 3],
  [4, 16, 5, 17, 6, 18, 8, 18, 3, 18, 7, 19, 8, 3],
  [4, 16, 3, 16, 9, 16, 5, 17, 6, 18, 7, 19, 3, 9],
  [4, 16, 3, 16, 5, 17, 9, 17, 6, 18, 7, 19, 3, 9],
  [4, 16, 3, 16, 5, 17, 6, 18, 9, 18, 7, 19, 3, 9],
  [4, 16, 5, 17, 3, 17, 9, 17, 6, 18, 7, 19, 3, 9],
  [4, 16, 5, 17, 3, 17, 6, 18, 9, 18, 7, 19, 3, 9],
  [4, 16, 5, 17, 6, 18, 3, 18, 9, 18, 7, 19, 3, 9],
  [4, 16, 3, 16, 3, 16, 5, 17, 6, 18, 7, 19, 3, 3],
  [4, 16, 3, 16, 5, 17, 3, 17, 6, 18, 7, 19, 3, 3],
  [4, 16, 3, 16, 5, 17, 6, 18, 3, 18, 7, 19, 3, 3],
  [4, 16, 5, 17, 3, 17, 3, 17, 6, 18, 7, 19, 3, 3],
  [4, 16, 5, 17, 3, 17, 6, 18, 3, 18, 7, 19, 3, 3],
  [4, 16, 5, 17, 6, 18, 3, 18, 3, 18, 7, 19, 3, 3],
  [4, 16, 8, 16, 8, 16, 5, 17, 6, 18, 7, 19],
  [4, 16, 8, 16, 5, 17, 8, 17, 6, 18, 7, 19],
  [4, 16, 8, 16, 5, 17, 6, 18, 8, 18, 7, 19],
  [4, 16, 5, 17, 8, 17, 8, 17, 6, 18, 7, 19],
  [4, 16, 5, 17, 8, 17, 6, 18, 8, 18, 7, 19],
  [4, 16, 5, 17, 6, 18, 8, 18, 8, 18, 7, 19],
  [4, 16, 3, 16, 3, 16, 5, 17, 6, 18, 7, 19],
  [4, 16, 3, 16, 5, 17, 3, 17, 6, 18, 7, 19],
  [4, 16, 3, 16, 5, 17, 6, 18, 3, 18, 7, 19],
  [4, 16, 5, 17, 3, 17, 3, 17, 6, 18, 7, 19],
  [4, 16, 5, 17, 3, 17, 6, 18, 3, 18, 7, 19],
  [4, 16, 5, 17, 6, 18, 3, 18, 3, 18, 7, 19]]

/-- The lines that are missing in the denominator of a word, as a monomial. -/
def linesOf (w : List ℕ) : ℕ :=
  (3 - w.count 16) + 32 * (3 - w.count 17) + 1024 * (3 - w.count 18)

/-- The words with their weights: `(d - 1) (d - 2)`, `-(d - 2)` and `-2`. -/
def startTerms : List LineTerm :=
  (startP.flatMap fun w => [(2, linesOf w, w), (-3, linesOf w + 32 ^ 19, w),
    (1, linesOf w + 32 ^ 19 + 32 ^ 19, w)]) ++
  (startE.flatMap fun w => [(2, linesOf w, w), (-1, linesOf w + 32 ^ 19, w)]) ++
  startM.map fun w => (-2, linesOf w, w)

/-- The reduced words. -/
noncomputable def reducedTerms : List LineTerm := startTerms.flatMap (reduced 8)

/-- **The words of letters.** -/
noncomputable def lineTerms : List LineTerm :=
  reducedTerms.flatMap fun t => multiplied t.2.1 t.2.2 [] t.1

theorem wordsP_eq : wordsP = startP.map fun w => (w.map (fac vec)).rotate 9 := rfl

theorem wordsE_eq : wordsE = startE.map fun w => (w.map (fac vec)).rotate 9 := rfl

theorem wordsM_eq : wordsM = startM.map fun w => (w.map (fac vec)).rotate 11 := rfl

/-- The powers of the lines of a word are the numbers of its propagators. -/
theorem powers_check : (∀ w ∈ startP ++ startE, ∀ j : Fin 3,
      powers ((w.map (fac vec)).rotate 9) (4 + j.val) = w.count (16 + j.val)) ∧
    ∀ w ∈ startM, ∀ j : Fin 3,
      powers ((w.map (fac vec)).rotate 11) (4 + j.val) = w.count (16 + j.val) := by
  decide +kernel

theorem fine_start : ∀ w ∈ startP ++ startE ++ startM, Fine w := by decide +kernel

theorem fine_reduced : ∀ t ∈ reducedTerms, Fine t.2.2 := by decide +kernel

/-- The conditions of the program. -/
theorem terms_check : ∀ t ∈ lineTerms, t.2.2.length ≤ 12 ∧ (∀ c ∈ t.2.2, c < 16) ∧
    digitSum 20 t.2.1 ≤ 24 := by decide +kernel

section Mono

variable {R : Type*} [CommRing R]

theorem mono_zero (n : ℕ) (x : ℕ → R) : monoVal n x 0 = 1 ∧ digitSum n 0 = 0 := by
  induction n generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun i => x (i + 1)
    rw [monoVal, digitSum_succ, Nat.zero_mod, Nat.zero_div, h1, h2]
    simp

theorem mono_lines (n : ℕ) (x : ℕ → R) {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    monoVal (n + 3) x (a + 32 * b + 1024 * c) = x 0 ^ a * (x 1 ^ b * x 2 ^ c) ∧
      digitSum (n + 3) (a + 32 * b + 1024 * c) = a + (b + c) := by
  have h1 : (a + 32 * b + 1024 * c) % 32 = a := by omega
  have h2 : (a + 32 * b + 1024 * c) / 32 = b + 32 * c := by omega
  have h3 : (b + 32 * c) % 32 = b := by omega
  have h4 : (b + 32 * c) / 32 = c := by omega
  have h5 : c % 32 = c := by omega
  have h6 : c / 32 = 0 := by omega
  obtain ⟨h7, h8⟩ := mono_zero n fun i => x (i + 1 + 1 + 1)
  constructor
  · rw [monoVal, monoVal, monoVal, h1, h2, h3, h4, h5, h6, h7]
    simp
  · rw [digitSum_succ, digitSum_succ, digitSum_succ, h1, h2, h3, h4, h5, h6, h8]
    simp

end Mono

section Total

variable {R : Type*} [CommRing R] {d : R} {B : Mom → Mom → R} {L : List (Factor Mom)}
  (hB : ∀ v w, B v w = B w v) (hL : Closed4 L)
include hB hL

omit hB hL in
/-- The factors of the missing lines. -/
theorem linesOf_val (w : List ℕ) : mono d B vec (linesOf w) =
    ∏ j : Fin 3, symbol B j.val ^ (3 - w.count (16 + j.val)) ∧
      digitSum 20 (linesOf w) ≤ 9 := by
  obtain ⟨h1, h2⟩ := mono_lines 17 (factorVal d B vec) (a := 3 - w.count 16)
    (b := 3 - w.count 17) (c := 3 - w.count 18) (by omega) (by omega) (by omega)
  refine ⟨?_, by rw [linesOf]; exact h2.le.trans (by omega)⟩
  rw [linesOf]
  refine h1.trans ?_
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

theorem rotate_val {w : List ℕ} (hw : Fine w) (n : ℕ) :
    twoWord d B 1 1 L ((w.map (fac vec)).rotate n) = lineVal d B vec L w :=
  (twoWord_rotate_right d hB 1 1 ⟨n, rfl⟩ (hw.matched hL)).symm

/-- **The combination of the diagrams as a sum over the words.** -/
theorem lineTotal_eq : lineTotal d B L = (startTerms.map (termVal d B vec L)).sum := by
  have hf := fine_start
  obtain ⟨hp, hm⟩ := powers_check
  have key (w : List ℕ) (hw : w ∈ startP ++ startE) :
      (∏ j : Fin 3, symbol B j.val ^ (3 - powers ((w.map (fac vec)).rotate 9) (4 + j.val))) *
        twoWord d B 1 1 L ((w.map (fac vec)).rotate 9) =
      mono d B vec (linesOf w) * lineVal d B vec L w := by
    rw [rotate_val hB hL (hf w (List.mem_append_left _ hw)), (linesOf_val (d := d) w).1]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => by rw [hp w hw j])
  have key' (w : List ℕ) (hw : w ∈ startM) :
      (∏ j : Fin 3, symbol B j.val ^ (3 - powers ((w.map (fac vec)).rotate 11) (4 + j.val))) *
        twoWord d B 1 1 L ((w.map (fac vec)).rotate 11) =
      mono d B vec (linesOf w) * lineVal d B vec L w := by
    rw [rotate_val hB hL (hf w (List.mem_append_right _ hw)), (linesOf_val (d := d) w).1]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j _ => by rw [hm w hw j])
  have hd (w : List ℕ) : mono d B vec (linesOf w + 32 ^ 19) = d * mono d B vec (linesOf w) ∧
      mono d B vec (linesOf w + 32 ^ 19 + 32 ^ 19) = d * (d * mono d B vec (linesOf w)) := by
    have h1 := (linesOf_val (d := d) (B := B) w).2
    obtain ⟨h2, h3⟩ := mono_dim (d := d) (B := B) (u := vec) (k := linesOf w) (by omega)
    exact ⟨h2, by rw [(mono_dim (by omega)).1, h2]⟩
  rw [lineTotal, overLines, overLines, overLines, wordsP_eq, wordsE_eq, wordsM_eq, List.map_map,
    List.map_map, List.map_map, startTerms, List.map_append, List.map_append, List.sum_append,
    List.sum_append, sum_flatMap, sum_flatMap, List.map_map, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_mul, ← neg_mul, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
    refine congrArg _ (List.map_congr_left fun w hw => ?_)
  · simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      termVal_mk, (hd w).1, (hd w).2]
    rw [key w (List.mem_append_left _ hw)]
    push_cast; ring
  · simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      termVal_mk, (hd w).1]
    rw [key w (List.mem_append_right _ hw)]
    push_cast; ring
  · simp only [Function.comp_apply, termVal_mk]
    rw [key' w hw]
    push_cast; ring

/-- **The combination of the diagrams as a sum over words of letters.** -/
theorem sum_lineTerms : lineTotal d B L = (lineTerms.map fun t => (t.1 : R) *
    mono d B vec t.2.1 * letterVal d B L (t.2.2.map (dec vec))).sum := by
  have h1 : (startTerms.map (termVal d B vec L)).sum =
      (reducedTerms.map (termVal d B vec L)).sum := by
    rw [reducedTerms, sum_flatMap]
    exact congrArg _ (List.map_congr_left fun t _ => (sum_reduced hB hL 8 t).symm)
  rw [lineTotal_eq hB hL, h1, lineTerms, sum_flatMap]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have hf := fine_reduced t ht
  rw [sum_multiplied _ hf.1, termVal, lineVal_eq hB hL hf]
  simp only [List.reverse_nil, List.map_nil, List.nil_append]

end Total

end QED.FourLoop.LoopD.LineRun

end
