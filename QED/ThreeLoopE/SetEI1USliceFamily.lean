/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordConst
public import QED.Polylog.MovingWordRatio
public import QED.Polylog.PVGlueSym
public import QED.ThreeLoopE.SetEI1USliceData
public import QED.ThreeLoopE.SetEMastersI7FibKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The letters of the slice

`sl_familyS`, `sl_familyG`: the letters at infinity move in `s` and then in `g`.
`slRootB`, `slRootA`, `slRootG`: the operations on letters at the roots `b`, `a - b` and at the
end point `g`.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The letters in `s`. The letters `0, …, 15` occur at infinity, `16, …, 23` between the cuts:
`-a`, `-b`, `q₃`, `q₄`, `b - a`, `q₃ + b`, `q₄ + b`, `1 / 2`. -/
def slRatS (g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 0, [g], [1]⟩
  | 3 => ⟨0, 0, [1], [g + 1]⟩
  | 4 => ⟨0, 0, [1], [2 * g + 1]⟩
  | 5 => ⟨1, 0, [g ^ 2], [2 * g + 1]⟩
  | 6 => ⟨0, 1, [2 * g + 1, g ^ 2], [g ^ 2]⟩
  | 7 => ⟨0, 0, [2 * g + 1], [2 * g + 1, g ^ 2]⟩
  | 8 => ⟨0, 0, [2 * g + 1, g ^ 2], [2 * g + 1]⟩
  | 9 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1)]⟩
  | 10 => ⟨0, 0, [2 * g + 1, g ^ 2], [(g + 1) ^ 2, g ^ 2]⟩
  | 11 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g + 1) ^ 2]⟩
  | 12 => ⟨2, 0, [g ^ 6], [(g + 1) ^ 2 * (2 * g + 1) ^ 2, g ^ 2 * (g + 1) ^ 2 * (2 * g + 1)]⟩
  | 13 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (2 * g + 1)],
      [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g + 1) ^ 2]⟩
  | 14 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g ^ 2 + 4 * g + 2), g ^ 4],
      [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | 15 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1) ^ 2, 2 * g ^ 2 * (g + 1) ^ 2 * (2 * g + 1),
      g ^ 4 * (2 * g + 1)], [(g + 1) ^ 2 * (2 * g + 1) ^ 2, 2 * g ^ 2 * (g + 1) ^ 2 * (2 * g + 1),
        g ^ 4 * (g + 1) ^ 2]⟩
  | 16 => ⟨1, 0, [-g ^ 4], [(g + 1) ^ 2 * (2 * g + 1)]⟩
  | 17 => ⟨1, 0, [-g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g + 1) ^ 2]⟩
  | 18 => ⟨1, 0, [g ^ 2], [(g + 1) ^ 2]⟩
  | 19 => ⟨0, 0, [(g + 1) ^ 2, g ^ 2], [(g + 1) ^ 2]⟩
  | 20 => ⟨2, 0, [-g ^ 6], [(g + 1) ^ 2 * (2 * g + 1) ^ 2, g ^ 2 * (g + 1) ^ 2 * (2 * g + 1)]⟩
  | 21 => ⟨1, 0, [g ^ 2 * (g + 1) ^ 2, g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g + 1) ^ 2]⟩
  | 22 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4],
      [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (g + 1) ^ 2]⟩
  | 23 => ⟨0, 0, [1], [2]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- The letters in `g`. -/
def slRatG : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨1, 0, [1], [1]⟩
  | 3 => ⟨0, 0, [1], [1, 1]⟩
  | 4 => ⟨0, 0, [1], [1, 2]⟩
  | 5 => ⟨0, 2, [1, 2], [1]⟩
  | 6 => ⟨2, 0, [1], [1, 2]⟩
  | 7 => ⟨0, 0, [1, 2], [1, 2, 1]⟩
  | 8 => ⟨4, 0, [1], [1, 4, 5, 2]⟩
  | 9 => ⟨6, 0, [1], [1, 6, 13, 12, 4]⟩
  | _ => ⟨0, 0, [], [1]⟩

/-- The kernels in `s` are `1 / (s + slRootsS g k)`. -/
noncomputable def slRootsS (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (g + 1) / g ^ 2
  | 2 => (g + 1) * (2 * g + 1) / g ^ 2
  | 3 => (2 * g + 1) / g ^ 2
  | 4 => (g + 1) ^ 2 / g ^ 2
  | _ => 1

/-- The kernels in `g` are `1 / (g + slRootsG k)`. -/
noncomputable def slRootsG : ℕ → ℝ
  | 0 => 0
  | 2 => 1 / 2
  | _ => 1

/-- Unfold rational letters. -/
macro "sl_unfold" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$ds,*, MwordTable.leadOf, List.getD_cons_succ, List.getD_cons_zero,
      RatLetter.val, RatLetter.val', RatLetter.num, RatLetter.num', RatLetter.den, RatLetter.den',
      listPoly, listPoly', List.headD_cons, List.headD_nil, pow_zero, pow_one, Nat.cast_zero,
      Nat.cast_one,
      Nat.cast_ofNat, Nat.reduceSub, Nat.sub_self, Nat.zero_sub, mul_zero, zero_mul, add_zero,
      zero_add, one_mul, mul_one, sub_zero, zero_sub, sub_self, div_one, one_pow, zero_div])

/-- The relation for one gap of a table. -/
def SlGap (K : ℕ → ℝ → ℝ) (r : ℕ → RatLetter) (y : ℝ) (p : ℕ × ℕ × List (ℕ × ℤ)) : Prop :=
  (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum * ((r p.1).val y - (r p.2.1).val y) =
    (r p.1).val' y - (r p.2.1).val' y

/-- Prove the relation for one gap. -/
macro "sl_gap" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [SlGap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Int.cast_one, Int.cast_neg, Int.cast_ofNat]
             sl_unfold [$ds,*]
             try first | ring1 | (field_simp; done) | (field_simp; ring)))

theorem sl_gapsS {g : ℝ} (hg : 0 < g) {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ slTabS.gaps, SlGap (i7FibKernel (slRootsS g)) (slRatS g) y p := by
  simp only [slTabS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> sl_gap [slRatS, i7FibKernel, slRootsS]

theorem sl_gapsG {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ slTabG.gaps, SlGap (i7FibKernel slRootsG) slRatG y p := by
  simp only [slTabG, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> sl_gap [slRatG, i7FibKernel, slRootsG]

theorem slRootsS_pos {g : ℝ} (hg : 0 < g) : ∀ k, 0 < slRootsS g (k + 1)
  | 0 | 1 | 2 | 3 => by simp only [slRootsS]; positivity
  | _ + 4 => by simp [slRootsS]

theorem slRootsG_pos : ∀ k, 0 < slRootsG (k + 1)
  | 0 | 1 => by simp [slRootsG]
  | _ + 2 => by simp [slRootsG]

/-- The family of the letters in `s`. -/
theorem sl_familyS {g : ℝ} (hg : 0 < g) (B : ℝ) : MwordFamily slTabS B 0
    (fun i => (slRatS g i).val) (fun i => (slRatS g i).val') (i7FibKernel (slRootsS g))
      fun i => (slRatG i).val g := by
  refine mwordFamily_ratio rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good rfl (slRootsS_pos hg) B) (fun p hp y hy => sl_gapsS hg hy p hp)
    (by sl_unfold [slRatG]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) (by simp [slTabS])
  · simp only [slTabS, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [slRatS] <;> constructor <;> positivity
  · simp only [slTabS, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [slTabS, slRatG] <;> positivity
  · simp only [slTabS, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [slTabS, slRatS, slRatG] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | ring1 | exact div_self (by positivity)

/-- The family of the letters in `g`. -/
theorem sl_familyG (B : ℝ) : MwordFamily slTabG B 0
    (fun i => (slRatG i).val) (fun i => (slRatG i).val') (i7FibKernel slRootsG)
      fun i => if i = 0 then 0 else 1 := by
  refine mwordFamily_ratio rfl (fun i hi h0 y hy => ?_)
    (i7Fib_kernel_good rfl slRootsG_pos B) (fun p hp y hy => sl_gapsG hy p hp)
    (by simp) (fun i hi h0 => ?_) (fun i hi h0 => ?_) ?_
  · simp only [slTabG, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [slRatG] <;> constructor <;> positivity
  · simp only [slTabG, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [MwordTable.leadOf, slTabG]
  · simp only [slTabG, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [MwordTable.leadOf, slTabG, slRatG]
  · simp [slTabG, mwordInf_c1, mwordInf_c11, mwordInf_c10, mwordInf_c01, MwordSum.keyValue]

/-! ### Numbered letters -/

/-- The letters by number. -/
noncomputable def slLet (s g : ℝ) (i : ℕ) : ℝ := (slRatS g i).val s

/-- The cut at `b`. -/
def slRootB : RootTable where
  root := 11
  one := 1
  vanish i := Nat.beq i 17
  zero i := Nat.beq i 0
  quot i := match i with | 16 => 6 | 18 => 10 | 19 => 14 | _ => 0
  shift i := match i with | 16 => 20 | 18 => 21 | 19 => 22 | 0 => 11 | _ => 0

/-- The cut at `a - b`. -/
def slRootA : RootTable where
  root := 12
  one := 1
  vanish i := Nat.beq i 20
  zero i := Nat.beq i 0
  quot i := match i with | 21 => 13 | 22 => 15 | 11 => 7 | _ => 0
  shift i := match i with | 0 => 12 | 21 => 5 | 22 => 8 | 11 => 9 | _ => 0

/-- The end point `g`. -/
def slRootG : RootTable where
  root := 2
  one := 1
  vanish _ := false
  zero i := Nat.beq i 0
  quot i := match i with | 1 => 3 | 23 => 4 | _ => 0
  shift _ := 0

/-- Evaluate numbered letters. -/
macro "sl_letters" : tactic =>
  `(tactic| (simp only [slLet, slRootB, slRootA, slRootG]
             sl_unfold [slRatS]))

variable {s g : ℝ}

/-- Close a relation between letters. -/
macro "sl_rel" : tactic =>
  `(tactic| (sl_letters; first | (field_simp; done) | (field_simp; ring)))

theorem slLet_pos (hs : 0 < s) (hg : 0 < g) : 0 < slLet s g 9 ∧ 0 < slLet s g 11 ∧
    0 < slLet s g 12 ∧ 0 < slLet s g 18 ∧ 0 < slLet s g 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> sl_letters <;> positivity

theorem slLet_add (hs : 0 < s) (hg : 0 < g) : slLet s g 9 = slLet s g 11 + slLet s g 12 := by
  sl_rel

theorem slRootB_ok (hs : 0 < s) (hg : 0 < g) : slRootB.Ok (slLet s g) [16, 17, 18, 19, 0] := by
  obtain ⟨h9, h11, h12, h18, h19⟩ := slLet_pos hs hg
  have ha := slLet_add hs hg
  have e0 : slLet s g 0 = 0 := by sl_letters
  have e16 : slLet s g 16 = -slLet s g 9 := by sl_rel
  have e17 : slLet s g 17 = -slLet s g 11 := by sl_rel
  refine ⟨h11, by sl_letters, ?_, ?_, ?_⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 5
    simp only [slRootB, e0, e16, e17, Nat.beq_eq]
    norm_num
    try linarith
  iterate 5
    simp only [slRootB, e0, e16, e17, Nat.beq_eq]
    norm_num
    try linarith
  · intro _
    rw [show slRootB.root = 11 from rfl, show slRootB.quot 16 = 6 from rfl, e16, ha,
      show slLet s g 11 + -(slLet s g 11 + slLet s g 12) = -slLet s g 12 by ring, neg_div_neg_eq,
      ← ha]
    sl_rel
  · intro h; simp [slRootB] at h
  · intro _; sl_rel
  · intro _; sl_rel
  · intro _
    rw [show slRootB.quot 0 = 0 from rfl, e0, zero_div]

theorem slRootA_ok (hs : 0 < s) (hg : 0 < g) : slRootA.Ok (slLet s g) [20, 0, 21, 22, 11] := by
  obtain ⟨h9, h11, h12, h18, h19⟩ := slLet_pos hs hg
  have e0 : slLet s g 0 = 0 := by sl_letters
  have e20 : slLet s g 20 = -slLet s g 12 := by sl_rel
  have e21 : slLet s g 21 = slLet s g 18 + slLet s g 11 := by sl_rel
  have e22 : slLet s g 22 = slLet s g 19 + slLet s g 11 := by sl_rel
  refine ⟨h12, by sl_letters, ?_, ?_, ?_⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
  iterate 5
    simp only [slRootA, e0, e20, e21, e22, Nat.beq_eq]
    norm_num
    try linarith
  iterate 5
    simp only [slRootA, e0, e20, e21, e22, Nat.beq_eq]
    norm_num
    try linarith
  · intro h; simp [slRootA] at h
  · intro _
    rw [show slRootA.quot 0 = 0 from rfl, e0, zero_div]
  · intro _; sl_rel
  · intro _; sl_rel
  · intro _; sl_rel

theorem slRootG_ok (hg : 0 < g) : slRootG.Ok (slLet s g) [0, 1, 23] := by
  have e0 : slLet s g 0 = 0 := by sl_letters
  have e1 : slLet s g 1 = 1 := by sl_letters
  have e2 : slLet s g 2 = g := by sl_letters
  have e23 : slLet s g 23 = 1 / 2 := by sl_letters
  refine ⟨by rw [show slRootG.root = 2 from rfl, e2]; exact hg, e1, ?_, ?_, ?_⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
    refine ⟨?_, ?_, ?_⟩
  iterate 3
    simp only [slRootG, e0, e1, e2, e23]
    norm_num
    try linarith
  iterate 3
    simp only [slRootG, e0, e1, e23, Nat.beq_eq]
    norm_num
  · intro _
    rw [show slRootG.quot 0 = 0 from rfl, e0, zero_div]
  · intro _; sl_letters
  · intro _; sl_rel

/-- The shifts at the two cuts. -/
theorem slRootB_shift (hs : 0 < s) (hg : 0 < g) : ∀ i ∈ [16, 17, 18, 19, 0],
    slRootB.shift i ∈ [20, 0, 21, 22, 11] ∧
      slLet s g (slRootB.shift i) = slLet s g i + slLet s g slRootB.root := by
  have ha := slLet_add hs hg
  have e0 : slLet s g 0 = 0 := by sl_letters
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, by decide, ?_⟩
  · have e16 : slLet s g 16 = -slLet s g 9 := by sl_rel
    have e20 : slLet s g 20 = -slLet s g 12 := by sl_rel
    simp only [slRootB, e16, e20]
    linarith
  · have e17 : slLet s g 17 = -slLet s g 11 := by sl_rel
    simp only [slRootB, e17, e0]
    ring
  · sl_rel
  · sl_rel
  · simp only [slRootB, e0]
    ring

theorem slRootA_shift (hs : 0 < s) (hg : 0 < g) : ∀ i ∈ [20, 0, 21, 22, 11],
    slLet s g (slRootA.shift i) = slLet s g i + slLet s g slRootA.root := by
  have ha := slLet_add hs hg
  have e0 : slLet s g 0 = 0 := by sl_letters
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ha⟩
  · have e20 : slLet s g 20 = -slLet s g 12 := by sl_rel
    simp only [slRootA, e20, e0]
    ring
  · simp only [slRootA, e0]
    ring
  · sl_rel
  · sl_rel

end QED.ThreeLoopE
