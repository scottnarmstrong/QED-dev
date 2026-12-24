/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cSharpDefs
public import QED.ThreeLoopE.SetESplitDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The subtraction term `P` of f3c as a term of `ThmR.Data`

`f3cP_letter`: the letter of the term `f3cP` is `4 * cTermSharpP`, for every `d` and all positive
parameters. The numerator `f3cP.num` is a literal; `num_ok` compares it in the kernel with the table
`cGTable` of the density.
-/

@[expose] public section

namespace QED.ThreeLoopE.TermEq

open QED.Algebra.IBPCert SetEF3c ThmR

/-- The data of the subtraction terms of f3c; each term is a separate definition. The atoms are
`2 c₂₂`, `2 c₂₃`, `2 c₃₃` of the block `P` and the mean `s` of the outer block `{0, 3}`. -/
def f3c : ThmR.Data where
  P :=
    [[([0, 0, 0, 1, 0, 0, 1, 1], 1), ([0, 0, 0, 1, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 1, 0, 0, 1], 1),
    ([0, 0, 0, 1, 1, 0, 1, 0], 1), ([0, 0, 0, 1, 1, 1, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 1, 0], 1),
    ([0, 0, 1, 1, 0, 1, 0, 0], 1), ([0, 0, 1, 1, 1, 0, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 0, 1], 1),
    ([0, 1, 0, 1, 0, 0, 1, 0], 1), ([0, 1, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0, 0], 1),
    ([1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 1, 0, 0, 1], 1),
    ([1, 0, 0, 0, 1, 0, 1, 0], 1), ([1, 0, 0, 0, 1, 1, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 1, 0], 1),
    ([1, 0, 1, 0, 0, 1, 0, 0], 1), ([1, 0, 1, 0, 1, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 0, 1], 1),
    ([1, 1, 0, 0, 0, 0, 1, 0], 1), ([1, 1, 0, 0, 0, 1, 0, 0], 1), ([1, 1, 1, 0, 0, 0, 0, 0], 1)],
    [([0, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 0, 1, 0, 0, 1], 1),
    ([0, 0, 0, 0, 1, 0, 1, 0], 1), ([0, 0, 0, 0, 1, 1, 0, 0], 1), ([0, 0, 1, 0, 0, 0, 1, 0], 1),
    ([0, 0, 1, 0, 0, 1, 0, 0], 1), ([0, 0, 1, 0, 1, 0, 0, 0], 1), ([0, 1, 0, 0, 0, 0, 0, 1], 1),
    ([0, 1, 0, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 0, 0, 1, 0, 0], 1), ([0, 1, 1, 0, 0, 0, 0, 0], 1)],
    [([0, 0, 0, 1, 0, 0, 0, 0], 1), ([1, 0, 0, 0, 0, 0, 0, 0], 1)], [([0, 0, 0, 2, 0, 0, 0, 0],
    1)], [([0, 0, 1, 0, 0, 0, 0, 0], 1), ([0, 1, 0, 0, 0, 0, 0, 0], 1)], [([0, 0, 0, 0, 0, 0, 0,
    0], 1)]]
  atoms :=
    [([([0, 0, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 0, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 0, 0],
    1), ([0, 0, 1, 0, 0, 0, 0, 0], 1)], 1), ([([0, 0, 0, 0, 0, 0, 1, 0], -1), ([0, 0, 0, 0, 0, 1,
    0, 0], -1)], 1), ([([0, 0, 0, 0, 0, 0, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 0, 0], 1), ([0, 0, 0, 0,
    1, 0, 0, 0], 1), ([0, 1, 0, 0, 0, 0, 0, 0], 1)], 1), ([([0, 0, 0, 1, 0, 0, 0, 0], 1)], 2)]
  nu := [1, 1, 1, 2, 2, 2, 2, 2]
  terms := []

/-- Part 0 of the numerator of the term `P` (generated). -/
def f3cPNum0 : List (List ℤ × List (ℕ × ℕ)) :=
  [([196608, -483328, 313344, 81920, -137984, 18048, 14208, -2240, -624, 40, 8], [(1, 3), (2, 3),
  (3, 2)]), ([196608, -385024, 120832, 142336, -66816, -15360, 6528, 1024, -112, -16], [(1, 3),
  (2, 3), (3, 1)]), ([737280, -1784832, 1108224, 351744, -509760, 50112, 56880, -7104, -2700, 120,
  36], [(1, 4), (2, 2), (3, 2)]), ([737280, -1416192, 400128, 551808, -233856, -66816, 23472,
  4632, -384, -72], [(1, 4), (2, 2), (3, 1)]), ([860160, -2050048, 1216512, 459520, -584832,
  38784, 70080, -6800, -3528, 104, 48], [(1, 5), (2, 1), (3, 2)]), ([860160, -1619968, 406528,
  662784, -253440, -87936, 26112, 6256, -400, -96], [(1, 5), (2, 1), (3, 1)]), ([311296, -735232,
  424448, 177408, -211456, 10752, 26528, -2480, -1328, 48, 16], [(1, 6), (3, 2)]), ([311296,
  -579584, 134656, 244736, -89088, -33792, 9632, 2336, -160, -32], [(1, 6), (3, 1)]), ([49152,
  -96256, 17920, 59648, -24256, -12736, 5808, 1216, -436, -68, 7, 1], [(0, 1), (1, 1), (2, 4), (3,
  2)]), ([49152, -71680, -17920, 50688, 1088, -12192, -288, 1072, 100, -18, -2], [(0, 1), (1, 1),
  (2, 4), (3, 1)]), ([688128, -1587200, 843776, 441728, -429440, -10080, 55680, 776, -3128, -290,
  44, 6], [(0, 1), (1, 2), (2, 3), (3, 2)]), ([688128, -1243136, 222208, 552832, -153024, -86592,
  12384, 6968, 356, -112, -12], [(0, 1), (1, 2), (2, 3), (3, 1)]), ([2211840, -5222400, 3012608,
  1225728, -1437440, 56832, 169536, -7680, -8720, -432, 116, 12], [(0, 1), (1, 3), (2, 2), (3,
  2)]), ([2211840, -4116480, 954368, 1702912, -585984, -236160, 51456, 18048, 304, -280, -24],
  [(0, 1), (1, 3), (2, 2), (3, 1)]), ([2457600, -5812224, 3377152, 1343744, -1611904, 76288,
  190656, -11376, -9832, -248, 136, 8], [(0, 1), (1, 4), (2, 1), (3, 2)]), ([2457600, -4583424,
  1085440, 1886464, -668672, -258048, 61632, 19440, -112, -304, -16], [(0, 1), (1, 4), (2, 1), (3,
  1)]), ([860160, -2050048, 1216512, 459520, -584832, 38784, 70080, -6800, -3528, 104, 48], [(0,
  1), (1, 5), (3, 2)]), ([860160, -1619968, 406528, 662784, -253440, -87936, 26112, 6256, -400,
  -96], [(0, 1), (1, 5), (3, 1)]), ([49152, -105472, 35584, 55936, -34240, -8160, 7536, 184, -532,
  2, 10], [(0, 2), (2, 4), (3, 2)]), ([49152, -80896, -4864, 53504, -7488, -11904, 1584, 976, -44,
  -20], [(0, 2), (2, 4), (3, 1)]), ([614400, -1421312, 739840, 438272, -411328, -15936, 60624,
  -880, -3652, -92, 61, 3], [(0, 2), (1, 1), (2, 3), (3, 2)]), ([614400, -1114112, 182784, 529664,
  -146496, -89184, 16032, 7136, -84, -134, -6], [(0, 2), (1, 1), (2, 3), (3, 1)]), ([2015232,
  -4741120, 2670080, 1208320, -1329920, 24768, 168288, -6368, -9056, -364, 128, 12], [(0, 2), (1,
  2), (2, 2), (3, 2)]), ([2015232, -3733504, 803328, 1609984, -524928, -237696, 49440, 18352, 120,
  -304, -24], [(0, 2), (1, 2), (2, 2), (3, 1)]), ([2211840, -5222400, 3012608, 1225728, -1437440,
  56832, 169536, -7680, -8720, -432, 116, 12], [(0, 2), (1, 3), (2, 1), (3, 2)]), ([2211840,
  -4116480, 954368, 1702912, -585984, -236160, 51456, 18048, 304, -280, -24], [(0, 2), (1, 3), (2,
  1), (3, 1)]), ([737280, -1784832, 1108224, 351744, -509760, 50112, 56880, -7104, -2700, 120,
  36], [(0, 2), (1, 4), (3, 2)]), ([737280, -1416192, 400128, 551808, -233856, -66816, 23472,
  4632, -384, -72], [(0, 2), (1, 4), (3, 1)]), ([131072, -303104, 153600, 101888, -91520, -5568,
  14848, -256, -984, 4, 20], [(0, 3), (2, 3), (3, 2)]), ([131072, -237568, 34816, 119296, -31872,
  -21504, 4096, 1792, -88, -40], [(0, 3), (2, 3), (3, 1)])]

/-- Part 1 of the numerator of the term `P` (generated). -/
def f3cPNum1 : List (List ℤ × List (ℕ × ℕ)) :=
  [([614400, -1421312, 739840, 438272, -411328, -15936, 60624, -880, -3652, -92, 61, 3], [(0, 3),
  (1, 1), (2, 2), (3, 2)]), ([614400, -1114112, 182784, 529664, -146496, -89184, 16032, 7136, -84,
  -134, -6], [(0, 3), (1, 1), (2, 2), (3, 1)]), ([688128, -1587200, 843776, 441728, -429440,
  -10080, 55680, 776, -3128, -290, 44, 6], [(0, 3), (1, 2), (2, 1), (3, 2)]), ([688128, -1243136,
  222208, 552832, -153024, -86592, 12384, 6968, 356, -112, -12], [(0, 3), (1, 2), (2, 1), (3,
  1)]), ([196608, -483328, 313344, 81920, -137984, 18048, 14208, -2240, -624, 40, 8], [(0, 3), (1,
  3), (3, 2)]), ([196608, -385024, 120832, 142336, -66816, -15360, 6528, 1024, -112, -16], [(0,
  3), (1, 3), (3, 1)]), ([49152, -105472, 35584, 55936, -34240, -8160, 7536, 184, -532, 2, 10],
  [(0, 4), (2, 2), (3, 2)]), ([49152, -80896, -4864, 53504, -7488, -11904, 1584, 976, -44, -20],
  [(0, 4), (2, 2), (3, 1)]), ([49152, -96256, 17920, 59648, -24256, -12736, 5808, 1216, -436, -68,
  7, 1], [(0, 4), (1, 1), (2, 1), (3, 2)]), ([49152, -71680, -17920, 50688, 1088, -12192, -288,
  1072, 100, -18, -2], [(0, 4), (1, 1), (2, 1), (3, 1)])]

/-- The term `P`. -/
def f3cP : ThmR.Term :=
  ⟨0, [(4, 5), (3, 2)], f3cPNum0 ++ f3cPNum1⟩

/-! ### The numerator from the table of the density -/

/-- The factor `(d - 1) (d - 2)² (d + 2) (d + 4)`. -/
def cFac : QED.Algebra.IBPCert.Poly :=
  [[-1, 1], [-2, 1], [-2, 1], [2, 1], [4, 1]].foldr Poly.mul [1]

/-- The two rows for an entry of `cGTable`, for the factor `s ((d - 2) s - 2)`. -/
def cRow (r : ℕ × ℕ × ℕ × List ℤ) : List (List ℤ × List (ℕ × ℕ)) :=
  let c := Poly.mul cFac r.2.2.2
  let m (k : ℕ) := [(0, r.1), (1, r.2.1), (2, r.2.2.1), (3, k)].filter fun p => !Nat.beq p.2 0
  [(Poly.mul [-2, 1] c, m 2), (Poly.smul (-2) c, m 1)]

/-- **The kernel check of the numerator.** -/
theorem num_ok : f3cP.num = cGTable.flatMap cRow := by decide +kernel

theorem evC_eq (p : List ℤ) (d : ℂ) : evC p d = Poly.eval d p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [evC, ih, Poly.eval_cons]

theorem evA_filter (D : ThmR.Data) (x : ℕ → ℂ) (m : List (ℕ × ℕ)) :
    D.evA (m.filter fun p => !Nat.beq p.2 0) x = D.evA m x := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    have h (l) : D.evA (p :: l) x =
        (ev (D.at p.1).1 x / ev (D.p (D.at p.1).2) x) ^ p.2 * D.evA l x := by simp [Data.evA]
    rw [List.filter_cons, h, ← ih]
    split_ifs with h0
    · exact h _
    · have : p.2 = 0 := by simpa using h0
      rw [this, pow_zero, one_mul]

variable {α : Fin 8 → ℝ}

/-- The values of the polynomials. -/
theorem f3c_p (α : Fin 8 → ℝ) : let x := ThmR.ext α
    ev (f3c.p 0) x = (cUP α * (α 0 + α 3) : ℝ) ∧ ev (f3c.p 1) x = (cUP α : ℝ) ∧
      ev (f3c.p 2) x = (α 0 + α 3 : ℝ) ∧ ev (f3c.p 3) x = (α 3 ^ 2 : ℝ) ∧
      ev (f3c.p 4) x = (α 1 + α 2 : ℝ) ∧ ev (f3c.p 5) x = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [f3c, Data.p, ev, evM, ThmR.ext, cUP] <;> ring

/-- The values of the atoms. -/
theorem f3c_at (h : ∀ i, 0 < α i) (a b c k : ℕ) :
    f3c.evA [(0, a), (1, b), (2, c), (3, k)] (ThmR.ext α) =
      (2 * cP22 α : ℂ) ^ a * (2 * cP23 α) ^ b * (2 * cP33 α) ^ c * (cSP α) ^ k := by
  obtain ⟨-, h1, h2, -⟩ := f3c_p α
  have hU : (cUP α : ℂ) ≠ 0 := mod_cast (cUP_pos h).ne'
  have a0 : ev (f3c.at 0).1 (ThmR.ext α) / ev (f3c.p (f3c.at 0).2) (ThmR.ext α) = 2 * cP22 α := by
    rw [show (f3c.at 0).2 = 1 from rfl, h1, cP22]; push_cast; field_simp
    simp [f3c, Data.at, ev, evM, ThmR.ext]; ring
  have a1 : ev (f3c.at 1).1 (ThmR.ext α) / ev (f3c.p (f3c.at 1).2) (ThmR.ext α) = 2 * cP23 α := by
    rw [show (f3c.at 1).2 = 1 from rfl, h1, cP23]; push_cast; field_simp
    simp [f3c, Data.at, ev, evM, ThmR.ext]
  have a2 : ev (f3c.at 2).1 (ThmR.ext α) / ev (f3c.p (f3c.at 2).2) (ThmR.ext α) = 2 * cP33 α := by
    rw [show (f3c.at 2).2 = 1 from rfl, h1, cP33]; push_cast; field_simp
    simp [f3c, Data.at, ev, evM, ThmR.ext]; ring
  have a3 : ev (f3c.at 3).1 (ThmR.ext α) / ev (f3c.p (f3c.at 3).2) (ThmR.ext α) = cSP α := by
    rw [show (f3c.at 3).2 = 2 from rfl, h2, cSP]
    simp [f3c, Data.at, ev, evM, ThmR.ext]
  simp only [Data.evA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, a0, a1, a2, a3]
  ring

/-- **The value of the numerator.** -/
theorem f3cP_num (d : ℂ) (h : ∀ i, 0 < α i) :
    (f3cP.num.map fun m => evC m.1 d * f3c.evA m.2 (ThmR.ext α)).sum = 4 * cMeanP d α := by
  have hz (k) (hk : k ∈ cGTable) : k.1 + k.2.1 + k.2.2.1 = 6 :=
    (by decide +kernel : ∀ k ∈ cGTable, k.1 + k.2.1 + k.2.2.1 = 6) k hk
  have hf : Poly.eval d cFac = (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4) := by
    simp only [cFac, List.foldr_cons, List.foldr_nil, Poly.eval_mul, Poly.eval_cons, Poly.eval_nil]
    push_cast; ring
  rw [num_ok, cMeanP, cG]
  revert hz
  generalize cGTable = T
  intro hz
  induction T with
  | nil => simp
  | cons r T ih =>
    have ih := ih fun k hk => hz k (List.mem_cons_of_mem _ hk)
    have h6 := hz r List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    simp only [cRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evA_filter,
      f3c_at h, evC_eq, Poly.eval_mul, Poly.eval_smul, Poly.eval_cons, Poly.eval_nil, hf, mul_pow]
    have e : (2 : ℂ) ^ r.1 * 2 ^ r.2.1 * 2 ^ r.2.2.1 = 64 := by
      rw [← pow_add, ← pow_add, h6]; norm_num
    push_cast
    linear_combination (d - 1) * (d - 2) ^ 2 * (d + 2) * (d + 4) * Poly.eval d r.2.2.2 *
      ((cP22 α : ℂ) ^ r.1 * (cP23 α : ℂ) ^ r.2.1 * (cP33 α : ℂ) ^ r.2.2.1) *
      ((d - 2) * (cSP α : ℂ) ^ 2 - 2 * cSP α) * e

/-- **The term `P` of f3c**: its letter is four times the landed subtraction term. -/
theorem f3cP_letter (d : ℂ) (h : ∀ i, 0 < α i) :
    f3c.letter f3cP d α = 4 * cTermSharpP d α := by
  obtain ⟨h0, -, h2, h3, h4, h5⟩ := f3c_p α
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3c.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (cNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  rw [Data.letter, hn, Data.tval, f3cP_num d h, cTermSharpP]
  simp only [f3cP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h2, h3, h4, h5]
  push_cast
  ring_nf

end QED.ThreeLoopE.TermEq
