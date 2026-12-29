/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndExplicit
public import QED.FourLoop.GroupV.OtherFive.EndShifts
public import QED.FourLoop.Ends.NumShift

/-!
# Explicit bounds of three functions with a numerator from shifted families

The labels of these functions have only massive lines with the external momentum. Their certificates
need the other choice of the loop momenta of `shiftSecs`.

* `numBnd_of_shift`: **the bound from the check** of such a certificate;
* `bnd3`, `bnd36`, `bnd668`: the bounds of the three functions.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.GroupV.OtherFive

/-- The check of a certificate `e` for the function `i` with the numerator `b`, in the family `k` of
the list `secs'`, whose lines and whose numerator are those of the function after the shift `s`. -/
def numShiftRow (secs' : List Sec) (i k b : ℕ) (s : List ℤ) (e : FastLab NumOne) : Bool :=
  let S := (⟨4, -1, 0, secs'⟩ : Prob).sec k
  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i 857 && fnConv i && Nat.blt b 14 &&
    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 && noSquare i
        &&
    ((List.range 14).all fun a => Nat.beq (dgt (fnKey i) a) (dgt e.key a)) &&
    decide (e.bs = [b]) && moveOk (fnSec i) S 4 (fnKey i) s && numMove (fnSec i) S 4 b s &&
    oneOkF ⟨4, -1, 0, secs'⟩ 14 k 1 1000 e

/-- The numerator of a label is the variable with the digit `5`. -/
theorem b_some {i b : ℕ} (hi : i < 857) (hb : b < 14) (h : dgt (fnKey i) b = 5) {R : ℕ} {e : Lab}
    (hl : Ends.labOk (fnSec i) 4 R (fnKey i) e = true) : e.b = some b := by
  have hc := fnSec_card hi
  have hN : (fnSec i).N ≤ b := by
    by_contra hN
    have h1 := (checked_line hl ⟨b, not_le.1 hN⟩).1
    simp only [h] at h1
    omega
  have hs : (fnSec i).N + (b - (fnSec i).N) = b := Nat.add_sub_cancel' hN
  have hM : b - (fnSec i).N < (fnSec i).M := by omega
  simp only [Ends.labOk, Bool.and_eq_true] at hl
  have h2 := hl.1.2
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.2 _ hM
    rw [hs, h] at h3
    omega
  | some b' =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.1.1.1.1.1.2 _ hM
    rw [hs, h] at h3
    cases h4 : Nat.beq b b' with
    | false => simp [h4] at h3
    | true => rw [Nat.eq_of_beq_eq_true h4]

/-- **The bound of a function with a numerator** from a certificate for a shifted family. -/
theorem numBnd_of_shift {secs' : List Sec} {i k : ℕ} (b : ℕ) (s : List ℤ) (e : FastLab NumOne)
    (hs : (⟨4, -1, 0, secs'⟩ : Prob).Shell k 0 1) (h : numShiftRow secs' i k b s e = true) :
    NumBnd i e.B := by
  simp only [numShiftRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, hs'⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi hs'
  intro t ht
  exact (abs_fnT_le_fnL i t).trans (abs_le_of_shift 4 (hosts ++ endHosts) secs' _ k 14 1 1
    (fnRank i) (fnKey i) l b 1 1000 s e (fam_fn hi) hs h3 h4 h0 h5 hl (b_some hi hb h2 hl) h6 h7 h8
    (by norm_num) (by norm_num) h9 (fnL i) f.lim t ht)

/-- The bound of the function 3. -/
theorem bnd3 : NumBnd 3 1380 :=
  numBnd_of_shift 11 [-1, 0, -1, 0]
    ⟨0xa66588696876666, [4, 5, 7, 9, 10], [11], 0, 1380, [(281479271743489, 12816),
    (18446744078004584449, 16912), (18447025548686327809, 17168), (18447025552981229569, 17184),
    (18447025552981295104, 17185)], [ ⟨⟨[0, 0, 0, 0, 3], 0, [], [[0, 1, -1, 1]], [0, 0, 0, 0, 0],
    [5, 5, 5, 5, 5], [(4, 2, [1])]⟩, [⟨[], [(8, 12816), (8, 16912), (8, 17184), (40, 17185)], 64,
    358399, [24, 56, 64, 56, 56]⟩, ⟨[], [(26, 12816), (4, 16912), (4, 17168), (4, 17184), (26,
    17185)], 64, 299897, [38, 60, 60, 60, 38]⟩, ⟨[], [(4, 12816), (26, 16912), (4, 17168), (4,
    17184), (26, 17185)], 64, 299897, [38, 60, 60, 38, 60]⟩], ⟨.mono, .const 2, .const 1⟩, [0, 1,
    2]⟩]⟩
    (shellShift (⟨10, by decide⟩ : Fin 13)) (by decide +kernel)

/-- The bound of the function 36. -/
theorem bnd36 : NumBnd 36 3606 :=
  numBnd_of_shift 11 [-1, 0, -1, 0]
    ⟨0xb66588768876666, [4, 5, 6, 8, 9, 10], [11], 0, 3606, [(18447025552981229569, 17184),
    (1208925819896108446449664, 21281), (1208944266358702884323329, 21520),
    (1208944266358707179290624, 21537)], [ ⟨⟨[0, 0, 3, 0, 0, 3], 0, [], [[0, 1, -1, 1]], [0, 0, 0,
    0, 0, 0], [6, 6, 6, 6, 6, 6], [(2, 3, [1, 3]), (5, 3, [1, 3])]⟩, [⟨[], [(10, 17184), (11,
    21281), (11, 21520), (32, 21537)], 64, 302848, [21, 54, 53, 21, 53, 54]⟩], ⟨.mono, .const 2,
    .const 1⟩, [0]⟩]⟩
    (shellShift (⟨11, by decide⟩ : Fin 13)) (by decide +kernel)

/-- The bound of the function 668. -/
theorem bnd668 : NumBnd 668 1863368478 :=
  numBnd_of_shift 11 [0, 0, -1, 0]
    ⟨0xc66577777787676, [1, 3, 4, 5, 6, 7, 8, 9, 10], [11], 0, 1863368478, [(18446744078004584449,
    16912), (18447025548686327809, 17168), (18447025552981295104, 17185),
    (1208925819614633469739009, 21008), (1208944266358707179225089, 21536),
    (1208944266640182155935744, 21554), (79228162514264337597838983169, 25104),
    (79228162514264619068520726529, 25360), (79228162514264619072815693824, 25377),
    (79228162532711081667253567489, 25616), (79228162532711363146525179904, 25650),
    (5192296858534827628530500624252929, 29200), (5192296858534846075274570038837249, 29712),
    (5192296858534846075274574333739009, 29728), (5192296858534846075556049310449664, 29746),
    (5192296859743753448145129798959104, 29985), (5192296859743771894889199213477889, 30016),
    (5192376086697341892868094168203264, 30241), (5192376087906267712482719047942144, 30289),
    (5192376087906286159226792757428224, 30292), (340282366920938463463374607436063244289, 33296),
    (340282366920938463481821351509772795904, 33825), (340282366920939672389194222060942983169,
    34064), (340282366920939672389194503540214595584, 34098),
    (340282367000166625977638945029607129089, 34336), (340287559217796998291003419403074142209,
    34608)], [ ⟨⟨[1, 1, 3, 3, 0, 0, 0, 0, 0], 0, [], [[1, 0, -1, 0]], [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [9, 9, 9, 9, 9, 9, 9, 9, 9], [(2, 4, [6, 7, 8]), (3, 4, [6, 7, 8])]⟩, [⟨[], [(17, 21536), (1,
    25104), (5, 25650), (8, 29200), (17, 30241), (4, 30292), (3, 33825), (7, 34098), (2, 34336)],
    64, 157552, [28, 29, 60, 12, 29, 28, 29, 29, 12]⟩, ⟨[], [(5, 25104), (19, 25377), (2, 29200),
    (7, 29728), (14, 30016), (5, 30292), (3, 33825), (9, 34098)], 64, 163071, [28, 29, 45, 28, 29,
    28, 29, 28, 12]⟩, ⟨[], [(1, 21008), (11, 21536), (3, 21554), (8, 25377), (8, 29746), (17,
    30241), (3, 30292), (3, 33825), (10, 34098)], 64, 147695, [12, 29, 61, 29, 28, 28, 28, 28,
    13]⟩], ⟨.rep [1, 0, -1, 1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 1], .const 2, .const 1⟩,
    [2, 0, 1, 2]⟩, ⟨⟨[1, 2, 3, 3, 0, 0, 0, 0, 0], 0, [], [[1, 0, -1, 0]], [0, 0, 0, 0, 0, 0, 0, 0,
    0], [9, 9, 9, 9, 9, 9, 9, 9, 9], [(2, 4, [6, 7, 8]), (3, 4, [6, 7, 8])]⟩, [⟨[], [(8, 16912),
    (8, 17185), (16, 21008), (16, 30241), (8, 30289), (8, 33825)], 64, 185364, [24, 64, 56, 8, 24,
    24, 24, 24, 8]⟩, ⟨[], [(8, 17168), (8, 17185), (8, 21008), (8, 25377), (8, 29200), (16,
    30289), (8, 33825)], 64, 155872, [24, 64, 40, 24, 24, 24, 24, 24, 8]⟩, ⟨[], [(16, 17185), (8,
    21008), (8, 25377), (8, 29985), (8, 30241), (8, 30289), (8, 33825)], 64, 155872, [8, 64, 56,
    24, 24, 24, 24, 24, 8]⟩], ⟨.rep [1, 0, -1, 1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 1],
    .const 2, .const 1⟩, [2, 0, 1, 2]⟩, ⟨⟨[2, 1, 3, 3, 0, 0, 0, 0, 0], 0, [], [[1, 0, -1, 0]], [0,
    0, 0, 0, 0, 0, 0, 0, 0], [9, 9, 9, 9, 9, 9, 9, 9, 9], [(2, 4, [6, 7, 8]), (3, 4, [6, 7, 8])]⟩,
    [⟨[], [(8, 21008), (19, 25104), (18, 29728), (8, 30292), (11, 34098)], 64, 224832, [45, 27,
    56, 11, 26, 27, 27, 26, 11]⟩, ⟨[], [(16, 21536), (6, 25104), (16, 25377), (5, 29728), (5,
    30016), (5, 30289), (11, 34608)], 64, 170704, [43, 27, 43, 27, 26, 26, 27, 26, 11]⟩], ⟨.rep
    [1, 0, -1, 1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 0, 1], .const 2, .const 1⟩, [1, 0, 1, 1]⟩,
    ⟨⟨[2, 2, 3, 3, 0, 0, 0, 0, 0], 0, [], [[1, 0, -1, 0]], [0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 9, 9,
    9, 9, 9, 9, 9, 9], [(2, 4, [6, 7, 8]), (3, 4, [6, 7, 8])]⟩, [⟨[], [(5, 16912), (2, 17168),
    (18, 21008), (18, 25104), (7, 29200), (12, 29712), (2, 33296)], 64, 194407, [64, 64, 50, 2,
    19, 18, 18, 19, 2]⟩, ⟨[], [(9, 17168), (16, 21008), (9, 25360), (9, 25616), (18, 29200), (3,
    34064)], 64, 196532, [64, 64, 34, 18, 18, 19, 18, 18, 3]⟩], ⟨.rep [1, 0, -1, 1, 0, 0, 0, 0, 0]
    [0, 0, 0, 0, 0, 0, 0, 0, 1], .const 2, .const 1⟩, [1, 0, 1, 0]⟩]⟩
    (shellShift (⟨12, by decide⟩ : Fin 13)) (by decide +kernel)

end QED.FourLoop.GroupV.OtherFive
