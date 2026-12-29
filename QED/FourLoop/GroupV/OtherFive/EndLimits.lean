/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.PowerFast
public import QED.FourLoop.Ends.SquareCheck
public import QED.FourLoop.Ends.SquareShell
public import QED.FourLoop.GroupV.OtherFive.EndIdent
public import QED.FourLoop.GroupV.OtherFive.EndRanks
public import QED.FourLoop.GroupV.OtherFive.EndLabels1
public import QED.FourLoop.GroupV.OtherFive.EndLabels2
public import QED.FourLoop.GroupV.OtherFive.EndLabels3
public import QED.FourLoop.GroupV.OtherFive.EndLabels4
public import QED.FourLoop.GroupV.OtherFive.EndLabels5
public import QED.FourLoop.GroupV.OtherFive.EndLabels6
public import QED.FourLoop.GroupV.OtherFive.EndLabels7

/-!
# The limits of the functions with a numerator of the other five sets

The one hundred and seventy functions with a numerator are single labels of further families. A
finite check for each label gives the convergence of its integral on the mass shell, and so for all
`z ≤ 1`.

* `numLabels`: the labels with the data of the check;
* `tendsto_numLabel`: **the limit for `d → 4` and `z → z₀`**, for `z₀ ≤ 1`;
* `tendsto_endRows`: the limit for `d → 4` at one `z ≤ 1`, for the labels of `endRows`.
-/

@[expose] public section

open Filter Topology MeasureTheory QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCone
open QED.FourLoop.Ends QED.DimReg.DilVal
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.OtherFive

/-- The labels with a numerator, each with the data of its check. -/
def numLabels : List ((ℕ × Lab) × Flat) :=
  numLabels1 ++ (numLabels2 ++ (numLabels3 ++ (numLabels4 ++ (numLabels5 ++ (numLabels6 ++
  (numLabels7 ++ (numLabels8 ++ (numLabels9 ++ (numLabels10 ++ (numLabels11 ++ (numLabels12 ++
  numLabels13)))))))))))

/-- The labels with a numerator pass the fast check. -/
theorem numLabels_ok : numLabels.all fastOk = true := by
  simp only [numLabels, List.all_append, Bool.and_eq_true]
  exact ⟨numLabels1_ok, numLabels2_ok, numLabels3_ok, numLabels4_ok, numLabels5_ok, numLabels6_ok,
    numLabels7_ok, numLabels8_ok, numLabels9_ok, numLabels10_ok, numLabels11_ok, numLabels12_ok,
    numLabels13_ok⟩

/-- **The limit of a label that passes the check**, as an integral at `d = 4`. -/
theorem limit_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin (probAll.sec (l.1 / 16 ^ 14)).N) (p : Fin m → ℕ)
      (b : Option (Fin ((probAll.sec (l.1 / 16 ^ 14)).N + (probAll.sec (l.1 / 16 ^ 14)).M))),
      IsLab probAll (l.1 / 16 ^ 14) f p b (QED.Algebra.CompactCert.idx _ l.1) ∧
      (b.map fun i => (i : ℕ)) = l.2.b ∧
      ∀ z₀ ≤ (1 : ℝ), IntegrableOn (labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀) (orth (Fin m)) ∧
        Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1) (toFour ×ˢ 𝓝[Set.Iic 1] z₀)
          (𝓝 ((∫ x in orth (Fin m), labDens probAll (l.1 / 16 ^ 14) f p b 4 z₀ x : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  have hk : l.1 / 16 ^ 14 < 124 := by simpa only [Nat.blt_eq] using h1
  refine exists_limit 4 (hosts ++ endHosts) (l.1 / 16 ^ 14) 14 1 _ l.1 l.2 (shellAll ⟨_, hk⟩)
    (b_probAll ⟨_, hk⟩) (fun d z hd hz => ?_) ?_ rfl (rankTable_ok ⟨_, hk⟩) h2
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz ⟨_, hk⟩
    · exact fineAll_one hd ⟨_, hk⟩
  · exact (by decide : ∀ k : Fin 124, (probAll.sec k).N + (probAll.sec k).M = 14) ⟨_, hk⟩

/-- A label that passes the check has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_of_labelOk {l : ℕ × Lab} (h : labelOk l = true) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  obtain ⟨m, f, p, b, h1⟩ := limit_of_labelOk h
  exact ⟨_, (h1.2.2 z₀ hz).2⟩

/-- **The functions with a numerator have a limit** for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_numLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ numLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) :=
  tendsto_of_labelOk (labelOk_of_fast (List.all_eq_true.1 numLabels_ok l hl)) hz

/-- The families satisfy the hypotheses of the theorems on the ends. -/
theorem fam_probAll (k : Fin 124) {κ : ℕ} (hκ : κ / 16 ^ 14 = k) :
    Fam 4 (hosts ++ endHosts) k 14 1 (rankTable (hostOf k)) κ := by
  refine ⟨shellAll k, b_probAll k, fun d z hd hz => ?_, ?_, hκ, rankTable_ok k⟩
  · rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz k
    · exact fineAll_one hd k
  · exact (by decide : ∀ k : Fin 124, (probAll.sec k).N + (probAll.sec k).M = 14) k

/-- The labels with a squared numerator, each with the data of its check. -/
def squareLabels : List ((ℕ × Lab) × Flat) := [
  ((6297799707355215735, ⟨4, 1, some 11, [(1, [(4, 2), (8, 2)]), (1, [(5, 2), (9, 2)]), (1, [(2,
    2), (3, 2), (5, 2)]), (1, [(0, 2), (1, 2), (2, 2), (10, 2)])], [(2, [(7, 1)]), (1, [(0, 1),
    (8, 1)]), (1, [(1, 1), (4, 1), (9, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true,
    false⟩], 1, [(1, 272), (1, 544), (1, 44), (1, 1031), (2, 128), (1, 257), (1, 530)]⟩, [(1, 4,
    8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4,
    4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((6225742113317287799, ⟨4, 1, some 11, [(1, [(2, 2), (5, 2)]), (1, [(3, -2), (7, 2)]), (2, [(0,
    2), (1, 2), (2, 2)])], [(2, [(8, 1)]), (1, [(0, -1), (5, 1), (9, 1)]), (1, [(4, -1), (6, 1),
    (10, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 36), (1,
    136), (2, 7), (2, 256), (1, 545), (1, 1104)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8),
    (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)],
    2047, 0, 2032, 15, 8, 32⟩),
  ((7955124370227558263, ⟨4, 1, some 11, [(1, [(0, 2), (1, 2)]), (1, [(2, -2), (6, 2)]), (1, [(5,
    2)]), (1, [(3, -2), (4, 2), (9, 2)])], [(1, [(7, 1), (10, 1)]), (1, [(4, -1), (6, 1), (10,
    1)]), (1, [(8, 1)]), (1, [(3, 1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(1, 3), (1, 68), (1, 32), (1, 536), (1, 1152), (1, 1104), (1, 256), (1,
    136)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128,
    4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((5721338955051792247, ⟨4, 1, some 11, [(1, [(0, 2)]), (1, [(2, 2), (5, 2), (7, -2)]), (1, [(6,
    2), (7, -2)]), (1, [(6, 2), (8, -2), (10, 2)])], [(1, [(2, -1), (8, 1)]), (1, [(3, 1), (4,
    -1), (5, 1)]), (1, [(9, 1)]), (1, [(1, 1), (3, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(1, 1), (1, 164), (1, 192), (1, 1344), (1, 260), (1, 56), (1, 512),
    (1, 10)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8027181964265486199, ⟨4, 1, some 11, [(1, [(0, -2), (5, 2)]), (1, [(2, -2), (7, 2)]), (1, [(1,
    2)]), (1, [(9, 2), (10, -2)])], [(1, [(2, 1), (5, 1)]), (1, [(3, -1), (4, 1), (8, 1)]), (1,
    [(6, 1)]), (1, [(0, 1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4,
    false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 33), (1, 132), (1, 2), (1, 1536), (1, 36), (1, 280), (1, 64), (1, 129)]⟩, [(1, 4, 8),
    (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((6009569331203503991, ⟨4, 1, some 11, [(2, [(3, -2), (8, 2)]), (1, [(1, 2), (2, 2)]), (1, [(1,
    2), (9, 2), (10, -2)])], [(1, [(7, 1)]), (1, [(0, -1), (2, 1), (5, 1)]), (1, [(0, -1), (6,
    1)]), (1, [(4, -1), (5, 1), (9, 1), (10, -1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(2, 264), (1, 6), (1, 1538), (1, 128), (1, 37), (1, 65), (1, 1584)]⟩, [(1,
    4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256,
    4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8099239558303414135, ⟨4, 1, some 11, [(1, [(5, 2), (10, 2)]), (1, [(0, 2), (1, 2), (2, 2)]),
    (1, [(6, 2)]), (1, [(3, -2), (7, 2)])], [(1, [(4, 1), (9, 1)]), (1, [(0, 1), (2, 1), (3, 1)]),
    (1, [(8, 1)]), (1, [(1, -1), (7, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩,
    ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4,
    true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true,
    false⟩], 1, [(1, 1056), (1, 7), (1, 64), (1, 136), (1, 528), (1, 13), (1, 256), (1, 130)]⟩,
    [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4),
    (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8171297152341342071, ⟨4, 1, some 11, [(1, [(4, 2)]), (1, [(1, -2), (7, 2), (9, -2)]), (1, [(0,
    2)]), (1, [(3, -2), (8, 2), (10, -2)])], [(1, [(1, 1), (3, -1), (8, 1)]), (1, [(2, 1), (7, 1),
    (9, -1)]), (1, [(6, 1)]), (1, [(2, 1), (5, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(1, 16), (1, 642), (1, 1), (1, 1288), (1, 266), (1, 644), (1, 64), (1,
    36)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128,
    4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((3631668727951882103, ⟨4, 1, some 11, [(1, [(1, -2), (5, 2)]), (1, [(6, 2), (7, -2)]), (1, [(0,
    2)]), (1, [(4, 2)])], [(1, [(3, 1)]), (1, [(7, -1), (8, 1)]), (1, [(10, 1)]), (1, [(2, -1),
    (9, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4,
    false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true,
    false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 34), (1,
    192), (1, 1), (1, 16), (1, 8), (1, 384), (1, 1024), (1, 516)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4,
    8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((4856647826596657015, ⟨4, 1, some 11, [(1, [(2, -2), (7, 2), (9, -2)]), (1, [(5, 2), (9, -2),
    (10, 2)]), (2, [(4, 2)])], [(1, [(7, 1), (10, -1)]), (1, [(0, 1), (3, -1), (8, 1)]), (1, [(6,
    1)]), (1, [(0, 1), (1, 1), (2, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2,
    4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true,
    false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩],
    1, [(1, 644), (1, 1568), (2, 16), (1, 1152), (1, 265), (1, 64), (1, 7)]⟩, [(1, 4, 8), (2, 4,
    8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512,
    4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((5216935796786296695, ⟨4, 1, some 11, [(2, [(3, -2), (7, 2), (10, -2)]), (1, [(1, 2), (4, 2)]),
    (1, [(0, 2), (8, 2), (9, -2)])], [(2, [(5, 1)]), (2, [(2, -1), (6, 1)])]⟩), ⟨⟨4, [⟨0, 4,
    false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true,
    false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩,
    ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 1160), (1, 18), (1, 769), (2, 32), (2,
    68)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128,
    4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8387469934455125879, ⟨4, 1, some 11, [(2, [(2, 2)]), (2, [(10, 2)])], [(1, [(3, 1), (6, 1)]),
    (1, [(0, 1), (1, 1), (9, 1)]), (1, [(7, 1)]), (1, [(4, 1), (8, 1)])]⟩), ⟨⟨4, [⟨0, 4, false,
    false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩,
    ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4,
    true, false⟩, ⟨10, 4, true, false⟩], 1, [(2, 4), (2, 1024), (1, 72), (1, 515), (1, 128), (1,
    272)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128,
    4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((6586030083506927479, ⟨4, 1, some 11, [(2, [(1, 2), (2, 2), (4, 2)]), (1, [(6, 2)]), (1, [(5,
    2), (10, 2)])], [(2, [(0, -1), (7, 1)]), (2, [(8, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4,
    false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true,
    false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩,
    ⟨10, 4, true, false⟩], 1, [(2, 22), (1, 64), (1, 1056), (2, 129), (2, 256)]⟩, [(1, 4, 8), (2,
    4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4),
    (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8243354746379270007, ⟨4, 1, some 11, [(1, [(10, 2)]), (1, [(1, -2), (4, -2), (6, 2)]), (1,
    [(3, -2), (9, 2)]), (1, [(5, -2), (6, 2)])], [(2, [(8, 1)]), (1, [(0, -1), (7, 1)]), (1, [(1,
    1), (2, 1), (3, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false,
    false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩,
    ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1,
    1024), (1, 82), (1, 520), (1, 96), (2, 256), (1, 129), (1, 14)]⟩, [(1, 4, 8), (2, 4, 8), (4,
    4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4),
    (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8459527528493053815, ⟨4, 1, some 11, [(1, [(5, 2)]), (1, [(0, 2), (9, 2), (10, -2)]), (1, [(1,
    2), (4, 2)]), (1, [(3, -2), (7, 2), (8, -2), (9, 2)])], [(2, [(6, 1)]), (2, [(2, 1), (5,
    1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false,
    false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩,
    ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 32), (1, 1537), (1,
    18), (1, 904), (2, 64), (2, 36)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4),
    (32, 4, 4), (64, 4, 4), (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032,
    15, 8, 32⟩),
  ((8531585122530981751, ⟨4, 1, some 11, [(1, [(3, -2), (9, 2)]), (1, [(2, -2), (8, 2), (10,
    -2)]), (2, [(0, -2), (5, 2)])], [(2, [(6, 1)]), (2, [(1, 1), (7, 1), (9, -1)])]⟩), ⟨⟨4, [⟨0,
    4, false, false⟩, ⟨1, 4, false, false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4,
    true, false⟩, ⟨5, 4, true, false⟩, ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true,
    false⟩, ⟨9, 4, true, false⟩, ⟨10, 4, true, false⟩], 1, [(1, 520), (1, 1284), (2, 33), (2, 64),
    (2, 642)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4),
    (128, 4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩),
  ((8603642716568909687, ⟨4, 1, some 11, [(1, [(1, 2)]), (1, [(3, -2), (9, 2)]), (1, [(4, -2), (5,
    2)]), (1, [(2, -2), (3, -2), (8, 2)])], [(1, [(6, 1), (10, 1)]), (1, [(0, 1), (2, 1), (9,
    1)]), (1, [(7, 1)]), (1, [(0, 1), (8, 1)])]⟩), ⟨⟨4, [⟨0, 4, false, false⟩, ⟨1, 4, false,
    false⟩, ⟨2, 4, false, false⟩, ⟨3, 4, false, false⟩, ⟨4, 4, true, false⟩, ⟨5, 4, true, false⟩,
    ⟨6, 4, true, false⟩, ⟨7, 4, true, false⟩, ⟨8, 4, true, false⟩, ⟨9, 4, true, false⟩, ⟨10, 4,
    true, false⟩], 1, [(1, 2), (1, 520), (1, 48), (1, 268), (1, 1088), (1, 517), (1, 128), (1,
    257)]⟩, [(1, 4, 8), (2, 4, 8), (4, 4, 8), (8, 4, 8), (16, 4, 4), (32, 4, 4), (64, 4, 4), (128,
    4, 4), (256, 4, 4), (512, 4, 4), (1024, 4, 4)], 2047, 0, 2032, 15, 8, 32⟩)]

/-- The check of one label with a squared numerator. -/
def squareLabelOk (l : (ℕ × Lab) × Flat) : Bool :=
  Nat.blt (l.1.1 / 16 ^ 14) 124 && Nat.blt 0 l.1.2.up && Nat.ble l.1.2.up l.1.2.den &&
    squareR (probAll.sec (l.1.1 / 16 ^ 14)) 4 (rankTable (hostOf (l.1.1 / 16 ^ 14))) l.1.1 l.1.2 l.2

/-- The first six labels with a squared numerator pass the check. In several theorems, so that the
kernel needs less memory. -/
private theorem squareLabels_ok₁ : (squareLabels.take 6).all squareLabelOk = true := by
  decide +kernel

/-- The next six labels pass the check. -/
private theorem squareLabels_ok₂ : ((squareLabels.drop 6).take 6).all squareLabelOk = true := by
  decide +kernel

/-- The other labels pass the check. -/
private theorem squareLabels_ok₃ : ((squareLabels.drop 6).drop 6).all squareLabelOk = true := by
  decide +kernel

/-- The labels with a squared numerator pass the check. -/
theorem squareLabels_ok : squareLabels.all squareLabelOk = true := by
  rw [← List.take_append_drop 6 squareLabels, ← List.take_append_drop 6 (squareLabels.drop 6),
    List.all_append, List.all_append, squareLabels_ok₁, squareLabels_ok₂, squareLabels_ok₃]
  rfl

/-- **The functions with a squared numerator have a limit** for `d → 4` and `z → z₀`, at each
`z₀ ≤ 1`. -/
theorem tendsto_squareLabel {l : (ℕ × Lab) × Flat} (hl : l ∈ squareLabels) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 l.1.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 squareLabels_ok l hl
  simp only [squareLabelOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hk, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨F, hF, -⟩ := exists_shell_rate_square 4 (hosts ++ endHosts) _ 14 1 _ _ l.1.2
    (fam_probAll ⟨_, hk⟩ rfl) (squareOk_of_squareR h3) h1 h2
  have h4 := hF (1 - z₀) (sub_nonneg.2 hz)
  rw [IsLim, sub_sub_cancel] at h4
  exact ⟨_, h4⟩

/-- The label of each row of the identities is one of the checked labels. -/
theorem endRows_labels : (endRows.all fun r => (numLabels.any fun l => Nat.beq l.1.1 r.2.1) ||
    squareLabels.any fun l => Nat.beq l.1.1 r.2.1) = true := by
  decide +kernel

/-- A joint limit in `d` and `z` gives the limit in `d` at a fixed `z`. -/
theorem tendsto_fst_of_joint {f : ℝ → ℝ → ℂ} {l : Filter ℝ} {z : ℝ} (hz : z ≤ 1) {L : ℂ}
    (h : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (l ×ˢ 𝓝[Set.Iic 1] z) (𝓝 L)) :
    Tendsto (fun d => f d z) l (𝓝 L) := by
  have h1 : Tendsto (fun d : ℝ => ((d, z) : ℝ × ℝ)) l (l ×ˢ 𝓝[Set.Iic 1] z) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin (Set.mem_Iic.2 hz))
  exact h.comp h1

/-- From the limit for `d → 4` and `z → z₀` to the limit at `z₀`. -/
theorem tendsto_at {κ : ℕ} {z : ℝ} (hz : z ≤ 1) (h : ∃ L : ℝ, Tendsto
    (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] z) (𝓝 (L : ℂ))) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z κ) toFour (𝓝 (L : ℂ)) :=
  h.imp fun _ hL => tendsto_fst_of_joint (f := fun d z => probAll.packVal 14 d z κ) hz hL

/-- The label of each row has a limit for `d → 4` and `z → z₀`, at each `z₀ ≤ 1`. -/
theorem tendsto_endRow {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z₀ : ℝ} (hz : z₀ ≤ 1) :
    ∃ L : ℝ, Tendsto (fun q : ℝ × ℝ => probAll.packVal 14 q.1 q.2 r.2.1)
      (toFour ×ˢ 𝓝[Set.Iic 1] z₀) (𝓝 (L : ℂ)) := by
  have h := List.all_eq_true.1 endRows_labels r hr
  simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at h
  rcases h with ⟨l, hl, h1⟩ | ⟨l, hl, h1⟩
  · exact h1 ▸ tendsto_numLabel hl hz
  · exact h1 ▸ tendsto_squareLabel hl hz

/-- **The complex values of the one hundred and seventy functions with a numerator have a limit for
`d → 4`**, at each `z ≤ 1`, and the limit is real. -/
theorem tendsto_endRows {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {z : ℝ} (hz : z ≤ 1) :
    ∃ L : ℝ, Tendsto (fun d => probAll.packVal 14 d z r.2.1) toFour (𝓝 (L : ℂ)) :=
  tendsto_at hz (tendsto_endRow hr hz)

end QED.FourLoop.GroupV.OtherFive

end
