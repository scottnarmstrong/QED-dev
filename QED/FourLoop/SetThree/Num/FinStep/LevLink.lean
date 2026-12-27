/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen
public import QED.FourLoop.SetThree.Num.FinStep.LevHolds
public import QED.FourLoop.SetThree.Num.LinkI0
public import QED.FourLoop.SetThree.Num.RowsA0.G1.L100020110
public import QED.FourLoop.SetThree.Num.RowsA0.G1.L10m1010110
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L102010100
public import QED.FourLoop.SetThree.Num.RowsA0.G2.L112010100
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L111010120
public import QED.FourLoop.SetThree.Num.RowsA0.G4.L200020110
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L001210100
public import QED.FourLoop.SetThree.Num.RowsA1.G2.L012110100
public import QED.FourLoop.SetThree.Num.RowsA1.G4.L211110110
public import QED.FourLoop.SetThree.Num.RowsC1.G2.L110111010
public import QED.FourLoop.SetThree.Num.RowsC1.G2.L210111010

/-!
# The classes of labels which are reduced by a row

Partly generated. Eleven classes of labels in the table `lev` are neither one of the integrals
`cols` nor a product. Each one contains the label of a row. The masters of these rows are integrals
or products (`linkLab`), so that the kernel can check the reduction of the class. `levHolds` is the
theorem that all reductions in `lev` hold.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The reduction of a label from its row. -/
theorem LabHolds.of_label {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ}
    {B : QED.Algebra.CompactCert.Box} {q : QED.Algebra.CompactCert.Poly3} {v : ℕ} {s : ℤ}
    {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B q v (1 * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0) :
    LabHolds κ w r :=
  (bigO_label H hf hS hw hL hq h0).congr
    (Near.of_forall fun d _ T _ => by rw [Int.cast_one, one_mul])

/-- The same with terms `q'` of higher order in the denominator. -/
theorem LabHolds.of_label_den {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ}
    {B : QED.Algebra.CompactCert.Box} {q q' : QED.Algebra.CompactCert.Poly3} {v p : ℕ} {s : ℤ}
    {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B (q ++ q') v (1 * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (w + v + p) = []) (hp : Poles prob [(κ, p)]) (hwp : 0 < w + p) :
    LabHolds κ w r :=
  (bigO_label_den H hf hS hw hL hq h0 hq' hp hwp).congr
    (Near.of_forall fun d _ T _ => by rw [Int.cast_one, one_mul])

theorem certLink4 : certOk linkLab 92 13 10 128 [3] RowsA1.G2.L001210100.box
    RowsA1.G2.L001210100.q 0 (1 * powSign [0, 0, 1, 2, 1, 0, 1, 0, 0]) 1
    RowsA1.G2.L001210100.masters 4 cls4 = true := by
  decide +kernel

/-- The class 4 of labels, from the row `[0, 0, 1, 2, 1, 0, 1, 0, 0]` of the sector `1`. -/
theorem link4 : LabHolds 27504641894 4 cls4 :=
LabHolds.of_eq (κ' := 96224118630) (LabHolds.of_label (w := 4) certLink4 RowsA1.G2.L001210100.row
    (Finset.empty_subset _) (by norm_num) linkLab_holds RowsA1.G2.L001210100.q_low
    RowsA1.G2.L001210100.q_ne) fun hd hT => (labelVal_equal (κ := 96224118630) (κ' := 27504641894)
    (by decide +kernel) hd hT).symm

theorem certLink70 : certOk linkLab 87 8 9 8 [3] RowsA0.G1.L100020110.box RowsA0.G1.L100020110.q 0
    (1 * powSign [1, 0, 0, 0, 2, 0, 1, 1, 0]) 0 RowsA0.G1.L100020110.masters 3 cls70 = true := by
  decide +kernel

/-- The class 70 of labels, from the row `[1, 0, 0, 0, 2, 0, 1, 1, 0]` of the sector `0`. -/
theorem link70 : LabHolds 714700514934 3 cls70 :=
LabHolds.of_eq (κ' := 27773134439) (LabHolds.of_label (w := 3) certLink70 RowsA0.G1.L100020110.row
    (Finset.empty_subset _) (by norm_num) linkLab_holds RowsA0.G1.L100020110.q_low
    RowsA0.G1.L100020110.q_ne) fun hd hT => (labelVal_equal (κ := 27773134439) (κ' :=
    714700514934) (by decide +kernel) hd hT).symm

theorem certLink75 : certOk linkLab 99 17 9 128 [3] RowsA0.G4.L200020110.box
    RowsA0.G4.L200020110.q 0 (1 * powSign [2, 0, 0, 0, 2, 0, 1, 1, 0]) 0
    RowsA0.G4.L200020110.masters 3 cls75 = true := by
  decide +kernel

/-- The class 75 of labels, from the row `[2, 0, 0, 0, 2, 0, 1, 1, 0]` of the sector `0`. -/
theorem link75 : LabHolds 714700514950 3 cls75 :=
LabHolds.of_eq (κ' := 27773134440) (LabHolds.of_label (w := 3) certLink75 RowsA0.G4.L200020110.row
    (by simp [badSet]) (by norm_num) linkLab_holds RowsA0.G4.L200020110.q_low
    RowsA0.G4.L200020110.q_ne) fun hd hT => (labelVal_equal (κ := 27773134440) (κ' :=
    714700514950) (by decide +kernel) hd hT).symm

theorem certLink80 : certOk linkLab 96 11 9 384 [3] RowsA0.G1.L10m1010110.box
    RowsA0.G1.L10m1010110.q 0 (1 * powSign [1, 0, -1, 0, 1, 0, 1, 1, 0]) 0
    RowsA0.G1.L10m1010110.masters 3 cls80 = true := by
  decide +kernel

/-- The class 80 of labels, from the row `[1, 0, -1, 0, 1, 0, 1, 1, 0]` of the sector `0`. -/
theorem link80 : LabHolds 1260161295975 3 cls80 :=
LabHolds.of_eq (κ' := 27773068647) (LabHolds.of_label (w := 3) certLink80
    RowsA0.G1.L10m1010110.row (by simp [badSet]) (by norm_num) linkLab_holds
    RowsA0.G1.L10m1010110.q_low RowsA0.G1.L10m1010110.q_ne) fun hd hT => (labelVal_i0_a0 hd hT)

theorem certLink81 : certOk linkLab 101 23 10 128 [4, 1, 0, 0, 2] RowsA1.G2.L012110100.box
    RowsA1.G2.L012110100.q 1 (1 * powSign [0, 1, 2, 1, 1, 0, 1, 0, 0]) 1
    RowsA1.G2.L012110100.masters 2 cls81 = true := by
  decide +kernel

/-- The class 81 of labels, from the row `[0, 1, 2, 1, 1, 0, 1, 0, 0]` of the sector `1`. -/
theorem link81 : LabHolds 783419926406 2 cls81 :=
LabHolds.of_eq (κ' := 96224114806) (LabHolds.of_label (w := 2) certLink81 RowsA1.G2.L012110100.row
    (by simp [badSet]) (by norm_num) linkLab_holds RowsA1.G2.L012110100.q_low
    RowsA1.G2.L012110100.q_ne) fun hd hT => (labelVal_equal (κ := 96224114806) (κ' :=
    783419926406) (by decide +kernel) hd hT).symm

/-- Terms of higher order in `d - 4` of the denominator for the class 93. -/
def denLink93 : QED.Algebra.CompactCert.Poly3 := [(3, 7, 0, 207014068224), (3, 8, 0, 66815262720),
  (4, 7, 0, -467735150592), (4, 8, 0, -105120792576), (5, 7, 0, 483136634880), (5, 8, 0,
  39678640128), (6, 7, 0, -294677250048), (6, 8, 0, 23721541632), (7, 7, 0, 113628413952), (7, 8,
  0, -27562180608), (8, 7, 0, -27808247808), (8, 8, 0, 11054665728), (9, 7, 0, 4157153280), (9, 8,
  0, -2287540224), (10, 7, 0, -343498752), (10, 8, 0, 244878336), (11, 7, 0, 11902464), (11, 8, 0,
  -10768896)]

theorem certLink93 : certOk linkLab 134 49 12 256 [5, 1, 0, 0, 4, 0, 0, 6]
    RowsA1.G4.L211110110.box (RowsA1.G4.L211110110.q ++ denLink93) 2 (1 * powSign [2, 1, 1, 1, 1,
    0, 1, 1, 0]) 1 RowsA1.G4.L211110110.masters 2 cls93 = true := by
  decide +kernel

/-- The class 93 of labels, from the row `[2, 1, 1, 1, 1, 0, 1, 1, 0]` of the sector `1`. -/
theorem link93 : LabHolds 508809410424 2 cls93 :=
LabHolds.of_eq (κ' := 96492550008) (LabHolds.of_label_den (p := 3) (w := 2) certLink93
    RowsA1.G4.L211110110.row (by simp [badSet, Finset.insert_subset_iff]) (by norm_num)
    linkLab_holds RowsA1.G4.L211110110.q_low RowsA1.G4.L211110110.q_ne (by decide +kernel)
    (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)) fun hd hT => (labelVal_equal (κ :=
    96492550008) (κ' := 508809410424) (by decide +kernel) hd hT).symm

/-- Terms of higher order in `d - 4` of the denominator for the class 94. -/
def denLink94 : QED.Algebra.CompactCert.Poly3 := [(2, 6, 0, 884736), (3, 6, 0, -1990656), (4, 6,
  0, 1105920), (5, 6, 0, 276480), (6, 6, 0, -331776), (7, 6, 0, 55296)]

theorem certLink94 : certOk linkLab 123 34 10 384 [4, 0, 0, 0, 1, 0, 0, 5]
    RowsA0.G4.L111010120.box (RowsA0.G4.L111010120.q ++ denLink94) 1 (1 * powSign [1, 1, 1, 0, 1,
    0, 1, 2, 0]) 0 RowsA0.G4.L111010120.masters 2 cls94 = true := by
  decide +kernel

/-- The class 94 of labels, from the row `[1, 1, 1, 0, 1, 0, 1, 2, 0]` of the sector `0`. -/
theorem link94 : LabHolds 371102025591 2 cls94 :=
LabHolds.of_eq (κ' := 28041504631) (LabHolds.of_label_den (p := 3) (w := 2) certLink94
    RowsA0.G4.L111010120.row (by simp [badSet, Finset.insert_subset_iff]) (by norm_num)
    linkLab_holds RowsA0.G4.L111010120.q_low RowsA0.G4.L111010120.q_ne (by decide +kernel)
    (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)) fun hd hT => (labelVal_equal (κ :=
    28041504631) (κ' := 371102025591) (by decide +kernel) hd hT).symm

theorem certLink95 : certOk linkLab 96 14 10 128 [4, 0, 0, 0, 1] RowsA0.G2.L102010100.box
    RowsA0.G2.L102010100.q 1 (1 * powSign [1, 0, 2, 0, 1, 0, 1, 0, 0]) 0
    RowsA0.G2.L102010100.masters 2 cls95 = true := by
  decide +kernel

/-- The class 95 of labels, from the row `[1, 0, 2, 0, 1, 0, 1, 0, 0]` of the sector `0`. -/
theorem link95 : LabHolds 371102017384 2 cls95 :=
LabHolds.of_eq (κ' := 27504633959) (LabHolds.of_label (w := 2) certLink95 RowsA0.G2.L102010100.row
    (by simp [badSet]) (by norm_num) linkLab_holds RowsA0.G2.L102010100.q_low
    RowsA0.G2.L102010100.q_ne) fun hd hT => (labelVal_equal (κ := 27504633959) (κ' :=
    371102017384) (by decide +kernel) hd hT).symm

theorem certLink96 : certOk linkLab 99 17 10 128 [4, 0, 0, 0, 1] RowsA0.G2.L112010100.box
    RowsA0.G2.L112010100.q 1 (1 * powSign [1, 1, 2, 0, 1, 0, 1, 0, 0]) 0
    RowsA0.G2.L112010100.masters 2 cls96 = true := by
  decide +kernel

/-- The class 96 of labels, from the row `[1, 1, 2, 0, 1, 0, 1, 0, 0]` of the sector `0`. -/
theorem link96 : LabHolds 371102017400 2 cls96 :=
LabHolds.of_eq (κ' := 27504633975) (LabHolds.of_label (w := 2) certLink96 RowsA0.G2.L112010100.row
    (by simp [badSet, Finset.insert_subset_iff]) (by norm_num) linkLab_holds
    RowsA0.G2.L112010100.q_low RowsA0.G2.L112010100.q_ne) fun hd hT => (labelVal_equal (κ :=
    27504633975) (κ' := 371102017400) (by decide +kernel) hd hT).symm

theorem certLink97 : certOk linkLab 105 25 8 384 [3, 0, 0, 0, 1] RowsC1.G2.L110111010.box
    RowsC1.G2.L110111010.q 0 (1 * powSign [1, 1, 0, 1, 1, 1, 0, 1, 0]) 7
    RowsC1.G2.L110111010.masters 2 cls97 = true := by
  decide +kernel

/-- The class 97 of labels, from the row `[1, 1, 0, 1, 1, 1, 0, 1, 0]` of the sector `7`. -/
theorem link97 : LabHolds 508793681527 2 cls97 :=
LabHolds.of_label (w := 2) certLink97 RowsC1.G2.L110111010.row (by simp [badSet,
    Finset.insert_subset_iff]) (by norm_num) linkLab_holds RowsC1.G2.L110111010.q_low
    RowsC1.G2.L110111010.q_ne

/-- Terms of higher order in `d - 4` of the denominator for the class 98. -/
def denLink98 : QED.Algebra.CompactCert.Poly3 := [(4, 6, 0, -28901376), (5, 6, 0, 34504704), (6,
  6, 0, -3428352), (7, 6, 0, -4128768), (8, 6, 0, 2737152), (9, 6, 0, -884736), (10, 6, 0,
  101376)]

theorem certLink98 : certOk linkLab 111 32 10 384 [4, 1, 0, 0, 2] RowsC1.G2.L210111010.box
    (RowsC1.G2.L210111010.q ++ denLink98) 1 (1 * powSign [2, 1, 0, 1, 1, 1, 0, 1, 0]) 7
    RowsC1.G2.L210111010.masters 2 cls98 = true := by
  decide +kernel

/-- The class 98 of labels, from the row `[2, 1, 0, 1, 1, 1, 0, 1, 0]` of the sector `7`. -/
theorem link98 : LabHolds 508793681528 2 cls98 :=
LabHolds.of_label_den (p := 3) (w := 2) certLink98 RowsC1.G2.L210111010.row (by simp [badSet,
    Finset.insert_subset_iff]) (by norm_num) linkLab_holds RowsC1.G2.L210111010.q_low
    RowsC1.G2.L210111010.q_ne (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by
    norm_num)

theorem linkTab_holds : ∀ u ∈ linkTab, LabHolds u.1 u.2.1 u.2.2 :=
List.forall_mem_cons.2 ⟨link4, List.forall_mem_cons.2 ⟨link70, List.forall_mem_cons.2 ⟨link75,
    List.forall_mem_cons.2 ⟨link80, List.forall_mem_cons.2 ⟨link81, List.forall_mem_cons.2
    ⟨link93, List.forall_mem_cons.2 ⟨link94, List.forall_mem_cons.2 ⟨link95,
    List.forall_mem_cons.2 ⟨link96, List.forall_mem_cons.2 ⟨link97, List.forall_mem_cons.2
    ⟨link98, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The reductions of the 537 labels of the certificates.** -/
theorem levHolds : LevHolds := levHolds_of linkTab_holds

end QED.FourLoop.SetThree.Num.FinStep

end
