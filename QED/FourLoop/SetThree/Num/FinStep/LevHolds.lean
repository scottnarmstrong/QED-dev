/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.LevProd
public import QED.FourLoop.SetThree.Num.AssemblyEqual

/-!
# The labels of the certificates by the integrals `cols`

Partly generated. The 537 labels of `lev` belong to 99 classes of equal labels (`equalData`):
73 are one of the integrals (`unitTab`), 15 are products of integrals (`prodTab`) and 11 are
reduced by the row of a certificate (`linkTab`). `levHolds_of` is `LevHolds` from the reductions of
the 11 classes in `linkTab`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The classes which are one of the integrals: label, order and reduction. -/
def unitTab : List (ℕ × ℕ × PRow) := [(27504633719, 4, cls1), (27504637799, 4, cls2), (27504637815,
  4, cls3), (27773069175, 4, cls7), (27773072999, 4, cls8), (27773073255, 4, cls9), (27773134711, 4,
  cls10), (27774117479, 4, cls12), (27774121575, 4, cls13), (27774121574, 4, cls14), (27504637798,
  4, cls16), (27773072998, 4, cls17), (27773069176, 4, cls20), (27773073256, 4, cls21),
  (27773068904, 4, cls23), (27773068905, 4, cls26), (27773068903, 4, cls27), (27504633704, 4,
  cls28), (27504633703, 4, cls29), (27504637800, 4, cls30), (27504633720, 4, cls32), (27504633735,
  4, cls33), (27774121576, 4, cls36), (96224110455, 4, cls38), (96224114551, 4, cls39),
  (96224114550, 4, cls40), (96240891766, 4, cls41), (96492549750, 4, cls42), (96492550007, 4,
  cls43), (96492549991, 4, cls44), (96493598326, 4, cls45), (96224110439, 4, cls46), (96224114566,
  4, cls47), (96224110471, 4, cls48), (96224110456, 4, cls49), (96492550023, 4, cls50),
  (439805704055, 4, cls51), (439806748535, 4, cls52), (439822477175, 4, cls53), (439822481271, 4,
  cls54), (439822481270, 4, cls55), (439822542711, 4, cls56), (439822546807, 4, cls57),
  (439822546806, 4, cls58), (440074139511, 4, cls59), (440090916727, 4, cls60), (440090916726, 4,
  cls61), (439805699975, 4, cls62), (439805699959, 4, cls63), (439805699960, 4, cls64),
  (440090916728, 4, cls65), (439822546808, 4, cls66), (440074200695, 4, cls67), (508542019447, 4,
  cls68), (440090977911, 4, cls69), (508558796663, 4, cls71), (440091043447, 4, cls72),
  (440074204791, 4, cls73), (440074200696, 4, cls76), (440074204792, 4, cls77), (508542019463, 4,
  cls78), (440090977912, 4, cls79), (440090982263, 4, cls82), (440090982264, 4, cls83),
  (508793616247, 4, cls84), (508793620343, 4, cls85), (508810458742, 4, cls86), (508810458999, 4,
  cls87), (509062116983, 4, cls88), (508810458758, 4, cls89), (508810459015, 4, cls90),
  (509062116999, 4, cls91), (508793616263, 4, cls92)]

/-- The numbers of these integrals. -/
def unitNum : List ℕ := [4, 40, 10, 12, 62, 44, 20, 61, 65, 68, 51, 67, 33, 54, 71, 72, 60, 59, 38,
  55, 36, 47, 69, 2, 9, 41, 49, 63, 15, 26, 66, 22, 56, 35, 48, 31, 1, 21, 3, 7, 23, 6, 13, 24, 8,
  14, 25, 50, 0, 37, 30, 29, 39, 5, 42, 18, 45, 43, 57, 52, 32, 53, 17, 27, 11, 19, 64, 16, 46, 70,
  28, 58, 34]

/-- The classes which are products of integrals. -/
def prodTab : List (ℕ × ℕ × PRow) := [(27504572279, 4, cls0), (27504698999, 4, cls5), (27505686119,
  4, cls6), (27774056039, 4, cls11), (27504637542, 4, cls15), (27505686118, 4, cls18), (27504572278,
  4, cls19), (27504637543, 4, cls22), (27504633464, 4, cls24), (27504633463, 4, cls25),
  (27504568183, 4, cls31), (27504633447, 4, cls34), (27774051943, 4, cls35), (27505682023, 4,
  cls37), (508525241976, 4, cls74)]

/-- The classes which are reduced by a row. -/
def linkTab : List (ℕ × ℕ × PRow) := [(27504641894, 4, cls4), (714700514934, 3, cls70),
  (714700514950, 3, cls75), (1260161295975, 3, cls80), (783419926406, 2, cls81), (508809410424, 2,
  cls93), (371102025591, 2, cls94), (371102017384, 2, cls95), (371102017400, 2, cls96),
  (508793681527, 2, cls97), (508793681528, 2, cls98)]

/-- The class of each label of `lev`, as a position in the three tables. -/
def levNum : List ℕ := [83, 79, 73, 84, 82, 81, 18, 17, 0, 20, 21, 77, 80, 10, 1, 19, 2, 88, 74, 86,
  78, 75, 16, 14, 15, 3, 12, 11, 4, 5, 13, 6, 85, 76, 7, 9, 8, 22, 84, 82, 81, 31, 23, 34, 33, 77,
  86, 10, 25, 24, 32, 80, 78, 75, 74, 26, 11, 27, 29, 28, 35, 9, 30, 83, 79, 73, 84, 82, 81, 18, 17,
  0, 20, 21, 77, 80, 10, 1, 19, 2, 88, 74, 86, 78, 75, 84, 82, 81, 31, 23, 34, 33, 77, 86, 10, 25,
  24, 32, 80, 78, 75, 74, 26, 83, 84, 85, 82, 87, 79, 18, 95, 0, 96, 20, 77, 16, 3, 14, 12, 15, 94,
  86, 78, 7, 74, 48, 49, 47, 31, 36, 84, 82, 81, 77, 80, 74, 37, 83, 79, 73, 18, 17, 0, 20, 21, 10,
  1, 19, 2, 38, 40, 39, 86, 25, 32, 41, 78, 75, 43, 42, 51, 26, 44, 85, 52, 58, 76, 57, 59, 16, 14,
  15, 3, 12, 11, 4, 5, 13, 6, 46, 45, 50, 7, 54, 61, 9, 8, 22, 62, 63, 56, 48, 47, 49, 84, 18, 17,
  82, 87, 77, 86, 74, 37, 31, 23, 34, 33, 10, 25, 24, 32, 85, 52, 58, 16, 14, 15, 53, 60, 78, 7, 54,
  61, 55, 26, 56, 64, 72, 65, 11, 27, 29, 28, 93, 9, 66, 69, 67, 70, 68, 71, 48, 49, 47, 31, 36, 84,
  82, 81, 77, 80, 74, 37, 83, 79, 73, 18, 17, 0, 20, 21, 10, 1, 19, 2, 38, 40, 39, 86, 25, 32, 41,
  78, 75, 43, 42, 51, 26, 44, 46, 45, 50, 11, 27, 9, 30, 48, 47, 49, 84, 18, 17, 82, 87, 77, 86, 74,
  37, 31, 23, 34, 33, 10, 25, 24, 32, 85, 52, 58, 16, 14, 15, 53, 60, 78, 7, 54, 61, 89, 90, 55, 26,
  56, 36, 80, 1, 44, 19, 75, 76, 57, 59, 11, 4, 9, 8, 22, 83, 84, 48, 47, 49, 18, 95, 79, 38, 77,
  86, 37, 82, 87, 0, 96, 20, 16, 3, 14, 12, 15, 94, 85, 52, 58, 10, 25, 41, 92, 78, 7, 54, 61, 88,
  74, 26, 56, 64, 72, 65, 97, 98, 11, 27, 9, 66, 69, 48, 49, 47, 31, 36, 84, 82, 81, 77, 80, 74, 37,
  18, 17, 10, 1, 19, 44, 86, 78, 75, 83, 84, 48, 47, 49, 18, 95, 79, 38, 77, 86, 37, 85, 16, 64, 14,
  72, 15, 65, 78, 7, 84, 82, 81, 31, 23, 33, 34, 77, 80, 74, 83, 84, 82, 87, 79, 18, 0, 21, 17, 20,
  77, 86, 74, 91, 48, 49, 47, 31, 36, 84, 82, 81, 77, 80, 74, 37, 23, 33, 34, 16, 14, 15, 53, 60,
  11, 4, 89, 55, 48, 47, 49, 84, 18, 17, 82, 87, 77, 86, 74, 37, 83, 79, 0, 21, 20, 38, 10, 25, 92,
  41, 11, 27, 88, 26, 48, 49, 47, 31, 36, 84, 82, 81, 77, 80, 74, 37, 48, 47, 49, 84, 18, 17, 82,
  87, 77, 86, 74, 37, 83, 84, 48, 47, 49, 18, 95, 79, 38, 77, 86, 37]

/-- The rows are equal. -/
def rowEq (r r' : PRow) : Bool := r.con == r'.con && (r.exp == r'.exp && r.num == r'.num)

theorem eq_of_rowEq {r r' : PRow} (h : rowEq r r' = true) : r = r' := by
  cases r; cases r'
  simpa [rowEq] using h

/-- The check for the integrals. -/
theorem unitTab_ok : ((unitTab.zip unitNum).all fun u =>
    unitOk u.2 u.1.2.2 && decide (u.1.1 = cols.getD u.2 0)) = true := by decide +kernel

/-- A check of the pairs of two lists. -/
theorem exists_of_all_zip {α β : Type*} {f : α × β → Bool} : ∀ {l : List α} {n : List β},
    l.length ≤ n.length → (l.zip n).all f = true → ∀ u ∈ l, ∃ i, f (u, i) = true
  | [], _, _, _, _, hu => absurd hu List.not_mem_nil
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | a :: l, i :: n, h, H, u, hu => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at H
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨i, H.1⟩
    · exact exists_of_all_zip (Nat.le_of_succ_le_succ h) H.2 u hu

theorem unitTab_holds : ∀ u ∈ unitTab, LabHolds u.1 u.2.1 u.2.2 := fun u hu => by
  obtain ⟨m, hm⟩ := exists_of_all_zip (by decide +kernel) unitTab_ok u hu
  exact LabHolds.of_unit hm

theorem prodTab_holds : ∀ u ∈ prodTab, LabHolds u.1 u.2.1 u.2.2 :=
  List.forall_mem_cons.2 ⟨red0_111100100, List.forall_mem_cons.2 ⟨red0_110020100,
  List.forall_mem_cons.2 ⟨red0_100111100, List.forall_mem_cons.2 ⟨red0_100101110,
  List.forall_mem_cons.2 ⟨red0_000110100, List.forall_mem_cons.2 ⟨red0_000111100,
  List.forall_mem_cons.2 ⟨red0_011100100, List.forall_mem_cons.2 ⟨red0_100110100,
  List.forall_mem_cons.2 ⟨red0_210010100, List.forall_mem_cons.2 ⟨red0_110010100,
  List.forall_mem_cons.2 ⟨red0_111000100, List.forall_mem_cons.2 ⟨red0_100010100,
  List.forall_mem_cons.2 ⟨red0_100001110, List.forall_mem_cons.2 ⟨red0_100011100,
  List.forall_mem_cons.2 ⟨red7_210011000, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The check that a label belongs to its class. -/
def levOk (u : ℕ × ℕ × PRow) (c : ℕ × ℕ × PRow) : Bool :=
  (u.2.1 == c.2.1 && rowEq u.2.2 c.2.2) &&
    (u.1 == c.1 || (equalData.flatMap Prod.snd).contains (u.1, c.1))

theorem LabHolds.of_class {u c : ℕ × ℕ × PRow} (h : LabHolds c.1 c.2.1 c.2.2)
    (H : levOk u c = true) : LabHolds u.1 u.2.1 u.2.2 := by
  rw [levOk, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    List.contains_iff_mem] at H
  obtain ⟨⟨hw, hr⟩, hk⟩ := H
  rw [hw, eq_of_rowEq hr]
  rcases hk with hk | hk
  · rw [hk]; exact h
  · exact h.of_eq fun hd hT => labelVal_equal hk hd hT

/-- **The labels of a table from their classes.** -/
theorem holds_of_tab {l cl : List (ℕ × ℕ × PRow)} {n : List ℕ}
    (hcl : ∀ c ∈ cl, LabHolds c.1 c.2.1 c.2.2) (hn : l.length ≤ n.length)
    (H : ((l.zip n).all fun u => (cl[u.2]?).any (levOk u.1)) = true) :
    ∀ u ∈ l, LabHolds u.1 u.2.1 u.2.2 := fun u hu => by
  obtain ⟨i, hi⟩ := exists_of_all_zip hn H u hu
  obtain ⟨c, h1, h2⟩ := (Option.any_eq_true _ _).1 hi
  exact (hcl c (List.mem_of_getElem? h1)).of_class h2

theorem tab_holds : ∀ u ∈ unitTab ++ prodTab, LabHolds u.1 u.2.1 u.2.2 := fun u hu =>
  (List.mem_append.1 hu).elim (unitTab_holds u) (prodTab_holds u)

/-- The labels in the certificates for the classes in `linkTab`. None of them is in such a
class. -/
def linkLab : List (ℕ × ℕ × PRow) := [(27504568183, 4, cls31), (27504572278, 4, cls19),
  (27504633447, 4, cls34), (27504633463, 4, cls25), (27504633464, 4, cls24), (27504633703, 4,
  cls29), (27504633704, 4, cls28), (27504633719, 4, cls1), (27504633720, 4, cls32), (27504633735, 4,
  cls33), (27504637542, 4, cls15), (27504698999, 4, cls5), (27773068903, 4, cls27), (27773068904, 4,
  cls23), (27773068905, 4, cls26), (27773069175, 4, cls7), (27773069176, 4, cls20), (27773134711, 4,
  cls10), (96224048758, 4, cls34), (96224049014, 4, cls25), (96224049030, 4, cls24), (96224110439,
  4, cls46), (96224110455, 4, cls38), (96224110456, 4, cls49), (96224110471, 4, cls48),
  (96224114278, 4, cls15), (96224114294, 4, cls37), (96224114534, 4, cls16), (96224114550, 4,
  cls40), (96224114551, 4, cls39), (96224114566, 4, cls47), (96240826230, 4, cls5), (96240891766, 4,
  cls41), (96492549734, 4, cls17), (96492549750, 4, cls42), (96492549991, 4, cls44), (96492550007,
  4, cls43), (96492550023, 4, cls50), (508525180534, 4, cls34), (508525180790, 4, cls29),
  (508525180806, 4, cls28), (508525241975, 4, cls25), (508525241976, 4, cls74), (508525246054, 4,
  cls15), (508525246070, 4, cls37), (508525307511, 4, cls5), (508541957750, 4, cls35),
  (508541958006, 4, cls67), (508541958022, 4, cls76), (508542019190, 4, cls27), (508542019206, 4,
  cls23), (508542019222, 4, cls26), (508542023270, 4, cls18), (508542023286, 4, cls12),
  (509062116983, 4, cls88), (509062116999, 4, cls91)]

/-- The classes of these labels. -/
def linkNum : List ℕ := [83, 79, 84, 82, 81, 18, 17, 0, 20, 21, 77, 74, 16, 14, 15, 3, 12, 6, 84,
  82, 81, 31, 23, 34, 33, 77, 86, 10, 25, 24, 32, 74, 26, 11, 27, 29, 28, 35, 84, 18, 17, 82, 87,
  77, 86, 74, 85, 52, 58, 16, 14, 15, 78, 7, 68, 71]

theorem linkLab_holds : ∀ u ∈ linkLab, LabHolds u.1 u.2.1 u.2.2 :=
  holds_of_tab (n := linkNum) tab_holds (by decide +kernel) (by decide +kernel)

/-- **The reductions of the labels of the certificates**, from those of the classes which are
reduced by a row. -/
theorem levHolds_of (H : ∀ u ∈ linkTab, LabHolds u.1 u.2.1 u.2.2) : LevHolds :=
  holds_of_tab (n := levNum) (cl := (unitTab ++ prodTab) ++ linkTab)
    (fun u hu => (List.mem_append.1 hu).elim (tab_holds u) (H u)) (by decide +kernel)
    (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
