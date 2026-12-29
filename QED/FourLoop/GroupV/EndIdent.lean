/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.EndHosts
import Mathlib.Tactic.LinearCombination

/-!
# The functions with a numerator as labels of the hosts

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`. So a label of a further family is a combination of labels of its host, in every
dimension.

* `endChg s`: the combinations, written as changes of the families for the external square `s t`;
* `endRows`: the thirty-four functions with a numerator. A row has the number of the function, its
  label, and the terms: a label of the host, the power of `z`, and the coefficient;
* `endRows_eq`: **the identities**, for `z ≤ 1` and irrational `d > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV

/-- The unit matrix. -/
def unit5 : List (List ℤ) :=
  [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

/-- The eleven lines are the same. -/
def same11 : List (ℕ × ℕ) := (List.range 11).map fun a => (a, a)

/-- The change from the family `k` to its host `k'`. The first numerator is the combination `l` of
the forms of the host, where the form `a` has the number `a + 2`, plus the constant `c` and `e`
times the external square `s t`. The other two numerators are the same. -/
def endC (s : ℤ) (k k' : ℕ) (e c : ℤ) (l : List (ℕ × ℤ)) : Chg :=
  ⟨k, k', unit5, unit5, same11, 1, (List.range 4).map fun a => (List.range 11).map fun b =>
    if a = b then 1 else 0, 1, List.replicate 11 (0, []) ++
      [(e, (0, c) :: (1, s * e) :: l), (0, [(14, 1)]), (0, [(15, 1)])]⟩

/-- **The products as combinations of the forms of the hosts**, for the external square `s t`. -/
def endChg (s : ℤ) : List Chg := [
  endC s 17 1 0 0 [(13, 1)],
  endC s 18 1 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 19 1 0 0 [(8, -1), (9, 1), (11, -1), (12, 1), (14, 1)],
  endC s 20 1 0 0 [(3, 2)],
  endC s 21 2 0 0 [(3, 2)],
  endC s 22 3 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 23 0 0 0 [(13, 1)],
  endC s 24 1 0 0 [(13, 1), (15, 1)],
  endC s 25 1 1 1 [(9, -1), (10, 1), (12, -1), (14, -1)],
  endC s 26 1 0 0 [(15, 1)],
  endC s 27 1 0 0 [(4, 2), (8, -1), (9, 1), (11, -1), (12, 1), (14, 1)],
  endC s 28 2 2 2 [(3, 2), (6, -1), (7, 1), (8, -2), (9, 1), (12, -1), (13, 1)],
  endC s 29 2 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 30 0 0 0 [(14, 1), (15, 1)],
  endC s 31 1 0 0 [(4, 2), (8, -1), (9, 1), (11, -1), (12, 1), (14, 2)],
  endC s 32 0 1 1 [(8, -1), (9, 1), (10, -1), (15, 1)],
  endC s 33 0 1 1 [(10, -1), (11, 1), (12, -1)],
  endC s 34 1 1 1 [(9, -1), (10, 1), (12, -1)],
  endC s 35 1 0 0 [(14, 1)],
  endC s 36 0 1 1 [(4, 2), (8, -1), (9, 1), (10, -1)]]

/-- **The identities of the thirty-four functions with a numerator.** -/
def endRows : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) := [
  (2, 1253785716886304631, [(100864212279457655, 0, 1)]),
  (17, 1325843310907455351, [(100881804448724855, 0, 1), (100881804448724855, 1, -1),
    (100881804448659319, 0, -1), (100881804447676279, 0, 1), (100881804431947639, 0, -1)]),
  (18, 1253785716869527415, [(100864212262680439, 0, 1)]),
  (19, 1397900904945383287, [(100881804431947639, 0, -1), (100881804180289399, 0, 1),
    (100881735729248119, 0, -1), (100880704937097079, 0, 1), (100600329472014199, 0, 1)]),
  (24, 1253785716885321591, [(100864212278474615, 0, 1)]),
  (26, 1397900904963143543, [(100881804449707895, 0, -1), (100881804198049655, 0, 1),
    (100881735747008375, 0, -1), (100880704954857335, 0, 1), (100600329489774455, 0, 1)]),
  (29, 1469958499000088423, [(100881804465502039, 0, 2)]),
  (30, 1397900904962160487, [(100881804448724839, 0, -1), (100881804197066599, 0, 1),
    (100881735746025319, 0, -1), (100880704953874279, 0, 1), (100600329488791399, 0, 1)]),
  (35, 1542016093038016359, [(172939398503429975, 0, 2)]),
  (40, 1614073687059167095, [(244996992524580727, 0, 1), (244996992524580727, 1, -1),
    (244996992524515191, 0, -1), (244996992523532151, 0, 1), (244996992507803511, 0, -1)]),
  (56, 1686131345521604471, [(28806682649261943, 0, 1)]),
  (65, 1686131281130649191, [(28806618258306663, 0, 1)]),
  (70, 1758187779918362487, [(100863117046019959, 0, 1), (96377109604693879, 0, 1)]),
  (102, 1830247568432920423, [(100882903708694375, 0, 1), (100882903708694375, 1, -1),
    (100882903440258919, 0, -1), (100882899413727079, 0, 1), (100881804197066599, 0, -1),
    (100601428731983719, 0, -1)]),
  (108, 1325843310908438391, [(100881804449707895, 0, 1), (100881804449707895, 1, -1),
    (100881804449642359, 0, -1), (100881804448659319, 0, 1), (100881804432930679, 0, -1)]),
  (109, 1902304063211861879, [(96378204822337399, 0, 1)]),
  (117, 1974361657249855335, [(100881804449773159, 0, 2), (100881804432996199, 0, -1),
    (100881804181337959, 0, 1), (100881735730296679, 0, -1), (100880704938145639, 0, 1),
    (100600329473062759, 0, 1)]),
  (127, 1253786816397928295, [(100865311791081319, 0, 1)]),
  (132, 1325843310925281126, [(100881804466550630, 0, 1), (100881804466550630, 1, -1),
    (100881804466485094, 0, -1), (100881804465502054, 0, 1), (100881804449773414, 0, -1)]),
  (133, 1902304063228704614, [(96378204839180134, 0, 1)]),
  (144, 2046419251555170151, [(172939398755088231, 0, 2), (172939398755088231, 1, -2),
    (172939398755088215, 0, 2), (172939398755022695, 0, -1), (172939398754039655, 0, 1),
    (172939398738311015, 0, -2), (172939398486652775, 0, 1), (172938299243460455, 0, -1),
    (172921806569043815, 0, 1)]),
  (151, 1542016161757488999, [(172939467222902615, 0, 2)]),
  (155, 2118476845342488422, [(172939398504478566, 0, 1), (172939398504478566, 1, -1),
    (172939398504413030, 0, -1), (172939398503429990, 0, 1), (172939398487701350, 0, -1)]),
  (162, 1614073687060150135, [(244996992525563767, 0, 1), (244996992525563767, 1, -1),
    (244996992525498231, 0, -1), (244996992524515191, 0, 1), (244996992508786551, 0, -1)]),
  (190, 2190535534597076838, [(28543830668572518, 0, 1), (24321706017912678, 0, 1)]),
  (219, 2262591002626193254, [(100880773674399334, 0, 2), (100880773657622374, 0, -1),
    (100880773405964134, 0, 1), (100880704954922854, 0, -1), (100879674162771814, 0, 1),
    (100599298697688934, 0, 2)]),
  (250, 1902304131679745894, [(96378273290221414, 0, 1)]),
  (342, 2334649760850867815, [(28824343823218279, 0, 1), (28824343823218279, 1, -1),
    (28824343806441063, 0, -1), (28824343554782823, 0, 1), (28824339528250983, 0, -1),
    (24320744195847783, 0, 1)]),
  (343, 2406708385680946791, [(28825374615369319, 0, 1), (28825374615369319, 1, -1),
    (28825370320402023, 0, -1), (28825305895892583, 0, 1), (28824275103741543, 0, -1)]),
  (367, 2478765850350810982, [(100882839285233510, 0, 1), (100882839285233510, 1, -1),
    (100882839016798054, 0, -1), (100882834990266214, 0, 1), (100881739773605734, 0, -1)]),
  (371, 2550823440613795703, [(100601360533579639, 0, 1)]),
  (386, 1614072652241467255, [(244995957706880887, 0, 1), (244995957706880887, 1, -1),
    (244995957706815351, 0, -1), (244995957705832311, 0, 1), (244995957690103671, 0, -1)]),
  (417, 1686132449094362726, [(28807786222020198, 0, 1)]),
  (431, 2622881168064210534, [(28825374884849254, 0, 1), (28825374884849254, 1, -1),
    (28825374884848998, 0, 2), (28825374868072038, 0, -1), (28825374616413798, 0, 1),
    (28825370589881958, 0, -1)])]

/-- The change for the label `κ`. -/
def chgOf (s : ℤ) (κ : ℕ) : Chg :=
  (endChg s).getD (κ / 16 ^ 14 - 17) (endC s 17 1 0 0 [(13, 1)])

/-- The check of a row: the label belongs to a further family, and the terms are those of the change
of the family. In the terms the parameter is `t` with `z = -s t`. -/
def rowOk (s : ℤ) (r : ℕ × ℕ × List (ℕ × ℕ × ℤ)) : Bool :=
  let m := chgOf s r.2.1
  decide (r.2.1 / 16 ^ 14 = m.k) && (decide (m.k < 37) && (decide (m.k' < 17) &&
  (decide (m.D = 1) && (decide (digSum 14 (m.num 14 r.2.1) = 1) &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 1 (dgt r.2.1 a) else
    Nat.ble (dgt r.2.1 a) 6) &&
  (decide (m.ls = same11) && decide ((((expn m.fs (m.num 14 r.2.1)).filter fun u =>
    decide (u.2 ≠ 0)).map fun u => (m.base 14 r.2.1 - u.1 / 16, u.1 % 16, u.2)).Perm
      (r.2.2.map fun u => (u.1, u.2.1, (-s) ^ u.2.1 * u.2.2)))))))))

/-- The changes of the loop momenta pass their check, for both signs. -/
theorem endChg_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

/-- The rows of the identities pass their check, for both signs. -/
theorem endRows_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ r ∈ endRows, rowOk s r = true := by
  decide +kernel

/-- The labels on the right side of a row belong to the hosts. -/
theorem endRows_host : ∀ r ∈ endRows, ∀ u ∈ r.2.2, u.1 / 16 ^ 14 < 17 := by
  decide +kernel

/-- The list `same11` contains the numbers below eleven. -/
theorem mem_same11 {a : ℕ} : a ∈ same11.map Prod.fst ↔ a < 11 := by
  simp [same11]

/-- The sum of a list of terms does not change without the terms with the coefficient `0`. -/
theorem sum_filter_ne {l : List (ℕ × ℤ)} (f : ℕ × ℤ → ℂ) (hf : ∀ u, u.2 = 0 → f u = 0) :
    ((l.filter fun u => decide (u.2 ≠ 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : u.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons, hf u h,
        zero_add]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]

/-- The identities for a parameter `t ≥ 0`, with the external square `s t`. -/
theorem rowOk_eq {s : ℤ} (hs : s ∈ [(-1 : ℤ), 1]) {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)}
    (hr : r ∈ endRows) {d t : ℝ} (h0 : 0 < d) (ht : 0 ≤ t)
    (hF : ∀ k < 37, (probS s).Fine d t k) :
    (probS s).packVal 14 d t r.2.1 = (r.2.2.map fun u =>
      (u.2.2 : ℂ) * (((-s : ℤ) * t : ℝ) : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum := by
  have h := endRows_ok s hs r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  set m := chgOf s r.2.1 with hm
  have hmem : m ∈ endChg s := by
    have h9 : r.2.1 / 16 ^ 14 - 17 < (endChg s).length := by
      rw [h1, show (endChg s).length = 20 from rfl]
      omega
    rw [hm, chgOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h9]
    exact List.getElem_mem h9
  have hK : ∀ k < 37, ((probS s).sec k).K = 14 := by
    have : ∀ k < 37, (probAll.sec k).K = 14 := by decide
    exact this
  have hc : (probS s).ChgOk m := Prob.good rfl (endChg_ok s hs m hmem)
  have h10 := Prob.move_pack hc h0 ht (hF _ h2) (hF _ (h3.trans (by norm_num))) (hK _ h2)
    (hK _ (h3.trans (by norm_num))) h1
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = true from Nat.ble_eq_true_of_le h9, Bool.cond_true] at this
      rw [h5]
      exact Nat.le_of_ble_eq_true this)
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = false from Bool.eq_false_iff.2 fun h => h9 (Nat.le_of_ble_eq_true h),
        Bool.cond_false] at this
      exact Nat.le_of_ble_eq_true this) (by omega)
  rw [h4, h5, Nat.cast_one, one_pow, one_mul] at h10
  rw [h10, ← sum_filter_ne _ fun u hu => by rw [hu, Int.cast_zero, zero_mul, zero_mul]]
  have h11 := (h8.map fun u => (u.2.2 : ℂ) * (t : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum_eq
  rw [List.map_map, List.map_map] at h11
  refine h11.trans (congrArg List.sum (List.map_congr_left fun u _ => ?_))
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Every label has a value also in the second notation. -/
theorem fine_neg {d z : ℝ} (k : Fin 37) (h : probAll.Fine d z k) : (probS 1).Fine d (-z) k := by
  unfold Prob.Fine at h ⊢
  rw [sq_probAll] at h
  rw [sq_probS, Int.cast_one, one_mul]
  have h1 := form_probS (-1) 1 z (-z) k
  change ((probS (-1)).sec k |>.form 4 z).Lines _ _ ∧ ((probS (-1)).sec k |>.form 4 z).Valued _ _ _
    at h
  rw [h1] at h
  exact h

/-- **The functions with a numerator as labels of the hosts**, in every dimension. -/
theorem endRows_eq {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {d z : ℝ} (hd : Irr d)
    (h0 : 0 < d) (hz : z ≤ 1) : probAll.packVal 14 d z r.2.1 =
      (r.2.2.map fun u => (u.2.2 : ℂ) * (z : ℂ) ^ u.2.1 * prob.packVal 14 d z u.1).sum := by
  have hF (k : ℕ) (hk : k < 37) : probAll.Fine d z k := by
    rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz ⟨k, hk⟩
    · exact fineAll_one hd ⟨k, hk⟩
  have h1 (u) (hu : u ∈ r.2.2) : prob.packVal 14 d z u.1 = probAll.packVal 14 d z u.1 :=
    (val_host ⟨_, endRows_host r hr u hu⟩ d z u.1 rfl).symm
  rw [List.map_congr_left fun u hu => by rw [h1 u hu]]
  rcases le_or_gt 0 z with h | h
  · have h2 := rowOk_eq (s := -1) (by simp) hr h0 h hF
    simp only [neg_neg, Int.cast_one, one_mul] at h2
    exact h2
  · have h2 := rowOk_eq (s := 1) (by simp) hr h0 (neg_nonneg.2 h.le) fun k hk =>
      fine_neg ⟨k, hk⟩ (hF k hk)
    have h3 : r.2.1 / 16 ^ 14 < 37 := by
      have h := endRows_ok 1 (by simp) r hr
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact h.2.1
    rw [val_neg d z ⟨_, h3⟩ _ rfl, h2]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [val_neg d z ⟨_, (endRows_host r hr u hu).trans (by norm_num)⟩ _ rfl]
    push_cast
    simp

end QED.FourLoop.GroupV
