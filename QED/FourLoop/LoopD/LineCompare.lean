/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineTerms

/-!
# Group IV(d): the comparison of the program with the table

* `convert_adds`: the squares of the vectors are replaced by the lines, without change of the value;
* `names_spec`: the names of the inner indices do not matter;
* `allPairs_adds`, `convertAll_adds`, `subTable_adds`: the values that the parts of the program add;
* `class_eq`: **if the program accepts a class, the pairings and the table have the same sum for
  this class**.
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Mom siteLetter)

namespace QED.FourLoop.LoopD.LineRun

section Convert

variable {V R : Type*} [CommRing R] {d : R} {B : V → V → R} {u : ℕ → V} {L : List (Factor V)}

/-! ### The squares of the vectors -/

/-- One step, written with conditions. -/
theorem convertStep_eq (x₀ x₁ x₂ x₃ y₀ y₁ y₂ : ℕ) (A : List ℕ)
    (g : ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool) (k p m : ℕ) (t : Tree) (f : Tree → Bool) :
    convertStep x₀ x₁ x₂ x₃ y₀ y₁ y₂ A g k p m t f = if k / x₀ % 32 = 0 then if k / x₁ % 32 = 0 then
      if k / x₂ % 32 = 0 then if k / x₃ % 32 = 0 then addKey A k p m t f
        else g (k - x₃) m p t f
        else g (k - x₂ + y₂) p m t fun t => g (k - x₂) m p t f
        else g (k - x₁ + y₁) p m t fun t => g (k - x₁) m p t f
        else g (k - x₀ + y₀) p m t fun t => g (k - x₀) m p t f := by
  have h (a : ℕ) (x y : Bool) :
      Bool.rec (motive := fun _ => Bool) y x (Nat.beq a 0) = if a = 0 then x else y := by
    rw [beq_iff]
    by_cases e : a = 0 <;> simp [e]
  have hd (a b : ℕ) : Nat.div a b = a / b := rfl
  have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
  rw [convertStep]
  simp only [now_eq, h, hd, hm, Nat.add_eq, Nat.sub_eq]

/-- The program with the steps for one more digit. -/
theorem convert_succ (n : ℕ) (A : List ℕ) (k p m : ℕ) (t : Tree) (f : Tree → Bool) :
    convert (n + 1) A k p m t f = convertStep (32 ^ 3) (32 ^ 8) (32 ^ 13) (32 ^ 18)
      (32 ^ 0) (32 ^ 1) (32 ^ 2) A (convert n A) k p m t f := by
  simp only [← Nat.pow_eq]
  rfl

theorem mono_step {i j a k : ℕ} (hi : i = 3 + (4 * a + a)) (ha : a < 4) (hj : j < 20)
    (hk : digitSum 20 k ≤ 30) (h : k / 32 ^ i % 32 ≠ 0) :
    mono d B u k = B (u a) (u a) * mono d B u (k - 32 ^ i) ∧ digitSum 20 (k - 32 ^ i) ≤ 30 ∧
      mono d B u (k - 32 ^ i + 32 ^ j) = factorVal d B u j * mono d B u (k - 32 ^ i) ∧
      digitSum 20 (k - 32 ^ i + 32 ^ j) ≤ 30 := by
  obtain ⟨k', h1, h2, h3⟩ := mono_sub (n := 20) (i := i) (by omega) (factorVal d B u) k h
  have h4 : k - 32 ^ i = k' := by omega
  obtain ⟨h5, h6⟩ := mono_add (n := 20) hj (factorVal d B u) k' (by omega)
  rw [h4]
  refine ⟨h2.trans ?_, by omega, h5, by omega⟩
  rw [factorVal, ite_eq_right (by omega), ite_eq_left (by omega),
    show (i - 3) / 4 = a by omega, show (i - 3) % 4 = a by omega]

theorem convert_adds (hp : B (u 3) (u 3) = -1) {A : List ℕ} (hA : Four A) (n k p m : ℕ)
    (hk : digitSum 20 k ≤ 30) :
    Adds d B u L (convert n A k p m) (((p : R) - m) * keyVal d B u L k A) := by
  induction n generalizing k p m with
  | zero => exact fun t f h => absurd h Bool.false_ne_true
  | succ n ih =>
    intro t f h
    rw [convert_succ, convertStep_eq] at h
    split_ifs at h with h1 h2 h3 h4
    · exact addKey_adds hA k p m t f h
    · obtain ⟨e1, e2, -, -⟩ := mono_step (d := d) (B := B) (u := u) (i := 18) (j := 0) (a := 3)
        rfl (by omega) (by omega) hk h4
      refine (ih _ m p e2).congr ?_ t f h
      rw [keyVal, keyVal, e1, hp]; ring
    · obtain ⟨e1, e2, e3, e4⟩ := mono_step (d := d) (B := B) (u := u) (i := 13) (j := 2) (a := 2)
        rfl (by omega) (by omega) hk h3
      refine ((ih _ p m e4).seq (ih _ m p e2)).congr ?_ t f h
      rw [keyVal, keyVal, keyVal, e1, e3, factorVal, ite_eq_left (by omega)]; ring
    · obtain ⟨e1, e2, e3, e4⟩ := mono_step (d := d) (B := B) (u := u) (i := 8) (j := 1) (a := 1)
        rfl (by omega) (by omega) hk h2
      refine ((ih _ p m e4).seq (ih _ m p e2)).congr ?_ t f h
      rw [keyVal, keyVal, keyVal, e1, e3, factorVal, ite_eq_left (by omega)]; ring
    · obtain ⟨e1, e2, e3, e4⟩ := mono_step (d := d) (B := B) (u := u) (i := 3) (j := 0) (a := 0)
        rfl (by omega) (by omega) hk h1
      refine ((ih _ p m e4).seq (ih _ m p e2)).congr ?_ t f h
      rw [keyVal, keyVal, keyVal, e1, e3, factorVal, ite_eq_left (by omega)]; ring

/-! ### The names of the indices -/

theorem lt_of_photon (hL : Closed4 L) {q : ℕ} (hq : Factor.site (.idx q) ∈ L) : q < 4 := by
  by_contra h
  have h1 := hL q
  rw [ite_eq_right h] at h1
  have h2 := List.countP_eq_zero.1 h1 _ hq
  simp at h2

/-- An index gets a new name. -/
theorem word_rename (hL : Closed4 L) {A : List ℕ} (hA : Four A) {q z : ℕ} (hq : 4 ≤ q) (hz : 4 ≤ z)
    (hz' : z ∉ A) : word d B u L (A.map (putN q z)) = word d B u L A := by
  rw [word, word, ← wordTrace_rename d 1 B (Equiv.swap (q - 4) (z - 4)).injective (L.map _),
    List.map_map]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  rcases x with (v | r) | v
  · rfl
  · have h1 := lt_of_photon hL hx
    have h2 : r < A.length := by rw [hA.1]; exact h1
    have h3 : A[r] ≠ z := fun e => hz' (e ▸ List.getElem_mem h2)
    simp only [Function.comp_apply, Factor.sub, Letter.sub, place, h2, List.length_map, dite_true,
      List.getElem_map]
    refine congrArg _ ?_
    rw [putN]
    by_cases h4 : A[r] = q
    · rw [ite_eq_left h4, h4, dec, dec, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [rename, Equiv.swap_apply_right]
    · rw [ite_eq_right h4, dec]
      split_ifs with h5
      · rfl
      · simp only [rename]
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rfl

theorem firstIndex_ge (A : List ℕ) : 4 ≤ firstIndex A := by
  induction A with
  | nil => exact (by decide : 4 ≤ 12)
  | cons y A ih =>
    change 4 ≤ Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) y (firstIndex A)
      (Nat.beq y 12)) (firstIndex A) (Nat.ble y 3)
    rw [ble_iff, beq_iff]
    by_cases h1 : y ≤ 3
    · rw [decide_eq_true h1]; exact ih
    · rw [decide_eq_false h1]
      by_cases h2 : y = 12
      · rw [decide_eq_true h2]; exact ih
      · rw [decide_eq_false h2]; exact (by omega : 4 ≤ y)

/-- A condition of the program that holds. -/
theorem and_of_sel {c b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b c = true) :
    c = true ∧ b = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem occ_eq (q : ℕ) (w : List ℕ) : occ q w = w.count q := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    change Bool.rec (motive := fun _ => ℕ) (occ q w) (Nat.succ (occ q w)) (Nat.beq y q) = _
    rw [beq_iff, ih, List.count_cons]
    by_cases h : y = q <;> simp [h]

theorem not_mem_of_occ {q : ℕ} {A : List ℕ} (h : Nat.beq (occ q A) 0 = true) : q ∉ A := by
  rw [Nat.beq_eq, occ_eq] at h
  exact List.count_eq_zero.1 h

/-- **The names of the inner indices do not matter.** -/
theorem names_spec (hL : Closed4 L) {A : List ℕ} (hA : Four A) {f : List ℕ → Bool}
    (h : namesThen A f = true) :
    ∃ A', Four A' ∧ word d B u L A' = word d B u L A ∧ f A' = true := by
  obtain ⟨h1, h2⟩ := and_of_sel h
  rw [now_eq, putThen_eq] at h2
  obtain ⟨h3, h4⟩ := and_of_sel h2
  have hA' := hA.put (firstIndex A) (z := 12) (by omega)
  have e1 := word_rename (d := d) (B := B) (u := u) hL hA (firstIndex_ge A) (z := 12) (by omega)
    (not_mem_of_occ h1)
  rw [now_eq, putThen_eq] at h4
  set A' := A.map (putN (firstIndex A) 12)
  rcases h5 : Nat.beq (firstIndex A') 12 with _ | _
  · rw [h5] at h4
    exact ⟨_, hA'.put _ (by omega), (word_rename hL hA' (firstIndex_ge A') (by omega)
      (not_mem_of_occ h3)).trans e1, h4⟩
  · rw [h5] at h4
    exact ⟨A', hA', e1, h4⟩

/-! ### All terms -/

theorem copy_eq (l : List ℕ) (f : List ℕ → Bool) : putThen 16 16 l f = f l := by
  rw [putThen_eq]
  refine congrArg f ((List.map_congr_left fun y _ => ?_).trans l.map_id)
  rw [putN]; split_ifs with h
  · exact h.symm
  · rfl

seal convert digitSum in
theorem convertWord_adds (hp : B (u 3) (u 3) = -1) (hL : Closed4 L) {A : List ℕ} (hA : Four A)
    (n p m : ℕ) : Adds d B u L (convertWord A n p m) (((p : R) - m) * keyVal d B u L n A) := by
  intro t f h
  obtain ⟨h1, h2⟩ := and_of_sel h
  rw [copy_eq] at h2
  obtain ⟨A', h3, h4, h5⟩ := names_spec (d := d) (B := B) (u := u) hL hA h2
  refine (convert_adds hp h3 32 _ p m (Nat.le_of_ble_eq_true h1)).congr ?_ t f h5
  rw [keyVal, keyVal, h4]

theorem convertKey_eq (N k p m : ℕ) (t : Tree) (f : Tree → Bool) :
    convertKey N k p m t f = convertWord (fourDigits (k % N)) (k / N) p m t f := by
  have hd (a b : ℕ) : Nat.div a b = a / b := rfl
  have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
  rw [convertKey, now_eq, now_eq, hd, hm]

theorem convertKey_adds (hp : B (u 3) (u 3) = -1) (hL : Closed4 L) (N k p m : ℕ) :
    Adds d B u L (convertKey N k p m)
      (((p : R) - m) * keyVal d B u L (k / N) (fourDigits (k % N))) := fun t f h => by
  rw [convertKey_eq] at h
  exact convertWord_adds hp hL (fourDigits_four _) _ p m t f h

theorem convertAll_node (l r : Tree) (k p m : ℕ) (t : Tree) (f : Tree → Bool) :
    convertAll (.node l k p m r) t f = convertAll l t fun t =>
      convertKey 65536 (unmix k) p m t fun t => convertAll r t f := by
  simp only [convertAll]

/-- The converted terms of a tree have the value of the tree. -/
theorem convertAll_adds (hp : B (u 3) (u 3) = -1) (hL : Closed4 L) (s : Tree) :
    Adds d B u L (convertAll s) (s.val (treeVal d B u L)) := by
  induction s with
  | leaf => exact Adds.id
  | node l k p m r hl hr =>
    intro t f h
    rw [convertAll_node] at h
    have key := convertKey_adds (d := d) (B := B) (u := u) hp hL 65536 (unmix k) p m
    obtain ⟨t', h1, h2⟩ := (hl.seq (key.seq hr)) t f h
    refine ⟨t', h1, h2.trans ?_⟩
    rw [Tree.val, treeVal]; ring

/-- The words of a list, in the class `cl`. -/
theorem allPairs_adds (hB : ∀ v w, B v w = B w v) (cl : ℕ) (T : List LineTerm)
    (hT : ∀ t ∈ T, t.2.2.length ≤ 12 ∧ (∀ c ∈ t.2.2, c < 16) ∧ digitSum 20 t.2.1 ≤ 24) :
    Adds d B u L (allPairs cl T) (T.map fun t => (t.1 : R) * mono d B u t.2.1 *
      sumS d B u (onClass cl fun A => 4 * word d B u L A) 6 t.2.2 [4, 5, 6, 7]).sum := by
  induction T with
  | nil => exact Adds.id
  | cons a T ih =>
    obtain ⟨h1, h2, h3⟩ := hT a (by simp)
    have hA : Four [4, 5, 6, 7] := ⟨rfl, by decide⟩
    have h4 := pairsIn_adds (d := d) (u := u) (L := L) hB cl 6 a.2.2 [4, 5, 6, 7] a.2.1
      a.1.toNat (-a.1).toNat h1 ⟨h2, hA, by omega⟩
    have h5 : ((a.1.toNat : ℕ) : R) - ((-a.1).toNat : ℕ) = a.1 := by
      have := congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg a.1)
      push_cast at this
      exact this
    intro t f h
    refine ((h4.seq (ih fun t ht => hT t (List.mem_cons_of_mem _ ht))).congr ?_) t f ?_
    · rw [h5, List.map_cons, List.sum_cons]
    · have h6 : putThen 16 16 a.2.2 (fun l => pairsIn cl 6 l [4, 5, 6, 7] a.2.1
          (Int.toNat (4 * a.1)) (Int.toNat (4 * -a.1)) t fun t => allPairs cl T t f) = true := h
      rwa [copy_eq, show Int.toNat (4 * a.1) = 4 * a.1.toNat by omega,
        show Int.toNat (4 * -a.1) = 4 * (-a.1).toNat by omega] at h6

end Convert

/-! ### The table -/

section Table

variable {R : Type*} [CommRing R] {d : R} {B : Mom → Mom → R} {L : List (Factor Mom)}

theorem symbol_eq (i : ℕ) (hi : i < 9) :
    symbol B i = factorVal d B vec (symbolIndex i) ∧ symbolIndex i < 20 := by
  interval_cases i <;> exact ⟨rfl, by decide⟩

theorem tableCode_val (m n : ℕ) (hm : m ≤ 8) (h : ∀ i ∈ digits m n, i < 9) :
    mono d B vec (tableCode m n) = ((digits m n).map (symbol B)).prod ∧
      digitSum 20 (tableCode m n) ≤ m := by
  induction m generalizing n with
  | zero =>
    obtain ⟨h1, h2⟩ := mono_zero 20 (factorVal d B vec)
    exact ⟨h1, h2.le⟩
  | succ m ih =>
    rw [tableCode, digits] at *
    split_ifs at * with h0
    · obtain ⟨h1, h2⟩ := mono_zero 20 (factorVal d B vec)
      exact ⟨h1, h2.le.trans (by omega)⟩
    · obtain ⟨h1, h2⟩ := ih (n / 16) (by omega) fun i hi => h i (List.mem_cons_of_mem _ hi)
      obtain ⟨h3, h4⟩ := symbol_eq (d := d) (B := B) _ (h _ List.mem_cons_self)
      obtain ⟨h5, h6⟩ := mono_add h4 (factorVal d B vec) (tableCode m (n / 16)) (by omega)
      exact ⟨by rw [List.map_cons, List.prod_cons, h3, ← h1]; exact h5, by omega⟩

theorem subKey_adds {A : List ℕ} (hA : Four A) (k : ℕ) (c : ℤ) :
    Adds d B vec L (subKey A k c) (-(c * keyVal d B vec L k A)) := fun t f h => by
  rw [subKey, now_eq, now_eq] at h
  refine (addKey_adds (d := d) (B := B) (u := vec) (L := L) hA k (-c).toNat c.toNat).congr ?_ t f h
  have := congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg c)
  push_cast at this
  rw [← this]; ring

theorem subRow_adds {A : List ℕ} (hA : Four A) (D k : ℕ) (x y z : ℤ) :
    Adds d B vec L (subRow D A k x y z) (-(x * keyVal d B vec L k A +
      y * keyVal d B vec L (k + D) A + z * keyVal d B vec L (k + D + D) A)) := fun t f h => by
  rw [subRow, now_eq, Nat.add_eq, Nat.add_eq] at h
  obtain ⟨t', h1, h2⟩ := ((subKey_adds (d := d) (B := B) (L := L) hA k x).seq
    ((subKey_adds hA (k + D) y).seq (subKey_adds hA (k + D + D) z))) t f h
  exact ⟨t', h1, h2.trans (by ring)⟩

theorem subWord_cons (A : List ℕ) (c : ℕ × ℤ × ℤ × ℤ) (s : List (ℕ × ℤ × ℤ × ℤ)) (t : Tree)
    (f : Tree → Bool) : subWord A (c :: s) t f =
      subRow (Nat.pow 32 19) A (tableCode 8 c.1) c.2.1 c.2.2.1 c.2.2.2 t
        fun t => subWord A s t f := by
  simp only [subWord]

/-- **The rows of one word are subtracted.** -/
theorem subWord_adds {A : List ℕ} (hA : Four A) (s : List (ℕ × ℤ × ℤ × ℤ))
    (hs : ∀ t ∈ s, ∀ i ∈ digits 8 t.1, i < 9) :
    Adds d B vec L (subWord A s) (-(lineCoef d B s * word d B vec L A)) := by
  induction s with
  | nil => exact Adds.id.congr (by simp [lineCoef])
  | cons c s ih =>
    have ih := ih fun t ht => hs t (List.mem_cons_of_mem _ ht)
    obtain ⟨e1, e2⟩ := tableCode_val (d := d) (B := B) 8 c.1 le_rfl (hs c List.mem_cons_self)
    obtain ⟨e3, e4⟩ := mono_dim (d := d) (B := B) (u := vec) (k := tableCode 8 c.1) (by omega)
    have e5 := (mono_dim (d := d) (B := B) (u := vec) (k := tableCode 8 c.1 + 32 ^ 19)
      (by omega)).1
    intro t f h
    rw [subWord_cons, Nat.pow_eq] at h
    obtain ⟨t', h1, h2⟩ := ((subRow_adds hA (32 ^ 19) (tableCode 8 c.1) c.2.1 c.2.2.1
      c.2.2.2).seq ih) t f h
    refine ⟨t', h1, h2.trans ?_⟩
    rw [keyVal, keyVal, keyVal, e5, e3, e1]
    simp only [lineCoef, List.map_cons, List.sum_cons]
    ring

/-- The conditions on the table. -/
def TableOk (T : List LineWord) : Prop := ∀ w ∈ T, w.1.length = 4 ∧
  (∀ c ∈ w.1, c ∈ [1, 3, 5, 7, 8, 9]) ∧ ∀ t ∈ w.2, ∀ i ∈ digits 8 t.1, i < 9

theorem four_letters {w : List ℕ} (h1 : w.length = 4) (h2 : ∀ c ∈ w, c ∈ [1, 3, 5, 7, 8, 9]) :
    Four (w.map letterCode) := by
  refine ⟨by rw [List.length_map, h1], fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
  have := h2 y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The trace of a word of the table. -/
theorem word_table (hL : Closed4 L) {w : List ℕ} (h1 : w.length = 4)
    (h2 : ∀ c ∈ w, c ∈ [1, 3, 5, 7, 8, 9]) : word d B vec L (w.map letterCode) =
      wordTrace d B 1 (L.map (Factor.sub (siteLetter lineVec w))) := by
  rw [word]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  rcases x with (v | r) | v
  · rfl
  · have h3 : r < w.length := by rw [h1]; exact lt_of_photon hL hx
    simp only [Factor.sub, Letter.sub, place, h3, List.length_map, dite_true, List.getElem_map,
      siteLetter, List.getElem?_eq_getElem]
    have := h2 _ (List.getElem_mem h3)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e | e | e | e <;> rw [e] <;> rfl
  · rfl

theorem subTable_cons (cl : ℕ) (a : LineWord) (T : List LineWord) (t : Tree) (f : Tree → Bool) :
    subTable cl (a :: T) t f = putThen 16 16 (a.1.map letterCode) fun A =>
      Bool.rec (motive := fun _ => Bool) (subTable cl T t f)
        (subWord A a.2 t fun t => subTable cl T t f) (Nat.beq (cls A) cl) := by
  simp only [subTable]

/-- **The table is subtracted.** -/
theorem subTable_adds (hL : Closed4 L) (cl : ℕ) (T : List LineWord) (hT : TableOk T) :
    Adds d B vec L (subTable cl T) (-(T.map fun w => if cls (w.1.map letterCode) = cl then
      lineCoef d B w.2 * wordTrace d B 1 (L.map (Factor.sub (siteLetter lineVec w.1)))
        else 0).sum) := by
  induction T with
  | nil => exact Adds.id.congr (by simp)
  | cons a T ih =>
    have ih := ih fun w hw => hT w (List.mem_cons_of_mem _ hw)
    obtain ⟨h1, h2, h3⟩ := hT a (by simp)
    have hA := four_letters h1 h2
    have hw := word_table (d := d) (B := B) hL h1 h2
    set A := a.1.map letterCode
    intro t f h
    rw [subTable_cons, copy_eq, beq_iff] at h
    rw [List.map_cons, List.sum_cons]
    by_cases e : cls A = cl
    · rw [decide_eq_true e] at h
      refine (((subWord_adds hA a.2 h3).seq ih).congr ?_) t f h
      rw [ite_eq_left e, hw]; ring
    · rw [decide_eq_false e] at h
      refine (ih.congr ?_) t f h
      rw [ite_eq_right e, zero_add]

/-- **A class that the program accepts**: the pairings and the table have the same sum. -/
theorem class_eq (hB : ∀ v w, B v w = B w v) (hp : B LoopC.ext LoopC.ext = -1) (hL : Closed4 L)
    {cl : ℕ} {T : List LineTerm} {W : List LineWord}
    (hT : ∀ t ∈ T, t.2.2.length ≤ 12 ∧ (∀ c ∈ t.2.2, c < 16) ∧ digitSum 20 t.2.1 ≤ 24)
    (hW : TableOk W) (h : lineCheck cl T W = true) :
    (T.map fun t => (t.1 : R) * mono d B vec t.2.1 *
      sumS d B vec (onClass cl fun A => 4 * word d B vec L A) 6 t.2.2 [4, 5, 6, 7]).sum =
    (W.map fun w => if cls (w.1.map letterCode) = cl then lineCoef d B w.2 *
      wordTrace d B 1 (L.map (Factor.sub (siteLetter lineVec w.1))) else 0).sum := by
  obtain ⟨s, h1, h2⟩ := allPairs_adds (d := d) (u := vec) (L := L) hB cl T hT _ _ h
  obtain ⟨t, h3, h4⟩ := subTable_adds (d := d) (B := B) hL cl W hW _ _ h1
  obtain ⟨r, h5, h6⟩ := convertAll_adds (d := d) (u := vec) hp hL s _ _ h3
  have h7 := Tree.val_eq_zero (treeVal d B vec L) h5
  rw [h6, h4, h2, Tree.val] at h7
  linear_combination h7

end Table

end QED.FourLoop.LoopD.LineRun

end
