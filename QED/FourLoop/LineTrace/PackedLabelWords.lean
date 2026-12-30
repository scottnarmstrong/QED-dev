/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelParts

/-! # From the two registers of a word to its labels

* `okGram`, `okLines`, `okTransfer`: the tests of the scalar products, of the labels of the lines,
  and of the transfer;
* `okLab`: the test of the notes of all parts;
* `labels_value`: **the bracket in `packed_reading` is the value of the last register as a sum of
  labels**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf linOf_append dataAt dataOf transferDot sideSign lineAt
    Point pairL linOf_pairL)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Mv LP Blk)
open PackedTest.Lab
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### Sums that are zero -/

section Lists
variable {K : Type*} [CommRing K]
theorem sum_fibers (f : ℕ → K) (L : List (ℕ × ℤ)) {S : Finset ℕ} (h : ∀ x ∈ L, x.1 ∈ S) :
    (L.map fun x => (x.2 : K) * f x.1).sum = ∑ l ∈ S,
        (((L.filter fun y => y.1 = l).map Prod.snd).sum : ℤ) * f l := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 (l : ℕ) : ((((x :: L).filter fun y => y.1 = l).map Prod.snd).sum : ℤ) * f l =
        (if x.1 = l then (x.2 : K) * f x.1 else 0) +
            (((L.filter fun y => y.1 = l).map Prod.snd).sum : ℤ) * f l := by
      by_cases h2 : x.1 = l
      · subst h2
        rw [ite_eq_left rfl, List.filter_cons_of_pos (p := fun y : ℕ × ℤ => decide (y.1 = x.1))
            (decide_eq_true rfl), List.map_cons,
          List.sum_cons, Int.cast_add, add_mul]
      · rw [ite_eq_right h2, List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h2),
            zero_add]
    rw [List.map_cons, List.sum_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
        sum_congr rfl fun l _ => h1 l,
      sum_add_distrib, sum_ite_eq, ite_eq_left (h x List.mem_cons_self)]
theorem zeroL_spec {L : List (ℕ × ℤ)} (h : zeroL L = true) (f : ℕ → K) : (L.map fun x => (x.2 : K) *
    f x.1).sum = 0 := by
  rw [sum_fibers f L (S := (L.map Prod.fst).toFinset) fun x hx => List.mem_toFinset.mpr
      (List.mem_map_of_mem hx)]
  refine sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  rw [of_decide_eq_true (List.all_eq_true.mp h x hx), Int.cast_zero, zero_mul]
end Lists

/-! ### The tests against the line -/

/-- The label of each line is its denominator: the square of the line plus 1 is twice the variable.
-/
def okLines (P : Par) (num : List (ℕ × ℤ) → ℕ) (v : List Point) : Bool :=
    (List.range (v.length - 1)).all fun g =>
  zeroL ((0, 1) :: (num (lineAt v g) + 1, -2) :: pairL P.G (lineAt v g) (lineAt v g))
/-- The component `q` of the transfer: the labels of the lines with their signs. -/
def lineW (num : List (ℕ × ℤ) → ℕ) (v : List Point) (q : ℕ) (l : List ℕ) : List (ℕ × ℤ) :=
  l.flatMap fun g => ((lineAt v g).filter fun e => e.1 = q).map fun e =>
      (num (lineAt v g), sideSign v g * e.2)
/-- `W` is the transfer of the line, with the opposite sign. -/
def okTransfer (P : Par) (num : List (ℕ × ℤ) → ℕ) (v : List Point) : Bool :=
    (List.range 5).all fun q =>
  zeroL (P.W q ++ lineW num v q (List.range (v.length - 1)))

variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}

theorem tab_out {M : List (List (List (ℕ × ℤ)))} (h : okGram M = true) {i j : ℕ} (hij : 5 ≤ i ∨ 5 ≤
    j) : tab M i j = [] := by
  simp only [okGram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := h
  rw [tab]
  rcases hij with hi | hj
  · rw [List.getD_eq_default _ _ (h1.trans hi)]; rfl
  · refine List.getD_eq_default _ _ (le_trans ?_ hj)
    by_cases hi : i < M.length
    · rw [List.getD_eq_getElem _ _ hi]; exact h2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
/-- **The conditions on the numbers from the table.** -/
theorem nums_of {M : List (List (List (ℕ × ℤ)))} (h : okGram M = true) (hG : P.G = tab M)
    (h2 : (two : K) = 2) :
    Nums δ two u P := by
  have h' := h
  simp only [okGram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h'
  obtain ⟨⟨_, h3⟩, h4⟩ := h'
  refine ⟨h2, ⟨fun i j => ?_, fun i j hi => ?_⟩, ?_⟩
  · change linOf u (P.G i j) = linOf u (P.G j i)
    rw [hG]
    by_cases hi : i < 5
    · by_cases hj : j < 5
      · rw [h3 i hi j hj]
      · rw [tab_out h (.inr (Nat.le_of_not_lt hj)), tab_out h (.inl (Nat.le_of_not_lt hj))]
    · rw [tab_out h (.inl (Nat.le_of_not_lt hi)), tab_out h (.inr (Nat.le_of_not_lt hi))]
  · change linOf u (P.G i j) = 0
    rw [hG, tab_out h (.inl hi)]; rfl
  · change linOf u (P.G 0 0) = 1
    rw [hG, h4]; simp [linOf]

/-- **The labels of the lines.** -/
theorem lines_spec {num : List (ℕ × ℤ) → ℕ} {v : List Point} (h : okLines P num v = true) (g : ℕ)
    (hg : g + 1 < v.length) :
    ((dataAt δ u P.G).pair (lineAt v g) (lineAt v g) + 1) * (dataAt δ u P.G).inv (num (lineAt v g))
        = 2 := by
  have h1 := zeroL_spec (List.all_eq_true.mp h g (List.mem_range.mpr (by omega))) (unit u)
  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← linOf_eq, linOf_pairL] at h1
  change ((dataOf u P.G).pair _ _ + 1) * ((u (num (lineAt v g) + 1))⁻¹ : Kˣ) = 2
  have h2 : unit u (num (lineAt v g) + 1) = u (num (lineAt v g) + 1) :=
      ite_eq_right (Nat.succ_ne_zero _)
  have h3 : unit u 0 = 1 := ite_eq_left rfl
  rw [h2, h3] at h1
  have h4 := Units.mul_inv (u (num (lineAt v g) + 1))
  push_cast at h1
  linear_combination ((u (num (lineAt v g) + 1))⁻¹ : Kˣ) * h1 + 2 * h4

theorem lineAt_five (v : List Point) (g : ℕ) : ∀ e ∈ lineAt v g, e.1 < 5 := fun e he => by
  rcases List.mem_cons.mp he with rfl | he
  · norm_num
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp (List.mem_filter.mp hi).1
    change i + 1 < 5; omega
theorem dots_split (Δ : Data K) (c : K) (k : ℕ) {l : List (ℕ × ℤ)} (h : ∀ e ∈ l, e.1 < 5) :
    ∑ q ∈ range 5, ((l.filter fun e => e.1 = q).map fun e => (e.2 : K) * c).sum * Δ.gram q k = c *
        Δ.dots l k := by
  induction l with
  | nil => simp [Data.dots]
  | cons e l ih =>
    have h1 (q : ℕ) : (((e :: l).filter fun e => e.1 = q).map fun e => (e.2 : K) * c).sum *
        Δ.gram q k =
        (if e.1 = q then (e.2 : K) * c * Δ.gram e.1 k else 0) +
            ((l.filter fun e => e.1 = q).map fun e => (e.2 : K) * c).sum * Δ.gram q k := by
      by_cases h2 : e.1 = q
      · subst h2
        rw [ite_eq_left rfl, List.filter_cons_of_pos (p := fun y : ℕ × ℤ => decide (y.1 = e.1))
            (decide_eq_true rfl), List.map_cons,
          List.sum_cons, add_mul]
      · rw [ite_eq_right h2, List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h2),
            zero_add]
    rw [sum_congr rfl fun q _ => h1 q, sum_add_distrib, sum_ite_eq,
        ite_eq_left (mem_range.mpr (h e List.mem_cons_self)),
      ih fun e he => h e (List.mem_cons_of_mem _ he), Data.dots, Data.dots, List.map_cons,
          List.sum_cons]
    ring
/-- **The transfer.** -/
theorem transfer_spec {num : List (ℕ × ℤ) → ℕ} {v : List Point} (h : okTransfer P num v = true)
    (k : ℕ) :
    transferDot (dataAt δ u P.G) num v k = -∑ q ∈ range 5, cf u P q * linOf u (P.G q k) := by
  have h1 (q : ℕ) (hq : q ∈ range 5) : cf u P q * linOf u (P.G q k) =
      -(((lineW num v q (List.range (v.length - 1))).map fun x => (x.2 : K) *
          (2 * ((u (x.1 + 1))⁻¹ : Kˣ))).sum *
        (dataAt δ u P.G).gram q k) := by
    have h2 := zeroL_spec (List.all_eq_true.mp h q (List.mem_range.mpr (mem_range.mp hq))) fun l =>
        2 * (((u (l + 1))⁻¹ : Kˣ) : K)
    rw [List.map_append, List.sum_append] at h2
    have h3 : cf u P q = ((P.W q).map fun x => (x.2 : K) * (2 * ((u (x.1 + 1))⁻¹ : Kˣ))).sum :=
      congrArg _ (List.map_congr_left fun x _ => by ring)
    rw [h3, eq_neg_of_add_eq_zero_left h2, neg_mul]; rfl
  rw [sum_congr rfl h1, sum_neg_distrib, neg_neg, transferDot]
  generalize List.range (v.length - 1) = l
  induction l with
  | nil => simp [lineW]
  | cons g l ih =>
    have h4 (q : ℕ) : ((lineW num v q (g :: l)).map fun x => (x.2 : K) *
        (2 * ((u (x.1 + 1))⁻¹ : Kˣ))).sum =
        (((lineAt v g).filter fun e => e.1 = q).map fun e => (e.2 : K) *
            (sideSign v g * (2 * ((u (num (lineAt v g) + 1))⁻¹ : Kˣ)))).sum +
          ((lineW num v q l).map fun x => (x.2 : K) * (2 * ((u (x.1 + 1))⁻¹ : Kˣ))).sum := by
      rw [lineW, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
      congr 2
      refine List.map_congr_left fun e _ => ?_
      rw [Function.comp_apply]; push_cast; ring
    rw [List.map_cons, List.sum_cons, ih, ← dots_split _ _ _ (lineAt_five v g), ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by rw [h4, add_mul]; rfl

/-! ### The numbers of the two registers -/

theorem Phi_at (Δ : Data K) (c : ℕ) (S : St) :
    Phi Δ S c = Lf (ev Δ) (fun k => if k / 2 ^ PackedTest.E = c then mon Δ (k % 2 ^ PackedTest.E)
        else 0) S := by
  induction S using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; rfl
  | add S T hS hT => rw [map_add, map_add, Finsupp.add_apply, hS, hT]
  | single k f =>
    rw [Phi_single, Lf_single, Finsupp.smul_apply, kval, Finsupp.single_apply, smul_eq_mul]
theorem Lf_mul (φ : ℤ[X] →+* K) (α : ℕ → K) (x : K) (S : St) : Lf φ (fun k => α k * x) S =
    Lf φ α S * x := by
  rw [Lf_sum, Lf_sum, Finsupp.sum_mul]
  exact Finsupp.sum_congr fun k _ => (mul_assoc _ _ _).symm
theorem Lf_sums (φ : ℤ[X] →+* K) (α : ℕ → ℕ → K) (n : ℕ) (S : St) :
    Lf φ (fun k => ∑ i ∈ range n, α i k) S = ∑ i ∈ range n, Lf φ (α i) S := by
  induction n with
  | zero => rw [sum_range_zero, ← Lf_zero φ S]; rfl
  | succ n ih => rw [sum_range_succ, ← ih, ← Lf_add]; exact Lf_congr φ fun k _ => sum_range_succ _ _

theorem value_closed {F : List (ℕ × ℕ)} {S : St} (h : Keyed (ok (.start F .one)) S) :
    vl δ two u P (.start F .one) S = Phi (dataAt δ u P.G) S 0 := by
  rw [Phi_at]
  refine Lf_congr _ fun k hk => ?_
  obtain ⟨_, _, h3, h4, _⟩ := h.at k hk
  have h5 : k / 2 ^ PackedTest.E = 0 := by
    have h4 : k / 2 ^ PackedTest.E / 2 ^ 15 = 0 := h4
    rw [← Nat.div_mul_cancel h3, h4, Nat.zero_mul]
  rw [val, tval, mul_one, ite_eq_left h5]
theorem value_open {F : List (ℕ × ℕ)} {S : St} (h : Keyed (ok (.start F (.opn five))) S) :
    vl δ two u P (.start F (.opn five)) S =
      ∑ k ∈ range 5, Phi (dataAt δ u P.G) S ((k + 1) * 2 ^ 15) * ∑ q ∈ range 5, cf u P q *
          linOf u (P.G q k) := by
  rw [sum_congr rfl fun k _ => by rw [Phi_at, ← Lf_mul], ← Lf_sums]
  refine Lf_congr _ fun k hk => ?_
  obtain ⟨_, _, h3, h4, _⟩ := h.at k hk
  have h4 : k / 2 ^ PackedTest.E / 2 ^ 15 < 8 := h4
  rw [val]
  obtain ⟨a, ha⟩ := h3
  rw [ha, Nat.mul_div_cancel_left _ (by positivity)] at h4 ⊢
  have h5 (i : ℕ) : 2 ^ 15 * a = (i + 1) * 2 ^ 15 ↔ a = i + 1 := by
    rw [Nat.mul_comm]; exact Nat.mul_left_inj (by positivity)
  have h6 : ∀ q ∈ range 5, q ∈ five := by decide
  simp only [h5, ite_mul, zero_mul]
  rw [tval]
  split_ifs with ha
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha.1
    rw [sum_congr rfl fun q hq => ite_eq_left (h6 q hq)]
    refine Eq.trans ?_ (sum_eq_single b (fun i _ hi => ite_eq_right fun h => hi (by omega))
        fun hb =>
      absurd (mem_range.mpr (by omega)) hb).symm
    rw [ite_eq_left rfl]; rfl
  · rw [mul_zero, sum_eq_zero fun i hi => ?_]
    exact ite_eq_right fun h => ha (by have := mem_range.mp hi; omega)

/-! ### The whole word -/

theorem gone_zero {T : Table} {x : ℕ × Cl} (h : gone T x = true) : rv δ two u P T x = 0 := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact spent_zero h _
  · have h1 := (Bool.and_eq_true_iff.mp h).2
    rw [rv]
    cases h2 : (T.reg x.1).2.2 with
    | nil => rw [st, vl, map_zero]
    | cons c n y tl => rw [h2] at h1; cases h1
theorem gone_all {T : Table} {B : Book} (h : B.all (gone T) = true) : bval δ two u P T B = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact gone_zero (List.all_eq_true.mp h y hy)
theorem okEnd_spec {T : Table} {e : ℕ} {B : Book} (h : okEnd T e B = true) : bval δ two u P T B =
    rv δ two u P T (e, .fin) := by
  induction B with
  | nil => cases h
  | cons x B ih =>
    rw [bval, List.map_cons, List.sum_cons, ← bval]
    rw [okEnd] at h
    split_ifs at h with hx
    · rw [hx, gone_all h, add_zero]
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [gone_zero h1, ih h2, zero_add]

/-- **The value of a register as a sum of labels**: a record with the key `k` and the polynomial `f`
stands for `f`, at the dimension minus 4, times the labels with the exponents in `k`, divided by the
labels of the lines and by `2 ^ 6`. The labels are the numbers `two * u i`. -/
noncomputable def finVal (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (S : St) : K :=
    vl δ two u P .fin S
theorem finVal_eq (S : St) : finVal δ two u P S = S.sum fun k f => ev (dataAt δ u P.G) f *
    ((∏ i ∈ range 14, ((two * u (i + 1) : Kˣ) : K) ^ (k / 2 ^ pos i % 32)) *
      ((P.ls.map fun l => two * u (l + 1)).prod⁻¹ : Kˣ) * (two⁻¹ : Kˣ) ^ 6) := rfl

/-- **From the two registers of a word to its labels.** The left side is the bracket of
`packed_reading`. -/
theorem labels_value (hn : Nums δ two u P) {num : List (ℕ × ℤ) → ℕ} {v : List Point}
    (hT : okTransfer P num v = true)
    {T : Table} {i j e : ℕ} {a a' : WS} (hY : Stored a (T.reg i).1 (T.reg i).2.1 (T.reg i).2.2)
    (hX : Stored a' (T.reg j).1 (T.reg j).2.1 (T.reg j).2.2) (ho' : a'.1.o = [1]) (ha : a.2 ≤ 13)
        (ha' : a'.2 ≤ 12)
    {FY FX : List (ℕ × ℕ)} {N N' : ℕ} {Q : List ℕ} (cY : PackedTest.clean N (bad FY .one)
        (T.reg i).2.2 = true)
    (cX : PackedTest.clean N' (bad FX (.opn Q)) (T.reg j).2.2 = true) {qs : List LabPart}
        (ht : Tested T (qs.map (·.part)))
    (hl : okLab P T FY FX qs i j e = true) :
    Phi (dataAt δ u P.G) (st (T.reg i).2.2) 0 - ∑ k ∈ range 5, Phi (dataAt δ u P.G)
        (st (T.reg j).2.2) ((k + 1) * 2 ^ (11 + 4 * 1)) *
      transferDot (dataAt δ u P.G) num v k = finVal δ two u P (st (T.reg e).2.2) := by
  rw [okLab, Bool.and_eq_true, Bool.and_eq_true] at hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hl
  split at h3
  · cases h3
  · next B hB =>
    have kY := start_closed hY ha h1 cY
    have kX := start_open hX ho' ha' h2 (N := N') cX
    obtain ⟨_, h4⟩ := parts_value hn hB ht fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hY.1, kY⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨hX.1, kX⟩
    rw [okEnd_spec h3, bval, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_cons, List.sum_nil, add_zero, rv, rv,
      value_closed kY, value_open kX] at h4
    rw [show finVal δ two u P (st (T.reg e).2.2) = _ from h4.symm, sub_eq_add_neg,
        ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [transfer_spec hT, mul_neg, neg_neg]
end QED.FourLoop.LineTrace.PackedSound
