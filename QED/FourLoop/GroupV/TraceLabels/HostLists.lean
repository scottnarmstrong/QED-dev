/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.TargetValues
public import QED.FourLoop.LineTrace.SumValue

/-! # The register of a list of labels with coefficients

A factor of a product comes from its own run as a list `A` of labels with polynomials. `listBlk M A`
is a register with these records: the key of a label is `M` minus its exponent. The kernel builds
the number from the list.

* `list_spec`: **the register stands for the list**, up to the monomial with the exponents `M`. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt polyAt_nil polyAt_cons)
namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

/-- The field `i` of the key of the label `y`: the label has the exponent `digitAt y i - 6`. -/
def fieldOf (M : List ℕ) (y i : ℕ) : ℕ := M.getD i 0 + 6 - y / 16 ^ i % 16
/-- The key of the label `y`. -/
def keyNo (M : List ℕ) (y : ℕ) : ℕ := (List.range 14).foldr (fun i s => fieldOf M y i *
    2 ^ PackedTest.Lab.pos i + s) 0
/-- The value of a polynomial at `2 ^ 31`. -/
def atB : List ℤ → ℤ
  | [] => 0
  | a :: c => a + 2147483648 * atB c
/-- The lane of a label with its polynomial. -/
def laneNo (M : List ℕ) (e : ℕ × List ℤ) : ℕ := keyNo M e.1 * 2 ^ 217 + (atB e.2 % 2 ^ 217).toNat
/-- The lanes one after the other. -/
def listNo (M : List ℕ) : List (ℕ × List ℤ) → ℕ
  | [] => 0
  | e :: A => laneNo M e + listNo M A * 2 ^ 296
/-- **The register of a list.** -/
def listBlk (M : List ℕ) (A : List (ℕ × List ℤ)) : Blk := .cons 0 A.length (listNo M A) .nil
/-- The test: no field is negative or above 15, the degree is at most `D`, the coefficients have at
most `b` bits. -/
def okEntries (M : List ℕ) (b D : ℕ) (A : List (ℕ × List ℤ)) : Bool := A.all fun e =>
  (List.range 14).all (fun i => Nat.ble (e.1 / 16 ^ i % 16) (M.getD i 0 + 6) && Nat.ble
      (fieldOf M e.1 i) 15) &&
    Nat.ble e.2.length (D + 1) && e.2.all fun a => Nat.ble a.natAbs (2 ^ b)

theorem keyNo_eq (M : List ℕ) (y : ℕ) : keyNo M y = keyOf (fieldOf M y) := by
  have h (l : List ℕ) (f : ℕ → ℕ) : l.foldr (fun i s => f i + s) 0 = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
  rw [keyNo, h, keyOf]; rfl

/-- The polynomial with the coefficients `c`. -/
theorem coeff_polX (c : List ℤ) (j : ℕ) : (polX c).coeff j = c.getD j 0 := by
  induction c generalizing j with
  | nil => rw [polX, polyAt_nil, coeff_zero, List.getD_nil]
  | cons a c ih =>
    rw [polX, polyAt_cons, ← polX, ← Polynomial.C_eq_intCast, Int.cast_id, coeff_add, coeff_C]
    cases j with
    | zero => rw [ite_eq_left rfl, coeff_X_mul_zero, add_zero, List.getD_cons_zero]
    | succ j => rw [ite_eq_right (Nat.succ_ne_zero j), coeff_X_mul, zero_add, ih,
          List.getD_cons_succ]
theorem bdd_polX {c : List ℤ} {B D : ℕ} (hD : c.length ≤ D + 1) (hB : ∀ a ∈ c, a.natAbs ≤ B) : Bdd B
    D (polX c) := by
  constructor
  · intro j hj
    rw [coeff_polX, List.getD_eq_default _ _ (by omega)]
  · intro j
    rw [coeff_polX]
    by_cases h : j < c.length
    · rw [List.getD_eq_getElem _ _ h]
      have := hB _ (List.getElem_mem h)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    · rw [List.getD_eq_default _ _ (by omega), abs_zero]; positivity
theorem eval_polX (c : List ℤ) : (polX c).eval (2 ^ 31) = atB c := by
  induction c with
  | nil => rw [polX, polyAt_nil, eval_zero, atB]
  | cons a c ih => rw [polX, polyAt_cons, ← polX, eval_add, eval_mul, eval_X, ih, atB, eval_intCast,
        Int.cast_id]; norm_num
theorem lane_part (c : List ℤ) : (atB c % 2 ^ 217).toNat < 2 ^ PackedTest.V := by
  rw [V217]
  have h1 := Int.emod_lt_of_pos (atB c) (by positivity : (0 : ℤ) < 2 ^ 217)
  have h2 := Int.emod_nonneg (atB c) (by positivity : (2 ^ 217 : ℤ) ≠ 0)
  zify; rw [Int.toNat_of_nonneg h2]; exact h1
theorem dec_lane {c : List ℤ} {B : ℕ} (h : Bdd B 6 (polX c)) (hB : B < 2 ^ 30) : dec PackedTest.bd 7
    (atB c % 2 ^ 217).toNat = polX c := by
  refine Is.dec_eq (n := 6) bd_pos ?_ h (by rw [bd31]; exact hB)
  have h2 := Int.emod_nonneg (atB c) (by positivity : (2 ^ 217 : ℤ) ≠ 0)
  rw [Is, bd31, eval_polX, ← Int.cast_natCast, Int.toNat_of_nonneg h2, ZMod.intCast_eq_intCast_iff]
  exact Int.mod_modEq _ _

section One
variable {M : List ℕ} {b D : ℕ} {e : ℕ × List ℤ}
/-- What the test says about an entry. -/
structure Entry (M : List ℕ) (b D : ℕ) (e : ℕ × List ℤ) : Prop where
  digit : ∀ i < 14, e.1 / 16 ^ i % 16 ≤ M.getD i 0 + 6 ∧ fieldOf M e.1 i ≤ 15
  deg : e.2.length ≤ D + 1
  coef : ∀ a ∈ e.2, a.natAbs ≤ 2 ^ b
theorem entry_of {A : List (ℕ × List ℤ)} (h : okEntries M b D A = true) : ∀ e ∈ A, Entry M b D e :=
    fun e he => by
  have h1 := List.all_eq_true.mp h e he
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  refine ⟨fun i hi => ?_, Nat.le_of_ble_eq_true h1.1.2, fun a ha => Nat.le_of_ble_eq_true
      (List.all_eq_true.mp h1.2 a ha)⟩
  have h2 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1.1.1 i (List.mem_range.mpr hi))
  exact ⟨Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩
/-- The fields as a function with small values everywhere. -/
def fieldS (M : List ℕ) (y i : ℕ) : ℕ := if i < 14 then fieldOf M y i else 0
theorem keyOf_S (M : List ℕ) (y : ℕ) : keyNo M y = keyOf (fieldS M y) := by
  rw [keyNo_eq, keyOf, keyOf]
  exact sum_congr rfl fun i hi => by rw [fieldS, ite_eq_left (mem_range.mp hi)]
theorem Entry.small (h : Entry M b D e) (i : ℕ) : fieldS M e.1 i < 16 := by
  rw [fieldS]; split_ifs with hi
  · exact Nat.lt_succ_of_le (h.digit i hi).2
  · norm_num
theorem lane_eq (e : ℕ × List ℤ) : laneNo M e = keyOf (fieldS M e.1) * 2 ^ PackedTest.V +
    (atB e.2 % 2 ^ 217).toNat := by
  rw [laneNo, keyOf_S, V217]
theorem Entry.lt (h : Entry M b D e) : laneNo M e < 2 ^ PackedTest.w := by
  rw [lane_eq]
  refine mk_lt ?_ (lane_part _)
  have h1 : keyOf (fieldS M e.1) ≤ keyOf fun _ => 15 :=
    sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (h.small j))
  exact h1.trans_lt (by rw [show PackedTest.K = 79 by unfold PackedTest.K; rfl]; decide +kernel)
theorem Entry.bdd (h : Entry M b D e) : Bdd (2 ^ b) D (polX e.2) := bdd_polX h.deg h.coef
theorem Entry.pv (h : Entry M b D e) (hb : b < 30) (hD : D < 7) : PackedSound.pv (laneNo M e) =
    polX e.2 := by
  rw [PackedSound.pv, lane_eq, value_mk (lane_part _)]
  exact dec_lane (h.bdd.mono le_rfl (by omega)) (Nat.pow_lt_pow_right (by norm_num) hb)
theorem Entry.rec1 (h : Entry M b D e) (hb : b < 30) (hD : D < 7) : PackedSound.rec1 0 (laneNo M e)
    = .single (keyOf (fieldS M e.1)) (polX e.2) := by
  rw [PackedSound.rec1, h.pv hb hD, lane_eq, key_mk (lane_part _), add_zero]
theorem Entry.lab {K : Type*} [CommRing K] (h : Entry M b D e) (z : ℕ → Kˣ) :
    ((exps z (keyOf (fieldS M e.1)))⁻¹ : Kˣ) = (∏ i ∈ range 14, z i ^ M.getD i 0)⁻¹ * lab z e.1 :=
        by
  have h0 (f : ℕ → Kˣ) (n : ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
          prod_range_succ]; simp
  rw [exps, QED.FourLoop.LineTrace.lab, h0, ← prod_inv_distrib, ← prod_inv_distrib,
      ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have h1 := (h.digit i hi).1
  rw [(keyOf_fields h.small).1 i hi, fieldS, ite_eq_left hi, fieldOf, digitAt, ← zpow_natCast,
      ← zpow_natCast, ← zpow_neg, ← zpow_neg,
    ← zpow_add]
  congr 1
  push_cast [Nat.cast_sub h1]; ring
end One

theorem listNo_cons (M : List ℕ) (e : ℕ × List ℤ) (A : List (ℕ × List ℤ)) : listNo M (e :: A) =
    laneNo M e + listNo M A * 2 ^ 296 := rfl
theorem listNo_nil (M : List ℕ) : listNo M [] = 0 := rfl
attribute [local irreducible] laneNo listNo keyNo atB
/-- The keys of the records have small exponents. -/
theorem keyed_entries {M : List ℕ} {b D : ℕ} (hb : b < 30) (hD : D < 7) {A : List (ℕ × List ℤ)}
    (h : ∀ e ∈ A, Entry M b D e) :
    Keyed Low (A.map fun e => rec1 0 (laneNo M e)).sum := by
  induction A with
  | nil => exact Submodule.zero_mem _
  | cons e A ih =>
    have h1 := h e List.mem_cons_self
    rw [List.map_cons, List.sum_cons, h1.rec1 hb hD]
    exact Submodule.add_mem _ (Finsupp.single_mem_supported _ _ (low_keyOf h1.small))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
/-- The value of the records. -/
theorem rd_entries {M : List ℕ} {b D : ℕ} (hb : b < 30) (hD : D < 7) {A : List (ℕ × List ℤ)}
    (h : ∀ e ∈ A, Entry M b D e)
    {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ) : rd x z (A.map fun e => rec1 0 (laneNo M e)).sum
        =
      (((∏ i ∈ range 14, z i ^ M.getD i 0)⁻¹ : Kˣ) : K) * listAt z x A := by
  induction A with
  | nil => rw [List.map_nil, List.sum_nil, rd, map_zero, listAt, List.map_nil, List.sum_nil,
        mul_zero]
  | cons e A ih =>
    have h1 := h e List.mem_cons_self
    have h2 (a b : St) : rd x z (a + b) = rd x z a + rd x z b := map_add _ a b
    have h3 : rd x z (rec1 0 (laneNo M e)) = (((∏ i ∈ range 14, z i ^ M.getD i 0)⁻¹ : Kˣ) : K) *
        (polyAt e.2 x * (lab z e.1 : K)) := by
      rw [h1.rec1 hb hD, rd, Lf_single, h1.lab z, polX, QED.FourLoop.LineTrace.map_polyAt,
          coe_eval₂RingHom, eval₂_X, Units.val_mul]
      ring
    rw [List.map_cons, List.sum_cons, h2, h3, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
        listAt, listAt, List.map_cons,
      List.sum_cons, mul_add]

/-- The lane `i` of the register. -/
theorem listNo_lanes {M : List ℕ} {b D : ℕ} {A : List (ℕ × List ℤ)} (h : ∀ e ∈ A, Entry M b D e) :
    listNo M A = pack PackedTest.w A.length fun i => (A.map (laneNo M)).getD i 0 := by
  induction A with
  | nil => simp [listNo_nil, pack]
  | cons e A ih =>
    rw [listNo_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), pack, pack, List.length_cons,
        sum_range_succ', mul_zero, pow_zero, mul_one,
      List.map_cons, List.getD_cons_zero, add_comm, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [List.getD_cons_succ, mul_assoc, ← w296, ← pow_add, Nat.mul_succ]

/-- The lanes of the register. -/
theorem lane_list {M : List ℕ} {b D : ℕ} {A : List (ℕ × List ℤ)} (hE : ∀ e ∈ A, Entry M b D e) :
    listNo M A < 2 ^ (PackedTest.w * A.length) ∧
    ∀ i, lane (listNo M A) i = if i < A.length then (A.map (laneNo M)).getD i 0 else 0 := by
  have hx := listNo_lanes hE
  have hw : ∀ i < A.length, (A.map (laneNo M)).getD i 0 < 2 ^ PackedTest.w := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    exact (hE _ (List.getElem_mem hi)).lt
  exact ⟨by rw [hx]; exact pack_lt _ _ _ hw, fun i => by rw [lane, hx, digit_pack _ _ _ hw]⟩
theorem sum_getD {N : Type*} [AddCommMonoid N] (f : ℕ → N) (l : List ℕ) : ∑ i ∈ range l.length,
    f (l.getD i 0) = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih,
        add_comm]; rfl
theorem st_one (n x : ℕ) : st (.cons 0 n x .nil) = arr 0 x := by rw [st, st, add_zero, zero_mul]
theorem st_list {M : List ℕ} {b D : ℕ} {A : List (ℕ × List ℤ)} (hE : ∀ e ∈ A, Entry M b D e) :
    st (listBlk M A) = (A.map fun e => rec1 0 (laneNo M e)).sum := by
  obtain ⟨hlt, hl⟩ := lane_list hE
  have h1 : (A.map fun e => rec1 0 (laneNo M e)) = (A.map (laneNo M)).map (rec1 0) := by
    rw [List.map_map]
    rfl
  rw [listBlk, st_one, arr, laneSum_eq (rec1_zero 0) hlt, h1, ← sum_getD, List.length_map]
  exact sum_congr rfl fun i hi => by rw [hl, ite_eq_left (mem_range.mp hi)]
theorem ok_one {N B D n x : ℕ} (h : Ok N B D 0 n x) : StOk N B D (.cons 0 n x .nil) := ⟨h, trivial⟩
theorem stOk_list {M : List ℕ} {b D : ℕ} (hb : b < 30) (hD : D < 7) {A : List (ℕ × List ℤ)}
    (hE : ∀ e ∈ A, Entry M b D e) :
    StOk A.length (2 ^ b) D (listBlk M A) := by
  obtain ⟨hlt, hl⟩ := lane_list hE
  refine ok_one {
    lt := hlt
    head := fun i => by rw [zero_mul, Nat.and_zero]
    inN := hlt
    dig := fun i => ?_ }
  rw [hl]
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    have h3 := hE _ (List.getElem_mem hi)
    rw [h3.pv hb hD]; exact h3.bdd
  · rw [pv_zero]; exact bdd_zero _ _

/-- **The register of a list stands for the list.** -/
theorem list_spec {M : List ℕ} {b D : ℕ} (hb : b < 30) (hD : D < 7) {A : List (ℕ × List ℤ)}
    (h : okEntries M b D A = true) :
    (∃ N, StOk N (2 ^ b) D (listBlk M A)) ∧ Keyed Low (st (listBlk M A)) ∧
        ∀ {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ),
      rd x z (st (listBlk M A)) = (((∏ i ∈ range 14, z i ^ M.getD i 0)⁻¹ : Kˣ) : K) *
          listAt z x A := by
  have hE := entry_of h
  rw [st_list hE]
  exact ⟨⟨_, stOk_list hb hD hE⟩, keyed_entries hb hD hE, fun x z => rd_entries hb hD hE x z⟩
end QED.FourLoop.LineTrace.PackedSound
