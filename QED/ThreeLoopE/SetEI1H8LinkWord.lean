/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8LinkDef

/-!
# Soundness: values of single words

A row of `WTab` that passes `uRow` or `gRow` is `24` times the value of its word. `wval` is the
value of a word by its number.
-/

@[expose] public section

open Set QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

variable {Λ U : ℕ → ℝ} {W X : Table}

theorem eqList_eq : ∀ {l m : List ℕ}, eqList l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp [eqList])
  | _ :: _, [], h => absurd h (by simp [eqList])
  | a :: l, b :: m, h => by
    rw [eqList, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqList_eq h.2]

/-! ### Powers of logarithms -/

theorem mwordInf_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (n.factorial : ℝ) * mwordInf (List.replicate n a) = mwordInf [a] ^ n := by
  have hs (n : ℕ) : HPL.shuffle [a] (List.replicate n a) =
      List.replicate (n + 1) (List.replicate (n + 1) a) := by
    induction n with
    | zero => simp [HPL.shuffle, HPL.shuffleAux]
    | succ n ih =>
      rw [HPL.shuffle] at ih ⊢
      rw [List.replicate_succ (n := n), HPL.shuffleAux, ih]
      simp [List.replicate_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mwordInf_mul [a] (List.replicate n a) (by simpa using ha)
      (fun r hr => (List.eq_of_mem_replicate hr) ▸ ha)
    rw [hs, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (n.factorial : ℝ) * (-h)

theorem powLen_spec {w : List ℕ} (h : powLen w ≠ 0) :
    powLen w = w.length ∧ 512 ≤ w.headD 0 ∧ w.headD 0 < 1024 ∧
      w = List.replicate w.length (w.headD 0) := by
  cases w with
  | nil => exact absurd rfl h
  | cons n t =>
    rw [powLen] at h ⊢
    cases hb : Nat.ble 512 n && (Nat.blt n 1024 && t.all (Nat.beq n)) with
    | false => rw [hb] at h; exact absurd rfl h
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Nat.beq_eq] at hb
      refine ⟨rfl, hb.1, hb.2.1, List.eq_replicate_iff.2 ⟨rfl, fun b hb' => ?_⟩⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      exacts [rfl, (hb.2.2 b hb').symm]

theorem splitW_value (hpos : ∀ n, 0 ≤ Λ n) (w : List ℕ) :
    ((splitW w).map fun v => mwordInf (v.map (ext Λ U))).prod =
      ((powLen w).factorial : ℝ) * mwordInf (w.map (ext Λ U)) := by
  rw [splitW]
  cases h : Nat.beq (powLen w) 0 with
  | true => rw [Nat.eq_of_beq_eq_true h]; simp
  | false =>
    obtain ⟨h1, h2, h3, h4⟩ := powLen_spec (Nat.ne_of_beq_eq_false h)
    have e : ext Λ U (w.headD 0 - 512) = ext Λ U (w.headD 0) := by
      rw [ext, ext, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h3]
    have e' : w.map (ext Λ U) = List.replicate w.length (ext Λ U (w.headD 0)) := by
      conv_lhs => rw [h4, List.map_replicate]
    have h5 : 0 ≤ ext Λ U (w.headD 0) := by
      rw [← e, ext, ite_eq_left (by omega)]; exact hpos _
    rw [Bool.cond_false, List.map_replicate, List.prod_replicate, List.map_cons, List.map_nil, e,
      e', h1, mwordInf_pow h5]

/-- Value of a term. -/
noncomputable def tval (L : ℕ → ℝ) (p : ℤ × List (List ℕ)) : ℝ :=
  (p.1 : ℝ) * (p.2.map fun w => mwordInf (w.map L)).prod

theorem norm24_value (hpos : ∀ n, 0 ≤ Λ n) (p : ℤ × List (List ℕ)) :
    tval (ext Λ U) (norm24 p) = 24 * tval (ext Λ U) p := by
  have h1 : ((p.2.flatMap splitW).map fun v => mwordInf (v.map (ext Λ U))).prod =
      ((p.2.map fun w => (powLen w).factorial).prod : ℕ) *
        (p.2.map fun w => mwordInf (w.map (ext Λ U))).prod := by
    induction p.2 with
    | nil => simp
    | cons w l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, splitW_value hpos]
      simp only [List.map_cons, List.prod_cons]; push_cast; ring
  rw [norm24]
  cases h : Nat.beq (24 % (p.2.map fun w => (powLen w).factorial).prod) 0 with
  | false => simp only [Bool.cond_false, tval]; push_cast; ring
  | true =>
    have h2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
    have h3 : ((24 / (p.2.map fun w => (powLen w).factorial).prod : ℕ) : ℝ) *
        ((p.2.map fun w => (powLen w).factorial).prod : ℕ) = 24 := by exact_mod_cast h2
    rw [Bool.cond_true, tval, tval, h1, Int.cast_mul, Int.cast_natCast]
    linear_combination (p.1 : ℝ) * (p.2.map fun w => mwordInf (w.map (ext Λ U))).prod * h3

/-! ### Lists of codes -/

variable (Λ) in
/-- Value of a list of codes. -/
noncomputable def cval (l : List ℕ) : ℝ := (l.map fun c => mwordInf ((dec 5 c).map Λ)).prod

theorem cval_insSort (a : ℕ) (l : List ℕ) :
    cval Λ (insSort a l) = mwordInf ((dec 5 a).map Λ) * cval Λ l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [insSort]
    cases Nat.ble a b with
    | true => rfl
    | false =>
      rw [Bool.cond_false, cval, List.map_cons, List.prod_cons, ← cval, ih]
      simp only [cval, List.map_cons, List.prod_cons]; ring

theorem cval_codes {ws : List (List ℕ)} (h : codable ws = true) :
    cval Λ (codesOf ws) = (ws.map fun w => mwordInf (w.map (ext Λ U))).prod := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [codable, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rw [codesOf, List.foldr_cons, ← codesOf, cval_insSort, eqList_eq h.1.2, ih h.2, List.map_cons,
      List.prod_cons]
    refine congrArg (mwordInf · * _) (List.map_congr_left fun n hn => ?_)
    rw [ext, ite_eq_left (by simpa using h.1.1 n hn)]

variable (Λ) in
/-- Value of a list of terms. -/
noncomputable def lval (l : List (List ℕ × ℤ)) : ℝ := (l.map fun p => (p.2 : ℝ) * cval Λ p.1).sum

theorem lval_addTerm (k : List ℕ) (z : ℤ) (l : List (List ℕ × ℤ)) :
    lval Λ (addTerm k z l) = z * cval Λ k + lval Λ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [addTerm]
    cases h : eqList k p.1 with
    | true =>
      rw [Bool.cond_true, eqList_eq h]
      simp only [lval, List.map_cons, List.sum_cons]; push_cast; ring
    | false =>
      rw [Bool.cond_false, lval, List.map_cons, List.sum_cons, ← lval, ih]
      simp only [lval, List.map_cons, List.sum_cons]; ring

theorem wval_zero : wval Λ W X 0 = 1 := by
  rw [wval, codeOf, show Nat.blt 0 2048 = true from rfl, Bool.cond_true, Table.code,
    Table.get_zero]
  simp [dec]

theorem cval_idCodes (f p : ℕ) (hp : p < 4096 ^ f) :
    cval Λ (idCodes W X f p) = digitProd (wval Λ W X) p := by
  induction f generalizing p with
  | zero => obtain rfl : p = 0 := by simpa using hp
            simp [idCodes, cval]
  | succ f ih =>
    rw [idCodes]
    cases h : Nat.beq p 0 with
    | true => rw [Nat.eq_of_beq_eq_true h]; simp [cval]
    | false =>
      rw [Bool.cond_false, cval_insSort,
        ih _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hp)), digitProd_step wval_zero p,
        wval]

theorem lval_subSum {S : MwordPacked.Sum} (h : keysLt S = true) (l : List (List ℕ × ℤ)) :
    lval Λ (subSum W X S l) = lval Λ l - S.eval (digitProd (wval Λ W X)) := by
  induction S generalizing l with
  | nil => simp [subSum, MwordPacked.Sum.eval]
  | cons p a b S ih =>
    rw [keysLt, Bool.and_eq_true] at h
    rw [subSum, ih h.2, lval_addTerm, cval_idCodes 5 p (by simpa using h.1),
      MwordPacked.Sum.eval, Int.subNatNat_eq_coe]
    push_cast; ring

/-- Soundness of `eqSum`. -/
theorem eqSum_value (hpos : ∀ n, 0 ≤ Λ n) {F : WordSum} {S : MwordPacked.Sum}
    (h : eqSum W X F S = true) :
    24 * symVal (ext Λ U) F = S.eval (digitProd (wval Λ W X)) := by
  rw [eqSum, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : lval Λ (F.foldr (fun p l => addTerm (codesOf (norm24 p).2) (norm24 p).1 l) []) =
      24 * symVal (ext Λ U) F := by
    clear h3
    induction F with
    | nil => simp [lval, symVal]
    | cons p F ih =>
      rw [List.foldr_cons, lval_addTerm, ih fun q hq => h1 q (List.mem_cons_of_mem _ hq),
        cval_codes (h1 p List.mem_cons_self)]
      have := norm24_value (U := U) hpos p
      simp only [tval] at this
      rw [this]
      simp only [symVal, List.map_cons, List.sum_cons]; ring
  have h5 := lval_subSum (Λ := Λ) (W := W) (X := X) h2 (F.foldr (fun p l =>
    addTerm (codesOf (norm24 p).2) (norm24 p).1 l) [])
  have h6 := List.sum_eq_zero (l := (subSum W X S (F.foldr (fun p l =>
    addTerm (codesOf (norm24 p).2) (norm24 p).1 l) [])).map fun p => (p.2 : ℝ) * cval Λ p.1)
    (List.forall_mem_map.2 fun p hp => by simp [eq_of_beq (h3 p hp)])
  rw [h4, lval, h6] at h5
  linarith

/-! ### Letters -/

/-- The numbers of a tree are correct. -/
def NTree.Ok (Λ U : ℕ → ℝ) (N : NTree) : Prop := ∀ p ∈ N.toList, ext Λ U p.2 = ext Λ U p.1

theorem NTree.look_eq {N : NTree} (h : N.Ok Λ U) (n : ℕ) :
    ext Λ U (N.look n) = ext Λ U n := by
  induction N with
  | leaf => rfl
  | node l k v r il ir =>
    rw [NTree.look]
    cases h1 : Nat.beq n k with
    | true =>
      rw [Bool.cond_true, Nat.eq_of_beq_eq_true h1]
      exact h (k, v) (by simp [NTree.toList])
    | false =>
      rw [Bool.cond_false]
      cases Nat.ble n k with
      | true => exact il fun p hp => h p (by simp [NTree.toList, hp])
      | false => exact ir fun p hp => h p (by simp [NTree.toList, hp])

/-! ### Rows of the tables -/

theorem ext_one {one : ℕ} (h : one < 512) (h1 : Λ one = 1) : ext Λ U one = 1 := by
  rw [ext, ite_eq_left h, h1]

/-- **The value of a word in `u`.** -/
theorem uRow_value {Z : Finset ℝ} {N O : List ℕ} {P : List (ℕ × ℕ)} {T : NTree} {one k : ℕ}
    {S : MwordPacked.Sum} (h : H8Letters Z U N) (hpos : ∀ n, 0 ≤ Λ n) (hT : T.Ok Λ U)
    (ho : one < 512) (h1 : Λ one = 1) (hn : O.Nodup) (hO : ∀ a ∈ O, a < 16)
    (hON : ∀ i, i ∈ O ↔ i ∈ N) (hP : ∀ p ∈ P, U p.2 < U p.1)
    (hk : uRow W X O P T one k S = true) :
    24 * gluesV 0 (Z.sort (· ≤ ·)) ((dec16 5 k).map U) = S.eval (digitProd (wval Λ W X)) := by
  rw [uRow, Bool.and_eq_true] at hk
  rw [← eqSum_value (U := U) hpos hk.2, symPrune_value (ext_one ho h1),
    wordSym_eq h (NTree.look_eq hT) (ext_one ho h1) hn hO hON hP hk.1]

/-- **The value of a word in `g`.** -/
theorem gRow_value {G : ℕ → ℝ} {g : ℝ} {T : NTree} {one k : ℕ} {S : MwordPacked.Sum}
    (hg : 0 < g) (hG : ∀ i, 0 ≤ G i) (hG0 : ∀ i, G i = 0 ↔ i = 0) (hpos : ∀ n, 0 ≤ Λ n)
    (hT : T.Ok Λ fun i => if i = 15 then -g else G i) (ho : one < 512) (h1 : Λ one = 1)
    (hk : gRow W X T one k S = true) :
    24 * mword ((dec16 5 k).map G) g = S.eval (digitProd (wval Λ W X)) := by
  rw [gRow, Bool.and_eq_true, List.all_eq_true] at hk
  set U : ℕ → ℝ := fun i => if i = 15 then -g else G i with hU
  have hlt : ∀ i ∈ dec16 5 k, i < 15 := fun i hi => by simpa using hk.1 i hi
  have hUi : ∀ i, i < 15 → U i = G i := fun i hi => ite_eq_right (by omega)
  have h0 : U 0 = 0 := (hUi 0 (by norm_num)).trans ((hG0 0).2 rfl)
  have h15 : U 15 = -g := ite_eq_left rfl
  obtain ⟨hA, hr⟩ := rootTab_ok (Λ := Λ) (U := U) (one := one) (o := 0) (a := 15)
    (v := dec16 5 k) (NTree.look_eq hT) (ext_one ho h1) (by norm_num) (by norm_num) 
    (by rw [h0, h15]; linarith) fun i hi => ⟨(hlt i hi).trans (by norm_num), fun e => by
      rw [hUi i (hlt i hi), h15] at e; linarith [hG i], fun e => by
      rw [hUi i (hlt i hi), h0] at e; exact (hG0 i).1 e⟩
  have e : ((dec16 5 k).map (enc 0)).map (ext Λ U) = (dec16 5 k).map G := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [Function.comp_apply, ext_enc (by norm_num) ((hlt i hi).trans (by norm_num)), h0, sub_zero,
      hUi i (hlt i hi)]
  rw [← eqSum_value (U := U) hpos hk.2, symPrune_value (ext_one ho h1),
    symAt_value hA fun _ h => h, hr, h0, h15, zero_sub, neg_neg, e,
    mwordAt_of_nonneg hg (List.forall_mem_map.2 fun i _ => hG i)]

theorem WTab.all_of {p : ℕ → MwordPacked.Sum → Bool} {q : ℕ → MwordPacked.Sum → Prop} {T : WTab}
    (h : T.all p = true) (hq : ∀ k S, p k S = true → q k S) : T.All q := by
  induction T with
  | leaf => trivial
  | node l k S r il ir =>
    rw [WTab.all, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨hq _ _ h.1, il h.2.1, ir h.2.2⟩

theorem WTab.get_of {q : ℕ → MwordPacked.Sum → Prop} {T : WTab} (h : T.All q) {k : ℕ}
    {K : MwordPacked.Sum → Bool} (hk : T.get k K = true) : ∃ S, q k S ∧ K S = true := by
  induction T with
  | leaf => exact absurd hk (by simp [WTab.get])
  | node l j S r il ir =>
    change cond (Nat.beq k j) (K S) (cond (Nat.ble k j) (l.get k K) (r.get k K)) = true at hk
    cases h1 : Nat.beq k j with
    | true => rw [h1] at hk; exact ⟨S, Nat.eq_of_beq_eq_true h1 ▸ h.1, hk⟩
    | false =>
      rw [h1, Bool.cond_false] at hk
      cases h2 : Nat.ble k j with
      | true => rw [h2] at hk; exact il h.2.1 hk
      | false => rw [h2] at hk; exact ir h.2.2 hk

end QED.ThreeLoopE.H8

end
