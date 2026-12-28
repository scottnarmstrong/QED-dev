/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelJoin
public import QED.DimReg.GaussCert.MoveTemplate

/-!
# The finite check of the templates of changes of the loop momenta

The table of terms of a certificate by labels has the terms of the template of a leaf `l` one after
the other: the label itself, and then `l.words` (`QED.DimReg.GaussCert.MoveTemplate`). `Leaf.run`
compares the terms with the numbers `q, q + 1, …, q₁ - 1` with the leaf. This is done once for each
template, not for each row. `moveAt t j` finds the change and the leaf with the number `j`.

* `IsTerm`: the description of a term of the table;
* `Leaf.run_sound`: an accepted comparison gives descriptions of all these terms;
* `moveAt_spec`: the leaf with the number `j` is the relation `j` of the table of relations;
* `MTab.template`: **after the check of the table and an accepted comparison the terms are the
  relation, at every accepted seed.**
-/

@[expose] public section

namespace QED.DimReg.GaussCert

open Finset
open QED.Algebra.RowCert
open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.Algebra.RowCert.ByLabel (Digs Term R0)

/-! ### Functions for the kernel -/

noncomputable section

/-- A change with one of its leaves, or nothing. -/
inductive Move where
  /-- Nothing. -/
  | nil
  /-- The leaf `l` of the change `M`. -/
  | mk (M : MoveMap) (l : Leaf)

/-- One step to the leaf with the number `j`, read from its lowest bit on. -/
def halfAt {α : Type} (il ir : Nat → α) (j : Nat) : α :=
  force (Nat.div j (nat_lit 2)) fun j' =>
    cif Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0) then il j' else ir j'

/-- The leaf with the number `j` of the change `M`. -/
def leafAt (M : MoveMap) (t : LTab) : Nat → Move :=
  LTab.rec (motive := fun _ => Nat → Move) (fun _ => .nil) (fun l _ => .mk M l)
    (fun _ _ => halfAt) t

/-- The leaf with the number `j` of the table. -/
def moveAt (t : MTab) : Nat → Move :=
  MTab.rec (motive := fun _ => Nat → Move) (fun _ => .nil) (fun M => leafAt M M.t)
    (fun _ _ => halfAt) t

/-- The number `a` is the word of the coefficient `n`. -/
def isPos (a n : Nat) : Bool :=
  Bool.and (Nat.beq a (Nat.add zeroW (Nat.mul n (nat_lit 4294967296)))) (Nat.ble n (nat_lit 4096))

/-- The number `a` is the word of the coefficient `-n`. -/
def isNeg (a n : Nat) : Bool :=
  Bool.and (Nat.beq (Nat.add a (Nat.mul n (nat_lit 4294967296))) zeroW) (Nat.ble n (nat_lit 4096))

/-- There are no digits in the form. -/
def noDigs (A : Digs) : Bool := Digs.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) A

/-- The term `x` has the label `image - e` and the word `a`. The number `b` is that of the shift
zero. -/
def imgOk (x : Term) (b e a : Nat) : Bool :=
  Term.rec (motive := fun _ => Bool)
    (fun d n => cif Nat.beq (Nat.add d e) b then isPos a n else false)
    (fun d n => cif Nat.beq (Nat.add d e) b then isNeg a n else false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun d w A B => cif Nat.beq (Nat.add d e) b then Bool.and (Nat.beq w a)
      (Bool.and (wordOk a) (Bool.and (noDigs A) (noDigs B))) else false)
    (fun _ _ _ _ _ => false) false x

/-- The term `x` is counted from the seed and has the word `a`. The number `b` is that of its
shift. -/
def selfOk (x : Term) (b a : Nat) : Bool :=
  Term.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false)
    (fun d n => cif Nat.beq d b then isPos a n else false)
    (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) false x

/-- The terms with the numbers `q, q + 1, …, q₁ - 1` are those of the list, without the
coefficients that are zero. -/
def imgsOk (look : Nat → Term) (b q₁ : Nat) (t : Terms) : Nat → Bool :=
  Terms.rec (motive := fun _ => Nat → Bool) (fun q => Nat.beq q q₁)
    (fun e a _ ih q => cif Nat.beq a zeroW then ih q else
      cif imgOk (look q) b e a then force (Nat.succ q) ih else false)
    (fun _ _ _ _ _ _ => false) t

/-- **The comparison of a template with a leaf.** Its terms have the numbers `q, …, q₁ - 1`, and
`b` is `(2 ^ 20 - o) R0` for the template `o`. -/
def Leaf.run (l : Leaf) (look : Nat → Term) (b U F q₁ q : Nat) : Bool :=
  cif selfOk (look q) (Nat.sub (Nat.add b F) U) l.a then
    imgsOk look b q₁ (.lin l.e l.a' l.t) (Nat.succ q) else false

end

/-! ### Soundness -/

/-- The term `x` of the table has the description `t`, with the template `o`, the shift `sh`, the
coefficient with the word `a`, and the weight `1`. -/
structure IsTerm (P : QED.Algebra.RowCert.Box) (o : ℕ) (img : Bool) (sh : ℤ) (a : ℕ) (x : Term)
    (t : TermD) : Prop where
  o : t.o = o
  img : t.img = img
  sh : t.sh = sh
  pol : ∀ κ, t.pol κ = wordPol a
  wt : ∀ κ, t.wt κ = 1
  d : t.d = x.d
  runs : t.Runs P.cfg x
  good : t.Good P

section Sound

variable {P : QED.Algebra.RowCert.Box} {o b : ℕ}

theorem of_cif_true {p q : Bool} (h : (cif p then q else false) = true) : p = true ∧ q = true := by
  cases p with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h Bool.false_ne_true

theorem isPos_spec {a n : ℕ} (h : isPos a n = true) : n ≤ 4096 ∧ a = zeroW + n * 4294967296 := by
  simp only [isPos, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  exact h.symm

theorem isNeg_spec {a n : ℕ} (h : isNeg a n = true) : n ≤ 4096 ∧ a + n * 4294967296 = zeroW := by
  simp only [isNeg, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  exact h.symm

theorem noDigs_spec {A : Digs} (h : noDigs A = true) : A = .nil := by
  cases A with
  | nil => rfl
  | cons => exact absurd h Bool.false_ne_true

theorem wordPol_pos {a n : ℕ} (hn : n ≤ 4096) (h : a = zeroW + n * 4294967296) :
    wordPol a = ((n : ℤ) : Pol2) := by
  rw [zeroW_eq] at h
  have h1 : smallZ n 0 = true := by
    simp only [smallZ, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h2 : a = wordZ n 0 := by unfold wordZ; omega
  rw [h2, wordPol_wordZ h1, Int.cast_zero, zero_mul, add_zero]

theorem wordPol_neg {a n : ℕ} (hn : n ≤ 4096) (h : a + n * 4294967296 = zeroW) :
    wordPol a = ((-n : ℤ) : Pol2) := by
  rw [zeroW_eq] at h
  have h1 : smallZ (-n) 0 = true := by
    simp only [smallZ, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h2 : a = wordZ (-n) 0 := by unfold wordZ; omega
  rw [h2, wordPol_wordZ h1, Int.cast_zero, zero_mul, add_zero]

/-- The number in the table for a shift. -/
theorem con_d {img neg : Bool} {n d : ℕ} {sh : ℤ} (h : (d : ℤ) = sh + (2 ^ 20 - o) * R0) :
    (TermD.con o img sh neg n).d = d := by
  change (sh + (2 ^ 20 - o) * R0).toNat = d
  rw [← h, Int.toNat_natCast]

theorem shift_cast (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0) :
    (b : ℤ) = (2 ^ 20 - o) * R0 := by
  rw [hb, Nat.cast_mul, Nat.cast_sub ho.le]
  push_cast
  rfl

/-- What is known of the lowering and the word of a term. -/
def LowOk (P : QED.Algebra.RowCert.Box) (v : ℕ × ℕ) : Prop :=
  v.1 < 2 ^ 62 ∧ (digX v.2 = 32768 ∨ P.D + 1 ≤ P.S)

theorem imgOk_sound (hP : P.ok = true) (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0) {e a : ℕ}
    {x : Term} (hv : LowOk P (e, a)) (h : imgOk x b e a = true) :
    ∃ t, IsTerm P o true (-(e : ℤ)) a x t := by
  obtain ⟨he, hx⟩ := hv
  have hb := shift_cast ho hb
  have hs : |(-(e : ℤ))| < 2 ^ 62 := by
    rw [abs_neg, Nat.abs_cast]
    exact_mod_cast he
  have hd {d : ℕ} (h1 : Nat.beq (d + e) b = true) : (d : ℤ) = -(e : ℤ) + (2 ^ 20 - o) * R0 := by
    rw [← hb, ← Nat.eq_of_beq_eq_true h1]
    push_cast
    ring
  cases x with
  | cp d n =>
    obtain ⟨h1, h2⟩ := of_cif_true h
    obtain ⟨h2, h3⟩ := isPos_spec h2
    exact ⟨.con o true (-e) false n, rfl, rfl, rfl, fun _ => (wordPol_pos h2 h3).symm,
      fun _ => rfl, con_d (hd h1), runs_cp (con_d (hd h1)), good_con hP ho hs h2⟩
  | cn d n =>
    obtain ⟨h1, h2⟩ := of_cif_true h
    obtain ⟨h2, h3⟩ := isNeg_spec h2
    exact ⟨.con o true (-e) true n, rfl, rfl, rfl, fun _ => (wordPol_neg h2 h3).symm,
      fun _ => rfl, con_d (hd h1), runs_cn (con_d (hd h1)), good_con hP ho hs h2⟩
  | gw d w A B =>
    obtain ⟨h1, h2⟩ := of_cif_true h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h2
    obtain ⟨rfl, h3, h4, h5⟩ := h2
    obtain rfl := noDigs_spec h4
    obtain rfl := noDigs_spec h5
    have h6 : (TermD.wrd P.cfg o (-e) w .nil .nil).d = d := by
      change (-(e : ℤ) + (2 ^ 20 - o) * R0).toNat = d
      rw [← hd h1, Int.toNat_natCast]
    exact ⟨.wrd P.cfg o (-e) w .nil .nil, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, h6,
      runs_gw h6, good_wrd hP ho hs fun _ => ⟨h3, hx⟩⟩
  | _ => exact absurd h Bool.false_ne_true

theorem selfOk_sound (hP : P.ok = true) (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0) {s a : ℕ}
    {x : Term} (hs : s < 2 ^ 62) (h : selfOk x (b + s) a = true) :
    ∃ t, IsTerm P o false (s : ℤ) a x t := by
  have hb := shift_cast ho hb
  cases x with
  | sp d n =>
    obtain ⟨h1, h2⟩ := of_cif_true h
    obtain ⟨h2, h3⟩ := isPos_spec h2
    have h4 : (TermD.con o false s false n).d = d := con_d (by
      rw [← hb, Nat.eq_of_beq_eq_true h1]
      push_cast
      ring)
    refine ⟨.con o false s false n, rfl, rfl, rfl, fun _ => (wordPol_pos h2 h3).symm,
      fun _ => rfl, h4, runs_sp h4, good_con hP ho ?_ h2⟩
    · rw [Nat.abs_cast]
      exact_mod_cast hs
  | _ => exact absurd h Bool.false_ne_true

theorem imgsOk_sound (hP : P.ok = true) (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0)
    {look : ℕ → Term} {q₁ : ℕ} : ∀ {t : Terms} {q : ℕ}, (∀ v ∈ wordsT t, LowOk P v) →
      imgsOk look b q₁ t q = true → q₁ = q + (wordsT t).length ∧
        ∃ td : ℕ → TermD, ∀ (i : ℕ) (hi : i < (wordsT t).length),
          IsTerm P o true (-((wordsT t)[i].1 : ℤ)) (wordsT t)[i].2 (look (q + i)) (td i)
  | .nil, _, _, h => ⟨(Nat.eq_of_beq_eq_true h).symm, fun _ => .con 0 true 0 true 0,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | .pw _ _ _ _, _, _, h => absurd h Bool.false_ne_true
  | .lin e a r, q, hv, h => by
    have h : (cif Nat.beq a zeroW then imgsOk look b q₁ r q else
      cif imgOk (look q) b e a then force (Nat.succ q) (imgsOk look b q₁ r) else false) =
        true := h
    rw [rec_eq, force_eq] at h
    by_cases h0 : a = zeroW
    · rw [ite_eq_left (Nat.beq_eq ▸ h0)] at h
      rw [wordsT, ite_eq_left h0] at hv ⊢
      exact imgsOk_sound hP ho hb hv h
    · rw [ite_eq_right (Nat.beq_eq ▸ h0)] at h
      rw [wordsT, ite_eq_right h0] at hv ⊢
      obtain ⟨h2, h3⟩ := of_cif_true h
      obtain ⟨t, ht⟩ := imgOk_sound hP ho hb (hv _ List.mem_cons_self) h2
      obtain ⟨h4, td, h5⟩ := imgsOk_sound hP ho hb
        (fun v hw => hv v (List.mem_cons_of_mem _ hw)) h3
      refine ⟨by rw [h4, List.length_cons]; omega, fun i => i.casesOn t td, ?_⟩
      rintro (_ | i) hi
      · exact ht
      · have h6 := h5 i (Nat.lt_of_succ_lt_succ hi)
        rwa [show q.succ + i = q + (i + 1) by omega] at h6

/-- **An accepted comparison** gives the number of the terms and descriptions of all of them. -/
theorem Leaf.run_sound (hP : P.ok = true) (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0)
    {look : ℕ → Term} {l : Leaf} {U F q q₁ : ℕ} (hF : U ≤ F) (hF' : F - U < 2 ^ 62)
    (hv : ∀ v ∈ l.words, LowOk P v) (h : l.run look b U F q₁ q = true) :
    q₁ = q + (l.words.length + 1) ∧ ∃ td : ℕ → TermD,
      IsTerm P o false ((F - U : ℕ) : ℤ) l.a (look q) (td 0) ∧
        ∀ (i : ℕ) (hi : i < l.words.length),
          IsTerm P o true (-(l.words[i].1 : ℤ)) l.words[i].2 (look (q + (i + 1)))
            (td (i + 1)) := by
  obtain ⟨h1, h2⟩ := of_cif_true h
  have h1 : selfOk (look q) (b + F - U) l.a = true := h1
  rw [Nat.add_sub_assoc hF] at h1
  obtain ⟨t, ht⟩ := selfOk_sound hP ho hb hF' h1
  obtain ⟨h3, td, h4⟩ := imgsOk_sound hP ho hb hv h2
  refine ⟨by rw [h3, Leaf.words]; omega, fun i => i.casesOn t td, ht, fun i hi => ?_⟩
  have h5 := h4 i hi
  rwa [show q.succ + i = q + (i + 1) by omega] at h5

end Sound

/-! ### The numbers of the leaves -/

section Numbers

variable {N B v : ℕ} {fr : Bool} {ms : List Chg}

theorem halfAt_eq {α : Type} (il ir : ℕ → α) (j : ℕ) :
    halfAt il ir j = if Nat.beq (j % 2) 0 = true then il (j / 2) else ir (j / 2) := by
  rw [halfAt, force_eq, rec_eq]
  rfl

/-- The relation `j` of a pair of tables. -/
theorem nd_terms (l r : Tab) (j : ℕ) : (Tab.nd l r).terms j = halfAt l.terms r.terms j := rfl

theorem nd_cond (l r : Tab) (j : ℕ) : (Tab.nd l r).cond j = halfAt l.cond r.cond j := rfl

theorem leafAt_spec {D : ℕ} {c : LineC} {fs : List (List (ℕ × ℤ))} {M M' : MoveMap} {l : Leaf}
    {F C : ℕ} {G : List (ℕ × ℕ × ℕ)} : ∀ {t : LTab} {j : ℕ}, t.ok N fr D c fs = true →
      leafAt M t j = .mk M' l → M' = M ∧ l.ok N fr D c fs = true ∧
        (t.tab v F C G).terms j = l.terms F C G ∧ (t.tab v F C G).cond j = l.c.ok v
  | .nil, _, _, h => Move.noConfusion h
  | .leaf _, _, h0, h => by
    obtain ⟨rfl, rfl⟩ := Move.mk.inj h
    exact ⟨rfl, h0, rfl, rfl⟩
  | .nd t₁ t₂, j, h0, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
    have h : halfAt (leafAt M t₁) (leafAt M t₂) j = .mk M' l := h
    change _ ∧ _ ∧ (Tab.nd (t₁.tab v F C G) (t₂.tab v F C G)).terms j = _ ∧
      (Tab.nd (t₁.tab v F C G) (t₂.tab v F C G)).cond j = _
    rw [nd_terms, nd_cond]
    rw [halfAt_eq] at h ⊢
    rw [halfAt_eq]
    split_ifs at h ⊢
    · exact leafAt_spec h1 h
    · exact leafAt_spec h2 h

/-- **The leaf with the number `j`** has passed the check, and it is the relation `j` of the table
of relations. -/
theorem moveAt_spec {M : MoveMap} {l : Leaf} : ∀ {t : MTab} {j : ℕ}, t.ok N B fr ms = true →
    moveAt t j = .mk M l → ∃ m ∈ ms, M.ok N B fr m = true ∧ l.ok N fr m.D M.c m.fs = true ∧
      (t.tab v).terms j = l.terms M.F M.C M.G ∧ (t.tab v).cond j = l.c.ok v
  | .nil, _, _, h => Move.noConfusion h
  | .mp M', j, h0, h => by
    rw [MTab.ok] at h0
    cases h1 : ms[M'.i]? with
    | none =>
      rw [h1] at h0
      exact absurd h0 Bool.false_ne_true
    | some m =>
      rw [h1] at h0
      have h0 : M'.ok N B fr m = true := h0
      have h2 : M'.t.ok N fr m.D M'.c m.fs = true := by
        have h3 := h0
        simp only [MoveMap.ok, Bool.and_eq_true] at h3
        exact h3.2.2.2.2.2.2.2
      obtain ⟨rfl, h3, h4, h5⟩ := leafAt_spec (v := v) (F := M'.F) (C := M'.C) (G := M'.G) h2 h
      exact ⟨m, List.mem_of_getElem? h1, h0, h3, h4, h5⟩
  | .nd t₁ t₂, j, h0, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h0
    have h : halfAt (moveAt t₁) (moveAt t₂) j = .mk M l := h
    change ∃ m ∈ ms, _ ∧ _ ∧ (Tab.nd (t₁.tab v) (t₂.tab v)).terms j = _ ∧
      (Tab.nd (t₁.tab v) (t₂.tab v)).cond j = _
    simp only [nd_terms, nd_cond]
    rw [halfAt_eq] at h ⊢
    rw [halfAt_eq]
    split_ifs at h ⊢
    · exact moveAt_spec h1 h
    · exact moveAt_spec h2 h

end Numbers

/-! ### The templates -/

/-- **The template of the change with the number `j`.** The table `t` has passed its check, the
relation `r` of the system `S` is the relation `j` of the table, and the terms with the numbers
`q, …, q₁ - 1` have passed the comparison with the leaf. Then they are the template `o` of this
relation, for all accepted seeds. The accepted seeds are below `16 ^ N`, and their images are below
`B * 16 ^ N`. -/
theorem MTab.template {Q : Prob} {N Nl B : ℕ} {fr : Bool} {ms : List Chg} {t : MTab}
    (hc : ∀ m ∈ ms, Q.ChgOk m) (hs : ∀ k < B, (Q.sec k).K = N ∧ (Q.sec k).N = Nl)
    (hB : B * 16 ^ N ≤ 2 ^ 62) (ht : t.ok N B fr ms = true) {P : QED.Algebra.RowCert.Box}
    (hP : P.ok = true) (hfr : fr = true → P.D + 1 ≤ P.S) {S : Sys} {r j : ℕ}
    (hU : S.U = 16 ^ N) (hT : S.T r = (t.tab (4 * N)).terms j)
    (hok : S.ok r = (t.tab (4 * N)).cond j) {M : MoveMap} {l : Leaf} (hj : moveAt t j = .mk M l)
    {o b q q₁ : ℕ} (ho : o < 2 ^ 20) (hb : b = (2 ^ 20 - o) * R0) {look : ℕ → Term}
    (h : l.run look b (16 ^ N) M.F q₁ q = true) :
    q < q₁ ∧ S.ok r = l.c.ok (4 * N) ∧
      (∀ κ, l.c.ok (4 * N) κ = true → κ < 16 ^ N ∧ M.im N κ < B * 16 ^ N) ∧
      IsTpl P look o q (q₁ - q) (M.im N) (fun _ => q₁ - q) (fun κ => l.c.ok (4 * N) κ = true)
        (relF S r) := by
  obtain ⟨m, hm, hM, hl, h1, h2⟩ := moveAt_spec (v := 4 * N) ht hj
  have hM' := hM
  simp only [MoveMap.ok, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hM'
  obtain ⟨k1, k2, k3, -⟩ := hM'
  have hpos : 0 < 16 ^ N := by positivity
  have hF : 16 ^ N ≤ M.F := by
    rw [k3, add_mul, one_mul]
    exact Nat.le_add_left _ _
  have hF' : M.F - 16 ^ N < 2 ^ 62 := by
    rw [k3, add_mul, one_mul, Nat.add_sub_cancel]
    exact (Nat.mul_lt_mul_of_pos_right k1 hpos).trans_le hB
  have hN : 16 ^ N ≤ 2 ^ 62 := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt k1)).trans hB
  have hv : ∀ v ∈ l.words, LowOk P v := fun v hv => by
    obtain ⟨h3, x, y, h4, h5, h6⟩ := l.words_spec (hc m hm) (hs _ k1).1 (hs _ k2).1 hM hl v hv
    exact ⟨h3.trans_le hN, h5 ▸ (wordZ_box h4 (h6.symm.imp_right hfr)).1⟩
  obtain ⟨h3, td, h4, h5⟩ := l.run_sound hP ho hb hF hF' hv h
  have h6 : q₁ - q = l.words.length + 1 := by omega
  refine ⟨by omega, hok.trans h2, fun κ hκ => M.im_lt (hc m hm) (hs _ k1).1 (hs _ k2).1
    (hs _ k1).2 (hs _ k2).2 hM hl hκ, td, ?_, fun κ hκ => ?_⟩
  · rw [h6]
    rintro (_ | i) hi
    · exact ⟨h4.o, h4.d, h4.runs, h4.good⟩
    · have h7 := h5 i (by omega)
      exact ⟨h7.o, h7.d, h7.runs, h7.good⟩
  · rw [h6]
    refine ⟨M.sum_eq (hc m hm) (hs _ k1).1 (hs _ k2).1 (hs _ k1).2 (hs _ k2).2 hM hl hκ hU
      (by rw [hT, h1]) ⟨h4.img, h4.sh, h4.pol κ⟩
      fun i hi => ⟨(h5 i hi).img, (h5 i hi).sh, (h5 i hi).pol κ⟩, ?_⟩
    rw [sum_congr rfl (g := fun _ => 1) fun i hi => ?_, sum_const, card_range, smul_eq_mul,
      mul_one]
    cases i with
    | zero => exact h4.wt κ
    | succ i => exact (h5 i (by have := mem_range.1 hi; omega)).wt κ

end QED.DimReg.GaussCert
