/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8LinkWord

/-!
# From the tables of the `u` step to packed sums

`link`: the sum over the rows `(A, j, k, T)` of `A * h8TabV ... j k T s g` is a combination of
prefactors `e` with packed sums `E` of products of words at infinity, if the kernel accepts
`unitChk` for every prefactor. The letters `Λ`, the values `Y` of the words in `s` and the relations
between the prefactors (`PrefOk`) are parameters.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

variable {Λ U : ℕ → ℝ} {W X : Table} {Y : List ℕ → ℝ} {gl gv : List ℕ → ℝ} {y m off : ℕ}

variable (Λ W X Y) in
/-- Value of a key with a constant. -/
noncomputable def kval (key : ℕ) : ℝ :=
  i1WB2Const (key / 2 ^ 84) * keyVal Y (wval Λ W X) (key % 2 ^ 84)

theorem kval_mk (hy : y < 16777216) (m : ℕ) {p : ℕ} (hp : p < 4096 ^ 5) :
    kval Λ W X Y (y + 2 ^ 84 * m + 16777216 * p) =
      i1WB2Const m * Y (keyWord y) * digitProd (wval Λ W X) p := by
  have h1 : (y + 2 ^ 84 * m + 16777216 * p) / 2 ^ 84 = m := by omega
  have h2 : (y + 2 ^ 84 * m + 16777216 * p) % 2 ^ 84 = y + 16777216 * p := by omega
  have h3 : (y + 16777216 * p) % 16777216 = y := by omega
  have h4 : (y + 16777216 * p) / 16777216 = p := by omega
  rw [kval, h1, h2, keyVal, h3, h4, mul_assoc]

/-! ### Terms -/

theorem addJ_eval (hy : y < 16777216) (v a b : ℕ) (J : MwordPacked.Sum) (t : Tree)
    (K : Tree → Bool) (h : addJ (y + 2 ^ 84 * m) v a b J t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) +
      ((a : ℝ) - b) * (i1WB2Const m * Y (keyWord y) * digitProd (wval Λ W X) v *
        J.eval (digitProd (wval Λ W X))) := by
  induction J generalizing t with
  | nil => exact ⟨t, h, by simp [MwordPacked.Sum.eval]⟩
  | cons u r d J ih =>
    change insDigits 5 v u (fun p => cond (Nat.blt p (4096 ^ 5))
      (mwpForce (y + 2 ^ 84 * m + 16777216 * p) fun key => mwpForce (a * r + b * d) fun a' =>
        mwpForce (a * d + b * r) fun b' => t.ins key a' b' fun t =>
          addJ (y + 2 ^ 84 * m) v a b J t K) false) = true at h
    obtain ⟨p, h1, h2⟩ := insDigits_prod (V := wval Λ W X) wval_zero _ _ _ _ h
    cases h3 : Nat.blt p (4096 ^ 5) with
    | false => rw [h3] at h1; exact absurd h1 (by simp)
    | true =>
      rw [h3] at h1
      simp only [mwpForce_eq, Bool.cond_true] at h1
      obtain ⟨t1, h4, e1⟩ := Tree.ins_eval (kval Λ W X Y) _ _ _ _ _ h1
      obtain ⟨t', h5, e⟩ := ih t1 h4
      refine ⟨t', h5, ?_⟩
      rw [e, e1, kval_mk hy m (by simpa using h3), h2, MwordPacked.Sum.eval]
      push_cast; ring

theorem addG_eval (hy : y < 16777216) (a b : ℕ) (J G : MwordPacked.Sum) (t : Tree)
    (K : Tree → Bool) (h : addG (y + 2 ^ 84 * m) a b J G t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) +
      ((a : ℝ) - b) * (i1WB2Const m * Y (keyWord y) * G.eval (digitProd (wval Λ W X)) *
        J.eval (digitProd (wval Λ W X))) := by
  induction G generalizing t with
  | nil => exact ⟨t, h, by simp [MwordPacked.Sum.eval]⟩
  | cons v r d G ih =>
    change mwpForce (a * r + b * d) (fun a' => mwpForce (a * d + b * r) fun b' =>
      addJ (y + 2 ^ 84 * m) v a' b' J t fun t => addG (y + 2 ^ 84 * m) a b J G t K) = true at h
    simp only [mwpForce_eq] at h
    obtain ⟨t1, h4, e1⟩ := addJ_eval (Λ := Λ) (W := W) (X := X) (Y := Y) hy _ _ _ _ _ _ h
    obtain ⟨t', h5, e⟩ := ih t1 h4
    refine ⟨t', h5, ?_⟩
    rw [e, e1, MwordPacked.Sum.eval]
    push_cast; ring

/-- The coefficient of the letter `x`. -/
def cv (C : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℝ := ((coefOf x C).1 : ℝ) - (coefOf x C).2

/-- A sign. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

variable (Λ W X) in
/-- The rows of a table are `24` times the values `f` of words. -/
def WTab.Ok (T : WTab) (f : List ℕ → ℝ) : Prop :=
  T.All fun k S => 24 * f (dec16 5 k) = S.eval (digitProd (wval Λ W X))

variable {JT GT : WTab}

theorem addExp_eval (hJ : JT.Ok Λ W X gl) (hy : y < 16777216) (C : List (ℕ × ℕ × ℕ)) (a b : ℕ)
    (G : MwordPacked.Sum) (l : List (ℕ × Bool × List ℕ)) (t : Tree) (K : Tree → Bool)
    (h : addExp JT C (y + 2 ^ 84 * m) a b G l t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) +
      ((a : ℝ) - b) * (i1WB2Const m * Y (keyWord y) * G.eval (digitProd (wval Λ W X)) *
        (24 * (l.map fun e => cv C e.1 * sgn e.2.1 * gl e.2.2).sum)) := by
  induction l generalizing t with
  | nil => exact ⟨t, h, by simp⟩
  | cons e l ih =>
    change mwpForce ((coefOf e.1 C).1 * a + (coefOf e.1 C).2 * b) (fun a' =>
      mwpForce ((coefOf e.1 C).1 * b + (coefOf e.1 C).2 * a) fun b' =>
      cond (Nat.beq a' b') (addExp JT C (y + 2 ^ 84 * m) a b G l t K)
        (mwpForce (code16 e.2.2) fun k => cond (eqList (dec16 5 k) e.2.2) (JT.get k fun J =>
          cond e.2.1 (addG (y + 2 ^ 84 * m) b' a' J G t fun t =>
              addExp JT C (y + 2 ^ 84 * m) a b G l t K)
            (addG (y + 2 ^ 84 * m) a' b' J G t fun t =>
              addExp JT C (y + 2 ^ 84 * m) a b G l t K)) false)) = true at h
    simp only [mwpForce_eq] at h
    cases h1 : Nat.beq ((coefOf e.1 C).1 * a + (coefOf e.1 C).2 * b)
        ((coefOf e.1 C).1 * b + (coefOf e.1 C).2 * a) with
    | true =>
      rw [h1] at h
      obtain ⟨t', h5, e'⟩ := ih t h
      refine ⟨t', h5, ?_⟩
      have h2 : ((coefOf e.1 C).1 * a + (coefOf e.1 C).2 * b : ℝ) =
          (coefOf e.1 C).1 * b + (coefOf e.1 C).2 * a := by
        exact_mod_cast Nat.eq_of_beq_eq_true h1
      have h3 : cv C e.1 * ((a : ℝ) - b) = 0 := by rw [cv]; linear_combination h2
      rw [e', List.map_cons, List.sum_cons]
      linear_combination -(i1WB2Const m * Y (keyWord y) * G.eval (digitProd (wval Λ W X)) *
        24 * sgn e.2.1 * gl e.2.2) * h3
    | false =>
      rw [h1, Bool.cond_false] at h
      cases h2 : eqList (dec16 5 (code16 e.2.2)) e.2.2 with
      | false => rw [h2] at h; exact absurd h (by simp)
      | true =>
        rw [h2, Bool.cond_true] at h
        obtain ⟨J, h3, h4⟩ := WTab.get_of hJ h
        rw [eqList_eq h2] at h3
        cases h6 : e.2.1 with
        | true =>
          rw [h6, Bool.cond_true] at h4
          obtain ⟨t1, h5, e1⟩ := addG_eval (Λ := Λ) (W := W) (X := X) (Y := Y) hy _ _ _ _ _ _ h4
          obtain ⟨t', h7, e'⟩ := ih t1 h5
          refine ⟨t', h7, ?_⟩
          rw [e', e1, ← h3, List.map_cons, List.sum_cons, h6, cv, sgn, ite_eq_left rfl]
          push_cast; ring
        | false =>
          rw [h6, Bool.cond_false] at h4
          obtain ⟨t1, h5, e1⟩ := addG_eval (Λ := Λ) (W := W) (X := X) (Y := Y) hy _ _ _ _ _ _ h4
          obtain ⟨t', h7, e'⟩ := ih t1 h5
          refine ⟨t', h7, ?_⟩
          rw [e', e1, ← h3, List.map_cons, List.sum_cons, h6, cv, sgn,
            ite_eq_right Bool.false_ne_true]
          push_cast; ring

variable (Y gl gv) in
/-- Value of a row for one prefactor. -/
noncomputable def rowVal (κ : ℕ → ℕ) (C : List (ℕ × ℕ × ℕ)) (ρ : ℕ × ℕ × List I1B1Term) : ℝ :=
  (ρ.2.2.map fun c => (c.1 : ℝ) * i1WB2Const c.2.1 * Y (keyWord (yKey κ c.2.2.2.1)) *
    gv c.2.2.2.2 * ((expK ρ.1 ρ.2.1 c.2.2.1).map fun e => cv C e.1 * sgn e.2.1 * gl e.2.2).sum).sum

theorem addRow_eval (hJ : JT.Ok Λ W X gl) (hG : GT.Ok Λ W X gv) (κ : ℕ → ℕ)
    (C : List (ℕ × ℕ × ℕ)) (j k : ℕ) (T : List I1B1Term) (t : Tree) (K : Tree → Bool)
    (h : addRow JT GT κ C j k T t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) +
      576 * rowVal Y gl gv κ C (j, k, T) := by
  induction T generalizing t with
  | nil => exact ⟨t, h, by simp [rowVal]⟩
  | cons c T ih =>
    change mwpForce (yKey κ c.2.2.2.1) (fun y => cond (Nat.blt y 16777216)
      (mwpForce (Nat.add y (Nat.mul (2 ^ 84) c.2.1)) fun off => mwpForce c.1.toNat fun m =>
        mwpForce (-c.1).toNat fun n => mwpForce (code16 c.2.2.2.2) fun q =>
        cond (eqList (dec16 5 q) c.2.2.2.2) (GT.get q fun G =>
          addExp JT C off m n G (expK j k c.2.2.1) t fun t => addRow JT GT κ C j k T t K) false)
      false) = true at h
    simp only [mwpForce_eq, natAdd_eq, natMul_eq] at h
    cases h1 : Nat.blt (yKey κ c.2.2.2.1) 16777216 with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1, Bool.cond_true] at h
      cases h2 : eqList (dec16 5 (code16 c.2.2.2.2)) c.2.2.2.2 with
      | false => rw [h2] at h; exact absurd h (by simp)
      | true =>
        rw [h2, Bool.cond_true] at h
        obtain ⟨G, h3, h4⟩ := WTab.get_of hG h
        rw [eqList_eq h2] at h3
        obtain ⟨t1, h5, e1⟩ := addExp_eval (Y := Y) hJ (by simpa using h1) _ _ _ _ _ _ _ h4
        obtain ⟨t', h7, e'⟩ := ih t1 h5
        refine ⟨t', h7, ?_⟩
        have h8 : ((c.1.toNat : ℝ) - (-c.1).toNat) = c.1 := by
          exact_mod_cast Int.toNat_sub_toNat_neg c.1
        rw [e', e1, h8, ← h3]
        simp only [rowVal, List.map_cons, List.sum_cons]
        ring

variable (Y gl gv) in
/-- Value of all rows for one prefactor. -/
noncomputable def rowsVal (κ : ℕ → ℕ) : List (ℕ × ℕ × List I1B1Term) →
    List (List (ℕ × ℕ × ℕ)) → ℝ
  | [], _ => 0
  | ρ :: R, C => rowVal Y gl gv κ (C.headD []) ρ + rowsVal κ R C.tail

theorem rowVal_nil (κ : ℕ → ℕ) (ρ : ℕ × ℕ × List I1B1Term) : rowVal Y gl gv κ [] ρ = 0 := by
  simp [rowVal, cv, coefOf]

theorem addRows_eval (hJ : JT.Ok Λ W X gl) (hG : GT.Ok Λ W X gv) (κ : ℕ → ℕ)
    (R : List (ℕ × ℕ × List I1B1Term)) (C : List (List (ℕ × ℕ × ℕ))) (t : Tree) (K : Tree → Bool)
    (h : addRows JT GT κ R C t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) +
      576 * rowsVal Y gl gv κ R C := by
  induction R generalizing t C with
  | nil => exact ⟨t, h, by simp [rowsVal]⟩
  | cons ρ R ih =>
    change cond (C.headD []).isEmpty (addRows JT GT κ R C.tail t K)
      (addRow JT GT κ (C.headD []) ρ.1 ρ.2.1 ρ.2.2 t fun t => addRows JT GT κ R C.tail t K)
        = true at h
    rw [rowsVal]
    cases h1 : (C.headD []).isEmpty with
    | true =>
      rw [h1, Bool.cond_true] at h
      rw [List.isEmpty_iff.1 h1, rowVal_nil, zero_add]
      exact ih _ _ h
    | false =>
      rw [h1, Bool.cond_false] at h
      obtain ⟨t1, h5, e1⟩ := addRow_eval (Y := Y) hJ hG _ _ _ _ _ _ _ h
      obtain ⟨t', h7, e'⟩ := ih _ t1 h5
      exact ⟨t', h7, by rw [e', e1]; ring⟩

/-! ### The sums -/

variable (Λ W) in
/-- Value of the word with number `id` in the table `W`. -/
noncomputable def wval₀ (id : ℕ) : ℝ := mwordInf ((dec 5 (W.code id)).map Λ)

theorem lowIds_prod (f p : ℕ) (h : lowIds f p = true) :
    digitProd (wval Λ W X) p = digitProd (wval₀ Λ W) p := by
  have h0 : wval₀ Λ W 0 = 1 := by
    rw [wval₀, Table.code, Table.get_zero]; simp [dec]
  induction f generalizing p with
  | zero => rw [Nat.eq_of_beq_eq_true h]; simp
  | succ f ih =>
    rw [lowIds, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · rw [Nat.eq_of_beq_eq_true h]; simp
    · rw [digitProd_step wval_zero, digitProd_step h0, ih _ h2, wval, codeOf, h1]; rfl

variable (Λ W Y) in
/-- Value of the sums `(m, E)` with the constants. -/
noncomputable def esVal (Es : List (ℕ × MwordPacked.Sum)) : ℝ :=
  (Es.map fun e => i1WB2Const e.1 * e.2.eval (keyVal Y (wval₀ Λ W))).sum

theorem subE_eval (n m : ℕ) (E : MwordPacked.Sum) (t : Tree) (K : Tree → Bool)
    (h : subE n m E t K = true) :
    ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) = t.eval (kval Λ W X Y) -
      n * (i1WB2Const m * E.eval (keyVal Y (wval₀ Λ W))) := by
  induction E generalizing t with
  | nil => exact ⟨t, h, by simp [MwordPacked.Sum.eval]⟩
  | cons key a b E ih =>
    change cond (Nat.blt key (2 ^ 84)) (cond (lowIds 5 (key / 16777216))
      (mwpForce (Nat.add key (Nat.mul (2 ^ 84) m)) fun key => mwpForce (Nat.mul n b) fun a' =>
        mwpForce (Nat.mul n a) fun b' =>
        t.ins key a' b' fun t => subE n m E t K) false) false = true at h
    simp only [mwpForce_eq, natAdd_eq, natMul_eq] at h
    cases h1 : Nat.blt key (2 ^ 84) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : lowIds 5 (key / 16777216) with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2, Bool.cond_true, Bool.cond_true] at h
        obtain ⟨t1, h5, e1⟩ := Tree.ins_eval (kval Λ W X Y) _ _ _ _ _ h
        obtain ⟨t', h7, e'⟩ := ih t1 h5
        refine ⟨t', h7, ?_⟩
        have h3 : key < 2 ^ 84 := by simpa using h1
        have h4 : (key + 2 ^ 84 * m) / 2 ^ 84 = m := by omega
        have h6 : (key + 2 ^ 84 * m) % 2 ^ 84 = key := by omega
        rw [e', e1, kval, h4, h6, keyVal, lowIds_prod 5 _ h2, ← keyVal, MwordPacked.Sum.eval]
        push_cast; ring

/-- **One prefactor.** -/
theorem unitChk_eval (hJ : JT.Ok Λ W X gl) (hG : GT.Ok Λ W X gv) {κ : ℕ → ℕ}
    {R : List (ℕ × ℕ × List I1B1Term)} {u : Unit} (h : unitChk JT GT κ R u = true) :
    576 * rowsVal Y gl gv κ R u.C = u.n * esVal Λ W Y u.Es := by
  obtain ⟨t1, h1, e1⟩ := addRows_eval (Y := Y) hJ hG _ _ _ _ _ h
  have key (Es : List (ℕ × MwordPacked.Sum)) (t : Tree) (K : Tree → Bool)
      (h : subEs u.n Es t K = true) : ∃ t', K t' = true ∧ t'.eval (kval Λ W X Y) =
        t.eval (kval Λ W X Y) - u.n * esVal Λ W Y Es := by
    induction Es generalizing t with
    | nil => exact ⟨t, h, by simp [esVal]⟩
    | cons e Es ih =>
      obtain ⟨t1, h5, e1⟩ := subE_eval (Λ := Λ) (W := W) (X := X) (Y := Y) _ _ _ _ _ h
      obtain ⟨t', h7, e'⟩ := ih t1 h5
      refine ⟨t', h7, ?_⟩
      rw [e', e1]
      simp only [esVal, List.map_cons, List.sum_cons]; ring
  obtain ⟨t2, h2, e2⟩ := key _ _ _ h1
  rw [Tree.eval_of_isNil _ h2, e1, Tree.eval] at e2
  linarith

/-! ### The prefactors -/

variable (U) in
/-- The prefactor of a row that belongs to the letter `x`. -/
noncomputable def pf (A : ℝ) (j k x : ℕ) : ℝ := if k = 1 then A else A * (U j - U x)⁻¹

theorem gluesV_nil : ∀ (L : List ℝ) (o : ℝ), gluesV o L [] = 1
  | [], _ => by simp [gluesV]
  | a :: L, o => by simp [gluesV, mwordGlueInf, mwordConv, gluesV_nil L a]

theorem h8V_exp (h0 : U 0 = 0) (L : List ℝ) (A : ℝ) {j k : ℕ} (w : List ℕ)
    (hne : k = 1 ∨ ∀ e ∈ expK j k w, U e.1 ≠ U j) :
    A * h8V L k (U j) (w.map U) = ((expK j k w).map fun e =>
      pf U A j k e.1 * sgn e.2.1 * gluesV 0 L (e.2.2.map U)).sum := by
  by_cases hk : k = 1
  · subst hk
    simp [h8V, expK, pf, sgn]
  · have hb : Nat.beq k 1 = false := beq_ne hk
    replace hne := hne.resolve_left hk
    rw [expK, hb, Bool.cond_false] at hne ⊢
    rw [h8V, ite_eq_right hk]
    have h1 : gluesV 0 L [] = 1 := gluesV_nil L 0
    induction w with
    | nil => simp [expW, h8V2, pf, hk, sgn, h0, h1]
    | cons x w ih =>
      rw [expW] at hne ⊢
      cases hx : Nat.beq x j with
      | true =>
        rw [hx, Bool.cond_true] at hne
        rw [Bool.cond_true, List.map_cons, h8V2, Nat.eq_of_beq_eq_true hx, ite_eq_left rfl]
        exact ih hne
      | false =>
        rw [hx, Bool.cond_false] at hne
        have hx' : U x ≠ U j := hne _ List.mem_cons_self
        rw [Bool.cond_false, List.map_cons, h8V2, ite_eq_right hx']
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf, ite_eq_right hk,
          sgn, Bool.false_eq_true, ite_false, ite_true]
        ring

variable (U) in
/-- The relations between the prefactors: for the letters `x` in `H`, `D` times the prefactor of a
row is the combination of the `e` with the coefficients in `Us`. -/
def PrefOk (D : ℝ) : List (ℝ × ℕ × ℕ × List I1B1Term) → List (ℝ × List (List (ℕ × ℕ × ℕ))) →
    List (List ℕ) → Prop
  | [], _, _ => True
  | ρ :: R, Us, H => (ρ.2.2.1 = 1 ∨ ∀ x ∈ H.headD [], U x ≠ U ρ.2.1) ∧
      (∀ x ∈ H.headD [], D * pf U ρ.1 ρ.2.1 ρ.2.2.1 x =
        (Us.map fun u => u.1 * cv (u.2.headD []) x).sum) ∧
      PrefOk D R (Us.map fun u => (u.1, u.2.tail)) H.tail

variable (U) in
/-- `PrefOk` for the row number `i`. -/
def RowOk (D : ℝ) (ρ : ℝ × ℕ × ℕ × List I1B1Term) (Us : List (ℝ × List (List (ℕ × ℕ × ℕ))))
    (H : List (List ℕ)) (i : ℕ) : Prop :=
  (ρ.2.2.1 = 1 ∨ ∀ x ∈ H.getD i [], U x ≠ U ρ.2.1) ∧
    ∀ x ∈ H.getD i [], D * pf U ρ.1 ρ.2.1 ρ.2.2.1 x =
      (Us.map fun u => u.1 * cv (u.2.getD i []) x).sum

theorem prefOk_of {D : ℝ} {R : List (ℝ × ℕ × ℕ × List I1B1Term)}
    {Us : List (ℝ × List (List (ℕ × ℕ × ℕ)))} {H : List (List ℕ)}
    (h : ∀ i, (hi : i < R.length) → RowOk U D R[i] Us H i) : PrefOk U D R Us H := by
  induction R generalizing Us H with
  | nil => trivial
  | cons ρ R ih =>
    have e0 {α : Type} (l : List (List α)) : l.getD 0 [] = l.headD [] := by cases l <;> rfl
    have e1 {α : Type} (l : List (List α)) (i : ℕ) : l.getD (i + 1) [] = l.tail.getD i [] := by
      cases l <;> simp
    have h0 := h 0 (Nat.succ_pos _)
    simp only [RowOk, e0] at h0
    refine ⟨h0.1, h0.2, ih fun i hi => ?_⟩
    have h1 : RowOk U D R[i] Us H (i + 1) := h (i + 1) (Nat.succ_lt_succ hi)
    simp only [RowOk, e1] at h1
    simpa only [RowOk, List.map_map, Function.comp_def] using h1

theorem sum_swap {α β : Type*} (l : List α) (m : List β) (f : α → β → ℝ) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

variable {Z : Finset ℝ} {S G : ℕ → ℝ} {s g D : ℝ} {κ : ℕ → ℕ}

theorem keyWord_yKey (hκ : ∀ i, 0 < κ i ∧ κ i < 64) (w : List ℕ) :
    keyWord (yKey κ w) = w.map κ := by
  induction w with
  | nil => simp [keyWord, yKey]
  | cons i w ih =>
    rw [keyWord, yKey, Nat.digits_add 64 (by norm_num) _ _ (hκ i).2 (.inl (hκ i).1.ne'),
      ← keyWord, ih, List.map_cons]

/-- The rows as combinations of the prefactors. -/
theorem rows_comb (h0 : U 0 = 0) (hκ : ∀ i, 0 < κ i ∧ κ i < 64)
    (hY : ∀ w : List ℕ, Y (w.map κ) = mword (w.map S) s)
    (R : List (ℝ × ℕ × ℕ × List I1B1Term)) (Us : List (ℝ × List (List (ℕ × ℕ × ℕ))))
    (H : List (List ℕ)) (hH : headsOk (R.map (·.2)) H = true) (hR : PrefOk U D R Us H) :
    D * (R.map fun ρ => ρ.1 * h8TabV Z U S G ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum =
      (Us.map fun u => u.1 * rowsVal Y (fun w => gluesV 0 (Z.sort (· ≤ ·)) (w.map U))
        (fun w => mword (w.map G) g) κ (R.map (·.2)) u.2).sum := by
  induction R generalizing Us H with
  | nil => simp [rowsVal]
  | cons ρ R ih =>
    rw [List.map_cons, headsOk, Bool.and_eq_true, List.all_eq_true] at hH
    obtain ⟨h1, h2, h3⟩ := hR
    have h4 := ih _ _ hH.2 h3
    simp only [List.map_map, Function.comp_def] at h4
    simp only [List.map_cons, List.sum_cons, rowsVal, mul_add, h4, List.sum_map_add]
    refine congrArg (· + _) ?_
    simp only [h8TabV, rowVal, ← List.sum_map_mul_left]
    rw [sum_swap]
    refine congrArg _ (List.map_congr_left fun c hc => ?_)
    have h5 : ∀ e ∈ expK ρ.2.1 ρ.2.2.1 c.2.2.1, e.1 ∈ H.headD [] := fun e he => by
      obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 (List.all_eq_true.1 (hH.1 c hc) e he)
      exact Nat.eq_of_beq_eq_true hxe ▸ hx
    have h6 := h8V_exp h0 (Z.sort (· ≤ ·)) ρ.1 c.2.2.1
      (h1.imp id fun h e he => h _ (h5 e he))
    calc _ = h8Coef S G s g c * (D * (ρ.1 * h8V (Z.sort (· ≤ ·)) ρ.2.2.1 (U ρ.2.1)
          (c.2.2.1.map U))) := by ring
      _ = _ := by
        rw [h6]
        simp only [← List.sum_map_mul_left]
        rw [sum_swap]
        refine congrArg _ (List.map_congr_left fun e he => ?_)
        have h7 := h2 _ (h5 e he)
        rw [keyWord_yKey hκ, hY]
        calc _ = h8Coef S G s g c * sgn e.2.1 * gluesV 0 (Z.sort (· ≤ ·)) (e.2.2.map U) *
              (D * pf U ρ.1 ρ.2.1 ρ.2.2.1 e.1) := by ring
          _ = _ := by
            rw [h7, ← List.sum_map_mul_left]
            refine congrArg _ (List.map_congr_left fun u _ => ?_)
            rw [h8Coef]; ring

/-- **From the tables to the packed sums.** `Us` is the list of prefactors `(e, u)`. -/
theorem link (h0 : U 0 = 0) (hκ : ∀ i, 0 < κ i ∧ κ i < 64)
    (hY : ∀ w : List ℕ, Y (w.map κ) = mword (w.map S) s)
    (hJ : JT.Ok Λ W X fun w => gluesV 0 (Z.sort (· ≤ ·)) (w.map U))
    (hG : GT.Ok Λ W X fun w => mword (w.map G) g)
    {R : List (ℝ × ℕ × ℕ × List I1B1Term)} {Us : List (ℝ × Unit)} {H : List (List ℕ)}
    (hH : headsOk (R.map (·.2)) H = true)
    (hR : PrefOk U D R (Us.map fun u => (u.1, u.2.C)) H)
    (hU : ∀ u ∈ Us, unitChk JT GT κ (R.map (·.2)) u.2 = true) :
    576 * D * (R.map fun ρ => ρ.1 * h8TabV Z U S G ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum =
      (Us.map fun u => u.1 * (u.2.n * esVal Λ W Y u.2.Es)).sum := by
  rw [mul_assoc, rows_comb h0 hκ hY R _ H hH hR, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun u hu => ?_)
  rw [← unitChk_eval hJ hG (hU u hu)]
  simp only [Function.comp_apply]; ring

end QED.ThreeLoopE.H8

end
