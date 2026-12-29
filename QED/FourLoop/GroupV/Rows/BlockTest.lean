/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.ProductTest
public import QED.FourLoop.GroupV.Rows.StoredMatrix
import Mathlib.Tactic.FieldSimp

/-!
# The test of a block of rows for the change of the functions, `S' + S A = A' S`

The functions `G k` of the path solve the stored system `A`, that is `e k * G k' = ∑ j, m k j * G j`
with polynomials `e k` and `m k j`. The matrix `S` gives the functions `H i = ∑ k, S i k * G k` of a
row. The system `A'` of the row has the leading polynomials `lead i` and the coefficients
`coef i k`. For each row `i` of `S` there are polynomials `w`, `P` and `a k` with

* `P = w * lead i` and `a k * e k = P * S i k`;
* `∑ k, a k * m k j + P * S' i j = w * ∑ k, coef i k * S k j` for each `j`.

A block of rows is tested together: for each `j` the identities of its rows are one identity between
linear forms, in which the local number of the row is the column. `changeColumnTest` is the test of
a column for a block, and `changeColumnTest_sound` says what it proves for each row.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage.Leg hiding zeroL
open QED.FourLoop.Passage.Packed (scaleL evp_scaleL)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

variable {β γ : Type}

/-- The rows of a block: `i`, the local number, `w`, `P`. -/
abbrev BlockRows := List (ℕ × ℕ × List ℤ × List ℤ)

/-- An entry of `S`: denominator and numerators. -/
abbrev MatrixEntry := ℕ × List ℤ

/-- The products `P * S i j`. -/
def addEntry (X D E d : ℕ) (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) :
    Accumulator → Accumulator :=
  addProduct X D E (scaleL (Int.negOfNat (Nat.div d g.1)) g.2) [(r.1, r.2.2)]

/-- The products `a k * m k j`. -/
def addSystem (X D E : ℕ) (f : Form) (ps : List (List ℤ)) : Accumulator → Accumulator :=
    addNonempty X D E (ps.getD 0 []) f

/-- The products `P * S' i j`. -/
def addDerivative (X D E d : ℕ) (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) :
    Accumulator → Accumulator :=
  addProduct X D E (scaleL (Int.ofNat (Nat.div d g.1)) (derL g.2)) [(r.1, r.2.2)]

/-- The products `w * coef i k * S k j`. -/
def addRowSystem (X D E d : ℕ) (g : MatrixEntry) (r : ℕ × List ℤ × List ℤ) (ps : List (List ℤ)) :
    Accumulator → Accumulator :=
  addProduct X D E (ps.getD 0 []) [(r.1, scaleL (Int.negOfNat (Nat.div d g.1))
    (Packed.mulL r.2.1 g.2))]

/-- The same products in a list. -/
def consRowSystem (d : ℕ) (g : MatrixEntry) (r : ℕ × List ℤ × List ℤ) (ps : List (List ℤ))
    (c : Cmb) : Cmb :=
  (scaleL (1 : ℕ) (ps.getD 0 []), [(r.1, scaleL (Int.negOfNat (Nat.div d g.1))
    (Packed.mulL r.2.1 g.2))]) :: c

/-- One step for each entry. -/
def foldEntries (F : ℕ × MatrixEntry → β → β) (c : β) (col : List (ℕ × MatrixEntry)) : β :=
    List.rec c (fun e _ ih => F e ih) col

/-- One more entry. -/
private theorem foldEntries_cons (F : ℕ × MatrixEntry → β → β) (c : β) (e : ℕ × MatrixEntry)
    (col : List (ℕ × MatrixEntry)) :
    foldEntries F c (e :: col) = F e (foldEntries F c col) := rfl

/-- The data of a column of `S`: a common denominator, the entries. -/
abbrev ColumnData := ℕ × List (ℕ × MatrixEntry)

/-- **The test of the column `j`** for the rows `rs` with the multipliers `af`. The column `k` of
the system of the row is `G k`, `f` is the column `j` of the system along the path, and `c` is the
column `j` of `S`; `z = (B, D)` are the sizes of the numbers. -/
def changeColumnTest (G : ℕ → Col) (rs : BlockRows) (af : List (ℕ × Form)) (f : Col) (z : ℕ × ℕ)
    (c : ColumnData) (j : ℕ) : Bool :=
  bindN z.2 fun D => bindN c.1 fun d => bindN (Nat.succ (Nat.pow 2 z.1)) fun X =>
    bindN (Nat.pow X D) fun E =>
    and (addNonempty X D E (f.e.getD 0 []) (formAt af j)
      (scaled d (foldMatching (addEntry X D E d) (finalTest X) rs c.2)) 0 0 0)
      (foldMatching (addSystem X D E) (scaled d
        (foldMatching (addDerivative X D E d)
          (foldEntries (fun e k => foldMatching (addRowSystem X D E d e.2) k rs (G e.1).ent)
            (finalTest X) c.2) rs c.2)) af f.ent 0 0 0)

/-- The local numbers are `q, q + 1, ...`. -/
def localNumbersTest (rs : BlockRows) : ℕ → Bool :=
    List.rec (fun _ => true) (fun r _ ih q => and (Nat.beq r.2.1 q) (ih (Nat.succ q))) rs

/-- In a sum over the rows of a block one local number counts. -/
private theorem sum_localNumber (H : ℕ × ℕ × List ℤ × List ℤ → ℝ) :
    ∀ {rs : BlockRows} {a : ℕ}, localNumbersTest rs a = true → ∀ {q : ℕ} (hq : q < rs.length),
    (rs.map fun r => if r.2.1 = a + q then H r else 0).sum = H rs[q] := by
  have h0 : ∀ (rs : BlockRows) (a b : ℕ), localNumbersTest rs a = true → b < a →
      (rs.map fun r => if r.2.1 = b then H r else 0).sum = 0 := by
    intro rs
    induction rs with
    | nil => intros; rfl
    | cons r rs ih =>
      intro a b h hb
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      have h1 : r.2.1 = a := Nat.eq_of_beq_eq_true h1
      rw [List.map_cons, List.sum_cons, ih _ _ h2 (by omega), ite_eq_right (by omega), add_zero]
  intro rs
  induction rs with
  | nil => intro a _ q hq; simp at hq
  | cons r rs ih =>
    intro a h q hq
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 : r.2.1 = a := Nat.eq_of_beq_eq_true h1
    rw [List.map_cons, List.sum_cons]
    cases q with
    | zero => rw [add_zero, h0 _ _ _ h2 (Nat.lt_succ_self a), ite_eq_left h1, add_zero]; rfl
    | succ q =>
      rw [ite_eq_right (by omega), zero_add, show a + (q + 1) = a.succ + q by omega]
      exact ih h2 (by simpa using hq)

/-- The value of an entry of `S`. -/
def entryValue (x : ℝ) (g : MatrixEntry) : ℝ := evp g.2 x / g.1
/-- The value of its derivative. -/
def entryDerivValue (x : ℝ) (g : MatrixEntry) : ℝ := evp (derL g.2) x / g.1

/-- The denominators divide `d`. -/
def denominatorsTest (d : ℕ) (col : List (ℕ × MatrixEntry)) : Bool :=
  List.rec true (fun e _ ih => and (Nat.beq (Nat.mul (Nat.div d e.2.1) e.2.1) d) ih) col

/-- The quotients of the common denominator by the denominators. -/
private theorem cast_div_of_denominatorsTest {d : ℕ} (hd : d ≠ 0) {col : List (ℕ × MatrixEntry)}
    (h : denominatorsTest d col = true) : ∀ e ∈ col, ((Nat.div d e.2.1 : ℕ) : ℝ) = d / e.2.1 := by
  induction col with
  | nil => simp
  | cons e col ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine List.forall_mem_cons.2 ⟨?_, ih h2⟩
    have h3 : ((Nat.div d e.2.1 : ℕ) : ℝ) * e.2.1 = d := by exact_mod_cast Nat.eq_of_beq_eq_true h1
    have h4 : (e.2.1 : ℝ) ≠ 0 := fun h => hd (by rw [h, mul_zero] at h3; exact_mod_cast h3.symm)
    rw [eq_div_iff h4]; exact h3

/-- The sum over the rows of a block, in which the row `q` counts. -/
private theorem sum_blockRow {rs : BlockRows} (hn : localNumbersTest rs 0 = true) {q : ℕ}
    (hq : q < rs.length) (ent : List (ℕ × γ)) (v : ℕ × List ℤ × List ℤ → γ → ℝ) :
    (rs.map fun p => (findEntry p.1 ent).elim 0 fun g => if p.2.1 = q then v p.2 g else 0).sum =
      (findEntry rs[q].1 ent).elim 0 (v rs[q].2) := by
  rw [← sum_localNumber (fun r => (findEntry r.1 ent).elim 0 (v r.2)) hn hq, zero_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  cases findEntry r.1 ent <;> simp

/-- **What the test of a column says for the row `q` of the block.** -/
theorem changeColumnTest_sound {G : ℕ → Col} {rs : BlockRows} {af : List (ℕ × Form)} {f : Col}
    {z : ℕ × ℕ} {c : ColumnData} {j : ℕ} (h : changeColumnTest G rs af f z c j = true)
    (hrs : Increasing rs) (hn : localNumbersTest rs 0 = true) (haf : Increasing af)
    (hcol : Increasing c.2) (hent : Increasing f.ent) (hG : ∀ e ∈ c.2, Increasing (G e.1).ent)
    (hd : c.1 ≠ 0) (hdens : denominatorsTest c.1 c.2 = true) {q : ℕ} (hq : q < rs.length) (x : ℝ) :
    evp (f.e.getD 0 []) x * formPart q x (formAt af j) = evp rs[q].2.2.2 x *
      (findEntry rs[q].1 c.2).elim 0 (entryValue x) ∧
    (af.map fun p => formPart q x p.2 * evp (entL p.1 f.ent) x).sum +
        evp rs[q].2.2.2 x * (findEntry rs[q].1 c.2).elim 0 (entryDerivValue x) =
      evp rs[q].2.2.1 x * (c.2.map fun e => evp (entL rs[q].1 (G e.1).ent) x *
        entryValue x e.2).sum := by
  obtain ⟨B, D⟩ := z
  obtain ⟨d, col⟩ := c
  simp only [changeColumnTest, bindN_eq] at h
  generalize Nat.succ (Nat.pow 2 B) = X at h
  have hE : X ^ D ≤ Nat.pow X D := le_rfl
  generalize Nat.pow X D = E at h hE
  change d ≠ 0 at hd
  change denominatorsTest d col = true at hdens
  change Increasing col at hcol
  change ∀ e ∈ col, Increasing (G e.1).ent at hG
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have hdn := cast_div_of_denominatorsTest hd hdens
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hneg (g : MatrixEntry) (x : ℝ) : ((Int.negOfNat (Nat.div d g.1) : ℤ) : ℝ) =
      -((Nat.div d g.1 : ℕ) : ℝ) := by
    rw [Int.negOfNat_eq]; push_cast; rfl
  constructor
  · have h3 := ((foldMatching_rel (R := Proves X D E 1) (F := addEntry X D E d)
      (F' := fun (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) c =>
        (scaleL (1 : ℕ) (scaleL (Int.negOfNat (Nat.div d g.1)) g.2), [(r.1, r.2.2)]) :: c)
      (fun r g k c hk => hk.cons _ _) Proves.of_finalTest rs col).scale d).cons_nonempty
        (f.e.getD 0 []) (formAt af j)
    have h4 : productsPart q x _ = 0 := h3.sum_eq_zero hE h1 x _
    rw [productsPart_consNonempty, value_foldMatching (μ := productsPart q x) (v :=
      fun (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) =>
      if r.1 = q then -((Nat.div d g.1 : ℕ) : ℝ) * evp g.2 x * evp r.2.2 x else 0) (fun r g c => by
        rw [productsPart_cons, formPart_single, evp_scaleL, evp_scaleL, hneg g x]
        split_ifs <;> simp) _ hrs hcol, sum_blockRow hn hq col
          (fun r g => -((Nat.div d g.1 : ℕ) : ℝ) * evp g.2 x * evp r.2.2 x), evp_scaleL] at h4
    have h5 : productsPart q x [] = 0 := rfl
    rw [h5, add_zero] at h4
    refine mul_left_cancel₀ hd' ?_
    cases h6 : findEntry rs[q].1 col with
    | none =>
      rw [h6] at h4
      simp only [Option.elim_none, Int.cast_natCast] at h4 ⊢
      linear_combination h4
    | some g =>
      rw [h6] at h4
      simp only [Option.elim_some, Int.cast_natCast, hdn _ (mem_of_findEntry h6),
        entryValue] at h4 ⊢
      linear_combination h4
  · have h3 : Proves X D E 1 (foldEntries (fun e k => foldMatching (addRowSystem X D E d e.2) k rs
      (G e.1).ent) (finalTest X) col)
        (foldEntries (fun e k => foldMatching (consRowSystem d e.2) k rs (G e.1).ent) [] col) := by
      clear h h1 h2 hdens hcol hG hdn
      induction col with
      | nil => exact Proves.of_finalTest
      | cons e col ih =>
        rw [foldEntries_cons, foldEntries_cons]
        exact foldMatching_rel (F := addRowSystem X D E d e.2) (F' :=
          consRowSystem d e.2) (fun r g k c hk => hk.cons _ _) ih rs (G e.1).ent
    have h4 := foldMatching_rel (R := Proves X D E d) (F := addSystem X D E)
      (F' := fun (f : Form) (ps : List (List ℤ)) c => consNonempty (scaleL d (ps.getD 0 [])) f c)
        (fun r g k c hk => hk.cons_nonempty _ _)
      ((foldMatching_rel (R := Proves X D E 1) (F := addDerivative X D E d)
        (F' := fun (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) c =>
          (scaleL (1 : ℕ) (scaleL (Int.ofNat (Nat.div d g.1)) (derL g.2)), [(r.1, r.2.2)]) :: c)
        (fun r g k c hk => hk.cons _ _) h3 rs col).scale d) af f.ent
    have h5 : productsPart q x _ = 0 := h4.sum_eq_zero hE h2 x _
    have h6 : productsPart q x (foldEntries (fun e k => foldMatching (consRowSystem d e.2) k rs
        (G e.1).ent) [] col) =
        -(d * (evp rs[q].2.2.1 x * (col.map fun e =>
          evp (entL rs[q].1 (G e.1).ent) x * entryValue x e.2).sum)) := by
      clear h h1 h2 h3 h4 h5 hdens hcol
      induction col with
      | nil => simp [foldEntries, productsPart, Cmb.sum]
      | cons e col ih =>
        obtain ⟨h7, h8⟩ := List.forall_mem_cons.1 hdn
        obtain ⟨h9, h10⟩ := List.forall_mem_cons.1 hG
        rw [foldEntries_cons, value_foldMatching (μ := productsPart q x) (v :=
          fun (r : ℕ × List ℤ × List ℤ) (ps : List (List ℤ)) =>
          if r.1 = q then evp (ps.getD 0 []) x *
            (-((Nat.div d e.2.1 : ℕ) : ℝ) * (evp r.2.1 x * evp e.2.2 x)) else 0)
          (fun r g c => by
            rw [consRowSystem, productsPart_cons, formPart_single, evp_scaleL, evp_scaleL,
              Packed.evp_mulL, hneg e.2 x]
            split_ifs <;> simp) _ hrs h9, sum_blockRow hn hq (G e.1).ent
              (fun r ps => evp (ps.getD 0 []) x *
              (-((Nat.div d e.2.1 : ℕ) : ℝ) * (evp r.2.1 x * evp e.2.2 x))), findEntry_entL,
              ih h10 h8, List.map_cons, List.sum_cons, h7, entryValue]
        ring
    rw [value_foldMatching (μ := productsPart q x) (v :=
      fun (f : Form) (ps : List (List ℤ)) => evp (ps.getD 0 []) x * (d * formPart q x f))
      (fun f ps c => by rw [productsPart_consNonempty, evp_scaleL]; push_cast; ring) _ haf hent,
      value_foldMatching (μ := productsPart q x) (v :=
        fun (r : ℕ × List ℤ × List ℤ) (g : MatrixEntry) =>
        if r.1 = q then ((Nat.div d g.1 : ℕ) : ℝ) * evp (derL g.2) x *
          evp r.2.2 x else 0) (fun r g c => by
          rw [productsPart_cons, formPart_single, evp_scaleL, evp_scaleL]
          split_ifs <;> simp) _ hrs hcol, sum_blockRow hn hq col
            (fun r g => ((Nat.div d g.1 : ℕ) : ℝ) * evp (derL g.2) x * evp r.2.2 x), h6] at h5
    have h7 : (af.map fun p => (findEntry p.1 f.ent).elim 0 fun ps =>
        evp (ps.getD 0 []) x * (d * formPart q x p.2)).sum =
        d * (af.map fun p => formPart q x p.2 * evp (entL p.1 f.ent) x).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      rw [findEntry_entL]; ring
    rw [h7] at h5
    refine mul_left_cancel₀ hd' ?_
    cases h8 : findEntry rs[q].1 col with
    | none =>
      rw [h8] at h5
      simp only [Option.elim_none] at h5 ⊢
      linear_combination h5
    | some g =>
      rw [h8] at h5
      simp only [Option.elim_some, hdn _ (mem_of_findEntry h8), entryDerivValue] at h5 ⊢
      linear_combination h5

end

end QED.FourLoop.GroupV.Rows
