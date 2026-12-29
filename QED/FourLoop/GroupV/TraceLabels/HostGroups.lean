/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.FactorLines
public import QED.FourLoop.GroupV.TraceLabels.HostRows
public import QED.FourLoop.GroupV.TraceLabels.HostLists

/-! # Sums over a host with products of factors

A term is a coefficient times a product of factors. The terms with the same largest factor `x` are a
group: the lines of `x` are the sources, and the sum of the products of the other factors, the
*small* ones, gives their shifts.
* `table_of_register`: a small register is a list of labels; `small_value`: the list of a factor
  from those of its lines;
* `Group.table_value`: the list of the small products of a group, computed by the kernel;
* `line_source`: **a line of the largest factor as a source**; `host_sum_blocks`: **the terms of a
  host add up to the target**, where a term is a word with its own source or belongs to a group. -/

@[expose] public section

open Finset Polynomial QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt polyAt_nil polyAt_cons polyAt_mulP
    polyAt_addP polyAt_eqP mulP addP eqP
  scaleL polyAt_scaleL)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound.Groups
/-! ### Lists of labels -/
/-- Labels with polynomials in `d - 4`; the digit `i` of a label is its exponent plus 6. -/
abbrev LabelList := List (ℕ × List ℤ)
/-- The exponents of the labels `a` and `b` add up to those of `a + b - 0x66666666666666`. -/
def digitsFit (a b : ℕ) : Bool := (List.range 14).all fun i =>
  Nat.beq (digitAt (a + b - 28823037615171174) i + 6) (digitAt a i + digitAt b i)
/-- All products of the two lists have exponents that lie in the digits. -/
def okMul (A B : LabelList) : Bool := A.all fun a => B.all fun b => digitsFit a.1 b.1
/-- The product of two lists. -/
def mulTab (A B : LabelList) : LabelList := A.flatMap fun a => B.map fun b =>
    (a.1 + b.1 - 28823037615171174, mulP a.2 b.2)
/-- The product of several lists. -/
def prodT : List LabelList → LabelList
  | [] => [(28823037615171174, [1])]
  | A :: l => mulTab A (prodT l)
/-- All products in `prodT` have exponents that lie in the digits. -/
def okProd : List LabelList → Bool
  | [] => true
  | A :: l => okMul A (prodT l) && okProd l
/-- One more label in a list with rising labels. -/
def ins (e : ℕ × List ℤ) : LabelList → LabelList
  | [] => [e]
  | a :: A => bif Nat.beq e.1 a.1 then (a.1,
        addP e.2 a.2) :: A else bif Nat.blt e.1 a.1 then e :: a :: A else a :: ins e A
/-- The same list with rising labels, each once, without zeros. -/
def norm (A : LabelList) : LabelList := (A.foldr ins []).filter fun e => !e.2.all (· == 0)

section Values
variable {R : Type*} [CommRing R] (z : ℕ → Rˣ) (x : R)
/-- The value of a list with one more label. -/
theorem at_cons (e : ℕ × List ℤ) (A : LabelList) : listAt z x (e :: A) = polyAt e.2 x *
    (lab z e.1 : R) + listAt z x A := by
  rw [listAt, listAt, List.map_cons, List.sum_cons]
/-- The value of two lists one after the other. -/
theorem at_append (A B : LabelList) : listAt z x (A ++ B) = listAt z x A + listAt z x B := by
  rw [listAt, listAt, listAt, List.map_append, List.sum_append]
/-- The monomial of the product of two labels. -/
theorem lab_mul {a b : ℕ} (h : digitsFit a b = true) : lab z (a + b - 28823037615171174) = lab z a *
    lab z b := by
  rw [lab, lab, lab, ← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h i hi)
  rw [← zpow_add]; congr 1; omega
/-- The value of the product of two lists. -/
theorem at_mulT {A B : LabelList} (h : okMul A B = true) : listAt z x (mulTab A B) = listAt z x A *
    listAt z x B := by
  induction A with
  | nil => rw [mulTab, List.flatMap_nil, listAt, listAt, List.map_nil, List.sum_nil, zero_mul]
  | cons a A ih =>
    rw [okMul, List.all_cons, Bool.and_eq_true] at h
    have h1 : listAt z x (B.map fun b => (a.1 + b.1 - 28823037615171174, mulP a.2 b.2)) =
        polyAt a.2 x * (lab z a.1 : R) * listAt z x B := by
      rw [listAt, listAt, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      rw [Function.comp_apply, lab_mul z (List.all_eq_true.mp h.1 b hb), polyAt_mulP, Units.val_mul]
      ring
    rw [mulTab, List.flatMap_cons, at_append, h1, at_cons, add_mul, ← ih h.2, mulTab]
/-- The value after `ins`. -/
theorem at_ins (e : ℕ × List ℤ) (A : LabelList) : listAt z x (ins e A) = polyAt e.2 x *
    (lab z e.1 : R) + listAt z x A := by
  induction A with
  | nil => rw [ins, at_cons]
  | cons a A ih =>
    rw [ins]
    cases h1 : Nat.beq e.1 a.1 with
    | true => rw [Bool.cond_true, at_cons, at_cons, polyAt_addP, Nat.eq_of_beq_eq_true h1]; ring
    | false =>
      rw [Bool.cond_false]
      cases Nat.blt e.1 a.1 with
      | true => rw [Bool.cond_true, at_cons]
      | false => rw [Bool.cond_false, at_cons, ih, at_cons]; ring
/-- `norm` keeps the value. -/
theorem at_norm (A : LabelList) : listAt z x (norm A) = listAt z x A := by
  have h1 (B : LabelList) : listAt z x (B.filter fun e => !e.2.all (· == 0)) = listAt z x B := by
    induction B with
    | nil => rfl
    | cons e B ih =>
      cases h : e.2.all (· == 0) with
      | true =>
        have h2 : polyAt e.2 x = 0 := by
          have h3 : ∀ c : List ℤ, c.all (· == 0) = true → polyAt c x = 0 := fun c hc => by
            induction c with
            | nil => exact polyAt_nil x
            | cons u c ih =>
              rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
              rw [polyAt_cons, hc.1, ih hc.2, Int.cast_zero, mul_zero, add_zero]
          exact h3 _ h
        rw [List.filter_cons_of_neg (by simp [h]), ih, at_cons, h2, zero_mul, zero_add]
      | false => rw [List.filter_cons_of_pos (by simp [h]), at_cons, ih, at_cons]
  rw [norm, h1]
  induction A with
  | nil => rfl
  | cons e A ih => rw [List.foldr_cons, at_ins, ih, at_cons]
end Values

noncomputable section
variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
    {d : ℝ}
/-- **The list of a register**, by comparison with the number that the list gives. -/
theorem table_of_register {b : ℕ → ℕ} {n X : ℕ} {q : ℚ} {P : HostLabels}
    (h : (monomial b : HostLabels) * labelValue d (.cons 0 n X .nil) = (q : ℝ) • P) {M : List ℕ}
        {A : LabelList}
    (hM : (List.range 14).all (fun i => Nat.beq (b i) (M.getD i 0)) = true) {B D : ℕ} (hB : B < 30)
        (hD : D < 7)
    (hA : (okEntries M B D A && Nat.beq A.length n && Nat.beq (listNo M A) X) = true) : HasValue d A
        q P := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hA
  obtain ⟨⟨h1, h2⟩, h3⟩ := hA
  obtain ⟨-, -, h4⟩ := list_spec hB hD h1
  have h5 := h4 (scalar (d - 4)) (zVar labelCount)
  rw [listBlk, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, ← labelValue_eq] at h5
  have h6 : monomial b = ∏ i ∈ range 14, zVar labelCount i ^ M.getD i 0 := by
    rw [LastRegister.monomial_eq]
    exact prod_congr rfl fun i hi => by
      rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp hM i (List.mem_range.mpr (mem_range.mp hi)))]
  rw [HasValue, ← h, h5, h6, ← mul_assoc, Units.mul_inv, one_mul]

/-- **The list of a factor from the lists of its lines.** -/
theorem small_value {q : ℚ} {x : ReadingFactor} {As : List LabelList}
    (h : List.Forall₂ (fun A v => HasValue d A q (lineLabels mask D d x v)) As (factorWords x))
        {A : LabelList}
    (hA : norm As.flatten = A) : HasValue d A q (factorLabels mask D d x) := by
  rw [← hA, HasValue, at_norm, factorLabels_lines]
  clear hA
  generalize factorWords x = vs at h ⊢
  induction h with
  | nil => simp [listAt]
  | cons h1 _ ih => rw [List.flatten_cons, at_append, ih, h1, List.map_cons, List.sum_cons,
        smul_add]

/-! ### Terms with the same largest factor -/
/-- A small factor with its list `A`, which has the value `q` times the factor. -/
structure SmallFactor where
  x : ReadingFactor
  q : ℚ
  A : LabelList
/-- The list has this value. -/
def SmallFactor.Holds (mask : Fin 7 → Finset Photon) (D : Fin 5 → Fin 5 →
    MvPolynomial (Fin (4 + 7 + 3)) ℝ) (d : ℝ) (s : SmallFactor) : Prop :=
  HasValue d s.A s.q (factorLabels mask D d s.x)
/-- The small factor `j` of a host. -/
def smallAt (sm : List SmallFactor) (j : ℕ) : SmallFactor := sm.getD j ⟨.mass [] 0, 0, []⟩
/-- A term of a group: the term itself, the small factors in it, and the integer that belongs to its
coefficient. -/
structure GroupTerm where
  κ : ReadingTerm
  o : ℤ
  js : List ℕ
/-- The terms with the largest factor `x`; their list has the factor `q`. -/
structure Group where
  x : ReadingFactor
  q : ℚ
  ts : List GroupTerm
/-- The factors of each term are the small ones and the largest one, the integers fit to the
coefficients, and the exponents of the products lie in the digits. -/
def Group.ok (sm : List SmallFactor) (g : Group) : Bool := g.ts.all fun t =>
  decide ((t.js.map (fun j => (smallAt sm j).x) ++ [g.x]).Perm t.κ.2) &&
  decide ((t.o : ℚ) * (t.js.map fun j => (smallAt sm j).q).prod = g.q *
      (t.κ.1 * (t.κ.2.map ReadingFactor.ratUnit).prod)) &&
  okProd (t.js.map fun j => (smallAt sm j).A)
/-- The list of the small products of the group. -/
def Group.table (sm : List SmallFactor) (g : Group) : LabelList :=
  norm (g.ts.flatMap fun t => (prodT (t.js.map fun j => (smallAt sm j).A)).map fun e =>
      (e.1, scaleL t.o e.2))
variable (mask D d) in
/-- The value of the small products of the group. -/
def Group.rest (sm : List SmallFactor) (g : Group) : HostLabels := (g.ts.map fun t =>
  ((t.κ.1 * (t.κ.2.map ReadingFactor.ratUnit).prod : ℚ) : ℝ) • (t.js.map fun j =>
      factorLabels mask D d (smallAt sm j).x).prod).sum

/-- The small factor `j` has its value, also outside the list, where it is the empty list with `q =
0`. -/
theorem small_holds {sm : List SmallFactor} (h : ∀ s ∈ sm, s.Holds mask D d) (j : ℕ) :
    (smallAt sm j).Holds mask D d := by
  rw [smallAt, List.getD_eq_getElem?_getD]
  rcases h1 : sm[j]? with _ | s
  · rw [Option.getD_none, SmallFactor.Holds, HasValue, listAt, List.map_nil, List.sum_nil,
        Rat.cast_zero, zero_smul]
  · exact h s (List.mem_of_getElem? h1)
/-- The list of a product of small factors has the product as its value. -/
theorem prodT_value {sm : List SmallFactor} (h : ∀ s ∈ sm, s.Holds mask D d) {js : List ℕ}
    (hj : okProd (js.map fun j => (smallAt sm j).A) = true) : HasValue d
        (prodT (js.map fun j => (smallAt sm j).A))
      (js.map fun j => (smallAt sm j).q).prod (js.map fun j => factorLabels mask D d
          (smallAt sm j).x).prod := by
  induction js with
  | nil => exact val_one d
  | cons j js ih =>
    rw [List.map_cons, okProd, Bool.and_eq_true] at hj
    have h1 := ih hj.2
    have h2 := small_holds h j
    rw [SmallFactor.Holds] at h2
    rw [HasValue] at h1 h2 ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, prodT, at_mulT _ _ hj.1, h1, h2,
        List.prod_cons, List.prod_cons,
      smul_mul_smul_comm, Rat.cast_mul]
/-- **The list of a group has the value of its small products.** -/
theorem Group.table_value {sm : List SmallFactor} (h : ∀ s ∈ sm, s.Holds mask D d) {g : Group}
    (hg : g.ok sm = true) :
    HasValue d (g.table sm) g.q (g.rest mask D d sm) := by
  obtain ⟨x, q, ts⟩ := g
  rw [HasValue, Group.table, at_norm, Group.rest]
  rw [Group.ok] at hg
  induction ts with
  | nil => simp [listAt]
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hg
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hg
    have h4 := (prodT_value h h2).scale t.o
    rw [of_decide_eq_true h1, HasValue] at h4
    rw [List.flatMap_cons, at_append, ih h3, h4, List.map_cons, List.sum_cons, smul_add, smul_smul,
        Rat.cast_mul]
/-- The small products times the largest factor are the terms. -/
theorem Group.rest_mul {sm : List SmallFactor} {g : Group} (hg : g.ok sm = true) :
    g.rest mask D d sm * factorLabels mask D d g.x =
        ((g.ts.map (·.κ)).map (termLabels mask D d)).sum := by
  rw [Group.rest, ← List.sum_map_mul_right, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h1 := List.all_eq_true.mp hg t ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  have h2 := ((of_decide_eq_true h1.1.1).map (factorLabels mask D d)).prod_eq
  rw [Function.comp_apply, termLabels, ← h2, List.map_append, List.prod_append, List.map_map,
      List.map_singleton,
    List.prod_singleton, smul_mul_assoc]
  rfl
/-- **A line of the largest factor as a source**: the list of the group gives the shifts, the line
stands in the register. -/
theorem line_source {sm : List SmallFactor} (h : ∀ s ∈ sm, s.Holds mask D d) {g : Group}
    (hg : g.ok sm = true)
    {v : List (Word.Point 4)} {t : PackedTest.Blk} {M : ℕ → ℕ} {q' r : ℚ}
    (ht : (monomial M : HostLabels) * labelValue d t = (q' : ℝ) • lineLabels mask D d g.x v) {o : ℤ}
        {L : LabelList}
    (hL : okList M o (g.table sm) L = true) (hr : r = o * g.q * q') :
    factorOf d L * labelValue d t = (r : ℝ) • ((nine⁻¹ : HostLabelsˣ) *
        (g.rest mask D d sm * lineLabels mask D d g.x v)) := by
  have h1 : (o : HostLabels) = algebraMap ℝ HostLabels o := (map_intCast _ _).symm
  have h2 := Group.table_value h hg
  rw [HasValue, Algebra.smul_def] at h2
  rw [Algebra.smul_def] at ht
  rw [list_factor hL, h2, Algebra.smul_def, hr, Rat.cast_mul, Rat.cast_mul, Rat.cast_intCast,
      map_mul, map_mul, h1, Units.val_mul]
  linear_combination ((nine⁻¹ : HostLabelsˣ) : HostLabels) * algebraMap ℝ HostLabels o *
      algebraMap ℝ HostLabels g.q *
    g.rest mask D d sm * ht

/-! ### The sum over a host -/
/-- A term with its own source, or a group. -/
inductive Block where
  | word (κ : ReadingTerm)
  | group (g : Group)
/-- The terms of a block. -/
def Block.terms : Block → List ReadingTerm
  | .word κ => [κ]
  | .group g => g.ts.map (·.κ)
/-- The test of a block. -/
def Block.ok (sm : List SmallFactor) : Block → Bool
  | .word _ => true
  | .group g => g.ok sm
variable (mask D d) in
/-- What the sources of the block stand for: the term, or one value for each line of the largest
factor. -/
def Block.values (sm : List SmallFactor) : Block → List HostLabels
  | .word κ => [termLabels mask D d κ]
  | .group g => (factorWords g.x).map fun v => g.rest mask D d sm * lineLabels mask D d g.x v
/-- **The sources of all blocks together are the terms of all blocks.** -/
theorem blocks_sum {sm : List SmallFactor} {bs : List Block} (hb : bs.all (Block.ok sm) = true) :
    (bs.flatMap (Block.values mask D d sm)).sum =
        ((bs.flatMap Block.terms).map (termLabels mask D d)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hb
    rw [List.flatMap_cons, List.flatMap_cons, List.sum_append, List.map_append, List.sum_append,
        ih hb.2]
    congr 1
    cases b with
    | word κ => rfl
    | group g => rw [Block.values, List.sum_map_mul_left, ← factorLabels_lines,
          Block.terms]; exact Group.rest_mul hb.1

/-- **The terms of a host add up to the stored target**, with products of factors in groups. The
conclusion is the one of `host_sum_rows`. -/
theorem host_sum_blocks {C : List (Fin 17 × ReadingTerm)} {B : TargetRows.Data} {k : Fin 17}
    {T : Table} {rs : List ℕ} {N : ℕ} (hr : (rs.all fun j => okReg N (T.reg j)) = true)
    {t b p n : ℕ} {es : PackedTest.NL} (hb : 23 ≤ b ∧ b < 30) (hT : T.reg t =
        (b, 6, PackedTest.rowBlk p n es (B.B k)))
    (hB : PackedTest.okRows p n es (B.B k) = true) {e : ℕ} (he : (T.reg e).2.2 = .nil)
    {ps : List Part} (ht : Tested T ps) {gs : Sources} {m : ℕ} (hm : m ≠ 0)
    (h : okHost (t :: rs) ps e (gs ++ [(t, [(0, [-(m : ℤ)])])]) = true)
    {sm : List SmallFactor} {bs : List Block} (hG : bs.all (Block.ok sm) = true)
    (hC : ((C.filter fun κ => κ.1 = k).map Prod.snd).Perm (bs.flatMap Block.terms))
    (hP : List.Forall₂ (fun g P => factorOf d g.2 * labelValue d (T.reg g.1).2.2 =
      ((16 * m : ℚ) : ℝ) • ((nine⁻¹ : HostLabelsˣ) * P)) gs
          (bs.flatMap (Block.values (hostPhotons k) (hostDots k) d sm))) :
    ((C.filter fun κ => κ.1 = k).map fun κ => termLabels (hostPhotons κ.1) (hostDots κ.1) d κ.2).sum
        =
      targetOnHost hostLabels B.coefficientsOf (fun _ => [1]) k d := by
  obtain ⟨h1, h2, h3⟩ := target_spec hB
  have hR : ∀ j ∈ t :: rs, T.Fine j ∧ Keyed Low (T.st j) := fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [Table.Fine, Table.st, hT]; exact ⟨⟨hb.2, by norm_num, h1 b hb.1⟩, h2⟩
    · exact okRegs_spec hr j hj
  have h4 := host_rows hR ht he hm h hP (A := B.rows k) (by rw [hT, labelValue_eq, h3]; rfl)
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm), blocks_sum hG] at h4
  have hC' : ((C.filter fun κ => κ.1 = k).map Prod.snd).Perm [bs.flatMap Block.terms].flatten := by
    rwa [List.flatten_singleton]
  rw [host_terms hC' d, List.flatten_singleton]
  exact host_value B k h4
end
end QED.FourLoop.LineTrace.PackedSound.Groups
