/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostGroups

/-!
# The test of a sum over a host for long lists of notes

`okHost` calls itself once for each term of a step and once for each note before it gives a first
answer. With some thousand notes the kernel refuses this as too deep. `okHostFast` gives its
lists entry by entry. It multiplies nothing by 1, and it looks for the registers and the shifts in
the notes, where each register occurs once.

* `timesFast_eq`: the product with the polynomial of a term of the program;
* `hsumFast_eq`, `hpartsFast_eq`: the run on formal sums;
* `glueFast_eq`: the sum of equal neighbours;
* `all_glue`, `all_same`: a condition on registers and shifts is the same for equal formal sums;
* `okHost_of_fast`: **the fast test gives the test `okHost`**.
-/

@[expose] public section

open QED.FourLoop.LineTrace (addP mulP eqP)

namespace QED.FourLoop.LineTrace.PackedSound

/-! ### The product with 1 -/

/-- Adding the empty list on the right changes nothing. -/
theorem addP_nil (a : List ℤ) : addP a [] = a := by cases a <;> rfl
/-- Zeros added to a list that is not longer only fill it up. -/
theorem addP_zeros (l : List ℤ) (k : ℕ) :
    addP l (List.replicate (l.length + k) 0) = l ++ List.replicate k 0 := by
  induction l with
  | nil => simp [addP]
  | cons x l ih => simp [addP, Nat.succ_add, List.replicate_succ, ih]
/-- The product with `1 + 0 x + 0 x ^ 2` has two more zeros. -/
theorem mulP_one (a : ℤ) (l : List ℤ) : mulP [1, 0, 0] (a :: l) = a :: (l ++ [0, 0]) := by
  have h0 (l : List ℤ) : l.map (fun y => (0 : ℤ) * y) = List.replicate l.length 0 := by simp
  have h1 := addP_zeros (List.replicate l.length 0) 1
  have h2 := addP_zeros l 2
  rw [List.length_replicate, List.replicate_append_replicate] at h1
  simp only [mulP, h0, List.length_cons, List.replicate_succ, addP, addP_nil, List.map_cons,
    add_zero, one_mul, List.map_id'] at h1 h2 ⊢
  rw [h1]; exact congrArg _ h2
/-- The product with the polynomial `p - r` of a term of the program. -/
def timesFast (p r : ℕ) : List ℤ → List ℤ
  | [] => mulP (polyL p r) []
  | a :: l => if p = 1 ∧ r = 0 then a :: (l ++ [0, 0]) else mulP (polyL p r) (a :: l)
/-- The fast product is the product. -/
theorem timesFast_eq (p r : ℕ) (c : List ℤ) : timesFast p r c = mulP (polyL p r) c := by
  cases c with
  | nil => rfl
  | cons a l =>
    rw [timesFast]
    split_ifs with h
    · rw [h.1, h.2, show polyL 1 0 = [1, 0, 0] by decide, mulP_one]
    · rfl

/-! ### The run on formal sums -/

/-- Only shifts of the keys. -/
def isShift : PackedTest.Ins → Bool
  | .mon mask val dn _ => decide (mask = 0 ∧ val = 0 ∧ dn = 0)
  | _ => false
/-- The terms of one summand of a step, if it only shifts the keys. -/
def shifted (L : List (List HT)) (p r : ℕ) (i : PackedTest.Ins) (j : ℕ) : List HT :=
  match i with
  | .mon _ _ _ s => (L.getD j []).map fun t => (t.1, t.2.1 + s, timesFast p r t.2.2)
  | _ => []
/-- All summands only shift the keys. -/
def allShifts : PackedTest.Sum → Bool
  | .nil => true
  | .cons _ _ i _ tl => isShift i && allShifts tl
/-- The terms of a step, one summand after the other. -/
def allTerms (L : List (List HT)) : PackedTest.Sum → List HT
  | .nil => []
  | .cons p r i j tl => shifted L p r i j ++ allTerms L tl
/-- The sum of a step. -/
def hsumFast (L : List (List HT)) (s : PackedTest.Sum) : Option (List HT) :=
  if allShifts s then some (allTerms L s) else none

/-- The terms of a summand, if it only shifts the keys. -/
theorem hterm_eq (L : List (List HT)) (p r : ℕ) (i : PackedTest.Ins) (j : ℕ) :
    hterm L p r i j = if isShift i then some (shifted L p r i j) else none := by
  cases i <;> simp [hterm, isShift, shifted, timesFast_eq]
/-- The fast sum of a step is the sum. -/
theorem hsumFast_eq (L : List (List HT)) (s : PackedTest.Sum) : hsumFast L s = hsum L s := by
  induction s with
  | nil => rfl
  | cons p r i j tl ih =>
    rw [hsum, hterm_eq, ← ih, hsumFast, hsumFast, allShifts, allTerms]
    cases isShift i <;> cases allShifts tl <;> simp

/-- The steps of a part. -/
def hprogFast : PackedTest.LP → List (List HT) → Option (List (List HT))
  | .nil, L => some L
  | .st _ _ _ _ s _ tl, L => (hsumFast L s).bind fun a => hprogFast tl (a :: L)
  | .rel _ _ _, _ => none
/-- The fast steps of a part are the steps. -/
theorem hprogFast_eq (q : PackedTest.LP) (L : List (List HT)) : hprogFast q L = hprog q L := by
  induction q generalizing L with
  | nil => rfl
  | st _ _ _ _ s _ tl ih => simp only [hprogFast, hprog, hsumFast_eq, ih]
  | rel => rfl
/-- The run through the parts. -/
def hpartsFast : List Part → List (ℕ × List HT) → Option (List (ℕ × List HT))
  | [], S => some S
  | p :: l, S => (hstart S p.start).bind fun R => if p.N ≤ 2 ^ PackedTest.K then
      (hprogFast p.prog R).bind fun R' =>
        hpartsFast l ((p.first :: p.ends).map (fun x => (x.2, R'.getD x.1 [])) ++ S) else none
/-- The fast run through the parts is the run. -/
theorem hpartsFast_eq (ps : List Part) (S : List (ℕ × List HT)) :
    hpartsFast ps S = hparts ps S := by
  induction ps generalizing S with
  | nil => rfl
  | cons p l ih => simp only [hpartsFast, hparts, hprogFast_eq, ih]

/-! ### Equal neighbours -/

/-- The term `t` before the others: it takes up the next ones with the same register and shift. -/
def glueFrom (t : HT) : List HT → List HT
  | [] => [t]
  | t' :: l => if t.1 = t'.1 ∧ t.2.1 = t'.2.1 then glueFrom (t.1, t.2.1, addP t.2.2 t'.2.2) l
      else t :: glueFrom t' l
/-- Neighbours with the same register and the same shift are added. -/
def glueFast : List HT → List HT
  | [] => []
  | t :: l => glueFrom t l

/-- The addition of polynomials is associative. -/
theorem addP_assoc (a b c : List ℤ) : addP (addP a b) c = addP a (addP b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      cases c with
      | nil => simp only [addP_nil]
      | cons z c => simp only [addP, ih, add_assoc]
/-- A polynomial added to the first term is added to the first term of the result. -/
theorem glueFrom_add (l : List HT) (r s : ℕ) (q : List ℤ) : ∃ (q' : List ℤ) (l' : List HT),
    ∀ p, glueFrom (r, s, addP p q) l = (r, s, addP p q') :: l' := by
  induction l generalizing q with
  | nil => exact ⟨q, [], fun p => rfl⟩
  | cons t l ih =>
    by_cases h : r = t.1 ∧ s = t.2.1
    · obtain ⟨q', l', h1⟩ := ih (addP q t.2.2)
      exact ⟨q', l', fun p => by simp only [glueFrom, ite_eq_left h, addP_assoc, h1]⟩
    · exact ⟨q, glueFrom t l, fun p => by simp only [glueFrom, ite_eq_right h]⟩
/-- Adding equal neighbours from the front gives the same list as `glue`. -/
theorem glueFrom_eq (t : HT) (l : List HT) : glueFrom t l = glue (t :: l) := by
  induction l generalizing t with
  | nil => rfl
  | cons t' l ih =>
    obtain ⟨r, s, q⟩ := t'
    obtain ⟨q', l', h⟩ := glueFrom_add l r s q
    have h0 : glue ((r, s, q) :: l) = (r, s, q') :: l' := by rw [← ih]; exact h []
    rw [glue, h0, glueFrom]
    by_cases h1 : t.1 = r ∧ t.2.1 = s
    · simp only [ite_eq_left h1]
      rw [h1.1, h1.2]; exact h _
    · simp only [ite_eq_right h1]
      rw [ih, h0]
/-- The fast sum of equal neighbours is the sum. -/
theorem glueFast_eq (l : List HT) : glueFast l = glue l := by
  cases l with
  | nil => rfl
  | cons t l => exact glueFrom_eq t l

/-! ### Conditions on the registers and shifts -/

variable {f : ℕ → ℕ → Bool}
/-- A condition on registers and shifts holds for the glued list if and only if it holds before. -/
theorem all_glue (c : List HT) :
    ((glue c).all fun t => f t.1 t.2.1) = c.all fun t => f t.1 t.2.1 := by
  induction c with
  | nil => rfl
  | cons t l ih =>
    rw [List.all_cons, ← ih, glue]
    split
    · next h => rw [h]; rfl
    · next t' l' h =>
      rw [h]
      split_ifs with h1
      · rw [List.all_cons, List.all_cons, h1.1, h1.2, ← Bool.and_assoc, Bool.and_self]
      · rw [List.all_cons]
/-- Lists that are the same for `sameH` agree in every such condition. -/
theorem all_same {a b : List HT} (h : sameH a b = true) :
    (a.all fun t => f t.1 t.2.1) = b.all fun t => f t.1 t.2.1 := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons t b => cases h
  | cons t a ih => cases b with
    | nil => cases h
    | cons t' b =>
      rw [sameH, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.all_cons, List.all_cons, ih h.2, h.1.1.1, h.1.1.2]

/-! ### The test -/

/-- The registers of the sources are tested ones, and the shifts have the right form. -/
def okNotes (rs : List ℕ) (gs : Sources) : Bool :=
  gs.all fun g => rs.contains g.1 && g.2.all fun y => Nat.beq (y.1 &&& highs) 0
/-- The test of the notes gives the condition for all terms of the sources. -/
theorem okNotes_flat {rs : List ℕ} {gs : Sources} (h : okNotes rs gs = true) :
    ((flat gs).all fun t => rs.contains t.1 && Nat.beq (t.2.1 &&& highs) 0) = true := by
  refine List.all_eq_true.mpr fun t ht => ?_
  obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h g hg)
  exact Bool.and_eq_true_iff.mpr ⟨h1.1, List.all_eq_true.mp h1.2 y hy⟩
/-- The test of a sum over a host, entry by entry. -/
def okHostFast (rs : List ℕ) (ps : List Part) (e : ℕ) (gs : Sources) : Bool :=
  okNotes rs gs && match hpartsFast ps (rs.map fun j => (j, [(j, 0, [1])])) with
    | some S => match S.lookup e with
      | some c => sameH (glueFast c) (glueFast (flat gs))
      | none => false
    | none => false
/-- **The fast test gives the test `okHost`.** -/
theorem okHost_of_fast {rs : List ℕ} {ps : List Part} {e : ℕ} {gs : Sources}
    (h : okHostFast rs ps e gs = true) : okHost rs ps e gs = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  rw [hpartsFast_eq] at h2
  rw [okHost]
  split at h2
  · next S hS =>
    rw [hS]
    split at h2
    · next c hc =>
      rw [glueFast_eq, glueFast_eq] at h2
      let f : ℕ → ℕ → Bool := fun r s => rs.contains r && Nat.beq (s &&& highs) 0
      have h3 : (c.all fun t => f t.1 t.2.1) = true := (all_glue c).symm.trans
        ((all_same h2).trans ((all_glue (flat gs)).trans (okNotes_flat h1)))
      simp only [hc]
      exact Bool.and_eq_true_iff.mpr ⟨h3, h2⟩
    · cases h2
  · cases h2

end QED.FourLoop.LineTrace.PackedSound
