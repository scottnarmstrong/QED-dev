/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSystem
public import QED.FourLoop.LoopB.ExtraRows

/-!
# The equations of the functions in their final columns

* `sameLab`: a column of one table of labels has the label of a column of another table, and so the
  same value;
* `agreeOk`, `agree_spec`: the columns of a relation for a derivative have the same values in the
  numbers of the solution;
* `GroupData.der_range`: the equations of a group tend to zero;
* `matchCols`, `row_of_der`: **an equation in the numbers of the solution is the equation
  `rowForm` of the list of the functions**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

variable {bad : Finset ℝ}

/-! ### Equal labels -/

/-- The test that the column `c` of the first table has the label of the column `b` of the second
one. -/
def sameLab {K K' : ℕ} (lab : Fin K → ℕ) (lab' : Fin K' → ℕ) (c b : ℕ) : Bool :=
  if h : c < K then (if h' : b < K' then Nat.beq (lab ⟨c, h⟩) (lab' ⟨b, h'⟩) else false) else false

theorem extVal_of_lt {K : ℕ} (S : Fin K → QED.Algebra.RowCert.Side) (N : ℕ) (d x : ℝ) {c : ℕ}
    (h : c < K) :
    extVal S N d x c = fam (N := 1) (fun _ => S ⟨c, h⟩) (fun _ => 0) d x 0 := by
  rw [extVal, dite_eq_left h]
  rfl

theorem sameLab_spec {K K' : ℕ} {lab : Fin K → ℕ} {lab' : Fin K' → ℕ} {c b : ℕ}
    (h : sameLab lab lab' c b = true) : c < K ∧ ∀ (N N' : ℕ) (d x : ℝ),
      extVal (fun j => one (lab j)) N d x c = extVal (fun j => one (lab' j)) N' d x b := by
  rw [sameLab] at h
  split_ifs at h with h1 h2
  refine ⟨h1, fun N N' d x => ?_⟩
  rw [extVal_of_lt _ _ _ _ h1, extVal_of_lt _ _ _ _ h2, Nat.eq_of_beq_eq_true h]

/-- The test of the columns of a relation from the second table: a label has the same label in the
first table, and the derivative `K' + i` has the number `K + i`. -/
def agreeOk {K K' : ℕ} (lab : Fin K → ℕ) (lab' : Fin K' → ℕ) (γ δ : ℕ → ℕ)
    (v : List (ℕ × ℕ)) : Bool :=
  v.all fun b => or (sameLab lab lab' (δ (γ b.1)) b.1)
    (and (Nat.ble K' b.1) (Nat.beq (δ (γ b.1)) (Nat.add K (Nat.sub b.1 K'))))

/-- **The columns of a relation for a derivative** have their values. -/
theorem agree_spec {K K' N N' : ℕ} {lab : Fin K → ℕ} {lab' : Fin K' → ℕ} {γ δ : ℕ → ℕ}
    {v : List (ℕ × ℕ)} (h : agreeOk lab lab' γ δ v = true) (d x : ℝ) : ∀ b ∈ v,
      GroupData.joinVal K (extVal (fun j => one (lab j)) N) (extVal (fun j => one (lab' j)) N') K'
        d x (δ (γ b.1)) = extVal (fun j => one (lab' j)) N' d x b.1 := by
  intro b hb
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.1 h b hb) with h1 | h1
  · obtain ⟨h2, h3⟩ := sameLab_spec h1
    rw [GroupData.joinVal, ite_eq_left h2, h3 N N']
  · obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
    have h2 : K' ≤ b.1 := Nat.le_of_ble_eq_true h2
    have h3 : δ (γ b.1) = K + (b.1 - K') := Nat.eq_of_beq_eq_true h3
    rw [h3, GroupData.joinVal, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      Nat.add_sub_cancel' h2]

/-- The test of the columns of a relation from another table that has only labels. -/
def labelsOk {K K' : ℕ} (lab : Fin K → ℕ) (lab' : Fin K' → ℕ) (γ δ : ℕ → ℕ)
    (v : List (ℕ × ℕ)) : Bool :=
  v.all fun b => sameLab lab lab' (δ (γ b.1)) b.1

theorem labels_spec {K K' N N' L : ℕ} {lab : Fin K → ℕ} {lab' : Fin K' → ℕ} {γ δ : ℕ → ℕ}
    {U : ℝ → ℝ → ℕ → ℝ} {v : List (ℕ × ℕ)} (h : labelsOk lab lab' γ δ v = true) (d x : ℝ) :
    ∀ b ∈ v, GroupData.joinVal K (extVal (fun j => one (lab j)) N) U L d x (δ (γ b.1)) =
      extVal (fun j => one (lab' j)) N' d x b.1 := by
  intro b hb
  obtain ⟨h2, h3⟩ := sameLab_spec (List.all_eq_true.1 h b hb)
  rw [GroupData.joinVal, ite_eq_left h2, h3 N N']

/-! ### The equations of a group -/

/-- **The equations of a group tend to zero.** -/
theorem GroupData.der_range {S : GroupData} {γ γ' : ℕ → ℕ} {rel r : ℕ → GroupData.PackedRel}
    {G : Group} {V : ℝ → ℝ → ℕ → ℝ} (hs : sumFits S.B S.h S.k = true)
    (h : ∀ j < S.m, S.entryOk j = true) (hS : (S.sys γ rel).Ok)
    (hb : (S.sys γ rel).zeros ⊆ bad) (hf : ∀ i < S.m, ((rel i).form γ).Vanishes bad V)
    {q : ℕ → GroupData.Der} {M : ℕ} (hz : ∀ i < M, (listPoly (q i).g).roots.toFinset ⊆ bad)
    (h0 : ∀ i < M, ((r i).form γ').Vanishes bad V) (hl : S.lamOk G = true) {a k c : ℕ}
    (hk : a + k ≤ M) (ht : GroupData.rangeAll (fun i => S.derOk G γ' c (r i) (q i)) a k = true) :
    Range (fun i => (q i).form.Vanishes bad V) a (a + k) := fun i h1 h2 =>
  der_vanishes hs h hl hS hb hf (rangeAll_spec ht i h1 h2) (hz i (h2.trans_le hk))
    (h0 i (h2.trans_le hk))

/-- **A form with a multiple that is a combination** of forms that tend to zero. The set `bad`
contains the zeros of the factor. -/
theorem vanishes_of_comb {V : ℝ → ℝ → ℕ → ℝ} {B D M : ℕ} {g : List ℤ} {f : Form} {c : Cmb}
    (h : cmbOkAt B D M [] ((scaleL (-1) g, f) :: c) = true) (hg : zeroL g = false)
    (hz : (listPoly g).roots.toFinset ⊆ bad) (hc : ∀ q ∈ c, Form.Vanishes bad V q.2) :
    f.Vanishes bad V := by
  refine .of_cmb_mul h (fun x _ hx h0 => hx (hz ?_)) hc
  rw [evp_scaleL] at h0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne hg), Polynomial.IsRoot,
    eval_listPoly]
  simpa using h0

/-- One more part of a test. -/
theorem range_of_test {q : ℕ → Bool} {a k b c : ℕ} (h : GroupData.rangeAll q a k = true)
    (e : Nat.beq (Nat.add a k) b = true) (h' : Range (fun i => q i = true) b c) :
    Range (fun i => q i = true) a c :=
  (Nat.eq_of_beq_eq_true e ▸ GroupData.rangeAll_spec h : Range _ a b).append h'

/-- One more part. -/
theorem range_step {p : ℕ → Prop} {a k b c : ℕ} (h : Range p a (a + k))
    (e : Nat.beq (Nat.add a k) b = true) (h' : Range p b c) : Range p a c :=
  (Nat.eq_of_beq_eq_true e ▸ h : Range p a b).append h'

/-! ### The final columns -/

/-- The test that a list, from its last entry on, has the coefficients `-(m j)` for the functions
`j < n`, where the function `j` has the column `α j`. Only functions with the property `p` may have
a coefficient. The list `s` begins with the largest function. -/
def matchCols (α : ℕ → ℕ) (p : ℕ → Bool) (m : ℕ → List ℤ) (n : ℕ) : Form → Bool :=
  Nat.rec (fun s => s.isEmpty) (fun j ih s =>
    List.rec (and (zeroL (m j)) (ih [])) (fun q s' _ =>
      bif and (Nat.beq q.1 (α j)) (p j) then
        and (decide (q.2 = scaleL (-1) (m j))) (ih s')
      else and (zeroL (m j)) (ih (q :: s'))) s) n

theorem matchCols_sum {α : ℕ → ℕ} {p : ℕ → Bool} {m : ℕ → List ℤ} {V U : ℕ → ℝ} {x : ℝ}
    (hp : ∀ a, p a = true → V (α a) = U a) : ∀ (n : ℕ) (s : Form), matchCols α p m n s = true →
      s.sum (fun l => evp l x) V = ∑ i ∈ range n, evp (scaleL (-1) (m i)) x * U i
  | 0, s, h => by
    obtain rfl := List.isEmpty_iff.1 (show s.isEmpty = true from h)
    rfl
  | n + 1, [], h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rw [sum_range_succ, evp_scaleL, evp_of_zeroL h1, mul_zero, zero_mul, add_zero]
    exact matchCols_sum hp n [] h2
  | n + 1, (c, l) :: s, h => by
    have h : (bif and (Nat.beq c (α n)) (p n) then
        and (decide (l = scaleL (-1) (m n))) (matchCols α p m n s)
      else and (zeroL (m n)) (matchCols α p m n ((c, l) :: s))) = true := h
    rw [sum_range_succ]
    cases hc : and (Nat.beq c (α n)) (p n) with
    | true =>
      rw [hc, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h2, h3⟩ := h
      obtain ⟨hc, h1⟩ := (Bool.and_eq_true _ _).mp hc
      have h4 := matchCols_sum (x := x) hp n s h3
      rw [Form.sum] at h4
      rw [Form.sum, List.map_cons, List.sum_cons, add_comm, h4, Nat.eq_of_beq_eq_true hc, h2,
        hp n h1]
    | false =>
      rw [hc, Bool.cond_false, Bool.and_eq_true] at h
      rw [evp_scaleL, evp_of_zeroL h.1, mul_zero, zero_mul, add_zero]
      exact matchCols_sum hp n _ h.2

/-- A function of the numbers below `n`, as a function of all numbers. -/
def extend {n : ℕ} (m : Fin n → List ℤ) (j : ℕ) : List ℤ := if h : j < n then m ⟨j, h⟩ else []

/-- **The equation in the list of the functions.** The derivatives `o` together are the derivative
in the column `c`, and the functions with the property `p` have the same values. -/
theorem row_of_forms {n c : ℕ} {e : List ℤ} {m : Fin n → List ℤ} {α : ℕ → ℕ} {p : ℕ → Bool}
    {o s : Form}
    {V U : ℝ → ℝ → ℕ → ℝ} (h : Form.Vanishes bad V (o ++ s))
    (hm : matchCols α p (extend m) n s.reverse = true)
    (hp : ∀ a, p a = true → ∀ d x, V d x (α a) = U d x a)
    (ho : ∀ d x, o.sum (fun l => evp l x) (V d x) = evp e x * U d x c) :
    (rowForm c e m).Vanishes bad U := by
  refine h.congr fun _ _ _ => Filter.Eventually.of_forall fun q => ?_
  have h1 := matchCols_sum (α := α) (V := V q.1 q.2) (U := U q.1 q.2) (x := q.2)
    (fun a ha => hp a ha q.1 q.2) n s.reverse hm
  have h2 : Form.sum (fun l => evp l q.2) (V q.1 q.2) (o ++ s) =
      o.sum (fun l => evp l q.2) (V q.1 q.2) + s.sum (fun l => evp l q.2) (V q.1 q.2) := by
    simp [Form.sum]
  have h3 : Form.sum (fun l => evp l q.2) (V q.1 q.2) s.reverse =
      s.sum (fun l => evp l q.2) (V q.1 q.2) := by
    simp only [Form.sum]
    exact ((List.reverse_perm s).map _).sum_eq
  rw [h3] at h1
  change _ = _
  rw [h2, h1, ho]
  rw [rowForm, Form.sum, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun i => evp (scaleL (-1) (extend m i)) q.2 *
      U q.1 q.2 i)]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp only [Function.comp_apply, extend, dite_eq_left i.2]

/-- **The equation of a function with one derivative.** -/
theorem row_of_der {n c : ℕ} {e : List ℤ} {m : Fin n → List ℤ} {α : ℕ → ℕ} {p : ℕ → Bool}
    {q : GroupData.Der}
    {V U : ℝ → ℝ → ℕ → ℝ} (h : q.form.Vanishes bad V) (he : q.a = e)
    (hm : matchCols α p (extend m) n q.s.reverse = true)
    (hp : ∀ a, p a = true → ∀ d x, V d x (α a) = U d x a) (hc : ∀ d x, V d x q.c = U d x c) :
    (rowForm c e m).Vanishes bad U :=
  row_of_forms (o := [(q.c, q.a)]) h hm hp fun d x => by simp [Form.sum, he, hc]

end

end QED.FourLoop.LoopB.Passage
