/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Transfer
public import QED.FourLoop.LineTrace.OpenIndex

/-! # The Pauli projection of a line from two registers

* `matchAt`, `matchAt_sum`: the comparison of two lists of words with one open index;
* `pauliTerms_split`: the Pauli projection of a line is a sum of closed words and, for each line,
  two open words;
* `reading_registers`: **the reading of a line from two registers of a program**, a closed one and
  one with an open index. -/

@[expose] public section

open QED.DimReg.FormalTrace Finset
open QED.FourLoop.TraceModel (State)
namespace QED.FourLoop.LineTrace

/-! ### Words with one open index -/

/-- The second word is the first word with other names of the indices, and `a` gets the name `a'`.
-/
def sameNamesAt (a a' : ℕ) (w w' : List Item) : Bool :=
  sameNames w w' && decide (a ∈ indices w) && decide (newName (names w w') a = a')

/-- **The test for two terms with the open index `a` and `a'`.** -/
def Term.likeOpen (a a' : ℕ) (base : List ℕ) (t t' : Term) : Bool :=
  eqP (prodP t.c) (prodP t'.c) && decide ((base ++ t.d).Perm t'.d) && decide (t.q.length =
      t'.q.length) &&
    ((turns t.w).any (sameNamesAt a a' · t'.w) || (turns t.w.reverse).any (sameNamesAt a a' · t'.w))

/-- **The test for two lists of terms with an open index.** -/
def matchAt (a a' : ℕ) (base : List ℕ) : List Term → List Term → Bool
  | [], l => l.isEmpty
  | t :: ws, l => match takeOut (t.likeOpen a a' base) l with
    | some l' => matchAt a a' base ws l'
    | none => false

/-- The letters of a word with the vector `x` in the place of the index `a`. -/
def atWord (a : ℕ) (x : List (ℕ × ℤ)) (w : List Item) : List (Factor (List (ℕ × ℤ))) :=
  (w.map Item.factor).map (Factor.sub (atIdx a (.vec x)))

theorem mem_indices {q : ℕ} {w : List Item} : q ∈ indices w ↔ .idx q ∈ w := by
  rw [indices, List.mem_filterMap]
  constructor
  · rintro ⟨z, hz, e⟩
    cases z with
    | line v => cases e
    | idx r => cases e; exact hz
  · exact fun h => ⟨_, h, rfl⟩

/-- An open word with the vector in the place of the index is paired. -/
theorem pairedF_atWord {a : ℕ} {Q : List ℕ} {w : List Item} (h : openAt a Q w = true)
    (x : List (ℕ × ℤ)) :
    PairedF (atWord a x w) := fun q => by
  have hc := of_decide_eq_true h
  rw [atWord, countF_atIdx]
  by_cases ha : q = a
  · exact .inl (ite_eq_left ha)
  · rw [ite_eq_right ha]
    by_cases hq : q ∈ Q
    · exact .inr (hc.2.2.2.1 q hq)
    · exact .inl (List.count_eq_zero_of_not_mem fun e => hq ((hc.2.2.2.2 q e).resolve_left ha))

section Trace
variable {C : Type*} [CommRing C] {Δ : Data C}

/-- Two open words that pass the test for the names have the same trace. -/
theorem sameNamesAt_trace {a a' : ℕ} {w w' : List Item} (h : sameNamesAt a a' w w' = true)
    (x : List (ℕ × ℤ)) :
    wordTrace Δ.dim Δ.pair 1 (atWord a' x w') = wordTrace Δ.dim Δ.pair 1 (atWord a x w) := by
  rw [sameNamesAt, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      sameNames, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : atWord a' x w' = (atWord a x w).map (Factor.sub (rename (newName (names w w')))) := by
    conv_lhs => rw [← h1]
    rw [atWord, atWord, List.map_map, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    cases z with
    | line v => rfl
    | idx q =>
      simp only [Function.comp_apply, Item.sub, Item.factor, Factor.sub, Letter.sub, atIdx]
      by_cases hq : q = a
      · rw [ite_eq_left hq, ite_eq_left (by rw [hq, h4])]
      · rw [ite_eq_right hq, ite_eq_right fun e =>
            hq (h2 q (mem_indices.mpr hz) a h3 (e.trans h4.symm))]
        rfl
  rw [e]
  refine wordTrace_rename_on Δ.dim 1 (s := (indices w).toFinset) (fun p hp q hq e => ?_) fun q hq =>
      ?_
  · exact h2 p (List.mem_toFinset.1 hp) q (List.mem_toFinset.1 hq) e
  · rw [atWord, List.map_map] at hq
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hq
    cases z with
    | line v => cases e
    | idx r =>
      simp only [Function.comp_apply, Item.factor, Factor.sub, Letter.sub, atIdx] at e
      split_ifs at e
      · cases e
      · cases e
        exact List.mem_toFinset.mpr (mem_indices.mpr hz)

/-- An open word that equals some rotation of `w` up to the names has the same trace as `w`. -/
theorem turnsAt_trace (hs : Δ.Symm) {a a' : ℕ} {x : List (ℕ × ℤ)} {w w' : List Item}
    (hw : PairedF (atWord a x w))
    (h : (turns w).any (sameNamesAt a a' · w') = true) :
    wordTrace Δ.dim Δ.pair 1 (atWord a' x w') = wordTrace Δ.dim Δ.pair 1 (atWord a x w) := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hr
  rw [sameNamesAt_trace h]
  refine wordTrace_rotated Δ.dim (pair_comm hs) 1 ⟨n, ?_⟩ hw
  rw [atWord, atWord, List.map_rotate, List.map_rotate]

/-- **Open terms that pass the test have the same trace**, up to the common inverse lines. -/
theorem Term.likeOpen_trace (hs : Δ.Symm) {a a' : ℕ} {base : List ℕ} {t t' : Term}
    (ht : openAt a t.q t.w = true)
    (h : t.likeOpen a a' base t' = true) (x : List (ℕ × ℤ)) :
    t'.traceAt Δ a' x = (base.map Δ.inv).prod * t.traceAt Δ a x := by
  simp only [Term.likeOpen, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hp := pairedF_atWord ht x
  have hrev : atWord a x t.w.reverse = (atWord a x t.w).reverse := by
    rw [atWord, atWord, List.map_reverse, List.map_reverse]
  have e1 : wordTrace Δ.dim Δ.pair 1 (atWord a' x t'.w) = wordTrace Δ.dim Δ.pair 1
      (atWord a x t.w) := by
    rcases h4 with h4 | h4
    · exact turnsAt_trace hs hp h4
    · rw [turnsAt_trace hs (w := t.w.reverse)
          (by rw [hrev]; exact hp.perm (List.reverse_perm _).symm) h4, hrev]
      exact wordTrace_reverse Δ.dim (pair_comm hs) 1 hp
  have e2 : t'.coeff Δ = (base.map Δ.inv).prod * t.coeff Δ := by
    rw [Term.coeff, Term.coeff, ← polyAt_prodP, ← polyAt_prodP, polyAt_eqP _ h1,
      ← (h2.map Δ.inv).prod_eq, List.map_append, List.prod_append]
    ring
  rw [atWord, atWord] at e1
  rw [Term.traceAt, Term.traceAt, e1, e2, h3]
  ring

/-- **Two lists of open terms that pass the test have the same sum.** -/
theorem matchAt_sum (hs : Δ.Symm) {a a' : ℕ} {base : List ℕ} {ws l : List Term} (hw : ∀ t ∈ ws,
    openAt a t.q t.w = true)
    (h : matchAt a a' base ws l = true) (x : List (ℕ × ℤ)) :
    (l.map (Term.traceAt Δ a' x)).sum = (base.map Δ.inv).prod * (ws.map (Term.traceAt Δ a x)).sum :=
        by
  induction ws generalizing l with
  | nil =>
    rw [matchAt, List.isEmpty_iff] at h
    rw [h, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, mul_zero]
  | cons t ws ih =>
    rw [matchAt] at h
    split at h
    · rename_i l' hl
      obtain ⟨u, hu, e⟩ := takeOut_sum (Term.traceAt Δ a' x) hl
      rw [e, Term.likeOpen_trace hs (hw t List.mem_cons_self) hu,
          ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h,
        List.map_cons, List.sum_cons, mul_add]
    · cases h

/-! ### The projection -/

/-- The sign of the transfer on the line `g`: `-1` before the external vertex and `1` behind it. -/
def sideSign (v : List Point) (g : ℕ) : ℤ := if .probe ∈ v.take (g + 1) then 1 else -1

/-- The closed words of the Pauli projection, times `m`: the words at transfer zero, and for each
line two words in which the index of the transfer has the place of the line. -/
def closedTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  restTerms num m v ++ (List.range (v.length - 1)).flatMap fun g => kickLine num (sideSign v g * m)
      v g

variable (hs : Δ.Symm) (num : List (ℕ × ℤ) → ℕ) (m : ℤ)

/-- The open terms are linear in the factor. -/
theorem openTerms_smul (s : ℤ) (v : List Point) (x : List (ℕ × ℤ)) :
    ((openTerms num (s * m) v).map (Term.traceAt Δ 1 x)).sum = s *
        ((openTerms num m v).map (Term.traceAt Δ 1 x)).sum := by
  simp only [openTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.traceAt,
      Term.coeff, List.prod_cons,
    List.prod_nil, polyAt_cons, polyAt_nil]
  push_cast
  ring

include hs in
/-- **The Pauli projection of a line in two parts.** -/
theorem pauliTerms_split {v : List Point} (hc : allClosed (closedTerms num m v) = true)
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2) :
    ((pauliTerms num m v).map (Term.trace Δ)).sum = ((closedTerms num m v).map (Term.trace Δ)).sum +
      ((List.range (v.length - 1)).map fun g => sideSign v g * (2 * Δ.inv (num (lineAt v g))) *
        ((openTerms num m v).map (Term.traceAt Δ 1 (lineAt v g))).sum).sum := by
  rw [allClosed, closedTerms, List.all_append, Bool.and_eq_true, List.all_flatMap, List.all_eq_true
      (l := List.range _)] at hc
  have key (l : List ℕ) (hl : ∀ g ∈ l, g ∈ List.range (v.length - 1)) :
      ((l.flatMap fun g => kickTerms num (if .probe ∈ v.take (g + 1) then m else -m)
        (v.insertIdx (g + 1) .kick)).map (Term.trace Δ)).sum =
      ((l.flatMap fun g => kickLine num (sideSign v g * m) v g).map (Term.trace Δ)).sum +
      (l.map fun g => sideSign v g * (2 * Δ.inv (num (lineAt v g))) *
        ((openTerms num m v).map (Term.traceAt Δ 1 (lineAt v g))).sum).sum := by
    induction l with
    | nil => simp
    | cons g l ih =>
      have hg := hl g List.mem_cons_self
      have hg' : g + 1 < v.length := by have := List.mem_range.mp hg; omega
      have hm : (if .probe ∈ v.take (g + 1) then m else -m) = sideSign v g * m := by
        rw [sideSign]; split_ifs <;> ring
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun g h =>
          hl g (List.mem_cons_of_mem _ h), hm,
        kick_split hs num _ hg' (hi g hg') (hc.2 g hg), openTerms_smul, List.flatMap_cons,
            List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      ring
  rw [pauliTerms, closedTerms, List.map_append, List.sum_append, key _ fun _ h => h,
      List.map_append, List.sum_append, add_assoc]

/-- The vector of the transfer: the sum of the lines with their signs and inverse lines, times the
generator `j`. -/
def transferDot (Δ : Data C) (num : List (ℕ × ℤ) → ℕ) (v : List Point) (j : ℕ) : C :=
  ((List.range (v.length - 1)).map fun g => sideSign v g * (2 * Δ.inv (num (lineAt v g))) *
      Δ.dots (lineAt v g) j).sum

/-- **The conditions on a program** whose register `i` has the closed words of the projection of the
line `v`, times `m`, and whose register `j` has the words with the open index `a`. The inverse lines
`base` are left out in the program. -/
structure ReadsOpen (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (m : ℤ) (v : List Point) (r : List Reg)
    (i j a : ℕ) : Prop where
  kick : .kick ∉ v
  pauli : allClosed (pauliTerms num m v) = true
  split : allClosed (closedTerms num m v) = true
  noOpen : (r.getD i .zero).o = []
  closed : ∀ t ∈ (r.getD i .zero).ws, closed t.q t.w = true
  same : matchAll base (r.getD i .zero).ws (closedTerms num m v) = true
  lt : a < 6
  oneOpen : (r.getD j .zero).o = [a]
  opened : ∀ t ∈ (r.getD j .zero).ws, openAt a t.q t.w = true
  sameAt : matchAt a 1 base (r.getD j .zero).ws (openTerms num m v) = true

include hs in
/-- **The Pauli projection of a line from two states** whose numbers are the traces of the words of
two registers. The first one gives the coefficient of the unit matrix, the second one the five
components of a vector, which is contracted with the vector of the transfer. -/
theorem reading_states (h1 : Δ.gram 0 0 = 1) {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ}
    {v : List Point}
    {r : List Reg} {i j a : ℕ} (h : ReadsOpen num base m v r i j a)
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2)
    {S T : State C} (hS : 4 * S 0 = ((r.getD i .zero).ws.map (Term.trace Δ)).sum)
    (hT : ∀ x, 4 * atVec Δ a x T = -((r.getD j .zero).ws.map (Term.traceAt Δ a x)).sum) :
    m * reading Δ num v = 4 * (base.map Δ.inv).prod *
      (S 0 - ∑ k ∈ range 5, T ((k + 1) * 2 ^ (11 + 4 * a)) * transferDot Δ num v k) := by
  rw [← pauliTerms_sum hs h1 num m h.kick h.pauli, pauliTerms_split hs num m h.split hi,
      matchAll_sum hs h.closed h.same, ← hS]
  have h2 (x : List (ℕ × ℤ)) : ((openTerms num m v).map (Term.traceAt Δ 1 x)).sum =
      (base.map Δ.inv).prod *
      -(4 * atVec Δ a x T) := by
    rw [matchAt_sum hs h.opened h.sameAt x, hT x, neg_neg]
  simp only [h2, transferDot, atVec]
  induction List.range (v.length - 1) with
  | nil => simp; ring
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib] at ih ⊢
    have e : ∑ k ∈ range 5, T ((k + 1) * 2 ^ (11 + 4 * a)) *
        (sideSign v g * (2 * Δ.inv (num (lineAt v g))) *
        Δ.dots (lineAt v g) k) = sideSign v g * (2 * Δ.inv (num (lineAt v g))) *
          ∑ k ∈ range 5, T ((k + 1) * 2 ^ (11 + 4 * a)) * Δ.dots (lineAt v g) k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e]
    linear_combination ih

include hs in
/-- **The Pauli projection of a line from two registers of a program.** -/
theorem reading_registers (h1 : Δ.gram 0 0 = 1) {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ}
    {v : List Point}
    {l : List Ins} {r : List Reg} {i j a : ℕ} (hr : wrun l [.start] = some r)
        (h : ReadsOpen num base m v r i j a)
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2) :
    m * reading Δ num v = 4 * (base.map Δ.inv).prod * ((run Δ l [.single 0 1]).getD i 0 0 -
      ∑ k ∈ range 5, (run Δ l [.single 0 1]).getD j 0 ((k + 1) * 2 ^ (11 + 4 * a)) *
          transferDot Δ num v k) :=
  reading_states hs h1 h hi (trace_at hs hr h.noOpen h.closed)
      (trace_open hs hr h.lt h.oneOpen h.opened)

end Trace
end QED.FourLoop.LineTrace
