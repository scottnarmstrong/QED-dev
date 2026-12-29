/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Trace
public import QED.DimReg.FormalTraceInner
public import QED.DimReg.FormalTraceList
public import QED.FourLoop.LoopC.TraceSymm

/-!
# Words with the same trace

The trace of a word does not depend on the place where one begins to read the closed line, on the
direction, and on the names of the indices. Two lists of words can so be compared by a computation.

* `wordTrace_rotated`, `wordTrace_reverse`, `wordTrace_rename_on`: the symmetries for words with
  propagators;
* `Term.like`, `Term.like_trace`: the test for two terms;
* `matchAll`, `matchAll_sum`: **the test for two lists of terms**.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R] (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (M : R)

include hB

/-- The trace of a word of letters read backwards. -/
theorem letterTrace_reverse {l : List (Letter V)} (h : Paired l) :
    letterTrace d B l.reverse = letterTrace d B l := by
  have key := transfer (vecs l) (p := letterTrace Polynomial.X univB l.reverse -
    letterTrace Polynomial.X univB l) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, evU_trace] at key
    exact sub_eq_zero.1 key
  · simp only [map_sub, evU_trace]
    rw [trace_model hx _ _ fun u hu => mem_vecs.2 (List.mem_reverse.1 hu),
      trace_model hx _ _ fun u hu => mem_vecs.2 hu, List.map_reverse,
      (frame_dot (R := ℂ) ι).reverse (isUnit_iff_ne_zero.2 two_ne_zero) (h.on x), sub_self]

/-- **The trace of a word read backwards.** -/
theorem wordTrace_reverse {w : List (Factor V)} (h : PairedF w) :
    wordTrace d B M w.reverse = wordTrace d B M w := by
  rw [wordTrace_eq_ev, ev_reverse, wordTrace_eq_ev]
  exact ev_congr fun l hl => letterTrace_reverse d hB fun q => by rw [hl]; exact h q

/-- The trace of a word does not change if its first factor is moved to the end. -/
theorem wordTrace_rotate_one (z : Factor V) {w : List (Factor V)} (h : PairedF (z :: w)) :
    wordTrace d B M (w ++ [z]) = wordTrace d B M (z :: w) := by
  rw [wordTrace_eq_ev, ev_append, wordTrace_eq_ev]
  rcases z with z | v
  · simp only [ev_site, ev_nil]
    refine ev_congr fun l hl => letterTrace_rotate d hB z fun q => ?_
    have := h q
    rw [countF, List.countP_cons, ← countF, ← hl] at this
    rcases z with v | r <;> simpa [count_idx] using this
  · simp only [ev_prop, ev_nil, List.append_nil]
    refine ev_congr fun l hl => ?_
    rw [letterTrace_rotate d hB (.vec v) fun q => ?_]
    simpa [hl] using h q

/-- **The trace of a word read from another place.** -/
theorem wordTrace_rotated {w w' : List (Factor V)} (e : w.IsRotated w') (h : PairedF w) :
    wordTrace d B M w' = wordTrace d B M w := by
  obtain ⟨n, rfl⟩ := e
  induction n generalizing w with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases w with
    | nil => rw [List.rotate_nil]
    | cons z w =>
      rw [List.rotate_cons_succ, ih (h.perm (List.perm_append_singleton z w).symm),
        wordTrace_rotate_one d hB M z h]

omit hB

/-- **New names of the indices**, if different indices of the word get different names. -/
theorem wordTrace_rename_on {e : ℕ → ℕ} {s : Finset ℕ} (he : Set.InjOn e s) {w : List (Factor V)}
    (hs : ∀ q, .site (.idx q) ∈ w → q ∈ s) :
    wordTrace d B M (w.map (Factor.sub (rename e))) = wordTrace d B M w := by
  classical
  let N := s.sup e + 1
  let g (q : ℕ) : ℕ := if q ∈ s then e q else q + N
  have hN {q : ℕ} (hq : q ∈ s) : e q < N := Nat.lt_succ_of_le (Finset.le_sup hq)
  have hg : g.Injective := fun a b h => by
    simp only [g] at h
    split_ifs at h with h1 h2 h2
    · exact he h1 h2 h
    · have := hN h1; omega
    · have := hN h2; omega
    · omega
  rw [← wordTrace_rename d M B hg w]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  rcases z with (v | q) | v
  · rfl
  · simp only [Factor.sub, Letter.sub, rename, g, ite_eq_left (hs q hz)]
  · rfl

end QED.DimReg.FormalTrace

namespace QED.FourLoop.LineTrace

open QED.DimReg.FormalTrace

/-! ### Coefficients -/

/-- The sum of two polynomials. -/
def addP : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addP a b

/-- The product of two polynomials. -/
def mulP : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => addP (b.map (x * ·)) (0 :: mulP a b)

/-- The product of a list of polynomials. -/
def prodP (l : List (List ℤ)) : List ℤ := l.foldr mulP [1]

/-- Two polynomials have the same coefficients. -/
def eqP (a b : List ℤ) : Bool := (addP a (b.map (-1 * ·))).all (· == 0)

section Poly

variable {C : Type*} [CommRing C] (x : C)

/-- The value of a polynomial with a first coefficient `a` is `a` plus `x` times the value of the
rest. -/
theorem polyAt_cons (a : ℤ) (c : List ℤ) : polyAt (a :: c) x = a + x * polyAt c x := rfl

/-- The empty polynomial has the value zero. -/
theorem polyAt_nil : polyAt [] x = 0 := rfl

/-- The value of a sum of two polynomials is the sum of the values. -/
theorem polyAt_addP (a b : List ℤ) : polyAt (addP a b) x = polyAt a x + polyAt b x := by
  induction a generalizing b with
  | nil => rw [addP, polyAt_nil, zero_add]
  | cons u a ih =>
    cases b with
    | nil => rw [addP, polyAt_nil, add_zero]; exact fun h => by cases h
    | cons v b =>
      rw [addP, polyAt_cons, polyAt_cons, polyAt_cons, ih]
      push_cast
      ring

/-- The value of a polynomial with all coefficients multiplied by `u` is `u` times its value. -/
theorem polyAt_smul (u : ℤ) (b : List ℤ) : polyAt (b.map (u * ·)) x = u * polyAt b x := by
  induction b with
  | nil => rw [List.map_nil, polyAt_nil, mul_zero]
  | cons v b ih =>
    rw [List.map_cons, polyAt_cons, polyAt_cons, ih]
    push_cast
    ring

/-- The value of a product of two polynomials is the product of the values. -/
theorem polyAt_mulP (a b : List ℤ) : polyAt (mulP a b) x = polyAt a x * polyAt b x := by
  induction a with
  | nil => rw [mulP, polyAt_nil, zero_mul]
  | cons u a ih =>
    rw [mulP, polyAt_addP, polyAt_smul, polyAt_cons, polyAt_cons, ih]
    push_cast
    ring

/-- The value of the product of a list of polynomials is the product of their values. -/
theorem polyAt_prodP (l : List (List ℤ)) :
    polyAt (prodP l) x = (l.map fun c => polyAt c x).prod := by
  induction l with
  | nil =>
    rw [prodP, List.foldr_nil, polyAt_cons, polyAt_nil, List.map_nil, List.prod_nil]
    push_cast
    ring
  | cons c l ih =>
    rw [prodP, List.foldr_cons, polyAt_mulP, ← prodP, ih, List.map_cons, List.prod_cons]

/-- Two polynomials that pass the test `eqP` have the same value. -/
theorem polyAt_eqP {a b : List ℤ} (h : eqP a b = true) : polyAt a x = polyAt b x := by
  have key (c : List ℤ) (hc : c.all (· == 0) = true) : polyAt c x = 0 := by
    induction c with
    | nil => rfl
    | cons u c ih =>
      rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
      rw [polyAt_cons, hc.1, ih hc.2, Int.cast_zero, mul_zero, add_zero]
  have := key _ h
  rw [polyAt_addP, polyAt_smul] at this
  push_cast at this
  linear_combination this

end Poly

/-! ### Terms -/

/-- Another name for each index. -/
def Item.sub (e : ℕ → ℕ) : Item → Item
  | .line v => .line v
  | .idx q => .idx (e q)

/-- Renaming the indices of a word renames the indices in its factors. -/
theorem factor_sub (e : ℕ → ℕ) (w : List Item) : (w.map (Item.sub e)).map Item.factor =
    (w.map Item.factor).map (Factor.sub (rename e)) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun z _ => by cases z <;> rfl

/-- The names in the second word for the indices of the first word. -/
def names : List Item → List Item → List (ℕ × ℕ)
  | .idx q :: w, .idx r :: w' => (q, r) :: names w w'
  | _ :: w, _ :: w' => names w w'
  | _, _ => []

/-- The new name of an index. -/
def newName (l : List (ℕ × ℕ)) (q : ℕ) : ℕ := (l.lookup q).getD 0

/-- The second word is the first word with other names of the indices. -/
def sameNames (w w' : List Item) : Bool :=
  let l := names w w'
  decide (w.map (Item.sub (newName l)) = w') &&
    decide (∀ a ∈ indices w, ∀ b ∈ indices w, newName l a = newName l b → a = b)

/-- All places where one can begin to read a word. -/
def turns (w : List Item) : List (List Item) := (List.range w.length).map w.rotate

/-- **The test for two terms.** The first term has the common inverse lines `base` in addition. -/
def Term.like (base : List ℕ) (t t' : Term) : Bool :=
  eqP (prodP t.c) (prodP t'.c) && decide ((base ++ t.d).Perm t'.d) &&
    decide (t.q.length = t'.q.length) &&
    ((turns t.w).any (sameNames · t'.w) || (turns t.w.reverse).any (sameNames · t'.w))

section Trace

variable {C : Type*} [CommRing C] {Δ : Data C}

/-- The order of a double sum over two lists can be exchanged. -/
theorem sum_sum_comm {α β : Type*} (f : α → β → C) (v : List α) (w : List β) :
    (w.map fun b => (v.map fun a => f a b).sum).sum =
      (v.map fun a => (w.map fun b => f a b).sum).sum := by
  induction w with
  | nil => simp
  | cons b w ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

/-- The scalar product of two lines is symmetric if the scalar products of the generators are. -/
theorem pair_comm (hs : Δ.Symm) (v w : List (ℕ × ℤ)) : Δ.pair v w = Δ.pair w v := by
  simp only [Data.pair, Data.dots, ← List.sum_map_mul_left]
  rw [sum_sum_comm]
  congr 3
  funext a
  congr 2
  funext b
  rw [hs.comm]
  ring

/-- Two words that pass the test `sameNames` have the same trace. -/
theorem sameNames_trace {w w' : List Item} (h : sameNames w w' = true) :
    wordTrace Δ.dim Δ.pair 1 (w'.map Item.factor) =
      wordTrace Δ.dim Δ.pair 1 (w.map Item.factor) := by
  rw [sameNames, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  conv_lhs => rw [← h1, factor_sub]
  refine wordTrace_rename_on Δ.dim 1 (s := (indices w).toFinset) (fun a ha b hb e => ?_)
    fun q hq => ?_
  · exact h2 a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb) e
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 hq
    rw [List.mem_toFinset, indices, List.mem_filterMap]
    refine ⟨z, hz, ?_⟩
    cases z with
    | line v => cases e
    | idx r => cases e; rfl

/-- A word that equals some rotation of `w` up to names of the indices has the same trace as `w`. -/
theorem turns_trace (hs : Δ.Symm) {w w' : List Item} (hw : PairedF (w.map Item.factor))
    (h : (turns w).any (sameNames · w') = true) :
    wordTrace Δ.dim Δ.pair 1 (w'.map Item.factor) =
      wordTrace Δ.dim Δ.pair 1 (w.map Item.factor) := by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 hr
  rw [sameNames_trace h]
  refine wordTrace_rotated Δ.dim (pair_comm hs) 1 ⟨n, ?_⟩ hw
  rw [List.map_rotate]

/-- **Terms that pass the test have the same trace**, up to the common inverse lines. -/
theorem Term.like_trace (hs : Δ.Symm) {base : List ℕ} {t t' : Term} (ht : closed t.q t.w = true)
    (h : t.like base t' = true) : t'.trace Δ = (base.map Δ.inv).prod * t.trace Δ := by
  simp only [Term.like, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hc := of_decide_eq_true ht
  have hp : PairedF (t.w.map Item.factor) := fun q => by
    rw [countF_factor]
    by_cases hq : q ∈ t.q
    · exact .inr (hc.2.1 q hq)
    · exact .inl (List.count_eq_zero_of_not_mem fun e => hq (hc.2.2 q e))
  have e1 : wordTrace Δ.dim Δ.pair 1 (t'.w.map Item.factor) =
      wordTrace Δ.dim Δ.pair 1 (t.w.map Item.factor) := by
    rcases h4 with h4 | h4
    · exact turns_trace hs hp h4
    · rw [turns_trace hs (w := t.w.reverse) (by
        rw [List.map_reverse]; exact hp.perm (List.reverse_perm _).symm) h4, List.map_reverse]
      exact wordTrace_reverse Δ.dim (pair_comm hs) 1 hp
  have e2 : t'.coeff Δ = (base.map Δ.inv).prod * t.coeff Δ := by
    rw [Term.coeff, Term.coeff, ← polyAt_prodP, ← polyAt_prodP, polyAt_eqP _ h1,
      ← (h2.map Δ.inv).prod_eq, List.map_append, List.prod_append]
    ring
  rw [Term.trace, Term.trace, e1, e2, h3]
  ring

/-- The list without the first member that satisfies `f`. -/
def takeOut (f : Term → Bool) : List Term → Option (List Term)
  | [] => none
  | t :: l => if f t then some l else (takeOut f l).map (t :: ·)

/-- **The test for two lists of terms**: a term for each term. -/
def matchAll (base : List ℕ) : List Term → List Term → Bool
  | [], l => l.isEmpty
  | t :: ws, l => match takeOut (t.like base) l with
    | some l' => matchAll base ws l'
    | none => false

/-- If `takeOut` removes a term that satisfies `f`, then the sum over the old list is the value at
this term plus the sum over the rest. -/
theorem takeOut_sum (g : Term → C) {f : Term → Bool} {l l' : List Term}
    (h : takeOut f l = some l') : ∃ t, f t = true ∧ (l.map g).sum = g t + (l'.map g).sum := by
  induction l generalizing l' with
  | nil => cases h
  | cons t l ih =>
    rw [takeOut] at h
    split_ifs at h with ht
    · cases h
      exact ⟨t, ht, by rw [List.map_cons, List.sum_cons]⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨u, hu, e⟩ := ih hm
      exact ⟨u, hu, by rw [List.map_cons, List.sum_cons, e, List.map_cons, List.sum_cons]; ring⟩

/-- **Two lists of terms that pass the test have the same sum.** -/
theorem matchAll_sum (hs : Δ.Symm) {base : List ℕ} {ws l : List Term}
    (hw : ∀ t ∈ ws, closed t.q t.w = true) (h : matchAll base ws l = true) :
    (l.map (Term.trace Δ)).sum = (base.map Δ.inv).prod * (ws.map (Term.trace Δ)).sum := by
  induction ws generalizing l with
  | nil =>
    rw [matchAll, List.isEmpty_iff] at h
    rw [h, List.map_nil, List.sum_nil, mul_zero]
  | cons t ws ih =>
    rw [matchAll] at h
    split at h
    · rename_i l' hl
      obtain ⟨u, hu, e⟩ := takeOut_sum (Term.trace Δ) hl
      rw [e, Term.like_trace hs (hw t List.mem_cons_self) hu,
        ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h, List.map_cons, List.sum_cons, mul_add]
    · cases h

/-- The words of a program are closed. -/
theorem closed_of_words {l : List Ins} {ws : List Term} (h : words l = some ws) :
    ∀ t ∈ ws, closed t.q t.w = true := by
  rw [words] at h
  split at h
  · split_ifs at h with hc
    cases h
    exact hc.2
  · cases h

end Trace

end QED.FourLoop.LineTrace

end
