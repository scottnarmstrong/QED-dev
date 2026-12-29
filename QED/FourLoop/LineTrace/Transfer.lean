/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Reading
public import QED.DimReg.FormalTraceDiv

/-! # The transfer index

The part of the first order in the transfer has the letter of the transfer on each line of the
electron: the line is doubled, `(1 + l) γ (1 + l) = (1 - l * l) γ + 2 l (1 + l)`. The factor `1 - l
* l` cancels one of the two inverse lines. So the sum over the lines is a sum of words with the
letter in the place of the line, and one more sum of words in which the letter occurs only once and
is contracted with a vector. -/

@[expose] public section

open QED.DimReg.FormalTrace
namespace QED.FourLoop.LineTrace

/-! ### The word of a line around one of its propagators -/

/-- The letters of the place `k`: the line behind the point and the point. -/
def seg (v : List Point) (k : ℕ) : List Item :=
  (if k + 1 < v.length then [.line (lineAt v k)] else []) ++ (v.getD k .unit).item

/-- The word of a line with the letters `z` in the place of the line number `g`. -/
def cutWord (v : List Point) (g : ℕ) (z : List Item) : List Item :=
  ((List.range (v.length - (g + 1))).map fun k => seg v (g + 1 + k)).reverse.flatten ++
    (z ++ ((v.getD g .unit).item ++ ((List.range g).map (seg v)).reverse.flatten))

theorem itemWord_seg (v : List Point) : itemWord v =
    ((List.range v.length).map (seg v)).reverse.flatten := rfl

theorem itemWord_cut {v : List Point} {g : ℕ} (hg : g + 1 < v.length) :
    itemWord v = cutWord v g [.line (lineAt v g)] := by
  have h : List.range v.length = List.range (g + 1 + (v.length - (g + 1))) := congrArg _ (by omega)
  rw [itemWord_seg, h, List.range_add, List.range_succ, cutWord]
  simp only [List.map_append, List.map_map, List.reverse_append, List.flatten_append, List.map_cons,
      List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
  rw [show seg v g = [.line (lineAt v g)] ++ (v.getD g .unit).item by rw [seg, ite_eq_left hg]]
  simp only [List.append_assoc, Function.comp_def]

/-- The momentum behind the points `w`. -/
theorem lineAt_congr {v v' : List Point} {e e' : ℕ}
    (h : ∀ i, (v.take (e + 1)).count (.ph i) = (v'.take (e' + 1)).count (.ph i)) : lineAt v e =
        lineAt v' e' := by
  simp only [lineAt, h]

/-- A letter put into a list. -/
theorem insertIdx_eq {A : Type*} (x : A) : ∀ (n : ℕ) (l : List A), n ≤ l.length → l.insertIdx n x =
    l.take n ++ x :: l.drop n
  | 0, l, _ => by simp
  | n + 1, [], h => absurd h (by simp)
  | n + 1, a :: l, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq x n l (Nat.le_of_succ_le_succ h)]
    rfl

section Insert
variable {v : List Point} {g : ℕ} (hg : g + 1 < v.length)
include hg

omit hg in
theorem lineAt_insert_lt {k : ℕ} (hk : k ≤ g) : lineAt (v.insertIdx (g + 1) .kick) k = lineAt v k :=
  lineAt_congr fun i => by rw [List.take_insertIdx_eq_take_of_le _ _ _ _ (by omega)]

theorem lineAt_insert_gt (k : ℕ) : lineAt (v.insertIdx (g + 1) .kick) (g + 1 + k) =
    lineAt v (g + k) :=
  lineAt_congr fun i => by
    have hl : (v.take (g + 1)).length = g + 1 := by rw [List.length_take]; omega
    have e : (v.insertIdx (g + 1) .kick).take (g + 1 + k + 1) = v.take (g + 1) ++
        .kick :: (v.drop (g + 1)).take k := by
      rw [insertIdx_eq _ _ _ (by omega), List.take_append, hl, List.take_take,
          show min (g + 1 + k + 1) (g + 1) = g + 1 by omega,
        show g + 1 + k + 1 - (g + 1) = k + 1 by omega, List.take_succ_cons]
    have e' : v.take (g + k + 1) = v.take (g + 1) ++ (v.drop (g + 1)).take k := by
      rw [show g + k + 1 = g + 1 + k by omega, List.take_add]
    rw [e, e', List.count_append, List.count_append, List.count_cons]
    simp

theorem seg_insert_lt {k : ℕ} (hk : k ≤ g) : seg (v.insertIdx (g + 1) .kick) k = seg v k := by
  have hl : (v.insertIdx (g + 1) .kick).length = v.length + 1 := List.length_insertIdx_of_le_length
      (by omega) _
  have hk' : (v.insertIdx (g + 1) .kick).getD k .unit = v.getD k .unit := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_insertIdx_of_lt
        (by omega)]
  rw [seg, seg, lineAt_insert_lt hk, ite_eq_left (by omega), ite_eq_left (by omega), hk']

theorem seg_insert_gt (k : ℕ) : seg (v.insertIdx (g + 1) .kick) (g + 1 + 1 + k) =
    seg v (g + 1 + k) := by
  have hl : (v.insertIdx (g + 1) .kick).length = v.length + 1 := List.length_insertIdx_of_le_length
      (by omega) _
  have hk' : (v.insertIdx (g + 1) .kick).getD (g + 1 + 1 + k) .unit = v.getD (g + 1 + k) .unit := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_insertIdx_of_gt
        (by omega)]
    rw [show g + 1 + 1 + k - 1 = g + 1 + k by omega]
  have h1 := lineAt_insert_gt hg (1 + k)
  rw [show g + 1 + (1 + k) = g + 1 + 1 + k by omega, show g + (1 + k) = g + 1 + k by omega] at h1
  rw [seg, seg, h1, hk', hl]
  simp only [show g + 1 + 1 + k + 1 < v.length + 1 ↔ g + 1 + k + 1 < v.length by omega]

theorem itemWord_insert : itemWord (v.insertIdx (g + 1) .kick) =
    cutWord v g [.line (lineAt v g), .idx 1, .line (lineAt v g)] := by
  have hl : (v.insertIdx (g + 1) .kick).length = v.length + 1 := List.length_insertIdx_of_le_length
      (by omega) _
  have h : List.range (v.length + 1) = List.range (g + 1 + 1 + (v.length - (g + 1))) :=
      congrArg _ (by omega)
  have h0 : seg (v.insertIdx (g + 1) .kick) (g + 1) = [.line (lineAt v g), .idx 1] := by
    have h1 := lineAt_insert_gt hg 0
    rw [add_zero, add_zero] at h1
    have hk : (v.insertIdx (g + 1) .kick).getD (g + 1) .unit = .kick := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_insertIdx_self, ite_eq_left (by omega)]
      rfl
    rw [seg, hk, h1, ite_eq_left (by omega)]
    rfl
  have h2 : (List.range g).map (seg (v.insertIdx (g + 1) .kick)) = (List.range g).map (seg v) :=
    List.map_congr_left fun k hk => seg_insert_lt hg (List.mem_range.mp hk).le
  rw [itemWord_seg, hl, h, List.range_add, List.range_succ, List.range_succ, cutWord]
  simp only [List.map_append, List.map_map, List.reverse_append, List.flatten_append, List.map_cons,
      List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatten_cons, List.flatten_nil,
        List.append_nil,
    Function.comp_def, h2, h0, seg_insert_lt hg le_rfl, seg_insert_gt hg]
  rw [show seg v g = [.line (lineAt v g)] ++ (v.getD g .unit).item by rw [seg, ite_eq_left hg]]
  simp only [List.cons_append, List.nil_append]

omit hg in
theorem prod_range_insert {C : Type*} [CommRing C] {F F' : ℕ → C} (h1 : ∀ k ≤ g, F' k = F k)
    (h2 : ∀ k, F' (g + 1 + k) = F (g + k)) (n : ℕ) :
    ((List.range (g + 1 + 1 + n)).map F').prod = ((List.range (g + 1 + n)).map F).prod * F g := by
  have h3 : (List.range (g + 1)).map F' = (List.range (g + 1)).map F :=
    List.map_congr_left fun k hk => h1 k (Nat.le_of_lt_succ (List.mem_range.mp hk))
  have h4 : F' (g + 1) = F g := h2 0
  have h5 (k : ℕ) : F' (g + 1 + 1 + k) = F (g + 1 + k) := by rw [add_assoc (g + 1), h2, add_assoc g]
  rw [List.range_add (n := g + 1 + 1) (m := n), List.range_add (n := g + 1) (m := 1),
      List.range_add (n := g + 1) (m := n), List.range_one]
  simp only [List.map_append, List.map_map, List.prod_append, h3, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, h4,
    Function.comp_def, h5]
  ring

theorem lineNos_insert {C : Type*} [CommRing C] (f : ℕ → C) (num : List (ℕ × ℤ) → ℕ) :
    ((lineNos num (v.insertIdx (g + 1) .kick)).map f).prod =
      ((lineNos num v).map f).prod * f (num (lineAt v g)) := by
  have hl : (v.insertIdx (g + 1) .kick).length = v.length + 1 := List.length_insertIdx_of_le_length
      (by omega) _
  have h3 : v.length - 1 = g + 1 + (v.length - 1 - (g + 1)) := by omega
  have h4 : v.length + 1 - 1 = g + 1 + 1 + (v.length - 1 - (g + 1)) := by omega
  have h := prod_range_insert (F := fun e => f (num (lineAt v e))) (F' := fun e =>
      f (num (lineAt (v.insertIdx (g + 1) .kick) e)))
    (fun k hk => by rw [lineAt_insert_lt hk]) (fun k => by rw [lineAt_insert_gt hg])
        (v.length - 1 - (g + 1))
  rw [← h3, ← h4] at h
  rw [lineNos, lineNos, hl, List.map_map, List.map_map]
  exact h

omit hg in
theorem count_insert (hg : g + 1 < v.length) (i : ℕ) : (v.insertIdx (g + 1) .kick).count (.ph i) =
    v.count (.ph i) := by
  rw [(List.perm_insertIdx _ _ (by omega)).count_eq, List.count_cons]
  simp

theorem photons_insert : photons (v.insertIdx (g + 1) .kick) = photons v := by
  simp only [photons, count_insert hg]

theorem lineSign_insert : lineSign (v.insertIdx (g + 1) .kick) = -lineSign v := by
  have hl : (v.insertIdx (g + 1) .kick).length = v.length + 1 := List.length_insertIdx_of_le_length
      (by omega) _
  rw [lineSign, lineSign, hl, show v.length + 1 - 1 = v.length - 1 + 1 by omega, pow_succ]
  ring

end Insert

/-! ### One of the two inverse lines goes away -/

/-- The letter `z` in the place of the index `a`. -/
def atIdx (a : ℕ) (z : Letter (List (ℕ × ℤ))) (q : ℕ) : Letter (List (ℕ × ℤ)) := if q =
    a then z else .idx q

/-- The trace of a term with one open index `a`, contracted with the vector `x`. -/
def Term.traceAt {C : Type*} [CommRing C] (Δ : Data C) (a : ℕ) (x : List (ℕ × ℤ)) (t : Term) : C :=
  t.coeff Δ * ((-1) ^ t.q.length *
    wordTrace Δ.dim Δ.pair 1 ((t.w.map Item.factor).map (Factor.sub (atIdx a (.vec x)))))

/-- The two terms of the line `g` in which the transfer has the place of the line, times `m`. -/
def kickLine (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) (g : ℕ) : List Term :=
  let q := 0 :: 1 :: (photons v).map (2 + ·)
  let m := m * lineSign v * photonSign v
  [⟨[[-2 * m]], lineNos num v, q, .line outP :: .idx 1 :: .idx 0 :: .line outP :: cutWord v g
      [.idx 1]⟩,
    ⟨[[2 * m]], lineNos num v, q, .line outP :: .idx 0 :: .idx 1 :: .line outP :: cutWord v g
        [.idx 1]⟩]

/-- The two terms with the open index `1`, times `m`. They do not depend on the line. -/
def openTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  let q := 0 :: (photons v).map (2 + ·)
  let m := m * lineSign v * photonSign v
  [⟨[[m]], lineNos num v, q, .line outP :: .idx 1 :: .idx 0 :: .line outP :: itemWord v⟩,
    ⟨[[-m]], lineNos num v, q, .line outP :: .idx 0 :: .idx 1 :: .line outP :: itemWord v⟩]

/-- `(1 + l) γ (1 + l)` in a word. The product of the scalar product and the inverse line is a
number. -/
theorem wordTrace_double {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) {l : List (ℕ × ℤ)}
    {i : C}
    (hi : (Δ.pair l l + 1) * i = 2) {A B : List Item}
    (h : PairedF ((A ++ .idx 1 :: B).map Item.factor)) :
    i * wordTrace Δ.dim Δ.pair 1 ((A ++ .line l :: .idx 1 :: .line l :: B).map Item.factor) =
      2 * wordTrace Δ.dim Δ.pair 1 ((A ++ .idx 1 :: B).map Item.factor) +
      2 * i * wordTrace Δ.dim Δ.pair 1 (((A ++ .line l :: B).map Item.factor).map
          (Factor.sub (atIdx 1 (.vec l)))) := by
  have hp : PairedF (.site (.idx 1) :: (A.map Item.factor ++ B.map Item.factor)) := by
    refine h.perm ?_
    rw [List.map_append, List.map_cons]
    exact List.perm_middle
  have key := wordTrace_insert_idx (d := Δ.dim) (M := 1) (pair_comm hs) l hp
  have he : ((A ++ .line l :: B).map Item.factor) = A.map Item.factor ++
      .prop l :: B.map Item.factor := by
    rw [List.map_append, List.map_cons]; rfl
  have hput : Letter.put 1 (.vec l) = Letter.sub (atIdx 1 (.vec l)) := by
    funext z; cases z <;> rfl
  rw [wordTrace_eq_ev _ _ _ (List.map _ (List.map _ _)), ev_map_sub, he, ← hput]
  simp only [List.map_append, List.map_cons, Item.factor]
  rw [key]
  linear_combination hi * wordTrace Δ.dim Δ.pair 1 (A.map Item.factor ++
      .site (.idx 1) :: B.map Item.factor)

section Split
variable {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (num : List (ℕ × ℤ) → ℕ) (m : ℤ)
include hs

/-- The word of one of the two terms: `s` is the outer factor. -/
theorem kick_term {v : List Point} {g : ℕ} (hg : g + 1 < v.length)
    (hi : (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g)) = 2) (s : List Item)
        (c : ℤ)
    (h : closed (0 :: 1 :: (photons v).map (2 + ·)) (s ++ cutWord v g [.idx 1]) = true) :
    Term.trace Δ ⟨[[c]], lineNos num (v.insertIdx (g + 1) .kick), 0 :: 1 :: (photons v).map (2 + ·),
        s ++ itemWord (v.insertIdx (g + 1) .kick)⟩ =
      Term.trace Δ ⟨[[2 * c]], lineNos num v, 0 :: 1 :: (photons v).map (2 + ·), s ++
          cutWord v g [.idx 1]⟩ +
      2 * Δ.inv (num (lineAt v g)) *
        Term.traceAt Δ 1 (lineAt v g) ⟨[[-c]], lineNos num v, 0 :: (photons v).map (2 + ·), s ++
            itemWord v⟩ := by
  have hw (z : List Item) : s ++ cutWord v g z =
      (s ++ ((List.range (v.length - (g + 1))).map fun k => seg v (g + 1 + k)).reverse.flatten) ++
        (z ++ ((v.getD g .unit).item ++ ((List.range g).map (seg v)).reverse.flatten)) := by
    rw [cutWord, List.append_assoc]
  have hp := pairedF_of_closed h
  rw [hw] at hp
  have key := wordTrace_double (A := s ++ ((List.range (v.length - (g + 1))).map fun k =>
      seg v (g + 1 + k)).reverse.flatten)
    (B := (v.getD g .unit).item ++ ((List.range g).map (seg v)).reverse.flatten) hs hi hp
  rw [itemWord_insert hg, itemWord_cut hg, Term.trace, Term.trace, Term.traceAt]
  simp only [Term.coeff, lineNos_insert hg, hw, List.length_cons, List.length_map, List.map_cons,
      List.map_nil, List.prod_cons,
    List.prod_nil, polyAt_cons, polyAt_nil]
  push_cast
  simp only [List.cons_append, List.nil_append] at key ⊢
  linear_combination (c : C) * ((lineNos num v).map Δ.inv).prod *
      (-1) ^ ((photons v).length + 1 + 1) * key

/-- **The terms of one line are the two terms without the double line, and the two open terms
contracted with the line.** -/
theorem kick_split {v : List Point} {g : ℕ} (hg : g + 1 < v.length)
    (hi : (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g)) = 2)
    (h : allClosed (kickLine num m v g) = true) :
    ((kickTerms num m (v.insertIdx (g + 1) .kick)).map (Term.trace Δ)).sum =
      ((kickLine num m v g).map (Term.trace Δ)).sum + 2 * Δ.inv (num (lineAt v g)) *
        ((openTerms num m v).map (Term.traceAt Δ 1 (lineAt v g))).sum := by
  have h' := List.all_eq_true.1 h
  have h1 := kick_term hs num hg hi [.line outP, .idx 1, .idx 0, .line outP]
      (-(m * lineSign v * photonSign v))
    (h' _ List.mem_cons_self)
  have h2 := kick_term hs num hg hi [.line outP, .idx 0, .idx 1, .line outP] (m * lineSign v *
      photonSign v)
    (h' _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hA : m * lineSign (v.insertIdx (g + 1) .kick) * photonSign (v.insertIdx (g + 1) .kick) =
      -(m * lineSign v * photonSign v) := by
    rw [photonSign, photons_insert hg, lineSign_insert hg, photonSign]; ring
  simp only [kickTerms, kickLine, openTerms, photons_insert hg, hA, neg_neg, List.map_cons,
      List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  simp only [neg_neg, List.cons_append, List.nil_append] at h1 h2
  rw [h1, h2, show 2 * -(m * lineSign v * photonSign v) = -2 *
      (m * lineSign v * photonSign v) by ring]
  ring

end Split

end QED.FourLoop.LineTrace
