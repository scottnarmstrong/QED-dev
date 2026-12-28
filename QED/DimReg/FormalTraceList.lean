/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo

/-!
# The product of two traces as an explicit list

`twoWord_eq_sum` says that a product of two traces is a sum of traces of the second word, in which
the common indices are replaced by letters. Here the coefficients and the letters are computed.
The vectors of the first word have numbers, so the list does not depend on the vectors.

* `picks`, `choices`, `combos`: the places of a list, the terms of a product of propagators, and
  the pairings of a word;
* `Entry`, `entries`: a term of the sum: an integer, a power of the mass, scalar products, and the
  letters in the places of the indices;
* `twoWord_eq_entries`: **the product of two traces is the sum over the list**;
* `letterTrace_rename`, `wordTrace_rename`: the names of the contracted indices do not matter;
* `Tree`, `sameSum`, `sum_eq_of_check`: two sums over lists of keys with integer coefficients are
  equal if the coefficients of each key are; this is checked by a computation.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R]

/-! ### Lists of terms -/

/-- The places of a list: the alternating sign, the entry, and the other entries. -/
def picks {α : Type*} : List α → List (ℤ × α × List α)
  | [] => []
  | z :: l => (1, z, l) :: (picks l).map fun t => (-t.1, t.2.1, z :: t.2.2)

theorem con_eq_picks {α : Type*} (F : α → List α → R) (l : List α) :
    con F l = ((picks l).map fun t => (t.1 : R) * F t.2.1 t.2.2).sum := by
  induction l generalizing F with
  | nil => rfl
  | cons z l ih =>
    rw [con, ih, picks, List.map_cons, List.sum_cons, List.map_map, sub_eq_add_neg,
      ← neg_one_mul, ← List.sum_map_mul_left]
    simp [Function.comp_def]

/-- The map `f` is applied to the vectors. -/
def Factor.over {W : Type*} (f : V → W) : Factor V → Factor W
  | .site z => .site (z.on f)
  | .prop v => .prop (f v)

/-- The terms of a product of propagators: the integer, the power of the mass, the letters. -/
def choices : List (Factor ℕ) → List (ℤ × ℕ × List (Letter ℕ))
  | [] => [(1, 0, [])]
  | .site z :: w => (choices w).map fun t => (t.1, t.2.1, z :: t.2.2)
  | .prop v :: w => (choices w).flatMap fun t =>
      [(t.1, t.2.1 + 1, t.2.2), (-t.1, t.2.1, .vec v :: t.2.2)]

theorem expand_over (M : R) (v : ℕ → V) (w : List (Factor ℕ)) :
    expand M (w.map (Factor.over v)) =
      (choices w).map fun t => ((t.1 : R) * M ^ t.2.1, t.2.2.map (Letter.on v)) := by
  induction w with
  | nil => simp [expand, choices]
  | cons z w ih =>
    rcases z with z | u
    · simp [Factor.over, expand, choices, ih, Function.comp_def]
    · simp only [List.map_cons, Factor.over, expand, choices, ih, List.flatMap_map,
        List.map_flatMap]
      refine List.flatMap_congr fun t _ => ?_
      simp only [List.map_nil, Letter.on, pow_succ, Int.cast_neg, neg_mul]
      rw [mul_left_comm, mul_comm M]

/-- The letter in the place of the index `r`. -/
def look : List (ℕ × Letter ℕ) → ℕ → Letter ℕ
  | [], r => .idx r
  | p :: s, r => if r = p.1 then p.2 else look s r

/-- A term of the product of two traces. -/
structure Entry where
  /-- The integer. -/
  coef : ℤ
  /-- The power of the mass. -/
  pow : ℕ
  /-- The scalar products. -/
  dots : List (ℕ × ℕ)
  /-- The letters in the places of the indices. -/
  subs : List (ℕ × Letter ℕ)

/-- The first letter `a` of the first word is paired with its letter `z`. -/
def Entry.pair (a z : Letter ℕ) (t : Entry) : Entry :=
  match a, z with
  | .vec v, .vec u => ⟨t.coef, t.pow, (v, u) :: t.dots, t.subs⟩
  | .vec v, .idx q => ⟨t.coef, t.pow, t.dots, (q, .vec v) :: t.subs⟩
  | .idx q, z => ⟨t.coef, t.pow, t.dots, (q, z.sub (look t.subs)) :: t.subs⟩

/-- The product with an integer and a power of the mass. -/
def Entry.times (c : ℤ) (n : ℕ) (t : Entry) : Entry := ⟨c * t.coef, n + t.pow, t.dots, t.subs⟩

/-- All pairings of a word of length at most `n`. -/
def combos : ℕ → List (Letter ℕ) → List Entry
  | _, [] => [⟨4, 0, [], []⟩]
  | 0, _ :: _ => []
  | n + 1, a :: l => (picks l).flatMap fun p =>
      (combos n p.2.2).map fun t => (t.pair a p.2.1).times (-p.1) 0

/-- **The list of a word with propagators.** -/
def entries (l : List (Factor ℕ)) : List Entry := (choices l).flatMap fun a =>
  (combos a.2.2.length a.2.2).map (Entry.times a.1 a.2.1)

/-- A product of scalar products of the vectors `v`. -/
def dotsVal (B : V → V → R) (v : ℕ → V) (l : List (ℕ × ℕ)) : R :=
  (l.map fun p => B (v p.1) (v p.2)).prod

/-- The coefficient of a term. -/
def Entry.val (B : V → V → R) (v : ℕ → V) (M : R) (t : Entry) : R :=
  t.coef * (M ^ t.pow * dotsVal B v t.dots)

/-- The letters in the places of the indices. -/
def Entry.fill (v : ℕ → V) (t : Entry) (r : ℕ) : Letter V := (look t.subs r).on v

/-! ### The sum over the list -/

theorem length_picks {α : Type*} {l : List α} {p : ℤ × α × List α} (h : p ∈ picks l) :
    p.2.2.length + 1 = l.length := by
  induction l generalizing p with
  | nil => simp [picks] at h
  | cons z l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      simp [ih ht]

theorem on_sub (v : ℕ → V) (s : List (ℕ × Letter ℕ)) (z : Letter ℕ) :
    (z.on v).sub (fun r => (look s r).on v) = (z.sub (look s)).on v := by
  rcases z with u | q <;> rfl

theorem put_fill (v : ℕ → V) (t : Entry) (q : ℕ) (z : Letter ℕ) (w : List (Letter V)) :
    (w.map (Letter.put q (z.on v))).map (Letter.sub (t.fill v)) =
      w.map (Letter.sub fun r => (look ((q, z.sub (look t.subs)) :: t.subs) r).on v) := by
  rw [put_sub]
  refine List.map_congr_left fun x _ => congrArg (fun σ => Letter.sub σ x) (funext fun r => ?_)
  simp only [look, Entry.fill]
  split_ifs
  · exact on_sub v t.subs z
  · rfl

theorem pairTwo_on (d : R) (B : V → V → R) (v : ℕ → V) (M : R) (a z : Letter ℕ)
    (m : List (Letter ℕ)) (K : List Entry) (c : ℤ)
    (h : ∀ w, twoTrace d B (m.map (Letter.on v)) w =
      (K.map fun t => t.val B v M * letterTrace d B (w.map (Letter.sub (t.fill v)))).sum)
    (w : List (Letter V)) :
    c * pairTwo d B w (a.on v) (z.on v) (m.map (Letter.on v)) =
      ((K.map fun t => (t.pair a z).times c 0).map fun t =>
        t.val B v M * letterTrace d B (w.map (Letter.sub (t.fill v)))).sum := by
  rw [List.map_map]
  rcases a with a | q
  · rcases z with z | q
    · simp only [Letter.on, pairTwo, h, ← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun t _ => ?_)
      simp only [Function.comp_apply, Entry.pair, Entry.times, Entry.val, dotsVal, List.map_cons,
        List.prod_cons, Int.cast_mul, Nat.zero_add]
      change _ = _ * letterTrace d B (w.map (Letter.sub (t.fill v)))
      ring
    · simp only [Letter.on, pairTwo, h, ← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun t _ => ?_)
      have e : (w.map (Letter.put q (.vec (v a)))).map (Letter.sub (t.fill v)) =
          w.map (Letter.sub fun r => (look ((q, .vec a) :: t.subs) r).on v) :=
        put_fill v t q (.vec a) w
      rw [e]
      simp only [Function.comp_apply, Entry.pair, Entry.times, Entry.val, Int.cast_mul,
        Nat.zero_add]
      change _ = _ * letterTrace d B (w.map (Letter.sub fun r => (look _ r).on v))
      ring
  · have h1 : pairTwo d B w ((Letter.idx q : Letter ℕ).on v) (z.on v) (m.map (Letter.on v)) =
        twoTrace d B (m.map (Letter.on v)) (w.map (Letter.put q (z.on v))) := by
      rcases z with z | s <;> rfl
    rw [h1, h, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    rw [put_fill]
    simp only [Function.comp_apply, Entry.pair, Entry.times, Entry.val, Int.cast_mul, Nat.zero_add]
    change _ = _ * letterTrace d B (w.map (Letter.sub fun r => (look _ r).on v))
    ring

theorem sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem twoTrace_eq_combos (d : R) (B : V → V → R) (v : ℕ → V) (M : R) (n : ℕ)
    (l : List (Letter ℕ)) (hl : l.length ≤ n) (w : List (Letter V)) :
    twoTrace d B (l.map (Letter.on v)) w = ((combos n l).map fun t =>
      t.val B v M * letterTrace d B (w.map (Letter.sub (t.fill v)))).sum := by
  have h0 (w : List (Letter V)) : twoTrace d B [] w = (([⟨4, 0, [], []⟩] : List Entry).map fun t =>
      t.val B v M * letterTrace d B (w.map (Letter.sub (t.fill v)))).sum := by
    have h1 : w.map (Letter.sub (Entry.fill v ⟨4, 0, [], []⟩)) = w := sub_idx w
    rw [twoTrace_nil, List.map_singleton, h1]
    simp [Entry.val, dotsVal]
  induction n generalizing l w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact h0 w
  | succ n ih =>
    rcases l with _ | ⟨a, l⟩
    · exact h0 w
    · rw [List.map_cons, twoTrace_cons, con_map, con_eq_picks, combos, sum_flatMap,
        ← neg_one_mul, ← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun p hp => ?_)
      have hm : p.2.2.length ≤ n := by
        have := length_picks hp
        simp only [List.length_cons] at hl
        omega
      rw [← pairTwo_on d B v M a p.2.1 p.2.2 _ (-p.1) (ih p.2.2 hm) w]
      push_cast
      ring

/-- **The product of two traces as a sum over an explicit list.** -/
theorem twoWord_eq_entries (d : R) (B : V → V → R) (v : ℕ → V) (M m : R) (l : List (Factor ℕ))
    (w : List (Factor V)) :
    twoWord d B M m (l.map (Factor.over v)) w = ((entries l).map fun t =>
      t.val B v M * wordTrace d B m (w.map (Factor.sub (t.fill v)))).sum := by
  have h1 (K : List Entry) : ev (fun b => (K.map fun t => t.val B v M *
      letterTrace d B (b.map (Letter.sub (t.fill v)))).sum) m w =
      (K.map fun t => t.val B v M * wordTrace d B m (w.map (Factor.sub (t.fill v)))).sum := by
    induction K with
    | nil => simp [ev_zero]
    | cons t K ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ev_add, ih, ev_mul, wordTrace_eq_ev, ev_map_sub]
  rw [twoWord, ev, expand_over, List.map_map, entries, sum_flatMap]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply]
  rw [funext (twoTrace_eq_combos d B v M a.2.2.length a.2.2 le_rfl), h1, List.map_map,
    ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, Entry.times, Entry.val, Int.cast_mul, pow_add]
  change _ = _ * wordTrace d B m (w.map (Factor.sub (t.fill v)))
  ring

/-! ### Names of the indices -/

/-- The names of the indices are changed by `e`. -/
def rename (e : ℕ → ℕ) (q : ℕ) : Letter V := .idx (e q)

theorem joined_rename {e : ℕ → ℕ} (he : e.Injective) (a z : Letter V) (m : List (Letter V)) :
    joined (a.sub (rename e)) (z.sub (rename e)) (m.map (Letter.sub (rename e))) =
      (joined a z m).map (Letter.sub (rename e)) := by
  have h (q : ℕ) (y : Letter V) : (m.map (Letter.sub (rename e))).map
      (Letter.put (e q) (y.sub (rename e))) = (m.map (Letter.put q y)).map
        (Letter.sub (rename e)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with x | r
    · rfl
    · simp only [Function.comp_apply, Letter.sub, rename, Letter.put, he.eq_iff]
      split_ifs <;> rfl
  rcases a with v | q
  · rcases z with u | r
    · rfl
    · exact h r (.vec v)
  · have h1 (y : Letter V) (l : List (Letter V)) : joined (.idx q) y l =
        l.map (Letter.put q y) := by rcases y <;> rfl
    have h2 (y : Letter V) (l : List (Letter V)) : joined (.idx (e q)) y l =
        l.map (Letter.put (e q) y) := by rcases y <;> rfl
    rw [h1]
    exact (h2 _ _).trans (h q z)

/-- **The names of the contracted indices do not matter.** -/
theorem letterTrace_rename (d : R) (B : V → V → R) {e : ℕ → ℕ} (he : e.Injective)
    (l : List (Letter V)) :
    letterTrace d B (l.map (Letter.sub (rename e))) = letterTrace d B l := by
  induction l using word_induction with
  | h0 => rfl
  | h a l ih =>
    rw [List.map_cons, letterTrace_cons, letterTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have h1 : pairing d B (a.sub (rename e)) (z.sub (rename e)) = pairing d B a z := by
      rcases a with v | q <;> rcases z with u | r <;>
        simp [Letter.sub, rename, pairing, he.eq_iff]
    rw [h1, joined_rename he, ih]
    rw [length_joined]
    exact length_lt_of_perm hm

theorem wordTrace_rename (d m : R) (B : V → V → R) {e : ℕ → ℕ} (he : e.Injective)
    (w : List (Factor V)) :
    wordTrace d B m (w.map (Factor.sub (rename e))) = wordTrace d B m w := by
  rw [wordTrace_eq_ev, ev_map_sub, wordTrace_eq_ev]
  exact congrArg (fun f => ev f m w) (funext fun b => letterTrace_rename d B he b)

/-! ### Comparison of two lists of terms -/

section Tree

/-- A search tree: the numbers of the keys, and the coefficient of each key as a difference. -/
inductive Tree
  | leaf
  | node (l : Tree) (k p m : ℕ) (r : Tree)

/-- `f n`. The kernel computes `n` before `f`. -/
def force {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n + 1 with
  | 0 => f 0
  | n + 1 => f n

theorem force_eq {α : Type*} (n : ℕ) (f : ℕ → α) : force n f = f n := rfl

namespace Tree

/-- The coefficient `p - m` is added to that of the key `k`. -/
def add (k p m : ℕ) : Tree → Tree
  | leaf => node leaf k p m leaf
  | node l k' p' m' r => bif Nat.blt k k' then node (l.add k p m) k' p' m' r else
      bif Nat.blt k' k then node l k' p' m' (r.add k p m) else node l k' (p' + p) (m' + m) r

/-- `f` of the tree with one more term. The kernel computes the new tree before `f`. The recursor is
written out: with the equation compiler the recursion of the kernel becomes too deep. -/
noncomputable def addThen {α : Type*} (k p m : ℕ) (t : Tree) : (Tree → α) → α :=
  Tree.rec (motive := fun _ => (Tree → α) → α) (fun f => f (node leaf k p m leaf))
    (fun l k' p' m' r hl hr f =>
      bif Nat.blt k k' then hl fun l => f (node l k' p' m' r) else
        bif Nat.blt k' k then hr fun r => f (node l k' p' m' r) else
          force (p' + p) fun p => force (m' + m) fun m => f (node l k' p m r)) t

/-- The sum of the terms, for the values `f` of the keys. -/
def val (f : ℕ → R) : Tree → R
  | leaf => 0
  | node l k p m r => l.val f + ((p : R) - m) * f k + r.val f

/-- All coefficients are zero. -/
def zero : Tree → Bool
  | leaf => true
  | node l _ p m r => l.zero && (Nat.beq p m && r.zero)

theorem addThen_eq {α : Type*} (k p m : ℕ) (t : Tree) (f : Tree → α) :
    t.addThen k p m f = f (t.add k p m) := by
  induction t generalizing f with
  | leaf => rfl
  | node l k' p' m' r hl hr =>
    change (bif Nat.blt k k' then l.addThen k p m fun l => f (node l k' p' m' r) else
      bif Nat.blt k' k then r.addThen k p m fun r => f (node l k' p' m' r) else
        f (node l k' (p' + p) (m' + m) r)) = _
    rw [add]
    cases Nat.blt k k'
    · cases Nat.blt k' k
      · rfl
      · exact hr _
    · exact hl _

theorem val_add (f : ℕ → R) (k p m : ℕ) (t : Tree) :
    (t.add k p m).val f = ((p : R) - m) * f k + t.val f := by
  induction t with
  | leaf => simp [add, val]
  | node l k' p' m' r hl hr =>
    rw [add]
    cases h : Nat.blt k k'
    · cases h' : Nat.blt k' k
      · have e : k = k' := by
          have h1 : ¬k < k' := by rw [← Nat.blt_eq, h]; simp
          have h2 : ¬k' < k := by rw [← Nat.blt_eq, h']; simp
          omega
        subst e
        simp only [Bool.cond_false, val, Nat.cast_add]
        ring
      · simp only [Bool.cond_false, Bool.cond_true, val, hr]
        ring
    · simp only [Bool.cond_true, val, hl]
      ring

theorem val_eq_zero (f : ℕ → R) {t : Tree} (h : t.zero = true) : t.val f = 0 := by
  induction t with
  | leaf => rfl
  | node l k p m r hl hr =>
    simp only [zero, Bool.and_eq_true, Nat.beq_eq] at h
    rw [val, hl h.1, hr h.2.2, h.2.1]
    simp

variable {K : Type*}

/-- `f` of the tree with the terms of a list, multiplied by the sign `s`, for the numbers `o`. The
kernel unfolds `id` in its main loop, so the steps for a long list are not nested. -/
noncomputable def addList {α : Type*} (o : K → ℕ) (s : ℤ) : List (ℤ × K) → Tree → (Tree → α) → α
  | [], t, f => f t
  | a :: A, t, f => force (o a.2) fun k => force (s * a.1).toNat fun p =>
      force (-(s * a.1)).toNat fun m => id (t.addThen k p m fun t => addList o s A t f)

theorem addList_eq {α : Type*} (o : K → ℕ) (s : ℤ) (A : List (ℤ × K)) (t : Tree)
    (f : Tree → α) : addList o s A t f =
      f (A.foldl (fun t a => t.add (o a.2) (s * a.1).toNat (-(s * a.1)).toNat) t) := by
  induction A generalizing t with
  | nil => rfl
  | cons a A ih => rw [addList, force_eq, force_eq, force_eq, id, addThen_eq, ih]; rfl

theorem val_foldl (o : K → ℕ) (s : ℤ) (f : ℕ → R) (A : List (ℤ × K)) (t : Tree) :
    (A.foldl (fun t a => t.add (o a.2) (s * a.1).toNat (-(s * a.1)).toNat) t).val f =
      s * (A.map fun a => (a.1 : R) * f (o a.2)).sum + t.val f := by
  induction A generalizing t with
  | nil => simp
  | cons a A ih =>
    have h : (((s * a.1).toNat : ℕ) : R) - ((-(s * a.1)).toNat : ℕ) = s * a.1 := by
      have := congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg (s * a.1))
      push_cast at this
      exact this
    rw [List.foldl_cons, ih, val_add, List.map_cons, List.sum_cons, h]
    ring

end Tree

variable {K : Type*} [DecidableEq K]

/-- The terms of `A` and `C` have the same sum for each key. The key `k` has the number `o k`, and
`c` gives the key back. -/
noncomputable def sameSum (o : K → ℕ) (c : ℕ → K) (A C : List (ℤ × K)) : Bool :=
  A.all (fun a => decide (c (o a.2) = a.2)) && (C.all (fun a => decide (c (o a.2) = a.2)) &&
    Tree.addList o (-1) C .leaf fun t => Tree.addList o 1 A t Tree.zero)

/-- **Two sums with the same coefficient for each key are equal.** -/
theorem sum_eq_of_check (o : K → ℕ) (c : ℕ → K) {A C : List (ℤ × K)} (h : sameSum o c A C = true)
    (f : K → R) :
    (A.map fun a => (a.1 : R) * f a.2).sum = (C.map fun a => (a.1 : R) * f a.2).sum := by
  simp only [sameSum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hA, hC, h⟩ := h
  have hf {A : List (ℤ × K)} (h : ∀ a ∈ A, c (o a.2) = a.2) :
      (A.map fun a => (a.1 : R) * f a.2) = A.map fun a => (a.1 : R) * f (c (o a.2)) :=
    List.map_congr_left fun a ha => by rw [h a ha]
  rw [hf hA, hf hC]
  rw [Tree.addList_eq, Tree.addList_eq] at h
  have h3 := Tree.val_eq_zero (fun n => f (c n)) h
  rw [Tree.val_foldl, Tree.val_foldl, Tree.val] at h3
  push_cast at h3
  linear_combination h3

end Tree

end QED.DimReg.FormalTrace

end
