/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rules for traces of slashed vectors in integer dimensions

The matrices behind the trace anticommute to `-2` times the scalar product, and the trace is cyclic.
For words of vectors these rules follow from the recursion (`vecTrace_swap`, `vecTrace_rotate`);
they determine the trace (`eq_vecTrace`).

If some vectors resolve the scalar product (`Frame`), a contracted index is a sum over them. Then
the rules hold for all paired words, by induction on the number of indices: `Frame.swap`,
`Frame.swap_idx`, `Frame.swap_idx_idx`, `Frame.idx_idx`, `Frame.rotate`.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R S : Type*} [CommRing R] [CommRing S]

/-! ### Words of vectors -/

/-- The trace of a word of vectors. -/
def vecTrace (d : R) (B : V → V → R) (l : List V) : R := letterTrace d B (l.map .vec)

section Vectors

variable (d : R) (B : V → V → R)

theorem vecTrace_cons (v : V) (l : List V) :
    vecTrace d B (v :: l) = -con (fun w m => B v w * vecTrace d B m) l := by
  rw [vecTrace, List.map_cons, letterTrace_cons, con_map]; rfl

theorem con_con (f : List V → R) (v w : V) (l : List V) :
    con (fun x m => B v x * con (fun y k => B w y * f k) m) l +
      con (fun x m => B w x * con (fun y k => B v y * f k) m) l = 0 := by
  induction l generalizing f with
  | nil => simp [con]
  | cons z l ih =>
    have h (v w : V) : con (fun x m => B v x * con (fun y k => B w y * f k) m) (z :: l) =
        B v z * con (fun y k => B w y * f k) l - B w z * con (fun y k => B v y * f k) l +
          con (fun x m => B v x * con (fun y k => B w y * f (z :: k)) m) l := by
      have e : (fun x m => B v x * con (fun y k => B w y * f k) (z :: m)) = fun x m =>
          B w z * (B v x * f m) + -1 * (B v x * con (fun y k => B w y * f (z :: k)) m) := by
        funext x m; rw [con]; ring
      rw [con, e, con_add, con_mul, con_mul]; ring
    rw [h, h]
    linear_combination ih fun k => f (z :: k)

theorem con_swap (u v w : V) (k : R) : ∀ (a c : List V) (G : List V → R),
    (∀ a' c' : List V, a'.length + c'.length < a.length + c.length →
      G (a' ++ v :: w :: c') + G (a' ++ w :: v :: c') = k * G (a' ++ c')) →
    con (fun y m => B u y * G m) (a ++ v :: w :: c) +
      con (fun y m => B u y * G m) (a ++ w :: v :: c) =
        k * con (fun y m => B u y * G m) (a ++ c)
  | [], c, G, h => by
    have e : con (fun y m => B u y * G (v :: w :: m)) c +
        con (fun y m => B u y * G (w :: v :: m)) c =
        k * con (fun y m => B u y * G m) c := by
      rw [← con_add, ← con_mul]
      refine con_congr fun z m hm => ?_
      have := h [] m (by simpa using length_lt_of_perm hm)
      simp only [List.nil_append] at this
      linear_combination B u z * this
    simp only [List.nil_append, con]
    linear_combination e
  | x :: a, c, G, h => by
    have ih := con_swap u v w k a c (fun m => G (x :: m)) fun a' c' h' =>
      h (x :: a') c' (by simp only [List.length_cons]; omega)
    have h0 := h a c (by simp)
    simp only [List.cons_append, con]
    linear_combination B u x * h0 - ih

/-- Two neighbours are exchanged in a word of vectors. -/
theorem vecTrace_swap (hB : ∀ v w, B v w = B w v) (v w : V) (a c : List V) :
    vecTrace d B (a ++ v :: w :: c) + vecTrace d B (a ++ w :: v :: c) =
      -2 * B v w * vecTrace d B (a ++ c) := by
  induction hn : a.length + c.length using Nat.strong_induction_on generalizing a c with
  | _ n ih =>
    rcases a with _ | ⟨u, a⟩
    · have h (v w : V) : vecTrace d B (v :: w :: c) = -(B v w * vecTrace d B c) -
          con (fun x m => B v x * con (fun y k => B w y * vecTrace d B k) m) c := by
        have e : (fun y m => B v y * vecTrace d B (w :: m)) = fun y m =>
            -1 * (B v y * con (fun y k => B w y * vecTrace d B k) m) := by
          funext y m; rw [vecTrace_cons]; ring
        rw [vecTrace_cons, con, e, con_mul]; ring
      simp only [List.nil_append, h]
      rw [hB w v]
      linear_combination -con_con B (vecTrace d B) v w c
    · have h := con_swap B u v w (-2 * B v w) a c (vecTrace d B) fun a' c' h' =>
        ih _ (by simp only [List.length_cons] at hn; omega) a' c' rfl
      simp only [List.cons_append, vecTrace_cons]
      linear_combination -h

theorem vecTrace_odd (l : List V) (h : Odd l.length) : vecTrace d B l = 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨v, l⟩
    · simp at h
    · rw [vecTrace_cons, con_congr (G := fun _ _ => 0 * 0) fun w m hm => ?_, con_mul, zero_mul,
        neg_zero]
      have h1 := hm.length_eq
      simp only [List.length_cons] at h1 hn h
      rw [ih m.length (by omega) m (by rw [← h1] at h; obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩)
        rfl, mul_zero, mul_zero]

variable {d B}

/-- A vector is moved to the end, for a function on words with the rule for neighbours. -/
theorem move_of_swap {f : List V → R} (hf : ∀ v w a c, f (a ++ v :: w :: c) + f (a ++ w :: v :: c) =
    -2 * B v w * f (a ++ c)) (v : V) : ∀ l p : List V, f (p ++ v :: l) =
      (-1) ^ l.length * f (p ++ l ++ [v]) + -2 * con (fun w m => B v w * f (p ++ m)) l
  | [], p => by simp [con]
  | w :: l, p => by
    have h1 := hf v w p l
    have h2 := move_of_swap hf v l (p ++ [w])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
    rw [con, List.length_cons, pow_succ]
    linear_combination h1 - h2

/-- A word of vectors may be rotated. -/
theorem vecTrace_rotate (hB : ∀ v w, B v w = B w v) (v : V) (l : List V) :
    vecTrace d B (l ++ [v]) = vecTrace d B (v :: l) := by
  rcases Nat.even_or_odd l.length with h | h
  · rw [vecTrace_odd _ _ _ (by simpa using h.add_one),
      vecTrace_odd _ _ _ (by simpa using h.add_one)]
  · have h1 := move_of_swap (vecTrace_swap d B hB) v l []
    have h2 := vecTrace_cons d B v l
    simp only [List.nil_append, h.neg_one_pow] at h1
    linear_combination h1 - 2 * h2

/-- The rules for neighbours and for rotations, the value of the empty word and zero for words of
odd length determine a function on words. -/
theorem eq_vecTrace (h2 : IsUnit (2 : R)) {f : List V → R} (h0 : f [] = 4)
    (hf : ∀ v w a c, f (a ++ v :: w :: c) + f (a ++ w :: v :: c) = -2 * B v w * f (a ++ c))
    (hr : ∀ v l, f (l ++ [v]) = f (v :: l)) (ho : ∀ l, Odd l.length → f l = 0) (l : List V) :
    f l = vecTrace d B l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨v, l⟩
    · rw [h0, vecTrace, List.map_nil, letterTrace_nil]
    · rcases Nat.even_or_odd l.length with h | h
      · have h' : Odd (v :: l).length := by simpa using h.add_one
        rw [ho _ h', vecTrace_odd _ _ _ h']
      · have h1 := move_of_swap hf v l []
        have h3 : con (fun w m => B v w * f m) l = con (fun w m => B v w * vecTrace d B m) l :=
          con_congr fun w m hm => by
            rw [ih m.length (by have := length_lt_of_perm hm; simp at hn; omega) m rfl]
        simp only [List.nil_append, h.neg_one_pow, hr, h3] at h1
        rw [vecTrace_cons]
        refine h2.mul_left_cancel ?_
        linear_combination h1

end Vectors

/-! ### Words with indices, when the dimension is an integer -/

/-- Vectors `e i` that resolve the scalar product; the sum of their squares is the dimension. -/
structure Frame {ι : Type*} [Fintype ι] (d : R) (B : V → V → R) (e : ι → V) : Prop where
  symm : ∀ v w, B v w = B w v
  res : ∀ v w, B v w = ∑ i, B v (e i) * B (e i) w
  dim : ∑ i, B (e i) (e i) = d

/-- A word without indices is a word of vectors. -/
theorem exists_vec : ∀ l : List (Letter V), (∀ q, count q l = 0) → ∃ m : List V, l = m.map .vec
  | [], _ => ⟨[], rfl⟩
  | .vec v :: l, h => by
    obtain ⟨m, rfl⟩ := exists_vec l fun q => by simpa using h q
    exact ⟨v :: m, rfl⟩
  | .idx q :: l, h => by simpa using h q

/-- The number of indices in a word. -/
def size (l : List (Letter V)) : ℕ := l.countP fun | .vec _ => false | .idx _ => true

theorem size_put (q : ℕ) (v : V) (l : List (Letter V)) :
    size (l.map (Letter.put q (.vec v))) + count q l = size l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with w | r
    · simpa [size, Letter.put] using ih
    · have h (z : Letter V) (m : List (Letter V)) : size (z :: m) = size m + size [z] := by
        simp only [size, List.countP_cons, List.countP_nil, zero_add]
      rw [List.map_cons, h, h (.idx r), count_idx, ← ih, Letter.put]
      have h1 : size [(.idx r : Letter V)] = 1 := rfl
      have h2 : size [(.vec v : Letter V)] = 0 := rfl
      split_ifs <;> omega

/-- Induction on the number of indices: an index that occurs twice is replaced by vectors. -/
theorem index_induction {P : List (Letter V) → Prop} (h0 : ∀ m : List V, P (m.map .vec))
    (h : ∀ l q, Paired l → count q l = 2 → (∀ v, P (l.map (Letter.put q (.vec v)))) → P l)
    (l : List (Letter V)) (hl : Paired l) : P l := by
  induction hn : size l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases h1 : ∀ q, count q l = 0
    · obtain ⟨m, rfl⟩ := exists_vec l h1
      exact h0 m
    · push Not at h1
      obtain ⟨q, hq⟩ := h1
      have h2 := (hl q).resolve_left hq
      refine h l q hl h2 fun v => ih _ ?_ _ (hl.put v) rfl
      have := size_put q v l
      omega

theorem map_append_split {α β : Type*} {f : α → β} {a c : List β} {m : List α}
    (h : a ++ c = m.map f) : ∃ a' c' : List α, a = a'.map f ∧ c = c'.map f := by
  obtain ⟨a', c', -, h1, h2⟩ := List.map_eq_append_iff.1 h.symm
  exact ⟨a', c', h1.symm, h2.symm⟩

namespace Frame

variable {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}

theorem index (F : Frame d B e) {l : List (Letter V)} (hl : Paired l) {q : ℕ}
    (hq : count q l = 2) :
    letterTrace d B l = ∑ i, letterTrace d B (l.map (Letter.put q (.vec (e i)))) :=
  letterTrace_index F.symm F.res F.dim l hl q hq

theorem swap (F : Frame d B e) (v w : V) (a c : List (Letter V)) (h : Paired (a ++ c)) :
    letterTrace d B (a ++ .vec v :: .vec w :: c) + letterTrace d B (a ++ .vec w :: .vec v :: c) =
      -2 * B v w * letterTrace d B (a ++ c) := by
  refine index_induction (P := fun l => ∀ a c, a ++ c = l →
    letterTrace d B (a ++ .vec v :: .vec w :: c) + letterTrace d B (a ++ .vec w :: .vec v :: c) =
      -2 * B v w * letterTrace d B (a ++ c)) (fun m => ?_) (fun l q hl hq ih => ?_) _ h a c rfl
  · intro a' c' h'
    obtain ⟨a, c, rfl, rfl⟩ := map_append_split h'
    simpa [vecTrace] using vecTrace_swap d B F.symm v w a c
  · rintro a c rfl
    have hc (x y : V) : ∀ r, count r (a ++ .vec x :: .vec y :: c) = count r (a ++ c) := fun r => by
      simp [count_append]
    have hs (x y : V) := F.index (l := a ++ .vec x :: .vec y :: c)
      (fun r => by rw [hc]; exact hl r) (q := q) (by rw [hc, hq])
    rw [hs, hs, F.index hl hq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [Letter.put] using ih (e i) _ _ List.map_append.symm

theorem swap_idx (F : Frame d B e) (v : V) (q : ℕ) (a c : List (Letter V))
    (h : Paired (.idx q :: (a ++ c))) :
    letterTrace d B (a ++ .vec v :: .idx q :: c) + letterTrace d B (a ++ .idx q :: .vec v :: c) =
      -2 * letterTrace d B ((a ++ c).map (Letter.put q (.vec v))) := by
  have hc : ∀ r, count r (a ++ .vec v :: .idx q :: c) = count r (.idx q :: (a ++ c)) := fun r => by
    simp [count_append, add_assoc]
  have hc' : ∀ r, count r (a ++ .idx q :: .vec v :: c) = count r (.idx q :: (a ++ c)) := fun r => by
    simp [count_append, add_assoc]
  have hq : count q (.idx q :: (a ++ c)) = 2 := by
    have := h.count_one
    rw [count_idx, this]; simp
  rw [F.index (fun r => by rw [hc]; exact h r) (q := q) (by rw [hc, hq]),
    F.index (fun r => by rw [hc']; exact h r) (q := q) (by rw [hc', hq]),
    letterTrace_put_sum Finset.univ d F.symm (x := fun i => B v (e i)) (F.res v) _ q h,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := F.swap v (e i) (a.map (Letter.put q (.vec (e i)))) (c.map (Letter.put q (.vec (e i))))
    (by rw [← List.map_append]; exact h.put_mark _)
  simp only [List.map_append, List.map_cons, Letter.put, ite_true]
  linear_combination this

theorem swap_idx_idx (F : Frame d B e) {q r : ℕ} (hqr : q ≠ r) (a c : List (Letter V))
    (h : Paired (.idx q :: .idx r :: (a ++ c))) :
    letterTrace d B (a ++ .idx q :: .idx r :: c) + letterTrace d B (a ++ .idx r :: .idx q :: c) =
      -2 * letterTrace d B ((a ++ c).map (Letter.put q (.idx r))) := by
  have hc : ∀ s, count s (a ++ .idx q :: .idx r :: c) =
      count s (.idx q :: .idx r :: (a ++ c)) := fun s => by
    simp only [count_append, count_idx]; omega
  have hc' : ∀ s, count s (a ++ .idx r :: .idx q :: c) =
      count s (.idx q :: .idx r :: (a ++ c)) := fun s => by
    simp only [count_append, count_idx]; omega
  have h1 := h.count_one
  have h2 := (h.perm (List.Perm.swap _ _ _)).count_one
  have hq : count q (.idx q :: .idx r :: (a ++ c)) = 2 := by
    rw [count_idx, h1, ite_eq_left rfl]
  rw [count_idx, ite_eq_right hqr.symm] at h1
  rw [count_idx, ite_eq_right hqr] at h2
  rw [F.index (fun s => by rw [hc]; exact h s) (q := q) (by rw [hc, hq]),
    F.index (fun s => by rw [hc']; exact h s) (q := q) (by rw [hc', hq]),
    F.index (h.put_idx hqr) (q := r)
      (by rw [count_put_idx, ite_eq_right hqr, ite_eq_left rfl]; omega),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : Paired (.idx r :: (a ++ c).map (Letter.put q (.vec (e i)))) := by
    simpa [Letter.put, hqr.symm] using h.put_mark (e i)
  have := F.swap_idx (e i) r (a.map (Letter.put q (.vec (e i))))
    (c.map (Letter.put q (.vec (e i)))) (by rw [← List.map_append]; exact hp)
  rw [put_idx_put]
  simp only [List.map_append, List.map_cons, Letter.put, ite_true, ite_eq_right hqr.symm] at this ⊢
  linear_combination this

theorem idx_idx (F : Frame d B e) (h2 : IsUnit (2 : R)) (q : ℕ) (a c : List (Letter V))
    (h : Paired (a ++ c)) (hq : count q (a ++ c) = 0) :
    letterTrace d B (a ++ .idx q :: .idx q :: c) = -d * letterTrace d B (a ++ c) := by
  have hc : ∀ r, count r (a ++ .idx q :: .idx q :: c) = count r (.idx q :: .idx q :: (a ++ c)) :=
    fun r => by simp [count_append, add_assoc]
  have hp : Paired (a ++ .idx q :: .idx q :: c) := fun r => by
    rw [hc, count_idx, count_idx]
    by_cases e : q = r
    · subst e; simp [hq]
    · simpa [e] using h r
  have ha : count q a = 0 ∧ count q c = 0 := by rw [count_append] at hq; omega
  have h1 : -d * letterTrace d B (a ++ c) = ∑ i, -(B (e i) (e i) * letterTrace d B (a ++ c)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, F.dim, neg_mul]
  rw [F.index hp (q := q) (by rw [hc]; simp [hq]), h1]
  refine Finset.sum_congr rfl fun i _ => h2.mul_left_cancel ?_
  have := F.swap (e i) (e i) a c h
  simp only [List.map_append, List.map_cons, Letter.put, ite_true, put_eq_self ha.1,
    put_eq_self ha.2]
  linear_combination this

theorem rotate (F : Frame d B e) (z : Letter V) {l : List (Letter V)} (h : Paired (z :: l)) :
    letterTrace d B (l ++ [z]) = letterTrace d B (z :: l) := by
  refine index_induction (P := fun m => ∀ z l, z :: l = m →
    letterTrace d B (l ++ [z]) = letterTrace d B (z :: l)) (fun m => ?_)
    (fun m q hm hq ih => ?_) _ h z l rfl
  · intro z l h
    rcases m with _ | ⟨v, m⟩
    · simp at h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      simpa [vecTrace] using vecTrace_rotate F.symm (d := d) v m
  · rintro z l rfl
    have hp : (z :: l).Perm (l ++ [z]) := (List.perm_append_singleton z l).symm
    rw [F.index (hm.perm hp) (q := q) (by rw [← count_perm hp, hq]), F.index hm hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using ih (e i) _ _ (List.map_cons ..).symm

end Frame

end QED.DimReg.FormalTrace

end
