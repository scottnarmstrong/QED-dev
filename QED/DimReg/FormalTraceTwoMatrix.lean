/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo
public import QED.DimReg.FormalTraceMatrix

/-!
# Products of two traces of matrices

In four dimensions the formal product of two traces is the product of the traces of the matrices,
summed over the common indices and over the contracted indices of the second word.

* `twoTrace_resolve`: a contracted index of the second word, or a vector in the place of an index,
  is a sum over the vectors of a frame;
* `twoTrace_common`: the same for an index that both words have in common;
* `sum_trace_mul_trace`: **the product of two traces of words with propagators**.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R]

theorem con_neg_sum {α ι : Type*} (s : Finset ι) (c : ι → R) (F : ι → α → List α → R) (l : List α) :
    -con (fun z m => ∑ i ∈ s, c i * F i z m) l = ∑ i ∈ s, c i * -con (F i) l := by
  rw [con_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [con_mul, mul_neg]

/-- Letters are put in the places of two different indices in any order. -/
theorem put_put_comm {q r : ℕ} {y z : Letter V} (h : r ≠ q) (hy : y ≠ .idx q) (hz : z ≠ .idx r)
    (w : List (Letter V)) : (w.map (Letter.put q z)).map (Letter.put r y) =
      (w.map (Letter.put r y)).map (Letter.put q z) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with v | s
  · rfl
  · change Letter.put r y (if s = q then z else .idx s) =
      Letter.put q z (if s = r then y else .idx s)
    by_cases h1 : s = q
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm h), put_of_ne y hz]
      exact (ite_eq_left rfl).symm
    · rw [ite_eq_right h1]
      by_cases h2 : s = r
      · subst h2
        rw [ite_eq_left rfl, put_of_ne z hy]
        exact ite_eq_left rfl
      · rw [ite_eq_right h2]
        exact (ite_eq_right h2).trans (ite_eq_right h1).symm

/-! ### Sums over a frame -/

section Resolve

variable {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}

/-- The coefficients of a letter in the frame. A contracted index has the coefficients `1`. -/
def coef (B : V → V → R) (e : ι → V) : Letter V → ι → R
  | .vec v, i => B v (e i)
  | .idx _, _ => 1

/-- The number of times that an index occurs, if the letter `z` is put in its place. -/
def places (q : ℕ) (z : Letter V) (w : List (Letter V)) : Prop :=
  (z = .idx q ∧ count q w = 2) ∨ ∃ v, z = .vec v ∧ count q w = 1

/-- What is known of the indices except `q`. -/
def Rest (q : ℕ) (l w : List (Letter V)) : Prop :=
  ∀ r, r ≠ q → count r l ≤ 1 ∧ (count r l + count r w = 0 ∨ count r l + count r w = 2)

omit [CommRing R] in
theorem count_put_ne {q r : ℕ} {y : Letter V} (h : r ≠ q) (hy : y ≠ .idx q)
    (w : List (Letter V)) : count q (w.map (Letter.put r y)) = count q w := by
  rcases y with v | s
  · rw [count_put_vec, ite_eq_right h]
  · rw [count_put_idx, ite_eq_right h, ite_eq_right fun e => hy (congrArg _ e), add_zero]

omit [CommRing R] in
/-- An index of the first word is paired with the letter `y`. -/
theorem Rest.put {q r : ℕ} {y : Letter V} {m w : List (Letter V)}
    (h : Rest q (.idx r :: y :: m) w) (hr : r ≠ q) :
    Rest q m (w.map (Letter.put r y)) := fun s hs => by
  have h1 := h s hs
  have h2 := h r hr
  rcases y with v | t
  · rw [count_put_vec]
    simp only [count_vec, count_idx] at h1 h2
    split_ifs at h1 h2 ⊢ <;> omega
  · rw [count_put_idx]
    simp only [count_idx] at h1 h2
    split_ifs at h1 h2 ⊢ <;> omega

omit [CommRing R] in
theorem Rest.perm {q : ℕ} {l l' w : List (Letter V)} (h : Rest q l w) (hl : l.Perm l') :
    Rest q l' w := fun r hr => by rw [← count_perm hl]; exact h r hr

/-- **A contracted index of the second word, or a vector in the place of an index, is a sum over
the frame.** -/
theorem twoTrace_resolve (hB : Frame d B e) {q : ℕ} {z : Letter V} (l w : List (Letter V))
    (hl : count q l = 0) (hw : places q z w) (h : Rest q l w) :
    twoTrace d B l (w.map (Letter.put q z)) =
      ∑ i, coef B e z i * twoTrace d B l (w.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing w with
  | h0 =>
    have h' (r : ℕ) (hr : r ≠ q) : count r w = 0 ∨ count r w = 2 := by simpa using (h r hr).2
    simp only [twoTrace_nil]
    rcases hw with ⟨rfl, hc⟩ | ⟨v, rfl, hc⟩
    · have hp : Paired w := fun r => by
        by_cases hr : r = q
        · exact hr ▸ .inr hc
        · exact h' r hr
      rw [put_self, letterTrace_index hB.symm hB.res hB.dim w hp q hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [coef, one_mul]
    · have hp : Paired (.idx q :: w) := fun r => by
        rw [count_idx]
        by_cases hr : q = r
        · subst hr; rw [ite_eq_left rfl, hc]; exact .inr rfl
        · rw [ite_eq_right hr]; simpa using h' r (Ne.symm hr)
      rw [letterTrace_put_sum Finset.univ d hB.symm (x := fun i => B v (e i)) (e := e)
        (fun u => hB.res v u) w q hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [coef]; ring
  | h a l ih =>
    simp only [twoTrace_cons]
    rw [← con_neg_sum]
    refine congrArg _ (con_congr fun y m hm => ?_)
    have hp : (a :: y :: m).Perm (a :: l) := hm.cons a
    have hc : count q (a :: y :: m) = 0 := (count_perm hp q).trans hl
    have hr : Rest q (a :: y :: m) w := h.perm hp.symm
    have hcm : count q m = 0 := by
      have h1 := count_le_cons q y m
      have h2 := count_le_cons q a (y :: m)
      omega
    -- the letter `x` is put in the place of the index `r`
    have key {r : ℕ} {x : Letter V} (h1 : (a :: y :: m).Perm (.idx r :: x :: m)) :
        twoTrace d B m ((w.map (Letter.put q z)).map (Letter.put r x)) =
          ∑ i, coef B e z i *
            twoTrace d B m ((w.map (Letter.put q (.vec (e i)))).map (Letter.put r x)) := by
      have hc' := (count_perm h1 q).symm.trans hc
      have hrq : r ≠ q := fun e => by rw [count_idx, ite_eq_left e] at hc'; omega
      have hx : x ≠ .idx q := fun e => by
        subst e; rw [count_idx, count_idx, ite_eq_left rfl] at hc'; omega
      have hz : z ≠ .idx r := by
        rcases hw with ⟨rfl, -⟩ | ⟨v, rfl, -⟩
        · exact fun e => hrq (Letter.idx.inj e).symm
        · exact fun e => by simp at e
      simp only [put_put_comm hrq hx hz, fun i => put_put_comm (z := .vec (e i)) hrq hx (by simp)]
      refine ih m (length_lt_of_perm hm) _ hcm ?_ ((hr.perm h1).put hrq)
      rcases hw with ⟨e, h2⟩ | ⟨v, e, h2⟩
      · exact .inl ⟨e, by rw [count_put_ne hrq hx, h2]⟩
      · exact .inr ⟨v, e, by rw [count_put_ne hrq hx, h2]⟩
    rcases a with v | r <;> rcases y with u | s
    · simp only [pairTwo]
      rw [ih m (length_lt_of_perm hm) w hcm hw fun r h2 => by simpa using hr r h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact key (List.Perm.swap _ _ _)
    · exact key (.refl _)
    · exact key (.refl _)

/-- **An index that both words have in common is a sum over the frame.** -/
theorem twoTrace_common (hB : Frame d B e) {q : ℕ} (l w : List (Letter V))
    (hl : count q l = 1) (hw : count q w = 1) (h : Rest q l w) :
    twoTrace d B l w = ∑ i, twoTrace d B (l.map (Letter.put q (.vec (e i))))
      (w.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing w with
  | h0 => simp at hl
  | h a l ih =>
    simp only [List.map_cons, twoTrace_cons, con_map]
    have e0 := con_neg_sum Finset.univ (fun _ : ι => (1 : R)) (fun i z m =>
      pairTwo d B (w.map (Letter.put q (.vec (e i)))) (Letter.put q (.vec (e i)) a)
        (Letter.put q (.vec (e i)) z) (m.map (Letter.put q (.vec (e i))))) l
    simp only [one_mul] at e0
    rw [← e0]
    refine congrArg _ (con_congr fun y m hm => ?_)
    have hp : (a :: y :: m).Perm (a :: l) := hm.cons a
    have hc : count q (a :: y :: m) = 1 := (count_perm hp q).trans hl
    have hr : Rest q (a :: y :: m) w := h.perm hp.symm
    have hlt := length_lt_of_perm hm
    -- the index is paired with a vector
    have vecs (v : V) (hm0 : count q m = 0) (h2 : Rest q m w) :
        twoTrace d B m (w.map (Letter.put q (.vec v))) =
          ∑ i, B v (e i) * twoTrace d B m (w.map (Letter.put q (.vec (e i)))) :=
      twoTrace_resolve hB m w hm0 (.inr ⟨v, rfl, hw⟩) h2
    -- the index is paired with another index
    have idxs (r : ℕ) (hrq : r ≠ q) (hm0 : count q m = 0) (hr' : Rest q (.idx r :: m) w) :
        twoTrace d B m (w.map (Letter.put r (.idx q))) =
          ∑ i, twoTrace d B m ((w.map (Letter.put q (.vec (e i)))).map
            (Letter.put r (.vec (e i)))) := by
      have h1 := hr' r hrq
      rw [count_idx, ite_eq_left rfl] at h1
      have h2 := twoTrace_resolve hB (q := q) (z := .idx q) m (w.map (Letter.put r (.idx q))) hm0
        (.inl ⟨rfl, by rw [count_put_idx, ite_eq_right hrq, ite_eq_left rfl]; omega⟩) fun s hs => by
          have h3 := hr' s hs
          rw [count_put_idx, ite_eq_right (Ne.symm hs)]
          rw [count_idx] at h3
          split_ifs at h3 ⊢ <;> omega
      rw [put_self] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun i _ => by rw [coef, one_mul, put_idx_put, put_comm]
    -- the index remains in both words
    have rest {r : ℕ} {x : Letter V} (h1 : (a :: y :: m).Perm (.idx r :: x :: m)) (hrq : r ≠ q)
        (hx : x ≠ .idx q) : twoTrace d B m (w.map (Letter.put r x)) =
          ∑ i, twoTrace d B (m.map (Letter.put q (.vec (e i))))
            ((w.map (Letter.put q (.vec (e i)))).map (Letter.put r x)) := by
      simp only [fun i => put_put_comm (z := .vec (e i)) hrq hx (by simp) w]
      refine ih m hlt _ ?_ (by rw [count_put_ne hrq hx, hw]) ((hr.perm h1).put hrq)
      have h2 := (count_perm h1 q).symm.trans hc
      rw [count_idx, ite_eq_right hrq] at h2
      rcases x with v | s
      · simpa using h2
      · rw [count_idx, ite_eq_right fun e => hx (congrArg _ e)] at h2
        simpa using h2
    rcases a with v | r <;> rcases y with u | s
    · simp only [Letter.put, pairTwo, ← Finset.mul_sum]
      rw [← ih m hlt w (by simpa using hc) hw fun r h2 => by simpa using hr r h2]
    · by_cases hs : s = q
      · subst hs
        have hm0 : count s m = 0 := by simpa using hc
        simp only [Letter.put, ite_true, pairTwo, put_eq_self hm0]
        exact vecs v hm0 fun r h2 => by simpa [Ne.symm h2] using hr r h2
      · simp only [Letter.put, hs, ite_false, pairTwo]
        exact rest (List.Perm.swap _ _ _) hs (by simp)
    · by_cases hs : r = q
      · subst hs
        have hm0 : count r m = 0 := by simpa using hc
        simp only [Letter.put, ite_true, pairTwo, put_eq_self hm0]
        rw [vecs u hm0 fun s h2 => by simpa [Ne.symm h2] using hr s h2]
        exact Finset.sum_congr rfl fun i _ => by rw [hB.symm]
      · simp only [Letter.put, hs, ite_false, pairTwo]
        exact rest (.refl _) hs (by simp)
    · by_cases hs : r = q
      · subst hs
        by_cases ht : s = r
        · subst ht
          simp at hc
        have hm0 : count r m = 0 := by simpa [ht] using hc
        simp only [Letter.put, ite_true, ht, ite_false, pairTwo, put_eq_self hm0]
        have h2 := idxs s ht hm0 fun t h3 => by simpa [Ne.symm h3] using hr t h3
        have h3 := hr s ht
        have h4 : count s w = 1 := by
          rw [count_idx, count_idx, ite_eq_left rfl] at h3
          omega
        have h5 : count s m = 0 := by
          rw [count_idx, count_idx, ite_eq_left rfl] at h3
          omega
        -- the two places of the common index
        have h6 := twoTrace_resolve hB (q := s) (z := .idx s) m (w.map (Letter.put r (.idx s))) h5
          (.inl ⟨rfl, by rw [count_put_idx, ite_eq_right (Ne.symm ht), ite_eq_left rfl, h4, hw]⟩)
          fun t h7 => by
            have h8 := hr t
            rw [count_put_idx, ite_eq_right (Ne.symm h7)]
            by_cases h9 : r = t
            · subst h9; rw [ite_eq_left rfl, hm0]; simp
            · rw [ite_eq_right h9]
              simpa [h9, Ne.symm h7] using h8 (Ne.symm h9)
        rw [put_self] at h6
        rw [h6]
        exact Finset.sum_congr rfl fun i _ => by rw [coef, one_mul, put_idx_put]
      · by_cases ht : s = q
        · subst ht
          have hm0 : count s m = 0 := by simpa [hs] using hc
          simp only [Letter.put, ite_true, hs, ite_false, pairTwo, put_eq_self hm0]
          refine idxs r hs hm0 fun t h3 => ?_
          simpa [count_idx, Ne.symm h3] using hr t h3
        · simp only [Letter.put, hs, ht, ite_false, pairTwo]
          exact rest (.refl _) hs fun e => ht (Letter.idx.inj e)

end Resolve

/-! ### Vectors -/

/-- For a first word of vectors the product splits. -/
theorem twoTrace_vec (d : R) (B : V → V → R) (m : List V) (w : List (Letter V)) :
    twoTrace d B (m.map .vec) w = letterTrace d B (m.map .vec) * letterTrace d B w := by
  induction hn : m.length using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases m with _ | ⟨v, m⟩
    · simp [twoTrace_nil, letterTrace_nil]
    · rw [List.map_cons, twoTrace_cons, letterTrace_cons, neg_mul, con_map, con_map,
        mul_comm (con _ _), ← con_mul]
      refine congrArg _ (con_congr fun u k hk => ?_)
      simp only [pairTwo, pairing, joined]
      rw [ih k.length (by
        have := length_lt_of_perm hk
        simp only [List.length_cons] at hn
        omega) k rfl]
      ring

/-- The product of two traces depends only on the scalar products. -/
theorem twoTrace_on {W : Type*} (d : R) {B : V → V → R} {B' : W → W → R} (f : V → W)
    (h : ∀ v w, B v w = B' (f v) (f w)) (l w : List (Letter V)) :
    twoTrace d B l w = twoTrace d B' (l.map (Letter.on f)) (w.map (Letter.on f)) := by
  induction l using word_induction generalizing w with
  | h0 => rw [List.map_nil, twoTrace_nil, twoTrace_nil, letterTrace_on d f w fun v u _ _ => h v u]
  | h a l ih =>
    rw [List.map_cons, twoTrace_cons, twoTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have ih' := ih m (length_lt_of_perm hm)
    rcases a with v | q <;> rcases z with u | r <;>
      simp only [Letter.on, pairTwo, ih', h, on_put]

/-! ### Matrices -/

section Matrices

open Matrix

variable {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The product of the traces of two words of letters, summed over the values of the indices. -/
theorem sum_letters_mul (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0)
    (x : V → Fin 4 → ℂ) (Q : Finset ℕ) (l w : List (Letter V)) (h1 : ∀ q, count q l ≤ 1)
    (hQ : ∀ q, count q l + count q w = if q ∈ Q then 2 else 0) :
    ∑ i : Q → Fin 4,
      ((l.map (letterMat γ x fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace *
      ((w.map (letterMat γ x fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace =
        twoTrace 4 (fun v v' => ∑ μ, x v μ * x v' μ) l w := by
  have key : ∀ (Q : Finset ℕ) (l w : List (Letter (Fin 4 → ℂ))), (∀ q, count q l ≤ 1) →
      (∀ q, count q l + count q w = if q ∈ Q then 2 else 0) → ∑ i : Q → Fin 4,
        ((l.map (letterMat γ id fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace *
          ((w.map (letterMat γ id fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0)).prod).trace =
        twoTrace 4 dot l w := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro l w h1 hQ
      have h0 (q : ℕ) : count q l = 0 ∧ count q w = 0 := by simpa using hQ q
      have t (m : List (Letter (Fin 4 → ℂ))) (hm : ∀ q, count q m = 0) :=
        trace_eq_letterTrace hγ id (l := m) (Q := ∅) (by simpa using hm)
      obtain ⟨m, rfl⟩ := exists_vec l fun q => (h0 q).1
      have e1 := t _ fun q => (h0 q).1
      have e2 := t w fun q => (h0 q).2
      rw [Fintype.sum_unique] at e1 e2 ⊢
      rw [e1, e2]
      exact (twoTrace_vec 4 dot m w).symm
    | insert q Q hq ih =>
      intro l w h1 hQ
      have hF := frame_dot (R := ℂ) (Fin 4)
      rw [Fintype.card_fin, Nat.cast_ofNat] at hF
      have hr : Rest q l w := fun r hr => ⟨h1 r, by rw [hQ r]; split_ifs <;> simp⟩
      have hs : count q l + count q w = 2 := by rw [hQ]; simp
      -- the sum over the values of the index `q`
      have e : twoTrace 4 dot l w = ∑ μ : Fin 4, twoTrace 4 dot
          (l.map (Letter.put q (.vec (Pi.single μ 1))))
          (w.map (Letter.put q (.vec (Pi.single μ 1)))) := by
        by_cases h0 : count q l = 0
        · have h := twoTrace_resolve hF (z := .idx q) l w h0 (.inl ⟨rfl, by omega⟩) hr
          rw [put_self] at h
          simpa only [coef, one_mul, put_eq_self h0] using h
        · have := h1 q
          exact twoTrace_common hF l w (by omega) (by omega) hr
      rw [e]
      have h2 (μ : Fin 4) := ih (l.map (Letter.put q (.vec (Pi.single μ 1))))
        (w.map (Letter.put q (.vec (Pi.single μ 1))))
        (fun r => by rw [count_put_vec]; split_ifs; exacts [zero_le_one, h1 r]) fun r => by
          rw [count_put_vec, count_put_vec]
          have := hQ r
          by_cases e : q = r
          · subst e; simp [hq]
          · simpa [e, Ne.symm e] using this
      simp only [← h2]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij' (fun i _ => (i ⟨q, Finset.mem_insert_self _ _⟩,
          fun r => i ⟨r, Finset.mem_insert_of_mem r.2⟩))
        (fun j _ r => if h : r.1 ∈ Q then j.2 ⟨r, h⟩ else j.1) (by simp) (by simp) ?_ ?_ ?_
      · intro i _
        funext r
        by_cases h : r.1 ∈ Q
        · simp [h]
        · obtain h3 | h3 := Finset.mem_insert.1 r.2
          · obtain rfl : r = ⟨q, Finset.mem_insert_self _ _⟩ := Subtype.ext h3
            simp [hq]
          · exact absurd h3 h
      · intro j _
        exact Prod.ext (by simp [hq]) (funext fun r => by simp)
      · intro i _
        have e (l : List (Letter (Fin 4 → ℂ))) :
            l.map (letterMat γ id fun r => if h : r ∈ insert q Q then i ⟨r, h⟩ else 0) =
              (l.map (Letter.put q (.vec (Pi.single (i ⟨q, Finset.mem_insert_self _ _⟩) 1)))).map
                (letterMat γ id fun r =>
                  if h : r ∈ Q then i ⟨r, Finset.mem_insert_of_mem h⟩ else 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun z _ => ?_
          rcases z with v | r
          · rfl
          · by_cases e : r = q
            · subst e
              simp [Letter.put, letterMat, Pi.single_apply]
            · simp [Letter.put, letterMat, e]
        rw [e l, e w]
  have h3 := key Q (l.map (Letter.on x)) (w.map (Letter.on x))
    (fun q => by rw [count_on]; exact h1 q) fun q => by rw [count_on, count_on, hQ]
  rw [show twoTrace 4 (fun v v' => ∑ μ, x v μ * x v' μ) l w = _ from
    twoTrace_on 4 (B' := dot) x (fun _ _ => rfl) l w, ← h3]
  have e (i : Q → Fin 4) (l : List (Letter V)) :
      l.map (letterMat γ x fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0) =
        (l.map (Letter.on x)).map
          (letterMat γ id fun q => if h : q ∈ Q then i ⟨q, h⟩ else 0) := by
    rw [List.map_map]
    exact List.map_congr_left fun z _ => by rcases z <;> rfl
  exact Finset.sum_congr rfl fun i _ => by rw [e, e]

/-- **In four dimensions the formal product of two traces is the product of the traces of the
matrices**, summed over the common indices `Q` and the contracted indices `P` of the second word. -/
theorem sum_trace_mul_trace (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then -2 else 0)
    (x : V → Fin 4 → ℂ) (M m : ℂ) {l w : List (Factor V)} {Q P : Finset ℕ}
    (hl : ∀ q, countF q l = if q ∈ Q then 1 else 0)
    (hw : ∀ q, countF q w = if q ∈ Q then 1 else if q ∈ P then 2 else 0) :
    ∑ i : (Q ∪ P : Finset ℕ) → Fin 4,
      ((l.map (factorMat γ M x fun q => if h : q ∈ Q ∪ P then i ⟨q, h⟩ else 0)).prod).trace *
      ((w.map (factorMat γ m x fun q => if h : q ∈ Q ∪ P then i ⟨q, h⟩ else 0)).prod).trace =
        twoWord 4 (fun v v' => ∑ μ, x v μ * x v' μ) M m l w := by
  have e (i : (Q ∪ P : Finset ℕ) → Fin 4) (M : ℂ) (l : List (Factor V)) :=
    factorMat_prod γ M x (fun q => if h : q ∈ Q ∪ P then i ⟨q, h⟩ else 0)
      (Matrix.traceLinearMap (Fin 4) ℂ ℂ) l
  simp only [Matrix.traceLinearMap_apply] at e
  simp only [e, twoWord]
  have h1 (i : (Q ∪ P : Finset ℕ) → Fin 4) (f g : List (Letter V) → ℂ) :
      ev f M l * ev g m w = ev (fun a => ev (fun b => f a * g b) m w) M l := by
    simp only [ev_mul]
    have h := ev_mul (f := f) (M := M) (ev g m w) l
    rw [mul_comm, ← h]
    simp only [mul_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i _ _).trans ?_
  rw [← ev_sum]
  refine ev_congr fun a ha => ?_
  rw [← ev_sum]
  refine ev_congr fun b hb => ?_
  refine sum_letters_mul hγ x (Q ∪ P) a b (fun q => ?_) fun q => ?_
  · rw [ha, hl]; split_ifs <;> simp
  · rw [ha, hb, hl, hw]
    by_cases h2 : q ∈ Q <;> by_cases h3 : q ∈ P <;> simp [h2, h3]

end Matrices

end QED.DimReg.FormalTrace

end
