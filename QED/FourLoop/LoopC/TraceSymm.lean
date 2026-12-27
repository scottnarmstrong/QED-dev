/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwoMatrix
public import QED.DimReg.FracExchange
public import QED.FourLoop.LoopC.Union
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic.LinearCombination

/-!
# Symmetries of the product of two traces

* `letterTrace_reverse`: a trace does not change if its word is read backwards;
* `twoTrace_same`: **each of the two words can be read backwards and from any place**;
* `twoTrace_rename`, `twoWord_rename`: the names of the indices do not matter;
* `twoWord_mirror`: the same for words with propagators;
* `twoWord_on`: the product depends only on the scalar products.
-/

@[expose] public section

universe u v

namespace QED.DimReg.FormalTrace

/-! ### Reading a word backwards -/

section Reverse

variable {V R : Type*} [CommRing R]

theorem vecTrace_reverse (h2 : IsUnit (2 : R)) (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) (l : List V) : vecTrace d B l.reverse = vecTrace d B l := by
  refine eq_vecTrace h2 (f := fun l => vecTrace d B l.reverse) (by simp [vecTrace, letterTrace_nil])
    (fun v w a c => ?_) (fun v l => ?_) (fun l h => vecTrace_odd _ _ _ (by simpa using h)) l
  · simpa [hB w v] using vecTrace_swap d B hB w v c.reverse a.reverse
  · simpa using (vecTrace_rotate (d := d) (B := B) hB v l.reverse).symm

theorem Frame.reverse {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) (h2 : IsUnit (2 : R)) {l : List (Letter V)} (h : Paired l) :
    letterTrace d B l.reverse = letterTrace d B l := by
  refine index_induction (P := fun m => letterTrace d B m.reverse = letterTrace d B m)
    (fun m => ?_) (fun m q hm hq ih => ?_) _ h
  · simpa [vecTrace] using vecTrace_reverse h2 d F.symm m
  · have hp : m.Perm m.reverse := (List.reverse_perm m).symm
    rw [F.index (hm.perm hp) (q := q) (by rw [← count_perm hp, hq]), F.index hm hq]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ih (e i), List.map_reverse]

end Reverse

/-! ### The same closed line -/

section Same

variable {α β : Type*}

/-- Two words of the same closed line, read from any place and in any direction. -/
def Same (l l' : List α) : Prop := l ~r l' ∨ l.reverse ~r l'

instance [DecidableEq α] (l l' : List α) : Decidable (Same l l') :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem Same.map {l l' : List α} (h : Same l l') (f : α → β) : Same (l.map f) (l'.map f) :=
  h.imp (·.map f) fun h => by rw [← List.map_reverse]; exact h.map f

theorem Same.perm {l l' : List α} (h : Same l l') : l.Perm l' :=
  h.elim (·.perm) fun h => (List.reverse_perm l).symm.trans h.perm

end Same

variable {V : Type u} {R : Type v} [CommRing R]

theorem letterTrace_rotated {d : R} {B : V → V → R} (hB : ∀ v w, B v w = B w v)
    {l l' : List (Letter V)} (h : l ~r l') (hp : Paired l) :
    letterTrace d B l = letterTrace d B l' := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, ← letterTrace_append_comm hB _ _ (by
    rwa [List.take_append_drop]), List.take_append_drop]

theorem Frame.same {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) (h2 : IsUnit (2 : R)) {l l' : List (Letter V)} (h : Same l l')
    (hp : Paired l) : letterTrace d B l = letterTrace d B l' := by
  rcases h with h | h
  · exact letterTrace_rotated F.symm h hp
  · rw [← F.reverse h2 hp]
    exact letterTrace_rotated F.symm h (hp.perm (List.reverse_perm l).symm)

theorem Matched.put {l w : List (Letter V)} (h : Matched l w) (q : ℕ) (v : V) :
    Matched (l.map (Letter.put q (.vec v))) (w.map (Letter.put q (.vec v))) := fun r => by
  have := h r
  rw [count_put_vec, count_put_vec]
  split_ifs
  · exact ⟨by omega, .inl rfl⟩
  · exact this

/-- In a frame the product is a sum of products of traces. -/
theorem Frame.twoTrace_same {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) (h2 : IsUnit (2 : R)) {l l' w w' : List (Letter V)} (hl : Same l l')
    (hw : Same w w') (h : Matched l w) : twoTrace d B l w = twoTrace d B l' w' := by
  induction hn : size l using Nat.strong_induction_on generalizing l l' w w' with
  | _ n ih =>
    by_cases h0 : ∃ q, count q l = 1
    · obtain ⟨q, hq⟩ := h0
      have hq' : count q w = 1 := by have := (h q).2; omega
      rw [twoTrace_common F l w hq hq' fun r _ => h r, twoTrace_common F l' w'
        (by rw [← count_perm hl.perm, hq]) (by rw [← count_perm hw.perm, hq']) fun r _ => by
          rw [← count_perm hl.perm, ← count_perm hw.perm]; exact h r]
      refine Finset.sum_congr rfl fun i _ => ih _ ?_ (hl.map _) (hw.map _) (h.put q (e i)) rfl
      have := size_put q (e i) l
      omega
    · have h1 (q : ℕ) : count q l = 0 := by
        have h3 := (h q).1
        have h4 : count q l ≠ 1 := fun h => h0 ⟨q, h⟩
        omega
      obtain ⟨m, rfl⟩ := exists_vec l h1
      obtain ⟨m', rfl⟩ := exists_vec l' fun q => by rw [← count_perm hl.perm, h1]
      rw [twoTrace_vec, twoTrace_vec, F.same h2 hl fun q => .inl (h1 q),
        F.same h2 hw fun q => by simpa [h1 q] using (h q).2]

/-- The product depends only on the scalar products of the vectors that occur. -/
theorem twoTrace_on_of_mem {W : Type*} (d : R) {B : V → V → R} {B' : W → W → R} (f : V → W)
    (s : List V) (h : ∀ v w, v ∈ s → w ∈ s → B v w = B' (f v) (f w)) (l w : List (Letter V))
    (hl : ∀ v, .vec v ∈ l → v ∈ s) (hw : ∀ v, .vec v ∈ w → v ∈ s) :
    twoTrace d B l w = twoTrace d B' (l.map (Letter.on f)) (w.map (Letter.on f)) := by
  induction l using word_induction generalizing w with
  | h0 => rw [List.map_nil, twoTrace_nil, twoTrace_nil,
      letterTrace_on d f w fun v u hv hu => h v u (hw v hv) (hw u hu)]
  | h a l ih =>
    rw [List.map_cons, twoTrace_cons, twoTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hs (v : V) (hv : .vec v ∈ a :: z :: m) : v ∈ s := hl v ((hm.cons a).subset hv)
    have hm' (v : V) (hv : .vec v ∈ m) : v ∈ s := hs v (by simp [hv])
    have ih' := ih m (length_lt_of_perm hm)
    have hp {q : ℕ} {y : Letter V} (hy : y ∈ a :: z :: m) (v : V)
        (hv : .vec v ∈ w.map (Letter.put q y)) : v ∈ s :=
      (mem_put hv).elim (hw v) fun e => hs v (e ▸ hy)
    rcases a with v | q <;> rcases z with u | r
    · simp only [Letter.on, pairTwo]
      rw [ih' w hm' hw, h v u (hs v (by simp)) (hs u (by simp))]
    all_goals
      simp only [Letter.on, pairTwo]
      rw [ih' _ hm' (hp (by simp)), on_put]
      rfl

/-- **Each of the two words can be read backwards and from any place.** -/
theorem twoTrace_same (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v)
    {l l' w w' : List (Letter V)} (hl : Same l l') (hw : Same w w') (h : Matched l w) :
    twoTrace d B l w = twoTrace d B l' w' := by
  have key := transfer (vecs (l ++ w)) (p := twoTrace Polynomial.X univB l w -
    twoTrace Polynomial.X univB l' w') (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_twoTrace, evU_X, evU_univB] at key
    exact sub_eq_zero.1 key
  · simp only [map_sub, map_twoTrace, evU_X, evU_univB]
    have h1 (v : V) (hv : .vec v ∈ l) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    have h2 (v : V) (hv : .vec v ∈ w) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    rw [twoTrace_on_of_mem _ x _ hx l w h1 h2, twoTrace_on_of_mem _ x _ hx l' w'
      (fun v hv => h1 v (hl.perm.symm.subset hv)) (fun v hv => h2 v (hw.perm.symm.subset hv)),
      (frame_dot (R := ℂ) ι).twoTrace_same (isUnit_iff_ne_zero.2 two_ne_zero) (hl.map _)
        (hw.map _) fun q => by rw [count_on, count_on]; exact h q, sub_self]

/-! ### Names of the indices -/

section Rename

/-- Another name for each index. -/
def Letter.name (ρ : ℕ → ℕ) : Letter V → Letter V := Letter.sub fun q => .idx (ρ q)

variable {ρ : ℕ → ℕ} (hρ : Function.Injective ρ)
include hρ

omit [CommRing R] in
theorem name_put (q : ℕ) (z : Letter V) (w : List (Letter V)) :
    (w.map (Letter.put q z)).map (Letter.name ρ) =
      (w.map (Letter.name ρ)).map (Letter.put (ρ q) (z.name ρ)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with v | r
  · rfl
  · simp only [Function.comp_apply, Letter.put, Letter.name, Letter.sub, hρ.eq_iff]
    split_ifs <;> rfl

theorem letterTrace_name (d : R) (B : V → V → R) (l : List (Letter V)) :
    letterTrace d B (l.map (Letter.name ρ)) = letterTrace d B l := by
  induction l using word_induction with
  | h0 => rfl
  | h a l ih =>
    rw [List.map_cons, letterTrace_cons, letterTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have h1 := ih (joined a z m) (by rw [length_joined]; exact length_lt_of_perm hm)
    rcases a with v | q <;> rcases z with w | r
    · exact congrArg _ h1
    all_goals
      rw [← h1]
      simp only [joined, name_put hρ]
      simp only [Letter.name, Letter.sub, pairing, hρ.eq_iff]

theorem twoTrace_name (d : R) (B : V → V → R) (l w : List (Letter V)) :
    twoTrace d B (l.map (Letter.name ρ)) (w.map (Letter.name ρ)) = twoTrace d B l w := by
  induction l using word_induction generalizing w with
  | h0 => rw [List.map_nil, twoTrace_nil, twoTrace_nil, letterTrace_name hρ]
  | h a l ih =>
    rw [List.map_cons, twoTrace_cons, twoTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have ih' := ih m (length_lt_of_perm hm)
    rcases a with v | q <;> rcases z with u | r
    · exact congrArg _ (ih' w)
    all_goals
      simp only [pairTwo, ← ih', name_put hρ]
      rfl

end Rename

/-! ### Words with propagators -/

theorem ev_reverse (f : List (Letter V) → R) (M : R) (w : List (Factor V)) :
    ev f M w.reverse = ev (fun l => f l.reverse) M w := by
  induction w generalizing f with
  | nil => simp [ev_nil]
  | cons z w ih =>
    rw [List.reverse_cons, ev_append, ih]
    rcases z with z | v
    · simp only [ev_site, ev_nil, List.reverse_cons]
    · simp only [ev_prop, ev_nil, List.reverse_cons, List.append_nil]

theorem ev_append_swap (f : List (Letter V) → R) (M : R) (a c : List (Factor V)) :
    ev f M (c ++ a) = ev (fun l => ev (fun m => f (m ++ l)) M c) M a := by
  rw [ev_append, ev_comm]

/-- The indices of two words with propagators. -/
def MatchedF (l w : List (Factor V)) : Prop :=
  ∀ q, countF q l ≤ 1 ∧ (countF q l + countF q w = 0 ∨ countF q l + countF q w = 2)

theorem MatchedF.letters {l w : List (Factor V)} (h : MatchedF l w) {a b : List (Letter V)}
    (ha : ∀ q, count q a = countF q l) (hb : ∀ q, count q b = countF q w) : Matched a b :=
  fun q => by rw [ha, hb]; exact h q

section Words

variable (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v) (M m : R)
include hB

theorem twoWord_rotate_left {l l' w : List (Factor V)} (hl : l ~r l') (h : MatchedF l w) :
    twoWord d B M m l w = twoWord d B M m l' w := by
  obtain ⟨n, rfl⟩ := hl
  rw [List.rotate_eq_drop_append_take_mod]
  generalize n % l.length = k
  rw [twoWord, twoWord, ev_append_swap, ← List.take_append_drop k l, ev_append]
  simp only [List.take_append_drop]
  refine ev_congr fun a ha => ev_congr fun c hc => ev_congr fun b hb =>
    twoTrace_same d hB (.inl ⟨a.length, by simp⟩) (.inl (List.IsRotated.refl _))
      (h.letters (fun q => ?_) hb)
  rw [count_append, ha, hc, ← countF_append, List.take_append_drop]

theorem twoWord_rotate_right {l w w' : List (Factor V)} (hw : w ~r w') (h : MatchedF l w) :
    twoWord d B M m l w = twoWord d B M m l w' := by
  obtain ⟨n, rfl⟩ := hw
  rw [List.rotate_eq_drop_append_take_mod]
  generalize n % w.length = k
  refine ev_congr fun b hb => ?_
  rw [ev_append_swap]
  conv_lhs => rw [← List.take_append_drop k w, ev_append]
  refine ev_congr fun a ha => ev_congr fun c hc =>
    twoTrace_same d hB (.inl (List.IsRotated.refl _)) (.inl ⟨a.length, by simp⟩)
      (h.letters hb fun q => ?_)
  rw [count_append, ha, hc, ← countF_append, List.take_append_drop]

theorem twoWord_reverse {l w : List (Factor V)} (h : MatchedF l w) :
    twoWord d B M m l.reverse w.reverse = twoWord d B M m l w := by
  rw [twoWord, twoWord, ev_reverse]
  refine ev_congr fun a ha => ?_
  rw [ev_reverse]
  exact ev_congr fun b hb => (twoTrace_same d hB (.inr (List.IsRotated.refl _))
    (.inr (List.IsRotated.refl _)) (h.letters ha hb)).symm

/-- Another name for each index of a word. -/
def Factor.name (ρ : ℕ → ℕ) : Factor V → Factor V := Factor.sub fun q => .idx (ρ q)

omit hB in
theorem twoWord_name {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) (l w : List (Factor V)) :
    twoWord d B M m (l.map (Factor.name ρ)) (w.map (Factor.name ρ)) = twoWord d B M m l w := by
  rw [twoWord, twoWord, Factor.name, ev_map_sub]
  refine ev_congr fun a _ => ?_
  rw [ev_map_sub]
  exact ev_congr fun b _ => twoTrace_name hρ d B a b

/-- **Both words are read backwards**, from any place and with other names of the indices. -/
theorem twoWord_mirror {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) {l l' w w' : List (Factor V)}
    (h : MatchedF l w) (hl : (l'.map (Factor.name ρ)).reverse ~r l)
    (hw : (w'.map (Factor.name ρ)).reverse ~r w) :
    twoWord d B M m l' w' = twoWord d B M m l w := by
  have hp (q : ℕ) : countF q (l'.map (Factor.name ρ)) = countF q l ∧
      countF q (w'.map (Factor.name ρ)) = countF q w :=
    ⟨((List.reverse_perm _).symm.trans hl.perm).countP_eq _,
      ((List.reverse_perm _).symm.trans hw.perm).countP_eq _⟩
  have h1 : MatchedF (l'.map (Factor.name ρ)) (w'.map (Factor.name ρ)) := fun q => by
    rw [(hp q).1, (hp q).2]; exact h q
  have h2 : MatchedF l (w'.map (Factor.name ρ)).reverse := fun q => by
    rw [show countF q (w'.map (Factor.name ρ)).reverse = _ from hw.perm.countP_eq _]; exact h q
  have h3 : MatchedF (l'.map (Factor.name ρ)).reverse (w'.map (Factor.name ρ)).reverse :=
    fun q => by
      rw [show countF q (l'.map (Factor.name ρ)).reverse = _ from hl.perm.countP_eq _]; exact h2 q
  rw [← twoWord_name d M m hρ l' w', ← twoWord_reverse d hB M m h1,
    twoWord_rotate_left d hB M m hl h3, twoWord_rotate_right d hB M m hw h2]

end Words

/-! ### Other vectors -/

/-- **The product depends only on the scalar products.** -/
theorem twoWord_on {W : Type*} (d : R) {B : V → V → R} {B' : W → W → R} (φ : V → W)
    (h : ∀ v w, B v w = B' (φ v) (φ w)) (M m : R) (l w : List (Factor V)) :
    twoWord d B' M m (l.map (Factor.on φ)) (w.map (Factor.on φ)) = twoWord d B M m l w := by
  rw [twoWord, twoWord, ev_on]
  refine ev_congr fun a _ => ?_
  rw [ev_on]
  exact ev_congr fun b _ => (twoTrace_on d φ h a b).symm

end QED.DimReg.FormalTrace

end
