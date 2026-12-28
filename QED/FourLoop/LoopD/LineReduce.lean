/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineSteps

/-!
# Group IV(d): the reduction of the words of the open line

The product of two traces does not change if a word of the open line is replaced by its reduced
words, and these by the words of letters that they contain.

* `rule_vec`, `rule_idx`: **a propagator on both sides of a vector or of an index**:
  `N z N = (q ^ 2 + 1) z + 2 (q · z) N`;
* `termVal`, `sum_reduced`: the reduction does not change the value of a term;
* `letterVal`, `sum_multiplied`: the same for the multiplication of the propagators.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopD.LineRun

variable {V R : Type*} [CommRing R] {d : R} {B : V → V → R} {u : ℕ → V} {L : List (Factor V)}

/-! ### The rule for one place -/

/-- A relation for the letters at one place of a word. -/
theorem ev_between {f g : List (Letter V) → R} {α β : R} {a c : List (Factor V)} {z : Letter V}
    {v : V} (h : ∀ l k, (∀ q, count q l = countF q a) → (∀ q, count q k = countF q c) →
      f (l ++ z :: k) - f (l ++ z :: .vec v :: k) - f (l ++ .vec v :: z :: k) +
        f (l ++ .vec v :: z :: .vec v :: k) =
      α * f (l ++ z :: k) + β * (g (l ++ k) - g (l ++ .vec v :: k))) :
    ev f 1 (a ++ .prop v :: .site z :: .prop v :: c) =
      α * ev f 1 (a ++ .site z :: c) + β * ev g 1 (a ++ .prop v :: c) := by
  simp only [ev_append, ev_prop, ev_site, one_mul]
  rw [← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun l hl => ?_
  rw [← ev_mul, ← ev_mul, ← ev_add]
  refine ev_congr fun k hk => ?_
  rw [← h l k hl hk]
  ring

section Rules

variable (hB : ∀ v w, B v w = B w v) {σ : ℕ → Letter V} {a c : List (Factor V)}
include hB

/-- The trace after the replacement `σ`. -/
abbrev subTrace (d : R) (B : V → V → R) (σ : ℕ → Letter V) (b : List (Letter V)) : R :=
  letterTrace d B (b.map (Letter.sub σ))

/-- **A propagator on both sides of a vector.** -/
theorem rule_vec (v z : V) (h : ∀ l k, (∀ q, count q l = countF q a) →
    (∀ q, count q k = countF q c) → Paired ((l ++ k).map (Letter.sub σ))) :
    ev (subTrace d B σ) 1 (a ++ .prop v :: .site (.vec z) :: .prop v :: c) =
      (B v v + 1) * ev (subTrace d B σ) 1 (a ++ .site (.vec z) :: c) +
        2 * B v z * ev (subTrace d B σ) 1 (a ++ .prop v :: c) := by
  refine ev_between fun l k hl hk => ?_
  have hp := h l k hl hk
  simp only [subTrace, List.map_append, List.map_cons] at hp ⊢
  set l' := l.map (Letter.sub σ)
  set k' := k.map (Letter.sub σ)
  change letterTrace d B (l' ++ .vec z :: k') - letterTrace d B (l' ++ .vec z :: .vec v :: k') -
    letterTrace d B (l' ++ .vec v :: .vec z :: k') +
    letterTrace d B (l' ++ .vec v :: .vec z :: .vec v :: k') = _ * letterTrace d B
      (l' ++ .vec z :: k') + _ * (letterTrace d B (l' ++ k') - letterTrace d B (l' ++ .vec v :: k'))
  have h1 := letterTrace_swap d hB l' k' v z hp
  have hp2 : Paired (l' ++ .vec v :: k') :=
    (paired_vec.2 hp).perm List.perm_middle.symm
  have h2 := letterTrace_swap d hB l' (.vec v :: k') v z hp2
  have h3 := letterTrace_vec_vec d hB (l' ++ [.vec z]) k' v (by
    rw [List.append_assoc]; exact (paired_vec.2 hp).perm List.perm_middle.symm)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h3
  linear_combination -h1 + h2 - h3

/-- **A propagator on both sides of an index.** In its other place is then the vector. -/
theorem rule_idx (v : V) (q : ℕ) (hq : σ q = .idx q)
    (h : ∀ l k, (∀ q, count q l = countF q a) → (∀ q, count q k = countF q c) →
      Paired (.idx q :: (l ++ k).map (Letter.sub σ)) ∧
        ∀ r, .idx r ∈ l ++ k → r ≠ q → σ r ≠ .idx q) :
    ev (subTrace d B σ) 1 (a ++ .prop v :: .site (.idx q) :: .prop v :: c) =
      (B v v + 1) * ev (subTrace d B σ) 1 (a ++ .site (.idx q) :: c) +
        2 * ev (subTrace d B σ) 1 ((a ++ .prop v :: c).map
          (Factor.sub fun r => if r = q then .vec v else .idx r)) := by
  rw [ev_map_sub]
  refine ev_between fun l k hl hk => ?_
  obtain ⟨hp, hr⟩ := h l k hl hk
  -- both replacements can be exchanged
  have hc (m : List (Letter V)) (hm : ∀ x ∈ m, x ∈ l ++ k) :
      (m.map (Letter.sub fun r => if r = q then .vec v else .idx r)).map (Letter.sub σ) =
        (m.map (Letter.sub σ)).map (Letter.put q (.vec v)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rcases x with w | r
    · rfl
    · simp only [Function.comp_apply, Letter.sub]
      by_cases e : r = q
      · subst e
        rw [ite_eq_left rfl, hq, Letter.put, ite_eq_left rfl]
      · rw [ite_eq_right e, put_of_ne _ (hr r (hm _ hx) e)]
  simp only [subTrace, List.map_append, List.map_cons] at hp ⊢
  rw [hc l fun x hx => List.mem_append_left _ hx, hc k fun x hx => List.mem_append_right _ hx]
  set l' := l.map (Letter.sub σ)
  set k' := k.map (Letter.sub σ)
  have h1 := letterTrace_swap_idx d hB l' k' v q hp
  have h2 := letterTrace_swap_idx d hB l' (.vec v :: k') v q
    ((paired_vec.2 hp).perm ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons _)))
  have h3 := letterTrace_vec_vec d hB (l' ++ [.idx q]) k' v (by
    rw [List.append_assoc]; exact hp.perm List.perm_middle.symm)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append,
    List.map_cons] at h1 h2 h3
  simp only [Letter.sub, hq]
  simp only [Letter.put] at h2
  linear_combination -h1 + h2 - h3

end Rules

/-! ### Words of numbers -/

theorem countF_fac {w : List ℕ} (hw : ∀ c ∈ w, c < 10 ∨ (16 ≤ c ∧ c < 20)) (q : ℕ) :
    countF q (w.map (fac u)) = if q < 6 then w.count (q + 4) else 0 := by
  induction w with
  | nil => simp
  | cons y w ih =>
    have hy := hw y (by simp)
    rw [List.map_cons, List.count_cons]
    have ih := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    by_cases h1 : y < 16
    · by_cases h2 : y < 4
      · rw [fac, ite_eq_left h1, dec, ite_eq_left h2, countF_vec, ih]
        simp [show y ≠ q + 4 by omega]
      · rw [fac, ite_eq_left h1, dec, ite_eq_right h2, countF_idx, ih]
        by_cases h3 : y = q + 4
        · subst h3
          simp [show q < 6 by omega]
        · simp [h3, show y - 4 ≠ q by omega]
    · rw [fac, ite_eq_right h1, countF_prop, ih]
      by_cases h3 : q < 6
      · simp [show y ≠ q + 4 by omega]
      · simp [h3]

/-- The second word has each photon once and no other index. -/
def Closed4 (L : List (Factor V)) : Prop := ∀ q, countF q L = if q < 4 then 1 else 0

theorem Fine.matched {w : List ℕ} (hw : Fine w) (hL : Closed4 L) :
    MatchedF L (w.map (fac u)) := fun q => by
  obtain ⟨h1, ⟨h4, h5, h6, h7⟩, h8, h9⟩ := hw
  rw [hL q, countF_fac h1]
  by_cases hq : q < 6
  · interval_cases q <;> simp_all
  · rw [ite_eq_right (by omega), ite_eq_right hq]; simp

variable (d B u L)

/-- The product of the traces of `L` and of the word `w`. -/
def lineVal (w : List ℕ) : R := twoWord d B 1 1 L (w.map (fac u))

/-- The value of a term. -/
def termVal (t : LineTerm) : R := t.1 * mono d B u t.2.1 * lineVal d B u L t.2.2

variable {d B u L}

theorem termVal_mk (e : ℤ) (k : ℕ) (w : List ℕ) :
    termVal d B u L (e, k, w) = e * mono d B u k * lineVal d B u L w := rfl

theorem count_sub {σ : ℕ → Letter V} {q : ℕ} (hq : σ q = .idx q) (m : List (Letter V)) :
    count q m ≤ count q (m.map (Letter.sub σ)) ∧ ∀ r, .idx r ∈ m → r ≠ q → σ r = .idx q →
      count q m < count q (m.map (Letter.sub σ)) := by
  induction m with
  | nil => simp
  | cons x m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hle : count q (x :: m) ≤ count q ((x :: m).map (Letter.sub σ)) ∧
        ∀ r, x = .idx r → r ≠ q → σ r = .idx q →
          count q (x :: m) < count q ((x :: m).map (Letter.sub σ)) := by
      rw [List.map_cons]
      rcases x with v | s
      · exact ⟨by simpa [Letter.sub] using h1, by simp⟩
      · by_cases hs : s = q
        · subst hs
          refine ⟨by simpa [Letter.sub, hq] using h1, fun r hr hr' => ?_⟩
          exact absurd (Letter.idx.inj hr).symm hr'
        · refine ⟨?_, fun r hr _ hr' => ?_⟩
          · rw [count_idx, ite_eq_right hs, add_zero]
            exact h1.trans (count_le_cons _ _ _)
          · obtain rfl := Letter.idx.inj hr
            rw [count_idx, ite_eq_right hs, Letter.sub, hr', count_idx, ite_eq_left rfl]
            omega
    refine ⟨hle.1, fun r hr hr1 hr2 => ?_⟩
    rcases List.mem_cons.1 hr with e | e
    · exact hle.2 r e.symm hr1 hr2
    · have h3 := h2 r e hr1 hr2
      have h4 : count q (m.map (Letter.sub σ)) + (count q (x :: m) - count q m) ≤
          count q ((x :: m).map (Letter.sub σ)) := by
        rw [List.map_cons]
        rcases x with v | s
        · simp [Letter.sub]
        · by_cases hs : s = q
          · subst hs; simp [Letter.sub, hq]
          · rw [count_idx, ite_eq_right hs, add_zero, Nat.sub_self]
            exact count_le_cons _ _ _
      have h5 := count_le_cons q x m
      omega

theorem sum_three {α : Type*} (K : List α) (f g h : α → R) (x y : R)
    (e : ∀ t ∈ K, f t = x * g t + y * h t) :
    (K.map f).sum = x * (K.map g).sum + y * (K.map h).sum := by
  induction K with
  | nil => simp
  | cons t K ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [e t (by simp), ih fun t ht => e t (List.mem_cons_of_mem _ ht)]
    ring

/-- The product is a sum of traces of the word. -/
theorem lineVal_sum (hL : Closed4 L) : ∃ K : List (R × (ℕ → Letter V)),
    (∀ t ∈ K, (∀ q, 4 ≤ q → t.2 q = .idx q) ∧ ∀ m : List (Letter V),
      (∀ q, countF q L + count q m = 0 ∨ countF q L + count q m = 2) →
        Paired (m.map (Letter.sub t.2))) ∧
    ∀ w : List (Factor V), twoWord d B 1 1 L w =
      (K.map fun t => t.1 * ev (subTrace d B t.2) 1 w).sum := by
  obtain ⟨K, hK, h⟩ := twoWord_eq_sum (S := ⊤) (d := d) (B := B) (P := fun _ => True)
    ⟨trivial, fun _ _ _ _ => trivial⟩ (M := 1) trivial 1 L ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    fun q => by rw [hL q]; split_ifs <;> omega
  refine ⟨K, fun t ht => ⟨fun q hq => (hK t ht).2.1 q ?_, (hK t ht).2.2.2⟩, fun w => ?_⟩
  · rw [hL q, ite_eq_right (by omega)]
  · rw [h w]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    rw [wordTrace_eq_ev, ev_map_sub]

section Reduction

variable (hB : ∀ v w, B v w = B w v) (hL : Closed4 L)
include hB hL

/-- **One step of the reduction.** -/
theorem lineVal_step {pre c : List ℕ} {x z : ℕ} (hw : Fine (pre ++ x :: z :: x :: c))
    (hx : 16 ≤ x ∧ x < 19) (hz : z < 4 ∨ z = 8 ∨ z = 9) :
    lineVal d B u L (pre ++ x :: z :: x :: c) =
      (B (u (x - 16)) (u (x - 16)) + 1) * lineVal d B u L (pre ++ z :: c) +
        2 * if z < 4 then B (u (x - 16)) (u z) * lineVal d B u L (pre ++ x :: c)
          else lineVal d B u L ((pre ++ x :: c).map (putN z (x - 16))) := by
  obtain ⟨K, hK, h⟩ := lineVal_sum (d := d) (B := B) hL
  have hm := hw.matched (u := u) hL
  have ex : fac u x = .prop (u (x - 16)) := ite_eq_right (by omega)
  have ez : fac u z = .site (dec u z) := ite_eq_left (by omega)
  simp only [lineVal, h, List.map_append, List.map_cons, ex, ez] at hm ⊢
  set a := pre.map (fac u)
  set c' := c.map (fac u)
  set v := u (x - 16)
  by_cases h4 : z < 4
  · have ez' : dec u z = .vec (u z) := ite_eq_left h4
    rw [ez'] at hm
    rw [ite_eq_left h4, ← mul_assoc, ez']
    refine sum_three K _ _ _ _ _ fun t ht => ?_
    rw [rule_vec hB v (u z) fun l k hl hk => (hK t ht).2 _ fun q => ?_]
    · ring
    · have := (hm q).2
      rw [count_append, hl, hk]
      simpa [countF_append] using this
  · have ez' : dec u z = .idx (z - 4) := ite_eq_right h4
    rw [ite_eq_right h4]
    have e1 : (pre.map (putN z (x - 16))).map (fac u) ++ (fac u (putN z (x - 16) x)) ::
        (c.map (putN z (x - 16))).map (fac u) = (a ++ .prop v :: c').map
          (Factor.sub fun r => if r = z - 4 then .vec v else .idx r) := by
      have key (y : ℕ) : fac u (putN z (x - 16) y) =
          (fac u y).sub fun r => if r = z - 4 then .vec v else .idx r := by
        rw [putN]
        by_cases e : y = z
        · subst e
          rw [ite_eq_left rfl, ez, ez', fac, ite_eq_left (by omega), dec, ite_eq_left (by omega)]
          simp [Factor.sub, Letter.sub, v]
        · rw [ite_eq_right e, fac]
          split_ifs with h1
          · rw [dec]
            split_ifs with h2
            · rfl
            · simp [Factor.sub, Letter.sub, show y - 4 ≠ z - 4 by omega]
          · rfl
      rw [List.map_append, List.map_cons, ← ex, ← key x, List.map_map, List.map_map, List.map_map,
        List.map_map]
      refine congrArg₂ _ (List.map_congr_left fun y _ => key y)
        (congrArg _ (List.map_congr_left fun y _ => key y))
    rw [ez'] at hm
    rw [e1, ez']
    refine sum_three K _ _ _ _ _ fun t ht => ?_
    have hq : t.2 (z - 4) = .idx (z - 4) := (hK t ht).1 _ (by omega)
    rw [rule_idx hB v (z - 4) hq fun l k hl hk => ?_]
    · ring
    · have hc (q : ℕ) : count q (.idx (z - 4) :: (l ++ k)) = countF q
          (a ++ .prop v :: .site (.idx (z - 4)) :: .prop v :: c') := by
        rw [count_idx, count_append, hl, hk, countF_append]
        simp only [countF_prop, countF_idx]
        ring
      have hp := (hK t ht).2 (.idx (z - 4) :: (l ++ k)) fun q => by rw [hc]; exact (hm q).2
      have h1 := count_sub hq (.idx (z - 4) :: (l ++ k))
      have h2 : count (z - 4) (.idx (z - 4) :: (l ++ k)) = 2 := by
        have h3 := (hm (z - 4)).2
        have h5 : count (z - 4) (.idx (z - 4) :: (l ++ k)) ≠ 0 := by
          rw [count_idx, ite_eq_left rfl]; omega
        have h6 := hL (z - 4)
        rw [ite_eq_right (by omega)] at h6
        rw [← hc] at h3
        omega
      refine ⟨by simpa [Letter.sub, hq] using hp, fun r hr hr' e => ?_⟩
      have h3 := h1.2 r (List.mem_cons_of_mem _ hr) hr' e
      have h5 := hp (z - 4)
      omega

omit hB hL in
theorem find_spec {pre w p c : List ℕ} {x z : ℕ} (h : find pre w = some (p, x, z, c)) :
    p.reverse ++ x :: z :: x :: c = pre.reverse ++ w ∧ (16 ≤ x ∧ x < 19) ∧
      (z < 4 ∨ z = 8 ∨ z = 9) := by
  induction w generalizing pre with
  | nil => simp [find] at h
  | cons x' w ih =>
    rcases w with _ | ⟨z', _ | ⟨y', c'⟩⟩
    · simp [find] at h
    · simp [find] at h
    · rw [find] at h
      split_ifs at h with h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, h2, h3, h4⟩ := h1
        exact ⟨rfl, ⟨h2, h3⟩, h4⟩
      · obtain ⟨h2, h3⟩ := ih h
        exact ⟨by rw [h2]; simp, h3⟩

/-- **The reduction does not change the value of a term.** -/
theorem sum_reduced (n : ℕ) (t : LineTerm) :
    ((reduced n t).map (termVal d B u L)).sum = termVal d B u L t := by
  induction n generalizing t with
  | zero => simp [reduced]
  | succ n ih =>
    obtain ⟨e, k, w⟩ := t
    rw [reduced]
    split_ifs with h
    · obtain ⟨hw, hk⟩ := h
      rcases h1 : find [] w with _ | ⟨pre, x, z, c⟩
      · simp
      · obtain ⟨h2, h3, h4⟩ := find_spec h1
        simp only [List.reverse_nil, List.nil_append] at h2
        subst h2
        have h5 := lineVal_step (d := d) (u := u) hB hL hw h3 h4
        have h6 := (mono_add (i := x - 16) (n := 20) (by omega) (factorVal d B u) k (by omega)).1
        rw [factorVal, ite_eq_left (by omega)] at h6
        change mono d B u (k + 32 ^ (x - 16)) = _ * mono d B u k at h6
        change (List.map _ (_ ++ _)).sum = _
        rw [List.map_append, List.sum_append, ih, termVal_mk, termVal_mk, h5, h6]
        split_ifs with h7
        · have h8 := (mono_dot (d := d) (u := u) hB (a := x - 16) (z := z) (k := k) (by omega) h7
            (by omega)).1
          rw [ih, termVal_mk, h8]
          push_cast; ring
        · rw [ih, termVal_mk]
          push_cast; ring
    · simp

end Reduction

/-! ### The multiplication of the propagators -/

variable (d B L)

/-- The product of the traces of the letters `l` and of `L`. -/
def letterVal (l : List (Letter V)) : R := ev (openTrace d B l) 1 L

variable {d B L}

theorem openTrace_odd {l : List (Letter V)} (hl : l.length % 2 = 1) (w : List (Letter V)) :
    openTrace d B l w = 0 := by
  induction l using word_induction generalizing w with
  | h0 => simp at hl
  | h a l ih =>
    rw [openTrace_cons, con_congr (G := fun _ _ => 0 * 0) fun z m hm => ?_, con_mul, zero_mul,
      neg_zero]
    have h1 := hm.length_eq
    simp only [List.length_cons] at h1 hl
    rw [ih _ (by rw [length_joined]; omega) (by rw [length_joined]; omega)]
    ring

theorem letterVal_odd {l : List (Letter V)} (hl : l.length % 2 = 1) : letterVal d B L l = 0 := by
  have h (b : List (Letter V)) : openTrace d B l b = 0 * openTrace d B l b := by
    rw [openTrace_odd hl]; ring
  rw [letterVal, ev_congr fun b _ => h b, ev_mul, zero_mul]

theorem lineVal_eq (hB : ∀ v w, B v w = B w v) (hL : Closed4 L) {w : List ℕ} (hw : Fine w) :
    lineVal d B u L w = ev (letterVal d B L) 1 (w.map (fac u)) := by
  rw [lineVal, twoWord, ev_comm_two]
  have hm := hw.matched (u := u) hL
  exact ev_congr fun b hb => ev_congr fun a ha =>
    twoTrace_eq_openTrace d hB (hm.letters ha hb)

/-- **The multiplication does not change the value.** -/
theorem sum_multiplied (k : ℕ) {w : List ℕ} (hw : ∀ c ∈ w, c < 10 ∨ (16 ≤ c ∧ c < 20))
    (pre : List ℕ) (e : ℤ) :
    ((multiplied k w pre e).map fun t => (t.1 : R) * mono d B u t.2.1 *
      letterVal d B L (t.2.2.map (dec u))).sum = e * mono d B u k *
        ev (fun l => letterVal d B L (pre.reverse.map (dec u) ++ l)) 1 (w.map (fac u)) := by
  induction w generalizing pre e with
  | nil =>
    rw [multiplied, List.map_nil, ev_nil, List.append_nil]
    split_ifs with h
    · rw [letterVal_odd (by simpa using h)]; simp
    · simp
  | cons x w ih =>
    have ih := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    have hx := hw x (by simp)
    rw [multiplied, List.map_cons, fac]
    split_ifs with h
    · rw [ih, ev_site]
      simp [List.append_assoc]
    · rw [List.map_append, List.sum_append, ih, ih, ev_prop, ev_sub]
      have e1 : dec u (x - 16) = .vec (u (x - 16)) := ite_eq_left (by omega)
      simp only [one_mul, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append, e1, Int.cast_neg]
      ring

end QED.FourLoop.LoopD.LineRun

end
