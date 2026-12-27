/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceRing

/-!
# Traces under an integral over one momentum

A momentum `k` occurs in some letters of a word, and the trace is used only under additive maps
`Φ`, `Ψ`, for example the integral over `k` with a weight. All other scalar products lie in a
subring `S`, whose elements can be taken out.

* `slot_one`: if `Φ (k·v c) = Ψ (u·v c)` for all `c` in `S`, then the letter `k` can be replaced by
  the letter `u`. With `Ψ = 0` this is the rule for odd integrands;
* `slot_two`: **the mean of two letters `k`**. If `Φ (k·v k·w c) = Ψ (v·w c)` and `Φ (k·k c) =
  Ψ (d c)`, then the two letters `k` can be replaced by one contracted index;
* `letterTrace_contract`: `γ_q z γ_q = (d - 2) z` for each letter `z`.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

universe u v

variable {V : Type u} {R : Type v} [CommRing R] {d : R} {B : V → V → R} {W : Type*}
  [AddCommGroup W]

/-! ### Words -/

/-- **The trace is cyclic.** -/
theorem letterTrace_append_comm (hB : ∀ v w, B v w = B w v) (a c : List (Letter V))
    (h : Paired (a ++ c)) : letterTrace d B (a ++ c) = letterTrace d B (c ++ a) := by
  induction a generalizing c with
  | nil => simp
  | cons z a ih =>
    have h1 : letterTrace d B (a ++ c ++ [z]) = letterTrace d B (z :: (a ++ c)) :=
      letterTrace_rotate d hB z h
    have h2 := ih (c ++ [z]) (h.perm (by
      rw [List.cons_append, ← List.append_assoc]
      exact (List.perm_append_singleton _ _).symm))
    rw [List.cons_append, ← h1, List.append_assoc, h2]
    simp

/-- An index that occurs once. -/
theorem exists_split {q : ℕ} {l : List (Letter V)} (h : count q l = 1) :
    ∃ x y : List (Letter V), l = x ++ .idx q :: y ∧ count q x = 0 ∧ count q y = 0 := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rcases z with v | r
    · rw [count_vec] at h
      obtain ⟨x, y, rfl, h1, h2⟩ := ih h
      exact ⟨.vec v :: x, y, rfl, by simpa using h1, h2⟩
    · by_cases hr : r = q
      · subst hr
        rw [count_idx, ite_eq_left rfl] at h
        exact ⟨[], l, rfl, rfl, by omega⟩
      · rw [count_idx, ite_eq_right hr] at h
        obtain ⟨x, y, rfl, h1, h2⟩ := ih h
        exact ⟨.idx r :: x, y, rfl, by simpa [hr] using h1, h2⟩

/-- The replacement of an index that occurs once. -/
theorem put_split {q : ℕ} {x y : List (Letter V)} (hx : count q x = 0) (hy : count q y = 0)
    (z : Letter V) : (x ++ .idx q :: y).map (Letter.put q z) = x ++ z :: y := by
  rw [List.map_append, List.map_cons, put_eq_self hx, put_eq_self hy]
  simp [Letter.put]

theorem con_append (F : Letter V → List (Letter V) → R) (z : Letter V) (y : List (Letter V)) :
    ∀ x : List (Letter V), con F (x ++ z :: y) = con (fun w m => F w (m ++ z :: y)) x +
      (-1) ^ x.length * (F z (x ++ y) - con (fun w m => F w (x ++ z :: m)) y)
  | [] => by simp [con]
  | a :: x => by
    rw [List.cons_append, con, con_append (fun w m => F w (a :: m)) z y x, con, List.length_cons,
      pow_succ]
    simp only [List.cons_append]
    ring

/-- Additive maps of sums over the letters. -/
theorem con_rel {Φ Ψ : R →+ W} {F G : Letter V → List (Letter V) → R} {l : List (Letter V)}
    (h : ∀ z m, (z :: m).Perm l → Φ (F z m) = Ψ (G z m)) : Φ (con F l) = Ψ (con G l) := by
  induction l generalizing F G with
  | nil => simp [con]
  | cons z l ih =>
    rw [con, con, map_sub, map_sub, h z l (.refl _),
      ih fun y m hm => h y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z))]

theorem map_neg_one_pow (Φ : R →+ W) (n : ℕ) (x : R) :
    Φ ((-1) ^ n * x) = (-1 : ℤ) ^ n • Φ x := by
  rcases neg_one_pow_eq_or R n with h | h <;> rcases Nat.even_or_odd n with h' | h'
  · simp [h'.neg_one_pow]
  · simp [h'.neg_one_pow]
  · simp [h'.neg_one_pow]
  · simp [h'.neg_one_pow]

/-! ### Subrings -/

/-- The scalar products of the vectors with the property `P` lie in the subring `S`. -/
structure Closed (S : Subring R) (d : R) (B : V → V → R) (P : V → Prop) : Prop where
  dim : d ∈ S
  mem : ∀ v w, P v → P w → B v w ∈ S

/-- All vectors of a word have the property `P`. -/
def Has (P : V → Prop) (l : List (Letter V)) : Prop := ∀ v, .vec v ∈ l → P v

variable {S : Subring R} {P : V → Prop}

theorem Has.sub {l m : List (Letter V)} (h : Has P l) (hm : ∀ z ∈ m, z ∈ l) : Has P m :=
  fun v hv => h v (hm _ hv)

theorem has_append {l m : List (Letter V)} : Has P (l ++ m) ↔ Has P l ∧ Has P m :=
  ⟨fun h => ⟨h.sub fun _ => List.mem_append_left _, h.sub fun _ => List.mem_append_right _⟩,
    fun h v hv => (List.mem_append.1 hv).elim (h.1 v) (h.2 v)⟩

theorem has_cons_idx {q : ℕ} {l : List (Letter V)} : Has P (.idx q :: l) ↔ Has P l :=
  ⟨fun h => h.sub fun _ => List.mem_cons_of_mem _, fun h v hv => h v (by simpa using hv)⟩

theorem has_cons_vec {v : V} {l : List (Letter V)} : Has P (.vec v :: l) ↔ P v ∧ Has P l :=
  ⟨fun h => ⟨h v (by simp), h.sub fun _ => List.mem_cons_of_mem _⟩, fun h w hw => by
    rcases List.mem_cons.1 hw with h1 | h1
    · rw [Letter.vec.inj h1]; exact h.1
    · exact h.2 w h1⟩

/-- **The trace lies in the subring.** -/
theorem letterTrace_mem (hS : Closed S d B P) (l : List (Letter V)) (hl : Has P l) :
    letterTrace d B l ∈ S := by
  induction l using word_induction with
  | h0 => rw [letterTrace_nil]; exact ofNat_mem S 4
  | h a l ih =>
    rw [letterTrace_cons]
    have h1 (F : Letter V → List (Letter V) → R) (l : List (Letter V))
        (h : ∀ z m, (z :: m).Perm l → F z m ∈ S) : con F l ∈ S := by
      induction l generalizing F with
      | nil => exact S.zero_mem
      | cons z l ih =>
        exact S.sub_mem (h z l (.refl _)) (ih _ fun y m hm =>
          h y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z)))
    refine S.neg_mem (h1 _ _ fun z m hm => S.mul_mem ?_ (ih _ ?_ fun v hv => ?_))
    · rcases a with v | q <;> rcases z with w | r
      · exact hS.mem v w (hl v (by simp)) (hl w (List.mem_cons_of_mem _ (hm.subset (by simp))))
      · exact S.one_mem
      · exact S.one_mem
      · simp only [pairing]; split_ifs
        exacts [hS.dim, S.one_mem]
    · rw [length_joined]; exact length_lt_of_perm hm
    · rcases List.mem_cons.1 (mem_joined hv) with h2 | h2
      · exact hl v (h2 ▸ by simp)
      · exact hl v (List.mem_cons_of_mem _ (hm.subset h2))

/-! ### One letter -/

variable {k : V} {Φ Ψ : R →+ W}

/-- **One letter `k`** under an additive map. -/
theorem slot_one (hB : ∀ v w, B v w = B w v) (hS : Closed S d B P) {u : V}
    (h : ∀ v, P v → ∀ c ∈ S, Φ (B k v * c) = Ψ (B u v * c)) (l : List (Letter V)) (hl : Has P l)
    (hp : Paired l) : Φ (letterTrace d B (.vec k :: l)) = Ψ (letterTrace d B (.vec u :: l)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rw [letterTrace_cons, letterTrace_cons, map_neg, map_neg]
    congr 1
    refine con_rel fun z m hm => ?_
    have hm' : Has P (z :: m) := hl.sub fun _ h => hm.subset h
    have hpm : Paired (z :: m) := hp.perm hm.symm
    rcases z with w | r
    · exact h w (has_cons_vec.1 hm').1 _ (letterTrace_mem hS _ (has_cons_vec.1 hm').2)
    · obtain ⟨x, y, rfl, hx, hy⟩ := exists_split hpm.count_one
      have h1 : Has P (y ++ x) := (has_cons_idx.1 hm').sub fun z hz => by
        rcases List.mem_append.1 hz with h | h <;> simp [h]
      have h2 : Paired (y ++ x) := by
        refine (hpm.perm (m := .idx r :: .idx r :: (y ++ x)) (.cons _ ?_)).of_pair.2
        exact List.perm_middle.trans (.cons _ List.perm_append_comm)
      have h3 (v : V) : letterTrace d B (joined (.vec v) (.idx r) (x ++ .idx r :: y)) =
          letterTrace d B (.vec v :: (y ++ x)) := by
        have h4 : Paired (x ++ .vec v :: y) :=
          (paired_vec.2 h2).perm ((List.perm_middle.trans (.cons _ List.perm_append_comm)).symm)
        rw [joined, put_split hx hy, letterTrace_append_comm hB _ _ h4, List.cons_append]
      simp only [pairing_vec_idx, one_mul, h3]
      refine ih _ ?_ _ h1 h2 rfl
      have := hm.length_eq
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-! ### Two letters -/

/-- **Two letters `k`** under an additive map are one contracted index. -/
theorem slot_two (hB : ∀ v w, B v w = B w v) (hS : Closed S d B P)
    (h : ∀ v w, P v → P w → ∀ c ∈ S, Φ (B k v * (B k w * c)) = Ψ (B v w * c))
    (hk : ∀ c ∈ S, Φ (B k k * c) = Ψ (d * c)) (l l' : List (Letter V)) (hl : Has P (l ++ l'))
    (hp : Paired (l ++ l')) {q : ℕ} (hq : count q (l ++ l') = 0) :
    Φ (letterTrace d B (.vec k :: (l ++ .vec k :: l'))) =
      Ψ (letterTrace d B (.idx q :: (l ++ .idx q :: l'))) := by
  induction hn : (l ++ l').length using Nat.strong_induction_on generalizing l l' q with
  | _ n ih =>
    -- one letter of the word is paired with the first letter
    have key (w : Letter V) (m m' : List (Letter V)) (hm : (w :: (m ++ m')).Perm (l ++ l')) :
        Φ (pairing d B (.vec k) w * letterTrace d B (joined (.vec k) w (m ++ .vec k :: m'))) =
          Ψ (pairing d B (.idx q) w * letterTrace d B (joined (.idx q) w (m ++ .idx q :: m'))) := by
      have hm' : Has P (w :: (m ++ m')) := hl.sub fun _ h => hm.subset h
      have hpm : Paired (w :: (m ++ m')) := hp.perm hm.symm
      have hqm : count q (w :: (m ++ m')) = 0 := (count_perm hm q).trans hq
      have hqm' : count q (m ++ m') = 0 := by
        have := count_le_cons q w (m ++ m')
        omega
      rw [count_append, Nat.add_eq_zero_iff] at hqm'
      have hlen := hm.length_eq
      have h1 : joined (.idx q) w (m ++ .idx q :: m') = m ++ w :: m' := by
        rw [joined, put_split hqm'.1 hqm'.2]
      rw [h1]
      rcases w with v | r
      · obtain ⟨hv, hmP⟩ := has_cons_vec.1 hm'
        have hp1 : Paired (m' ++ m) := (paired_vec.1 hpm).perm List.perm_append_comm
        have hr (v : V) : letterTrace d B (m ++ .vec v :: m') =
            letterTrace d B (.vec v :: (m' ++ m)) := by
          rw [letterTrace_append_comm hB _ _ ((paired_vec.2 hp1).perm
            ((List.perm_middle.trans (.cons _ List.perm_append_comm)).symm)), List.cons_append]
        rw [joined, pairing_idx_vec, one_mul, hr, hr]
        exact slot_one (Φ := Φ.comp (AddMonoidHom.mulLeft (B k v))) hB hS
          (fun w hw c hc => h v w hv hw c hc) _
          (hmP.sub fun z hz => by
            rcases List.mem_append.1 hz with h | h <;> simp [h]) hp1
      · have hmP := has_cons_idx.1 hm'
        have hqr : q ≠ r := fun e => by
          subst e
          simp at hqm
        have h2 : pairing d B (.idx q) (.idx r : Letter V) = 1 := by simp [pairing, hqr]
        rw [h2, one_mul, pairing_vec_idx, one_mul, joined]
        have hc := hpm.count_one
        rw [count_append] at hc
        have hr (a b c : List (Letter V)) (z : Letter V) (hp : Paired (a ++ z :: (b ++ z :: c))) :
            letterTrace d B (a ++ z :: (b ++ z :: c)) =
              letterTrace d B (z :: (b ++ z :: (c ++ a))) := by
          rw [letterTrace_append_comm hB _ _ hp]
          simp
        rcases Nat.eq_zero_or_pos (count r m) with h3 | h3
        · obtain ⟨x, y, rfl, hx, hy⟩ := exists_split (q := r) (l := m') (by omega)
          have h4 : ((m ++ .vec k :: (x ++ .idx r :: y)).map (Letter.put r (.vec k))) =
              m ++ .vec k :: (x ++ .vec k :: y) := by
            rw [List.map_append, List.map_cons, put_eq_self h3, put_split hx hy]
            rfl
          have h5 : Paired (x ++ (y ++ m)) := by
            refine (hpm.perm (m := .idx r :: .idx r :: (x ++ (y ++ m))) (.cons _ ?_)).of_pair.2
            refine List.perm_append_comm.trans ?_
            rw [List.append_assoc, List.cons_append]
            exact List.perm_middle
          have h6 (z : Letter V) (hz : Paired (z :: z :: (x ++ (y ++ m)))) :
              Paired (m ++ z :: (x ++ z :: y)) := by
            refine hz.perm ?_
            refine List.Perm.trans ?_ List.perm_append_comm
            rw [List.cons_append, List.append_assoc, List.cons_append]
            exact .cons _ List.perm_middle.symm
          rw [h4, hr _ _ _ _ (h6 _ (paired_vec.2 (paired_vec.2 h5))), hr _ _ _ _ (h6 _ ?_)]
          · refine ih _ ?_ _ _ ?_ h5 ?_ rfl
            · simp only [List.length_append, List.length_cons] at hn hlen ⊢
              omega
            · refine hmP.sub fun z hz => ?_
              simp only [List.mem_append, List.mem_cons] at hz ⊢
              tauto
            · rw [count_append, count_append]; omega
          · refine hpm.perm (.cons _ ?_)
            refine List.perm_append_comm.trans ?_
            rw [List.append_assoc, List.cons_append]
            exact List.perm_middle
        · obtain ⟨x, y, rfl, hx, hy⟩ := exists_split (q := r) (l := m) (by omega)
          have h3' : count r m' = 0 := by omega
          have h4 : ((x ++ .idx r :: y ++ .vec k :: m').map (Letter.put r (.vec k))) =
              x ++ .vec k :: (y ++ .vec k :: m') := by
            rw [List.map_append, List.map_cons, put_eq_self h3', put_split hx hy]
            simp [Letter.put]
          have h5 : Paired (y ++ (m' ++ x)) := by
            refine (hpm.perm (m := .idx r :: .idx r :: (y ++ (m' ++ x))) (.cons _ ?_)).of_pair.2
            rw [List.append_assoc, List.cons_append]
            refine List.perm_middle.trans (.cons _ ?_)
            exact List.perm_append_comm.trans (by rw [List.append_assoc])
          have h6 (z : Letter V) (hz : Paired (z :: z :: (y ++ (m' ++ x)))) :
              Paired (x ++ z :: (y ++ z :: m')) := by
            refine hz.perm ?_
            refine List.Perm.trans ?_ List.perm_append_comm
            rw [List.cons_append, List.append_assoc, List.cons_append]
            exact .cons _ List.perm_middle.symm
          rw [h4, hr _ _ _ _ (h6 _ (paired_vec.2 (paired_vec.2 h5))),
            show x ++ .idx r :: y ++ .idx r :: m' = x ++ .idx r :: (y ++ .idx r :: m') by simp,
            hr _ _ _ _ (h6 _ ?_)]
          · refine ih _ ?_ _ _ ?_ h5 ?_ rfl
            · simp only [List.length_append, List.length_cons] at hn hlen ⊢
              omega
            · refine hmP.sub fun z hz => ?_
              simp only [List.mem_append, List.mem_cons] at hz ⊢
              tauto
            · rw [count_append, count_append]; omega
          · refine hpm.perm (.cons _ ?_)
            rw [List.append_assoc, List.cons_append]
            refine List.perm_middle.trans (.cons _ ?_)
            exact List.perm_append_comm.trans (by rw [List.append_assoc])
    rw [letterTrace_cons, letterTrace_cons, map_neg, map_neg, con_append, con_append, map_add,
      map_add, map_neg_one_pow, map_neg_one_pow, map_sub, map_sub]
    congr 2
    · exact con_rel fun w m hm => key w m l' (hm.append_right l')
    · congr 2
      · have h1 : joined (.idx q) (.idx q) (l ++ l') = l ++ l' := put_eq_self hq
        rw [h1, joined, show pairing d B (.idx q) (.idx q : Letter V) = d by simp [pairing]]
        exact hk _ (letterTrace_mem hS _ hl)
      · refine con_rel fun w m hm => key w l m ?_
        exact List.perm_middle.symm.trans (hm.append_left l)

/-- **The contraction around one letter**: `γ_q z γ_q = (d - 2) z`. -/
theorem letterTrace_contract (hB : ∀ v w, B v w = B w v) (a c : List (Letter V)) (z : Letter V)
    {q : ℕ} (hp : Paired (a ++ z :: c)) (hq : count q (a ++ z :: c) = 0) :
    letterTrace d B (a ++ .idx q :: z :: .idx q :: c) =
      (d - 2) * letterTrace d B (a ++ z :: c) := by
  have hqa : count q a = 0 := by rw [count_append] at hq; omega
  have hqz : count q (z :: c) = 0 := by rw [count_append] at hq; omega
  have hqc : count q c = 0 := Nat.eq_zero_of_le_zero ((count_le_cons q z c).trans hqz.le)
  have h1 : letterTrace d B (a ++ z :: .idx q :: .idx q :: c) =
      -d * letterTrace d B (a ++ z :: c) := by
    have h := letterTrace_idx_idx d hB (a ++ [z]) c q (by simpa using hp)
      (by simpa using hq)
    simpa using h
  have h2 : (a ++ .idx q :: c).map (Letter.put q z) = a ++ z :: c := put_split hqa hqc z
  rcases z with v | r
  · have hp' : Paired (.idx q :: (a ++ .idx q :: c)) := by
      have h3 : Paired (a ++ c) := paired_vec.1 (hp.perm List.perm_middle)
      have h4 : Paired (.idx q :: .idx q :: (a ++ c)) := fun s => by
        have h5 := h3 s
        by_cases hs : q = s
        · subst hs
          right
          simp only [count_idx, ite_true, count_append, hqa, hqc]
        · simpa [hs] using h5
      exact h4.perm (.cons _ List.perm_middle.symm)
    have h := letterTrace_swap_idx d hB a (.idx q :: c) v q hp'
    rw [h1, h2] at h
    linear_combination h
  · have hqr : q ≠ r := fun e => by simp [e] at hqz
    have hp' : Paired (.idx q :: .idx r :: (a ++ .idx q :: c)) := by
      have h3 : Paired (.idx r :: (a ++ c)) := hp.perm List.perm_middle
      have h4 : Paired (.idx q :: .idx q :: .idx r :: (a ++ c)) := fun s => by
        have h5 := h3 s
        by_cases hs : q = s
        · subst hs
          right
          simp only [count_idx, ite_true, count_append, hqa, hqc, ite_eq_right (Ne.symm hqr)]
        · simpa [hs] using h5
      refine h4.perm (.cons _ ?_)
      exact (List.Perm.swap _ _ _).trans (.cons _ List.perm_middle.symm)
    have h := letterTrace_swap_idx_idx d hB a (.idx q :: c) hqr hp'
    rw [h1, h2] at h
    linear_combination h

end QED.DimReg.FormalTrace

end
