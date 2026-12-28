/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.TraceSymm
public import QED.FourLoop.LoopC.Union

/-!
# The product of two traces, computed from the second word

`twoTrace` pairs the letters of the first word, in which each index occurs once. Here the letters of
the second word are paired, in which an index can occur twice. The letters of a pair are put in the
places of the indices in both words.

* `openTrace`: the product of two traces, computed in this way;
* `openTrace_put_sum`, `openTrace_index`: it is linear in the vector at one place, and an index is a
  sum over a frame;
* `twoTrace_eq_openTrace`: **both computations give the same**, in any commutative ring.
-/

@[expose] public section

universe u v

namespace QED.DimReg.FormalTrace

variable {V : Type u} {R : Type v} [CommRing R]

/-- The product of the traces of the words `l` and `w`. The first letter of `l` is paired with
each other letter of `l`, and the letters of `w` are only replaced. -/
def openTrace (d : R) (B : V → V → R) : List (Letter V) → List (Letter V) → R
  | [], w => 4 * letterTrace d B w
  | a :: l, w => ∑ j : Fin l.length, (-1) ^ (j.val + 1) * (pairing d B a l[j] *
      openTrace d B (joined a l[j] (l.eraseIdx j)) (joined a l[j] w))
  termination_by l => l.length
  decreasing_by
    rw [length_joined, List.length_eraseIdx_of_lt j.2, List.length_cons]
    omega

theorem openTrace_nil (d : R) (B : V → V → R) (w : List (Letter V)) :
    openTrace d B [] w = 4 * letterTrace d B w := by rw [openTrace]

theorem openTrace_cons (d : R) (B : V → V → R) (a : Letter V) (l w : List (Letter V)) :
    openTrace d B (a :: l) w =
      -con (fun z m => pairing d B a z * openTrace d B (joined a z m) (joined a z w)) l := by
  rw [openTrace, con_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

omit [CommRing R] in
theorem joined_append (a z : Letter V) (m w : List (Letter V)) :
    joined a z (m ++ w) = joined a z m ++ joined a z w := by
  rcases a with v | q <;> rcases z with u | r <;> simp [joined]

theorem perm_two {α : Type*} {a z : α} {m l : List α} (h : (z :: m).Perm l) (w : List α) :
    (a :: z :: (m ++ w)).Perm (a :: l ++ w) := (h.append_right w).cons a

/-- **The product is linear in the vector at one place**, which is marked by the index `q`. -/
theorem openTrace_put_sum {ι : Type*} (s : Finset ι) (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) {v : V} {x : ι → R} {e : ι → V}
    (h : ∀ w, B v w = ∑ i ∈ s, x i * B (e i) w) (l w : List (Letter V)) (q : ℕ)
    (hl : Paired (.idx q :: (l ++ w))) :
    openTrace d B (l.map (Letter.put q (.vec v))) (w.map (Letter.put q (.vec v))) =
      ∑ i ∈ s, x i * openTrace d B (l.map (Letter.put q (.vec (e i))))
        (w.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing q w with
  | h0 =>
    simp only [List.map_nil, openTrace_nil]
    rw [letterTrace_put_sum s d hB h w q hl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  | h a l ih =>
    have key (F : V → Letter V → List (Letter V) → R)
        (hF : ∀ z m, (z :: m).Perm l → F v z m = ∑ i ∈ s, x i * F (e i) z m) :
        -con (F v) l = ∑ i ∈ s, x i * -con (F (e i)) l := by
      rw [con_congr hF, con_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [con_mul, mul_neg]
    by_cases ha : a = .idx q
    · subst ha
      have h0 : count q (l ++ w) = 0 := hl.of_pair.1
      rw [count_append, Nat.add_eq_zero_iff] at h0
      simp only [List.map_cons, Letter.put, ite_true, put_eq_self h0.1, put_eq_self h0.2,
        openTrace_cons]
      refine key (fun v z m => pairing d B (.vec v) z *
        openTrace d B (joined (.vec v) z m) (joined (.vec v) z w)) fun z m hm => ?_
      rcases z with u | r
      · simp only [pairing, joined, h u, Finset.sum_mul, mul_assoc]
      · simp only [pairing, joined, one_mul]
        exact ih m (length_lt_of_perm hm) w r (hl.of_pair.2.perm (hm.append_right w).symm)
    · simp only [List.map_cons, put_of_ne _ ha, openTrace_cons, con_map]
      refine key (fun v z m => pairing d B a (Letter.put q (.vec v) z) * openTrace d B
        (joined a (Letter.put q (.vec v) z) (m.map (Letter.put q (.vec v))))
        (joined a (Letter.put q (.vec v) z) (w.map (Letter.put q (.vec v))))) fun z m hm => ?_
      have hp : Paired (.idx q :: a :: z :: (m ++ w)) := hl.perm ((perm_two hm w).symm.cons _)
      by_cases hz : z = .idx q
      · subst hz
        have hp' := hp.perm ((List.Perm.swap (.idx q) a (m ++ w)).cons _)
        have h0 : count q (m ++ w) = 0 := Nat.eq_zero_of_le_zero
          ((count_le_cons q a (m ++ w)).trans hp'.of_pair.1.le)
        rw [count_append, Nat.add_eq_zero_iff] at h0
        simp only [Letter.put, ite_true, put_eq_self h0.1, put_eq_self h0.2]
        rcases a with u | r
        · simp only [pairing, joined, hB u, h, Finset.sum_mul, mul_assoc]
        · simp only [pairing, joined, one_mul]
          exact ih m (length_lt_of_perm hm) w r hp'.of_pair.2
      · simp only [put_of_ne _ hz, joined_put _ _ ha hz]
        rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm) _ q
          (by rw [← joined_append]; exact hp.joined_mark ha hz), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **A contracted index is a sum over the frame.** -/
theorem Frame.openTrace_index {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) (l w : List (Letter V)) (hl : Paired (l ++ w)) (q : ℕ)
    (hq : count q (l ++ w) = 2) :
    openTrace d B l w = ∑ i, openTrace d B (l.map (Letter.put q (.vec (e i))))
      (w.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing q w with
  | h0 =>
    simp only [List.map_nil, openTrace_nil]
    rw [F.index (l := w) hl hq, Finset.mul_sum]
  | h a l ih =>
    simp only [List.map_cons, openTrace_cons, con_map]
    rw [Finset.sum_neg_distrib, ← con_sum]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hp : Paired (a :: z :: (m ++ w)) := hl.perm (perm_two hm w).symm
    have hq' : count q (a :: z :: (m ++ w)) = 2 := by rw [← hq, count_perm (perm_two hm w)]
    have hlen := length_lt_of_perm hm
    by_cases ha : a = .idx q
    · subst ha
      by_cases hz : z = .idx q
      · subst hz
        have h0 := hp.of_pair.1
        rw [count_append, Nat.add_eq_zero_iff] at h0
        simp only [Letter.put, ite_true, pairing, joined, put_eq_self h0.1, put_eq_self h0.2,
          ← Finset.sum_mul, F.dim]
      · rcases z with u | r
        · have h1 : Paired (.idx q :: (m ++ w)) := paired_vec.1 (hp.perm (List.Perm.swap _ _ _))
          simp only [Letter.put, ite_true, pairing, joined, one_mul]
          rw [openTrace_put_sum Finset.univ d F.symm (x := fun i => B u (e i)) (F.res u) m w q h1]
          exact Finset.sum_congr rfl fun i _ => by rw [F.symm]
        · have hr : q ≠ r := fun h => hz (h ▸ rfl)
          have h1 := hp.put_idx hr
          have h2 : count r ((m ++ w).map (Letter.put q (.idx r))) = 2 := by
            have h3 := hp.count_one
            have h4 := (hp.perm (List.Perm.swap _ _ _)).count_one
            rw [count_idx, ite_eq_right (Ne.symm hr)] at h3
            rw [count_idx, ite_eq_right hr] at h4
            rw [count_put_idx, ite_eq_right hr, ite_eq_left rfl]
            omega
          rw [List.map_append] at h1 h2
          simp only [Letter.put, ite_true, pairing, joined, ite_eq_right hr,
            ite_eq_right (Ne.symm hr), one_mul]
          rw [ih _ (by rw [List.length_map]; exact hlen) _ h1 r h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [put_idx_put, put_idx_put]
    · by_cases hz : z = .idx q
      · subst hz
        have hp' := hp.perm (List.Perm.swap _ _ _)
        rcases a with v | r
        · have h1 : Paired (.idx q :: (m ++ w)) := paired_vec.1 hp
          simp only [Letter.put, ite_true, pairing, joined, one_mul]
          exact openTrace_put_sum Finset.univ d F.symm (x := fun i => B v (e i)) (F.res v) m w q h1
        · have hr : r ≠ q := fun h => ha (h ▸ rfl)
          have h1 := hp.put_idx hr
          have h2 : count q ((m ++ w).map (Letter.put r (.idx q))) = 2 := by
            have h3 := hp.count_one
            have h4 := hp'.count_one
            rw [count_idx, ite_eq_right (Ne.symm hr)] at h3
            rw [count_idx, ite_eq_right hr] at h4
            rw [count_put_idx, ite_eq_right hr, ite_eq_left rfl]
            omega
          rw [List.map_append] at h1 h2
          simp only [Letter.put, ite_true, pairing, joined, ite_eq_right hr, one_mul]
          rw [ih _ (by rw [List.length_map]; exact hlen) _ h1 q h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [put_idx_put, put_comm, put_idx_put, put_comm r q]
      · have h2 : count q (joined a z (m ++ w)) = 2 := (count_joined _ ha hz).trans hq'
        simp only [put_of_ne _ ha, put_of_ne _ hz, joined_put _ _ ha hz]
        rw [ih _ (by rw [length_joined]; exact hlen) _ (by rw [← joined_append]; exact hp.joined) q
          (by rw [← joined_append]; exact h2), Finset.mul_sum]

/-- If the second word has only vectors, the product splits. -/
theorem openTrace_vec (d : R) (B : V → V → R) (l : List (Letter V)) (m : List V) :
    openTrace d B l (m.map .vec) = letterTrace d B l * letterTrace d B (m.map .vec) := by
  have h (a z : Letter V) : joined a z (m.map Letter.vec) = m.map .vec := by
    have h1 (q : ℕ) (y : Letter V) :
        (m.map Letter.vec).map (Letter.put q y) = m.map .vec := by
      rw [List.map_map]; rfl
    rcases a with v | q <;> rcases z with u | r <;> simp only [joined, h1]
  induction l using word_induction with
  | h0 => rw [openTrace_nil, letterTrace_nil]
  | h a l ih =>
    rw [openTrace_cons, letterTrace_cons, neg_mul, mul_comm (con _ _), ← con_mul]
    refine congrArg _ (con_congr fun z k hk => ?_)
    rw [h, ih _ (by rw [length_joined]; exact length_lt_of_perm hk)]
    ring

/-- In a frame both computations give the same. -/
theorem Frame.twoTrace_eq_openTrace {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) {l w : List (Letter V)} (h : Matched l w) :
    twoTrace d B l w = openTrace d B w l := by
  induction hn : size l using Nat.strong_induction_on generalizing l w with
  | _ n ih =>
    by_cases h0 : ∃ q, count q l = 1
    · obtain ⟨q, hq⟩ := h0
      have hq' : count q w = 1 := by have := (h q).2; omega
      have hp : Paired (w ++ l) := fun r => by
        have := (h r).2
        rw [count_append]; omega
      rw [twoTrace_common F l w hq hq' fun r _ => h r,
        F.openTrace_index w l hp q (by rw [count_append, hq, hq'])]
      refine Finset.sum_congr rfl fun i _ => ih _ ?_ (h.put q (e i)) rfl
      have := size_put q (e i) l
      omega
    · have h1 (q : ℕ) : count q l = 0 := by
        have h3 := (h q).1
        have h4 : count q l ≠ 1 := fun h => h0 ⟨q, h⟩
        omega
      obtain ⟨m, rfl⟩ := exists_vec l h1
      rw [twoTrace_vec, openTrace_vec, mul_comm]

theorem map_openTrace {S : Type*} [CommRing S] (f : R →+* S) (d : R) (B : V → V → R)
    (l w : List (Letter V)) :
    f (openTrace d B l w) = openTrace (f d) (fun v w => f (B v w)) l w := by
  induction l using word_induction generalizing w with
  | h0 => rw [openTrace_nil, openTrace_nil, map_mul, map_ofNat, map_letterTrace]
  | h a l ih =>
    rw [openTrace_cons, openTrace_cons, map_neg, map_con]
    refine congrArg _ (con_congr fun z m hm => ?_)
    rw [map_mul, ih _ (by rw [length_joined]; exact length_lt_of_perm hm)]
    congr 1
    rcases a with v | q <;> rcases z with u | r <;> simp only [pairing, map_one]
    split_ifs <;> simp

/-- The product depends only on the scalar products of the vectors that occur. -/
theorem openTrace_on_of_mem {W : Type*} (d : R) {B : V → V → R} {B' : W → W → R} (f : V → W)
    (s : List V) (h : ∀ v w, v ∈ s → w ∈ s → B v w = B' (f v) (f w)) (l w : List (Letter V))
    (hl : ∀ v, .vec v ∈ l → v ∈ s) (hw : ∀ v, .vec v ∈ w → v ∈ s) :
    openTrace d B l w = openTrace d B' (l.map (Letter.on f)) (w.map (Letter.on f)) := by
  induction l using word_induction generalizing w with
  | h0 => rw [List.map_nil, openTrace_nil, openTrace_nil,
      letterTrace_on d f w fun v u hv hu => h v u (hw v hv) (hw u hu)]
  | h a l ih =>
    rw [List.map_cons, openTrace_cons, openTrace_cons, con_map]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hs (v : V) (hv : .vec v ∈ a :: z :: m) : v ∈ s := hl v ((hm.cons a).subset hv)
    have hj (k : List (Letter V)) : (joined a z k).map (Letter.on f) =
        joined (a.on f) (z.on f) (k.map (Letter.on f)) := by
      rcases a with v | q <;> rcases z with u | r
      · rfl
      all_goals exact on_put _ _ _ _
    rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm) _
      (fun v hv => hs v (mem_joined hv)) (fun v hv => ?_), hj, hj]
    · refine congrArg₂ _ ?_ rfl
      rcases a with v | q <;> rcases z with u | r
      · exact h v u (hs v (by simp)) (hs u (by simp))
      all_goals rfl
    · rcases List.mem_cons.1 (mem_joined hv) with e | e
      · exact hs v (by simp [e])
      · rcases List.mem_cons.1 e with e | e
        · exact hs v (by simp [e])
        · exact hw v e

/-- **The product of two traces can be computed from either word**, if each index occurs at most
once in the first word. -/
theorem twoTrace_eq_openTrace (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v)
    {l w : List (Letter V)} (h : Matched l w) : twoTrace d B l w = openTrace d B w l := by
  have key := transfer (vecs (l ++ w)) (p := twoTrace Polynomial.X univB l w -
    openTrace Polynomial.X univB w l) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_twoTrace, map_openTrace, evU_X, evU_univB] at key
    exact sub_eq_zero.1 key
  · simp only [map_sub, map_twoTrace, map_openTrace, evU_X, evU_univB]
    have h1 (v : V) (hv : .vec v ∈ l) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    have h2 (v : V) (hv : .vec v ∈ w) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    rw [twoTrace_on_of_mem _ x _ hx l w h1 h2, openTrace_on_of_mem _ x _ hx w l h2 h1,
      (frame_dot (R := ℂ) ι).twoTrace_eq_openTrace fun q => by
        rw [count_on, count_on]; exact h q, sub_self]

end QED.DimReg.FormalTrace

end
