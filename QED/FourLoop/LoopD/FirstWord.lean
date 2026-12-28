/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceTwo
import QED.FourLoop.LoopC.TraceSymm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(d): traces of the first word, and loops that are read backwards

Two statements of trace algebra in the dimension `d`.

* `twoWord_eq_sum_first`: the product of two traces is a sum of traces of the first word, in which
  the common indices are replaced. The coefficients and the letters depend only on the second word.
  An index may occur twice in the second word.
* `wordTrace_turn_reverse`: a closed loop that is read backwards, with the opposite momenta in its
  propagators, has the same trace up to the sign `-1` for each vertex.
-/

@[expose] public section

open QED.DimReg.FormalTrace

universe u v

namespace QED.FourLoop.LoopD

variable {V : Type u} {R : Type v} [CommRing R]

/-! ### Alternating sums -/

section Con

variable {α β : Type*}

theorem con_zero (l : List α) : con (fun _ _ => (0 : R)) l = 0 := by
  simpa using con_mul (0 : R) (fun _ _ => (0 : R)) l

theorem con_sub (F G : α → List α → R) (l : List α) :
    con (fun z m => F z m - G z m) l = con F l - con G l := by
  have h := con_add F (fun z m => -1 * G z m) l
  rw [con_mul] at h
  simpa [sub_eq_add_neg] using h

/-- Two alternating sums over different lists can be interchanged. -/
theorem con_comm (F : α → List α → β → List β → R) (l : List α) (w : List β) :
    con (fun z m => con (F z m) w) l = con (fun y k => con (fun z m => F z m y k) l) w := by
  induction l generalizing F with
  | nil => exact (con_zero w).symm
  | cons z l ih => simp only [con, ih, con_sub]

end Con

/-! ### The first letter of the second word -/

theorem pairing_put (d : R) (B : V → V → R) {q r : ℕ} {t : Letter V} (hr : r ≠ q)
    (ht : t ≠ .idx q) (z : Letter V) :
    pairing d B (.idx q) (Letter.put r t z) = pairing d B (.idx q) z := by
  rcases z with v | s
  · rfl
  · by_cases h : s = r
    · subst h
      rw [show Letter.put s t (.idx s) = t from ite_eq_left rfl]
      rcases t with v | p
      · simp [pairing, Ne.symm hr]
      · have hp : q ≠ p := fun e => ht (e ▸ rfl)
        simp [pairing, Ne.symm hr, hp]
    · rw [show Letter.put r t (.idx s) = .idx s from ite_eq_right h]

omit [CommRing R] in
theorem joined_put_comm {q r : ℕ} {t : Letter V} (hr : r ≠ q) (ht : t ≠ .idx q) (z : Letter V)
    (m : List (Letter V)) : joined (.idx q) (Letter.put r t z) (m.map (Letter.put r t)) =
      (joined (.idx q) z m).map (Letter.put r t) := by
  change (m.map _).map _ = (m.map _).map _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with v | s
  · rfl
  · simp only [Function.comp_apply]
    by_cases h : s = r
    · subst h
      rw [show Letter.put s t (.idx s) = t from ite_eq_left rfl,
        show Letter.put q z (.idx s) = .idx s from ite_eq_right hr,
        show Letter.put s t (.idx s) = t from ite_eq_left rfl]
      rcases t with v | p
      · rfl
      · exact ite_eq_right fun e => ht (congrArg _ e)
    · rw [show Letter.put r t (.idx s) = .idx s from ite_eq_right h]
      by_cases h' : s = q
      · rw [show Letter.put q _ (.idx s) = Letter.put r t z from ite_eq_left h',
          show Letter.put q z (.idx s) = z from ite_eq_left h']
      · rw [show Letter.put q _ (.idx s) = .idx s from ite_eq_right h',
          show Letter.put q z (.idx s) = .idx s from ite_eq_right h',
          show Letter.put r t (.idx s) = .idx s from ite_eq_right h]

/-- **The recursion in the second word**, for an index that does not occur in the first word. -/
theorem twoTrace_idx_cons (d : R) (B : V → V → R) (q : ℕ) (a w : List (Letter V))
    (hq : count q a = 0) : twoTrace d B a (.idx q :: w) =
      -con (fun z m => pairing d B (.idx q) z * twoTrace d B a (joined (.idx q) z m)) w := by
  induction a using word_induction generalizing w with
  | h0 =>
    simp only [twoTrace_nil]
    rw [letterTrace_cons, mul_neg, ← con_mul]
    exact congrArg _ (con_congr fun z m _ => by ring)
  | h x l ih =>
    have key (y : Letter V) (m : List (Letter V)) (hm : (y :: m).Perm l) :
        pairTwo d B (.idx q :: w) x y m = con (fun z k => -(pairing d B (.idx q) z *
          pairTwo d B (joined (.idx q) z k) x y m)) w := by
      have hc : count q (x :: y :: m) = 0 := (count_perm (hm.cons x) q).trans hq
      have hm0 : count q m = 0 := by
        have h1 := count_le_cons q y m
        have h2 := count_le_cons q x (y :: m)
        omega
      have hrec (w : List (Letter V)) := ih m (length_lt_of_perm hm) w hm0
      have neg (F : Letter V → List (Letter V) → R) : con (fun z k => -F z k) w = -con F w := by
        simpa using con_mul (-1) F w
      -- a letter is put in the place of an index of the first word
      have sub {r : ℕ} {t : Letter V} (hr : r ≠ q) (ht : t ≠ .idx q) :
          twoTrace d B m ((Letter.idx q :: w).map (Letter.put r t)) =
            con (fun z k => -(pairing d B (.idx q) z *
              twoTrace d B m ((joined (.idx q) z k).map (Letter.put r t)))) w := by
        rw [List.map_cons, show Letter.put r t (.idx q) = .idx q from ite_eq_right (Ne.symm hr),
          hrec, con_map, neg]
        exact congrArg _ (con_congr fun z k _ => by
          rw [pairing_put d B hr ht, joined_put_comm hr ht])
      have ne {r : ℕ} (h : .idx r ∈ x :: y :: m) : r ≠ q := fun e => by
        subst e
        have : 0 < count r (x :: y :: m) := List.countP_pos_iff.2 ⟨_, h, by simp⟩
        omega
      have ne' {r : ℕ} (h : .idx r ∈ x :: y :: m) : (.idx r : Letter V) ≠ .idx q :=
        fun e => ne h (Letter.idx.inj e)
      rcases x with v | r <;> rcases y with u | s
      · simp only [pairTwo]
        rw [hrec, neg, mul_neg, ← con_mul]
        exact congrArg _ (con_congr fun z k _ => by ring)
      · exact sub (ne (by simp)) (by simp)
      · exact sub (ne (by simp)) (by simp)
      · exact sub (ne (by simp)) (ne' (by simp))
    rw [twoTrace_cons, con_congr key, con_comm]
    refine congrArg _ (con_congr fun z k _ => ?_)
    rw [twoTrace_cons, mul_neg, ← con_mul, ← neg_one_mul, ← con_mul]
    exact con_congr fun _ _ _ => by ring

/-! ### The two words are interchanged -/

theorem frame_twoTrace_symm {ι : Type*} [Fintype ι] {d : R} {B : V → V → R} {e : ι → V}
    (F : Frame d B e) {l w : List (Letter V)} (h : Matched l w) (h' : Matched w l) :
    twoTrace d B l w = twoTrace d B w l := by
  induction hn : size l using Nat.strong_induction_on generalizing l w with
  | _ n ih =>
    by_cases h0 : ∃ q, count q l = 1
    · obtain ⟨q, hq⟩ := h0
      have hq' : count q w = 1 := by have := (h q).2; omega
      rw [twoTrace_common F l w hq hq' fun r _ => h r,
        twoTrace_common F w l hq' hq fun r _ => h' r]
      refine Finset.sum_congr rfl fun i _ => ih _ ?_ (h.put q (e i)) (h'.put q (e i)) rfl
      have := size_put q (e i) l
      omega
    · have h1 (q : ℕ) : count q l = 0 := by
        have h3 := (h q).1
        have h4 : count q l ≠ 1 := fun h => h0 ⟨q, h⟩
        omega
      obtain ⟨m, rfl⟩ := exists_vec l h1
      obtain ⟨m', rfl⟩ := exists_vec w fun q => by
        have := (h q).2
        have := (h' q).1
        have := h1 q
        omega
      rw [twoTrace_vec, twoTrace_vec, mul_comm]

/-- **The product of two traces is symmetric**, if each common index occurs once in each word and
no other index occurs. -/
theorem twoTrace_symm (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v)
    {l w : List (Letter V)} (h : Matched l w) (h' : Matched w l) :
    twoTrace d B l w = twoTrace d B w l := by
  have key := transfer (vecs (l ++ w)) (p := twoTrace Polynomial.X univB l w -
    twoTrace Polynomial.X univB w l) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, map_twoTrace, evU_X, evU_univB] at key
    exact sub_eq_zero.1 key
  · simp only [map_sub, map_twoTrace, evU_X, evU_univB]
    have h1 (v : V) (hv : .vec v ∈ l) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    have h2 (v : V) (hv : .vec v ∈ w) : v ∈ vecs (l ++ w) := mem_vecs.2 (by simp [hv])
    rw [twoTrace_on_of_mem _ x _ hx l w h1 h2, twoTrace_on_of_mem _ x _ hx w l h2 h1,
      frame_twoTrace_symm (frame_dot (R := ℂ) ι)
        (fun q => by rw [count_on, count_on]; exact h q)
        (fun q => by rw [count_on, count_on]; exact h' q), sub_self]

/-! ### Sums of traces of the first word -/

/-- A function of words that is a sum of traces after the replacement of the indices `q` with
`N q ≠ 0`, for the words in which each index `q` occurs `N q` times. -/
def FirstComb (S : Subring R) (d : R) (B : V → V → R) (P : V → Prop) (N : ℕ → ℕ)
    (F : List (Letter V) → R) : Prop :=
  ∃ K : List (R × (ℕ → Letter V)),
    (∀ t ∈ K, t.1 ∈ S ∧ (∀ q, N q = 0 → t.2 q = .idx q) ∧ (∀ q v, t.2 q = .vec v → P v) ∧
      ∀ a : List (Letter V), (∀ q, count q a = N q) → Paired (a.map (Letter.sub t.2))) ∧
    ∀ a : List (Letter V), (∀ q, count q a = N q) →
      F a = (K.map fun t => t.1 * letterTrace d B (a.map (Letter.sub t.2))).sum

namespace FirstComb

variable {S : Subring R} {d : R} {B : V → V → R} {P : V → Prop} {N : ℕ → ℕ}
  {F G : List (Letter V) → R}

theorem congr (h : ∀ a, (∀ q, count q a = N q) → F a = G a) (hG : FirstComb S d B P N G) :
    FirstComb S d B P N F := by
  obtain ⟨K, hK, h'⟩ := hG
  exact ⟨K, hK, fun a ha => (h a ha).trans (h' a ha)⟩

theorem zero : FirstComb S d B P N fun _ => 0 := ⟨[], by simp, by simp⟩

theorem add (hF : FirstComb S d B P N F) (hG : FirstComb S d B P N G) :
    FirstComb S d B P N fun a => F a + G a := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨K', hK', h'⟩ := hG
  exact ⟨K ++ K', fun t ht => (List.mem_append.1 ht).elim (hK t) (hK' t), fun a ha => by
    simp only [h a ha, h' a ha, List.map_append, List.sum_append]⟩

theorem mul {c : R} (hc : c ∈ S) (hF : FirstComb S d B P N F) :
    FirstComb S d B P N fun a => c * F a := by
  obtain ⟨K, hK, h⟩ := hF
  refine ⟨K.map fun t => (c * t.1, t.2), fun t ht => ?_, fun a ha => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact ⟨S.mul_mem hc (hK t' ht').1, (hK t' ht').2⟩
  · simp only [h a ha, List.map_map, ← List.sum_map_mul_left, Function.comp_def, mul_assoc]

theorem neg (hF : FirstComb S d B P N F) : FirstComb S d B P N fun a => -F a := by
  simpa using hF.mul (S.neg_mem S.one_mem)

theorem con {m : List (Letter V)} {F : Letter V → List (Letter V) → List (Letter V) → R}
    (h : ∀ z k, (z :: k).Perm m → FirstComb S d B P N (F z k)) :
    FirstComb S d B P N fun a => con (fun z k => F z k a) m := by
  induction m generalizing F with
  | nil => exact .zero
  | cons z m ih =>
    simp only [QED.DimReg.FormalTrace.con, sub_eq_add_neg]
    exact (h z m (.refl _)).add (ih fun y k hk => h y (z :: k)
      ((List.Perm.swap z y k).trans (hk.cons z))).neg

/-- The second word is multiplied out. -/
theorem ev {M : R} (hM : M ∈ S) {w : List (Factor V)} (hw : HasF P w)
    {F : List (Letter V) → List (Letter V) → R}
    (h : ∀ b, (∀ q, count q b = countF q w) → Has P b → FirstComb S d B P N (F b)) :
    FirstComb S d B P N fun a => ev (fun b => F b a) M w := by
  induction w generalizing F with
  | nil =>
    simp only [ev_nil]
    exact h [] (fun _ => rfl) fun _ h => by simp at h
  | cons z w ih =>
    have hw' : HasF P w := ⟨fun v hv => hw.1 v (List.mem_cons_of_mem _ hv),
      fun v hv => hw.2 v (List.mem_cons_of_mem _ hv)⟩
    rcases z with z | v
    · simp only [ev_site]
      refine ih hw' (F := fun b => F (z :: b)) fun b hb hP => h _ (fun q => ?_) fun v hv => ?_
      · rcases z with v | r
        · simpa [countF] using hb q
        · have := hb q
          simp only [count_idx, countF, List.countP_cons, decide_eq_true_eq] at this ⊢
          rw [this]
      · rcases List.mem_cons.1 hv with e | e
        · exact hw.1 v (by simp [e])
        · exact hP v e
    · simp only [ev_prop]
      refine ih hw' (F := fun b a => M * F b a - F (.vec v :: b) a) fun b hb hP => ?_
      simp only [sub_eq_add_neg]
      refine ((h b (fun q => by simpa [countF] using hb q) hP).mul hM).add
        (h (.vec v :: b) (fun q => by simpa [countF] using hb q) fun u hu => ?_).neg
      rcases List.mem_cons.1 hu with e | e
      · exact hw.2 u (by simp [Letter.vec.inj e])
      · exact hP u e

end FirstComb

section First

variable {S : Subring R} {d : R} {B : V → V → R} {P : V → Prop}

/-- **The product of two traces is a sum of traces of the first word.** An index may occur twice in
the second word. -/
theorem twoTrace_eq_sum_first (hS : Closed S d B P) (hB : ∀ v w, B v w = B w v)
    (w : List (Letter V)) (hP : Has P w) (h2 : ∀ q, count q w ≤ 2) :
    FirstComb S d B P (fun q => if count q w = 1 then 1 else 0) fun a => twoTrace d B a w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h0 : ∃ q, count q w = 2
    · -- an index that occurs twice is removed
      obtain ⟨q, hq⟩ := h0
      have hmem : (.idx q : Letter V) ∈ w := by
        have h1 : 0 < count q w := by omega
        obtain ⟨z, hz, h1⟩ := List.countP_pos_iff.1 h1
        rcases z with v | r
        · simp at h1
        · simpa using (of_decide_eq_true h1) ▸ hz
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
      have hrot : (u ++ .idx q :: v) ~r (.idx q :: (v ++ u)) := ⟨u.length, by simp⟩
      have hc (r : ℕ) : count r (u ++ .idx q :: v) =
          count r (v ++ u) + if q = r then 1 else 0 := by
        rw [count_perm hrot.perm, count_idx]
      have hc1 : count q (v ++ u) = 1 := by
        have := hc q
        rw [ite_eq_left rfl] at this
        omega
      refine FirstComb.congr (G := fun a => -con (fun z m => pairing d B (.idx q) z *
        twoTrace d B a (joined (.idx q) z m)) (v ++ u)) (fun a ha => ?_)
        (FirstComb.con (F := fun z m a => pairing d B (.idx q) z *
          twoTrace d B a (joined (.idx q) z m)) fun z m hm => ?_).neg
      · have hm : Matched a (u ++ .idx q :: v) := fun r => by
          have h1 := h2 r
          rw [ha r]
          split_ifs <;> omega
        rw [twoTrace_same d hB (.inl (List.IsRotated.refl _)) (.inl hrot) hm]
        exact twoTrace_idx_cons d B q a _ (by rw [ha q, hq]; rfl)
      · have hz : pairing d B (.idx q) z ∈ S := by
          rcases z with x | r
          · exact S.one_mem
          · simp only [pairing]
            split_ifs
            exacts [hS.dim, S.one_mem]
        have hcm (r : ℕ) : count r (joined (.idx q) z m) =
            if q = r then 0 else count r (u ++ .idx q :: v) := by
          have h3 := count_perm hm r
          have h4 := count_perm hm q
          rw [hc1] at h4
          rw [hc r, ← h3]
          change count r (m.map (Letter.put q z)) = _
          rcases z with x | s
          · rw [count_put_vec, count_vec]
            split_ifs <;> rfl
          · rw [count_put_idx, count_idx]
            rw [count_idx] at h4
            split_ifs at h4 ⊢ <;> omega
        have hN : (fun r => if count r (u ++ .idx q :: v) = 1 then 1 else 0) =
            fun r => if count r (joined (.idx q) z m) = 1 then 1 else 0 := funext fun r => by
          rw [hcm r]
          by_cases h : q = r
          · subst h; rw [ite_eq_left rfl, hq]; rfl
          · rw [ite_eq_right h]
        rw [hN]
        refine (ih _ ?_ _ (fun x hx => ?_) (fun r => ?_) rfl).mul hz
        · rw [length_joined, ← hn, hrot.perm.length_eq, List.length_cons, ← hm.length_eq,
            List.length_cons]
          omega
        · refine hP x (hrot.perm.symm.subset (List.mem_cons_of_mem _ (hm.subset ?_)))
          exact (mem_put (l := m) hx).elim (List.mem_cons_of_mem _) fun e => by simp [e]
        · rw [hcm r]
          split_ifs
          exacts [by omega, h2 r]
    · -- each index occurs at most once
      have h1 (q : ℕ) : count q w ≤ 1 := by
        have h3 := h2 q
        have h4 : count q w ≠ 2 := fun h => h0 ⟨q, h⟩
        omega
      obtain ⟨K, hK, h⟩ := twoTrace_eq_sum hS w hP h1
      have hm {a : List (Letter V)} (ha : ∀ q, count q a = if count q w = 1 then 1 else 0) :
          Matched w a ∧ Matched a w := by
        constructor <;> intro q <;> have := h1 q <;> rw [ha q] <;> split_ifs <;> omega
      refine ⟨K, fun t ht => ⟨(hK t ht).1, fun q hq => (hK t ht).2.fix q ?_, (hK t ht).2.has,
        fun a ha => (hK t ht).2.paired a (hm ha).1⟩, fun a ha => ?_⟩
      · have := h1 q
        have h3 : count q w ≠ 1 := fun e => by simp [e] at hq
        omega
      · exact (twoTrace_symm d hB (hm ha).2 (hm ha).1).trans (h a)

/-- The indices of `l` are the ones that occur once in `w`; each of them occurs once in `l`. -/
def Fits {V : Type*} (l w : List (Factor V)) : Prop :=
  ∀ q, countF q l = if countF q w = 1 then 1 else 0

/-- The letters of the vertices of a word. -/
def siteLetters {V : Type*} (l : List (Factor V)) : List (Letter V) :=
  l.filterMap fun | .site z => some z | .prop _ => none

omit [CommRing R] in
theorem count_siteLetters (q : ℕ) (l : List (Factor V)) :
    count q (siteLetters l) = countF q l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with (v | r) | v
    · simpa [siteLetters] using ih
    · simpa [siteLetters] using ih
    · simpa [siteLetters] using ih

omit [CommRing R] in
theorem siteLetters_sub (σ : ℕ → Letter V) (l : List (Factor V)) :
    siteLetters (l.map (Factor.sub σ)) = (siteLetters l).map (Letter.sub σ) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with z | v
    · exact congrArg (_ :: ·) ih
    · exact ih

theorem ev_sum_letterTrace (K : List (R × (ℕ → Letter V))) (M : R) (l : List (Factor V)) :
    ev (fun a => (K.map fun t => t.1 * letterTrace d B (a.map (Letter.sub t.2))).sum) M l =
      (K.map fun t => t.1 * wordTrace d B M (l.map (Factor.sub t.2))).sum := by
  induction K with
  | nil => simp [ev_zero]
  | cons t K ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ev_add, ih, ev_mul, wordTrace_eq_ev, ev_map_sub]

/-- **The product of two traces of words with propagators is a sum of traces of the first word**,
in which the common indices are replaced. The letters and the coefficients depend only on the
second word, which may have indices that occur twice in it. -/
theorem twoWord_eq_sum_first (hS : Closed S d B P) (hB : ∀ v w, B v w = B w v) (M : R) {m : R}
    (hm : m ∈ S) (w : List (Factor V)) (hw : HasF P w) (h2 : ∀ q, countF q w ≤ 2) :
    ∃ K : List (R × (ℕ → Letter V)),
      (∀ t ∈ K, t.1 ∈ S ∧ (∀ q, countF q w ≠ 1 → t.2 q = .idx q) ∧
        (∀ q v, t.2 q = .vec v → P v) ∧
        ∀ l : List (Factor V), Fits l w → PairedF (l.map (Factor.sub t.2))) ∧
      ∀ l : List (Factor V), Fits l w → twoWord d B M m l w =
        (K.map fun t => t.1 * wordTrace d B M (l.map (Factor.sub t.2))).sum := by
  obtain ⟨K, hK, h⟩ := FirstComb.ev (S := S) (d := d) (B := B) (P := P)
    (N := fun q => if countF q w = 1 then 1 else 0) hm hw (F := fun b a => twoTrace d B a b)
    fun b hb hP => by
      have := twoTrace_eq_sum_first hS hB b hP fun q => (hb q).trans_le (h2 q)
      simpa only [hb] using this
  refine ⟨K, fun t ht => ⟨(hK t ht).1, fun q hq => (hK t ht).2.1 q (ite_eq_right hq),
    (hK t ht).2.2.1, fun l hl q => ?_⟩, fun l hl => ?_⟩
  · rw [← count_siteLetters, siteLetters_sub]
    exact (hK t ht).2.2.2 _ (fun q => by rw [count_siteLetters]; exact hl q) q
  · rw [twoWord, ← ev_sum_letterTrace]
    exact ev_congr fun a ha => h a fun q => (ha q).trans (hl q)

end First

/-! ### A closed loop that is read backwards -/

theorem letterTrace_odd (d : R) (B : V → V → R) (l : List (Letter V)) (h : Odd l.length) :
    letterTrace d B l = 0 := by
  induction l using word_induction with
  | h0 => simp at h
  | h a l ih =>
    rw [letterTrace_cons, con_congr (G := fun _ _ => 0) fun z m hm => ?_, con_zero, neg_zero]
    have h1 := hm.length_eq
    rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm), mul_zero]
    rw [length_joined]
    simp only [List.length_cons] at h h1
    rw [Nat.odd_iff] at h ⊢
    omega

/-- **A trace does not change if its word is read backwards.** -/
theorem letterTrace_backwards (d : R) {B : V → V → R} (hB : ∀ v w, B v w = B w v)
    {l : List (Letter V)} (h : Paired l) : letterTrace d B l.reverse = letterTrace d B l := by
  have key := transfer (vecs l) (p := letterTrace Polynomial.X univB l.reverse -
    letterTrace Polynomial.X univB l) (fun ι _ _ x B hB hx => ?_) d hB
  · simp only [map_sub, evU_trace] at key
    exact sub_eq_zero.1 key
  · simp only [map_sub, evU_trace]
    have h1 (v w : V) (hv : .vec v ∈ l) (hw : .vec w ∈ l) := hx v w (mem_vecs.2 hv) (mem_vecs.2 hw)
    rw [letterTrace_on _ x l.reverse fun v w hv hw => h1 v w (by simpa using hv)
      (by simpa using hw), letterTrace_on _ x l h1, List.map_reverse,
      (frame_dot (R := ℂ) ι).reverse (isUnit_iff_ne_zero.2 two_ne_zero) (h.on x), sub_self]

/-- A factor with the opposite momentum of the propagator. -/
def turn {V : Type*} [Neg V] : Factor V → Factor V
  | .site z => .site z
  | .prop v => .prop (-v)

/-- The number of vertices of a word. -/
def sites {V : Type*} (l : List (Factor V)) : ℕ :=
  l.countP fun | .site _ => true | .prop _ => false

section Turn

variable [Neg V] {B : V → V → R}

omit [CommRing R] in
theorem countF_turn (q : ℕ) (l : List (Factor V)) : countF q (l.map turn) = countF q l := by
  induction l with
  | nil => rfl
  | cons z l ih => rcases z with (v | r) | v <;> simp [turn, ih]

/-- The opposite momenta in the propagators give a sign for each vector of a propagator. -/
theorem ev_turn (d : R) (hB : ∀ v w, B v w = B w v) (hn : ∀ v w, B (-v) w = -B v w) (M : R)
    (l : List (Factor V)) (a : List (Letter V))
    (h : ∀ q, count q a + countF q l = 0 ∨ count q a + countF q l = 2) :
    ev (fun b => letterTrace d B (a ++ b)) M (l.map turn) =
      ev (fun b => (-1) ^ (sites l + b.length) * letterTrace d B (a ++ b)) M l := by
  induction l generalizing a with
  | nil => simp [ev_nil, sites]
  | cons z l ih =>
    rcases z with z | v
    · have h1 := ih (a ++ [z]) fun q => by
        have := h q
        rw [count_append]
        rcases z with v | r
        · simpa using this
        · simp only [countF_idx, count_idx, count_nil] at this ⊢
          omega
      simp only [List.append_assoc, List.singleton_append] at h1
      rw [List.map_cons, turn, ev_site, ev_site, h1]
      refine ev_congr fun b _ => ?_
      rw [show sites (.site z :: l) = sites l + 1 by simp [sites], List.length_cons]
      ring
    · have h0 (q : ℕ) : count q a + countF q l = 0 ∨ count q a + countF q l = 2 := by
        simpa using h q
      have h1 := ih a h0
      have h2 := ih (a ++ [.vec v]) fun q => by simpa [count_append] using h0 q
      simp only [List.append_assoc, List.singleton_append] at h2
      have h3 : ev (fun b => letterTrace d B (a ++ .vec (-v) :: b)) M (l.map turn) =
          ev (fun b => -1 * letterTrace d B (a ++ .vec v :: b)) M (l.map turn) :=
        ev_congr fun b hb => by
          have := letterTrace_add d hB a b (v := -v) (v₁ := v) (v₂ := v) (x := -1) (y := 0)
            (fun w => by rw [hn]; ring) fun q => by
              rw [count_append, hb, countF_turn]; exact h0 q
          rw [this]
          ring
      rw [List.map_cons, turn, ev_prop, ev_prop, ev_sub, ev_sub, ev_mul, h3, ev_mul, h1, h2,
        ← ev_mul, ← ev_mul]
      rw [show sites (.prop v :: l) = sites l by simp [sites], ← ev_sub, ← ev_sub]
      refine ev_congr fun b _ => ?_
      rw [List.length_cons]
      ring

/-- **A closed loop that is read backwards**, with the opposite momenta in its propagators, has
the same trace up to the sign `-1` for each vertex. -/
theorem wordTrace_turn_reverse (d : R) (hB : ∀ v w, B v w = B w v)
    (hn : ∀ v w, B (-v) w = -B v w) (M : R) (l : List (Factor V)) (h : PairedF l) :
    wordTrace d B M (l.map turn).reverse = (-1) ^ sites l * wordTrace d B M l := by
  have h1 := ev_turn d hB hn M l [] fun q => by simpa using h q
  simp only [List.nil_append] at h1
  rw [wordTrace_eq_ev, wordTrace_eq_ev, QED.DimReg.FormalTrace.ev_reverse,
    ev_congr (g := letterTrace d B) fun b hb => letterTrace_backwards d hB fun q => by
      rw [hb, countF_turn]; exact h q, h1, ← ev_mul]
  refine ev_congr fun b _ => ?_
  rcases Nat.even_or_odd b.length with e | e
  · rw [pow_add, e.neg_one_pow, mul_one]
  · rw [letterTrace_odd d B b e, mul_zero, mul_zero]

end Turn

end QED.FourLoop.LoopD

end
