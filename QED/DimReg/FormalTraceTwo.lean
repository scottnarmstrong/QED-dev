/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceInner

/-!
# Products of two traces with common indices

Two words `l` and `w` have some indices in common, each once in `l` and once in `w`. The product of
their traces, summed over these indices, is defined by pairing the letters of `l`.

* `twoTrace`, `twoWord`: the product of two traces, for letters and for words with propagators;
* `twoTrace_eq_sum`, `twoWord_eq_sum`: **the product is a sum of traces of the second word**, in
  which the common indices are replaced by letters. The coefficients and the letters depend only on
  the first word. So each rule for one trace holds for a product of two traces.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R : Type*} [CommRing R]

/-- The product of the traces of the words `l` and `w` in the dimension `d`, summed over their
common indices. An index of `l` that is paired with the letter `z` puts `z` in its place in `w`. -/
def twoTrace (d : R) (B : V → V → R) : List (Letter V) → List (Letter V) → R
  | [], w => 4 * letterTrace d B w
  | a :: l, w => ∑ j : Fin l.length, (-1) ^ (j.val + 1) *
      match a, l[j] with
      | .vec v, .vec v' => B v v' * twoTrace d B (l.eraseIdx j) w
      | .vec v, .idx q => twoTrace d B (l.eraseIdx j) (w.map (Letter.put q (.vec v)))
      | .idx q, z => twoTrace d B (l.eraseIdx j) (w.map (Letter.put q z))
  termination_by l => l.length
  decreasing_by all_goals (rw [List.length_eraseIdx_of_lt j.2, List.length_cons]; omega)

/-- The same for words with numerators of propagators, with the mass `M` in `l` and `m` in `w`. -/
def twoWord (d : R) (B : V → V → R) (M m : R) (l w : List (Factor V)) : R :=
  ev (fun a => ev (fun b => twoTrace d B a b) m w) M l

/-- The two letters `a`, `z` of the first word are paired, `m` are its other letters. -/
def pairTwo (d : R) (B : V → V → R) (w : List (Letter V)) :
    Letter V → Letter V → List (Letter V) → R
  | .vec v, .vec v', m => B v v' * twoTrace d B m w
  | .vec v, .idx q, m => twoTrace d B m (w.map (Letter.put q (.vec v)))
  | .idx q, z, m => twoTrace d B m (w.map (Letter.put q z))

theorem twoTrace_nil (d : R) (B : V → V → R) (w : List (Letter V)) :
    twoTrace d B [] w = 4 * letterTrace d B w := by rw [twoTrace]

theorem twoTrace_cons (d : R) (B : V → V → R) (a : Letter V) (l w : List (Letter V)) :
    twoTrace d B (a :: l) w = -con (pairTwo d B w a) l := by
  rw [twoTrace, con_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg_one, neg_mul]
  rcases a with v | q
  · generalize l[j] = z
    rcases z with v' | r <;> rfl
  · rfl

/-! ### Replacement of all indices -/

/-- Each index `q` is replaced by the letter `σ q`. -/
def Letter.sub (σ : ℕ → Letter V) : Letter V → Letter V
  | .vec v => .vec v
  | .idx q => σ q

/-- Each index `q` is replaced by the letter `σ q`. -/
def Factor.sub (σ : ℕ → Letter V) : Factor V → Factor V
  | .site z => .site (z.sub σ)
  | .prop v => .prop v

theorem put_sub (σ : ℕ → Letter V) (q : ℕ) (z : Letter V) (w : List (Letter V)) :
    (w.map (Letter.put q z)).map (Letter.sub σ) =
      w.map (Letter.sub fun r => if r = q then z.sub σ else σ r) := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with v | r
  · rfl
  · simp only [Function.comp_apply, Letter.put, Letter.sub]
    split_ifs <;> rfl

theorem sub_idx (w : List (Letter V)) : w.map (Letter.sub .idx) = w := by
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun z _ => by rcases z <;> rfl

/-- Each index occurs at most once in `l`, and twice or not at all in both words together. -/
def Matched (l w : List (Letter V)) : Prop :=
  ∀ q, count q l ≤ 1 ∧ (count q l + count q w = 0 ∨ count q l + count q w = 2)

/-- What is known of the letters that replace the indices of `l`. -/
structure Good (P : V → Prop) (l : List (Letter V)) (σ : ℕ → Letter V) : Prop where
  fix : ∀ q, count q l = 0 → σ q = .idx q
  has : ∀ q v, σ q = .vec v → P v
  paired : ∀ w, Matched l w → Paired (w.map (Letter.sub σ))

/-- A function of words that is a sum of traces after the replacement of the indices of `l`. -/
def IsComb (S : Subring R) (d : R) (B : V → V → R) (P : V → Prop) (l : List (Letter V))
    (F : List (Letter V) → R) : Prop :=
  ∃ K : List (R × (ℕ → Letter V)), (∀ t ∈ K, t.1 ∈ S ∧ Good P l t.2) ∧
    ∀ w, F w = (K.map fun t => t.1 * letterTrace d B (w.map (Letter.sub t.2))).sum

section Comb

variable {S : Subring R} {d : R} {B : V → V → R} {P : V → Prop} {l : List (Letter V)}
  {F G : List (Letter V) → R}

theorem IsComb.zero : IsComb S d B P l fun _ => 0 := ⟨[], by simp, by simp⟩

theorem IsComb.add (hF : IsComb S d B P l F) (hG : IsComb S d B P l G) :
    IsComb S d B P l fun w => F w + G w := by
  obtain ⟨K, hK, h⟩ := hF
  obtain ⟨K', hK', h'⟩ := hG
  exact ⟨K ++ K', fun t ht => (List.mem_append.1 ht).elim (hK t) (hK' t), fun w => by
    simp only [h, h', List.map_append, List.sum_append]⟩

theorem IsComb.mul {c : R} (hc : c ∈ S) (hF : IsComb S d B P l F) :
    IsComb S d B P l fun w => c * F w := by
  obtain ⟨K, hK, h⟩ := hF
  refine ⟨K.map fun t => (c * t.1, t.2), fun t ht => ?_, fun w => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact ⟨S.mul_mem hc (hK t' ht').1, (hK t' ht').2⟩
  · simp only [h, List.map_map, ← List.sum_map_mul_left, Function.comp_def, mul_assoc]

theorem IsComb.neg (hF : IsComb S d B P l F) : IsComb S d B P l fun w => -F w := by
  simpa using hF.mul (S.neg_mem S.one_mem)

theorem IsComb.con {m : List (Letter V)} {F : Letter V → List (Letter V) → List (Letter V) → R}
    (h : ∀ z k, (z :: k).Perm m → IsComb S d B P l (F z k)) :
    IsComb S d B P l fun w => con (fun z k => F z k w) m := by
  induction m generalizing F with
  | nil => exact .zero
  | cons z m ih =>
    simp only [FormalTrace.con, sub_eq_add_neg]
    exact (h z m (.refl _)).add (ih fun y k hk => h y (z :: k)
      ((List.Perm.swap z y k).trans (hk.cons z))).neg

/-- The word `l` matters only through its indices. -/
theorem IsComb.congr {m : List (Letter V)} (h : ∀ q, count q m = count q l)
    (hF : IsComb S d B P m F) : IsComb S d B P l F := by
  obtain ⟨K, hK, h'⟩ := hF
  refine ⟨K, fun t ht => ⟨(hK t ht).1, fun q hq => (hK t ht).2.fix q ((h q).trans hq),
    (hK t ht).2.has, fun w hw => (hK t ht).2.paired w fun q => ?_⟩, h'⟩
  rw [h]
  exact hw q

/-- A letter `z` is put in the place of the index `q` before the other replacements. -/
theorem IsComb.put {m : List (Letter V)} {q : ℕ} {z : Letter V} (hF : IsComb S d B P m F)
    (hz : ∀ v, z = .vec v → P v) (hm : ∀ r, count r l = 0 → count r m = 0 ∧ r ≠ q)
    (hw : ∀ w, Matched l w → Matched m (w.map (Letter.put q z))) :
    IsComb S d B P l fun w => F (w.map (Letter.put q z)) := by
  obtain ⟨K, hK, h⟩ := hF
  refine ⟨K.map fun t => (t.1, fun r => if r = q then z.sub t.2 else t.2 r), fun t ht => ?_,
    fun w => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    obtain ⟨h1, h2⟩ := hK t' ht'
    refine ⟨h1, fun r hr => ?_, fun r v hv => ?_, fun w h3 => ?_⟩
    · simp only [ite_eq_right (hm r hr).2, h2.fix r (hm r hr).1]
    · simp only at hv
      split_ifs at hv
      · rcases z with u | s
        · exact hz v hv
        · exact h2.has s v hv
      · exact h2.has r v hv
    · rw [← put_sub]
      exact h2.paired _ (hw w h3)
  · rw [List.map_map]
    refine (h _).trans (congrArg _ (List.map_congr_left fun t _ => ?_))
    rw [put_sub]
    rfl

end Comb

variable {S : Subring R} {d : R} {B : V → V → R} {P : V → Prop}

/-- **The product of two traces is a sum of traces of the second word.** -/
theorem twoTrace_eq_sum (hS : Closed S d B P) (l : List (Letter V)) (hl : Has P l)
    (h1 : ∀ q, count q l ≤ 1) : IsComb S d B P l (twoTrace d B l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨a, l⟩
    · refine ⟨[(4, .idx)], fun t ht => ?_, fun w => by simp [twoTrace_nil, sub_idx]⟩
      rw [List.mem_singleton.1 ht]
      refine ⟨ofNat_mem S 4, fun _ _ => rfl, fun _ _ h => by simp at h, fun w hw q => ?_⟩
      rw [sub_idx]
      simpa using (hw q).2
    · rw [funext (twoTrace_cons d B a l)]
      refine (IsComb.con (F := fun z k w => pairTwo d B w a z k) fun z k hk => ?_).neg
      have hp : (a :: z :: k).Perm (a :: l) := hk.cons a
      have hc (q : ℕ) : count q (a :: z :: k) = count q (a :: l) := count_perm hp q
      have hl' : Has P (a :: z :: k) := hl.sub fun _ h => hp.subset h
      have h1' (q : ℕ) : count q (a :: z :: k) ≤ 1 := (hc q).trans_le (h1 q)
      have hk1 (q : ℕ) : count q k ≤ 1 :=
        ((count_le_cons q z k).trans (count_le_cons q a _)).trans (h1' q)
      have hrec : IsComb S d B P k (twoTrace d B k) := by
        refine ih k.length ?_ k (hl'.sub fun _ h => by simp [h]) hk1 rfl
        have := hp.length_eq
        simp only [List.length_cons] at this hn
        omega
      have hmat {w : List (Letter V)} (hw : Matched (a :: l) w) (q : ℕ) :
          count q (a :: z :: k) ≤ 1 ∧ (count q (a :: z :: k) + count q w = 0 ∨
            count q (a :: z :: k) + count q w = 2) := by rw [hc]; exact hw q
      rcases a with v | q <;> rcases z with u | r
      · refine IsComb.mul (hS.mem v u (hl' v (by simp)) (hl' u (by simp))) ?_
        exact hrec.congr fun q => by simpa using hc q
      · refine hrec.put (fun w hw => ?_) (fun s hs => ?_) fun w hw s => ?_
        · rw [← Letter.vec.inj hw]; exact hl' v (by simp)
        · have := (hc s).trans hs; simp only [count_vec, count_idx] at this
          by_cases e : r = s
          · rw [ite_eq_left e] at this; omega
          · rw [ite_eq_right e] at this; exact ⟨by omega, fun h => e h.symm⟩
        · have := hmat hw s
          rw [count_put_vec]
          simp only [count_vec, count_idx] at this
          split_ifs at this ⊢ <;> omega
      · refine hrec.put (fun w hw => ?_) (fun s hs => ?_) fun w hw s => ?_
        · rw [← Letter.vec.inj hw]; exact hl' u (by simp)
        · have := (hc s).trans hs; simp only [count_vec, count_idx] at this
          by_cases e : q = s
          · rw [ite_eq_left e] at this; omega
          · rw [ite_eq_right e] at this; exact ⟨by omega, fun h => e h.symm⟩
        · have := hmat hw s
          rw [count_put_vec]
          simp only [count_vec, count_idx] at this
          split_ifs at this ⊢ <;> omega
      · refine hrec.put (fun w hw => by simp at hw) (fun s hs => ?_) fun w hw s => ?_
        · have := (hc s).trans hs; simp only [count_idx] at this
          by_cases e : q = s
          · simp only [e, ite_true] at this; omega
          · exact ⟨by split_ifs at this; omega, fun h => e h.symm⟩
        · have := hmat hw s
          have := hmat hw q
          rw [count_put_idx]
          simp only [count_idx] at *
          by_cases h4 : q = s <;> by_cases h5 : r = s <;> by_cases h6 : r = q <;>
            simp_all
          all_goals omega

/-! ### Words with propagators -/

theorem ev_map_sub (σ : ℕ → Letter V) (f : List (Letter V) → R) (m : R)
    (w : List (Factor V)) :
    ev f m (w.map (Factor.sub σ)) = ev (fun b => f (b.map (Letter.sub σ))) m w := by
  induction w generalizing f with
  | nil => simp [ev_nil]
  | cons z w ih =>
    rcases z with z | v
    · simp only [List.map_cons, Factor.sub, ev_site, ih]
    · simp only [List.map_cons, Factor.sub, ev_prop, ih]
      rfl

theorem ev_sub (f g : List (Letter V) → R) (m : R) (w : List (Factor V)) :
    ev (fun b => f b - g b) m w = ev f m w - ev g m w := by
  have h := ev_add f (fun b => -1 * g b) m w
  rw [ev_mul] at h
  simpa [sub_eq_add_neg] using h

/-- Two words with different masses are multiplied out in any order. -/
theorem ev_comm_two (G : List (Letter V) → List (Letter V) → R) (M m : R) (l w : List (Factor V)) :
    ev (fun a => ev (G a) m w) M l = ev (fun b => ev (fun a => G a b) M l) m w := by
  induction l generalizing G with
  | nil => simp [ev_nil]
  | cons z l ih =>
    rcases z with z | v
    · simp only [ev_site, ih fun a => G (z :: a)]
    · simp only [ev_prop, ev_sub, ev_mul, ih G, ih fun a => G (.vec v :: a)]

/-- The words of `ev` have the letters of the word with propagators. -/
theorem ev_congr_has {f g : List (Letter V) → R} {m : R} {w : List (Factor V)} (hw : HasF P w)
    (h : ∀ l, (∀ q, count q l = countF q w) → Has P l → f l = g l) : ev f m w = ev g m w := by
  induction w generalizing f g with
  | nil => simpa [ev_nil] using h [] (fun _ => rfl) fun _ h => by simp at h
  | cons z w ih =>
    have hw' : HasF P w := ⟨fun v hv => hw.1 v (List.mem_cons_of_mem _ hv),
      fun v hv => hw.2 v (List.mem_cons_of_mem _ hv)⟩
    rcases z with z | v
    · rw [ev_site, ev_site]
      refine ih hw' fun l hl hP => h _ (fun q => ?_) fun v hv => ?_
      · rcases z with v | r
        · simpa [countF] using hl q
        · have := hl q
          simp only [count_idx, countF, List.countP_cons, decide_eq_true_eq] at this ⊢
          rw [this]
      · rcases List.mem_cons.1 hv with e | e
        · exact hw.1 v (by simp [e])
        · exact hP v e
    · rw [ev_prop, ev_prop]
      refine ih hw' fun l hl hP => ?_
      rw [h l (fun q => by simpa [countF] using hl q) hP, h (.vec v :: l)
        (fun q => by simpa [countF] using hl q) fun u hu => ?_]
      rcases List.mem_cons.1 hu with e | e
      · exact hw.2 u (by simp [Letter.vec.inj e])
      · exact hP u e

/-- **The product of two traces of words with propagators is a sum of traces of the second word**,
in which the common indices are replaced. -/
theorem twoWord_eq_sum (hS : Closed S d B P) {M : R} (hM : M ∈ S) (m : R) (l : List (Factor V))
    (hl : HasF P l) (h1 : ∀ q, countF q l ≤ 1) : ∃ K : List (R × (ℕ → Letter V)),
      (∀ t ∈ K, t.1 ∈ S ∧ (∀ q, countF q l = 0 → t.2 q = .idx q) ∧
        (∀ q v, t.2 q = .vec v → P v) ∧ ∀ w : List (Letter V),
          (∀ q, countF q l + count q w = 0 ∨ countF q l + count q w = 2) →
            Paired (w.map (Letter.sub t.2))) ∧
      ∀ w, twoWord d B M m l w =
        (K.map fun t => t.1 * wordTrace d B m (w.map (Factor.sub t.2))).sum := by
  -- the statement for any function of the first word that is a sum of traces
  suffices h : ∀ (N : ℕ → ℕ) (l : List (Factor V)), HasF P l →
      ∀ F : List (Letter V) → List (Letter V) → R,
      (∀ a, (∀ q, count q a = countF q l) → Has P a →
        ∃ K : List (R × (ℕ → Letter V)), (∀ t ∈ K, t.1 ∈ S ∧ (∀ q, N q = 0 → t.2 q = .idx q) ∧
          (∀ q v, t.2 q = .vec v → P v) ∧ ∀ w : List (Letter V),
            (∀ q, N q + count q w = 0 ∨ N q + count q w = 2) → Paired (w.map (Letter.sub t.2))) ∧
          ∀ w, F a w = (K.map fun t => t.1 * letterTrace d B (w.map (Letter.sub t.2))).sum) →
      ∃ K : List (R × (ℕ → Letter V)), (∀ t ∈ K, t.1 ∈ S ∧ (∀ q, N q = 0 → t.2 q = .idx q) ∧
          (∀ q v, t.2 q = .vec v → P v) ∧ ∀ w : List (Letter V),
            (∀ q, N q + count q w = 0 ∨ N q + count q w = 2) → Paired (w.map (Letter.sub t.2))) ∧
          ∀ w, ev (fun a => F a w) M l =
            (K.map fun t => t.1 * letterTrace d B (w.map (Letter.sub t.2))).sum by
    obtain ⟨K, hK, h2⟩ := h (countF · l) l hl (twoTrace d B) fun a ha hP => by
      obtain ⟨K, hK, h2⟩ := twoTrace_eq_sum hS a hP fun q => (ha q).trans_le (h1 q)
      exact ⟨K, fun t ht => ⟨(hK t ht).1, fun q hq => (hK t ht).2.fix q ((ha q).trans hq),
        (hK t ht).2.has, fun w hw => (hK t ht).2.paired w fun q => by rw [ha]; exact ⟨h1 q, hw q⟩⟩,
        h2⟩
    refine ⟨K, hK, fun w => ?_⟩
    have h3 : twoWord d B M m l w = ev (fun b => ev (fun a => twoTrace d B a b) M l) m w :=
      ev_comm_two _ M m l w
    rw [h3, show (fun b => ev (fun a => twoTrace d B a b) M l) = _ from funext h2]
    clear h2 h3 hK
    induction K with
    | nil => simp [ev_zero]
    | cons t K ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ev_add, ih, ev_mul, wordTrace_eq_ev, ev_map_sub]
  intro N l hl
  induction l with
  | nil =>
    intro F hF
    obtain ⟨K, hK, h⟩ := hF [] (fun _ => rfl) fun _ h => by simp at h
    exact ⟨K, hK, fun w => by rw [ev_nil, h]⟩
  | cons z l ih =>
    have hl' : HasF P l := ⟨fun v hv => hl.1 v (List.mem_cons_of_mem _ hv),
      fun v hv => hl.2 v (List.mem_cons_of_mem _ hv)⟩
    intro F hF
    rcases z with z | v
    · simp only [ev_site]
      refine ih hl' (fun a w => F (z :: a) w) fun a ha hP => hF _ (fun q => ?_) fun v hv => ?_
      · rcases z with v | r
        · simpa [countF] using ha q
        · have := ha q
          simp only [count_idx, countF, List.countP_cons, decide_eq_true_eq] at this ⊢
          rw [this]
      · rcases List.mem_cons.1 hv with e | e
        · exact hl.1 v (by simp [e])
        · exact hP v e
    · simp only [ev_prop]
      refine ih hl' (fun a w => M * F a w - F (.vec v :: a) w) fun a ha hP => ?_
      obtain ⟨K, hK, h⟩ := hF a (fun q => by simpa [countF] using ha q) hP
      obtain ⟨K', hK', h'⟩ := hF (.vec v :: a) (fun q => by simpa [countF] using ha q)
        fun u hu => by
        rcases List.mem_cons.1 hu with e | e
        · exact hl.2 u (by simp [Letter.vec.inj e])
        · exact hP u e
      refine ⟨(K.map fun t => (M * t.1, t.2)) ++ K'.map fun t => (-t.1, t.2), fun t ht => ?_,
        fun w => ?_⟩
      · rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        · exact ⟨S.mul_mem hM (hK _ ht').1, (hK _ ht').2⟩
        · exact ⟨S.neg_mem (hK' _ ht').1, (hK' _ ht').2⟩
      · rw [h, h', List.map_append, List.sum_append, List.map_map, List.map_map,
          ← List.sum_map_mul_left, sub_eq_add_neg, ← neg_one_mul, ← List.sum_map_mul_left]
        simp only [Function.comp_def, mul_assoc, neg_mul, one_mul]

end QED.DimReg.FormalTrace

end
