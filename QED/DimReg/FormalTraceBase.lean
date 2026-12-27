/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTrace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traces of slashed vectors: ring maps, linearity and a bound

A word is *paired* if each contracted index occurs twice or not at all.

* `map_letterTrace`: the trace commutes with maps of rings;
* `letterTrace_put_sum`: the trace is linear in the vector at one place;
* `norm_letterTrace_le`: the trace of a paired word is at most a constant times the product of the
  lengths of its vectors;
* `letterTrace_index`: if vectors `e i` resolve the scalar product, a contracted index is the sum
  over these vectors.

The sums over the places of a list are written with the recursive function `con`.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

variable {V R S : Type*} [CommRing R] [CommRing S]

/-! ### Alternating sums over the places of a list -/

/-- The alternating sum of `F z m` over the places of a list, where `z` is the entry at the place
and `m` the list of the other entries. -/
def con {α : Type*} (F : α → List α → R) : List α → R
  | [] => 0
  | z :: l => F z l - con (fun y m => F y (z :: m)) l

section Con

variable {α β : Type*}

theorem con_eq_sum (F : α → List α → R) (l : List α) :
    con F l = ∑ j : Fin l.length, (-1) ^ j.val * F l[j] (l.eraseIdx j) := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih =>
    rw [con, ih]
    change _ = ∑ j : Fin (l.length + 1), (-1) ^ j.val * F (z :: l)[j] ((z :: l).eraseIdx j)
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ => ?_)
    simp [pow_succ]

theorem con_congr {F G : α → List α → R} {l : List α}
    (h : ∀ z m, (z :: m).Perm l → F z m = G z m) : con F l = con G l := by
  induction l generalizing F G with
  | nil => rfl
  | cons z l ih =>
    rw [con, con, h z l (.refl _), ih fun y m hm => h y (z :: m)
      ((List.Perm.swap z y m).trans (hm.cons z))]

theorem con_map (F : β → List β → R) (f : α → β) (l : List α) :
    con F (l.map f) = con (fun z m => F (f z) (m.map f)) l := by
  induction l generalizing F with
  | nil => rfl
  | cons z l ih => rw [List.map_cons, con, con, ih]; rfl

theorem con_add (F G : α → List α → R) (l : List α) :
    con (fun z m => F z m + G z m) l = con F l + con G l := by
  induction l generalizing F G with
  | nil => simp [con]
  | cons z l ih => rw [con, con, con, ih]; ring

theorem con_mul (c : R) (F : α → List α → R) (l : List α) :
    con (fun z m => c * F z m) l = c * con F l := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih => rw [con, con, ih]; ring

theorem con_sum {ι : Type*} (s : Finset ι) (F : ι → α → List α → R) (l : List α) :
    con (fun z m => ∑ i ∈ s, F i z m) l = ∑ i ∈ s, con (F i) l := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih => simp only [con, ih, Finset.sum_sub_distrib]

theorem map_con (f : R →+* S) (F : α → List α → R) (l : List α) :
    f (con F l) = con (fun z m => f (F z m)) l := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih => rw [con, con, map_sub, ih]

theorem norm_con_le {F : α → List α → ℂ} {l : List α} {K : ℝ}
    (h : ∀ z m, (z :: m).Perm l → ‖F z m‖ ≤ K) : ‖con F l‖ ≤ l.length * K := by
  induction l generalizing F with
  | nil => simp [con]
  | cons z l ih =>
    have h1 := h z l (.refl _)
    have h2 := ih fun y m hm => h y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z))
    rw [con, List.length_cons]
    push_cast
    linarith [norm_sub_le (F z l) (con (fun y m => F y (z :: m)) l)]

end Con

/-- The recursion of the trace. -/
theorem letterTrace_cons (d : R) (B : V → V → R) (a : Letter V) (l : List (Letter V)) :
    letterTrace d B (a :: l) =
      -con (fun z m => pairing d B a z * letterTrace d B (joined a z m)) l := by
  rw [letterTrace, con_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

theorem letterTrace_nil (d : R) (B : V → V → R) : letterTrace d B [] = 4 := by rw [letterTrace]

/-- Induction for statements on words: the first letter is paired, the shorter words are known. -/
theorem word_induction {P : List (Letter V) → Prop} (h0 : P [])
    (h : ∀ a l, (∀ m : List (Letter V), m.length < l.length → P m) → P (a :: l)) (l) : P l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨a, l⟩
    · exact h0
    · exact h a l fun m hm => ih m.length (by simp at hn; omega) m rfl

theorem length_lt_of_perm {α : Type*} {z : α} {m l : List α} (h : (z :: m).Perm l) :
    m.length < l.length := by rw [← h.length_eq, List.length_cons]; omega

theorem pairing_vec_idx (d : R) (B : V → V → R) (v : V) (q : ℕ) :
    pairing d B (.vec v) (.idx q) = 1 := rfl

theorem pairing_idx_vec (d : R) (B : V → V → R) (v : V) (q : ℕ) :
    pairing d B (.idx q) (.vec v) = 1 := rfl

/-- **The trace commutes with maps of rings.** -/
theorem map_letterTrace (f : R →+* S) (d : R) (B : V → V → R) (l : List (Letter V)) :
    f (letterTrace d B l) = letterTrace (f d) (fun v w => f (B v w)) l := by
  induction l using word_induction with
  | h0 => simp only [letterTrace_nil, map_ofNat]
  | h a l ih =>
    rw [letterTrace_cons, letterTrace_cons, map_neg, map_con]
    refine congrArg _ (con_congr fun z m hm => ?_)
    rw [map_mul, ih _ (by rw [length_joined]; exact length_lt_of_perm hm)]
    congr 1
    rcases a with v | q <;> rcases z with w | r <;> simp only [pairing, map_one]
    split_ifs <;> simp

/-! ### Paired words -/

/-- The number of times that the index `q` occurs. -/
def count (q : ℕ) (l : List (Letter V)) : ℕ :=
  l.countP fun | .vec _ => false | .idx r => decide (r = q)

/-- Each index occurs twice or not at all. -/
def Paired (l : List (Letter V)) : Prop := ∀ q, count q l = 0 ∨ count q l = 2

@[simp] theorem count_nil (q : ℕ) : count q ([] : List (Letter V)) = 0 := rfl

@[simp] theorem count_vec (q : ℕ) (v : V) (l : List (Letter V)) :
    count q (.vec v :: l) = count q l := by simp [count]

@[simp] theorem count_idx (q r : ℕ) (l : List (Letter V)) :
    count q (.idx r :: l) = count q l + if r = q then 1 else 0 := by
  simp [count, List.countP_cons]

theorem count_le_cons (q : ℕ) (a : Letter V) (l : List (Letter V)) :
    count q l ≤ count q (a :: l) := by
  rcases a with v | r <;> simp

theorem count_append (q : ℕ) (l m : List (Letter V)) :
    count q (l ++ m) = count q l + count q m := List.countP_append

theorem count_perm {l m : List (Letter V)} (h : l.Perm m) (q : ℕ) : count q l = count q m :=
  h.countP_eq _

theorem Paired.perm {l m : List (Letter V)} (h : Paired l) (e : l.Perm m) : Paired m :=
  fun q => count_perm e q ▸ h q

theorem count_put_vec (q r : ℕ) (v : V) (l : List (Letter V)) :
    count r (l.map (Letter.put q (.vec v))) = if q = r then 0 else count r l := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rcases z with w | s
    · simpa [Letter.put] using ih
    · rw [List.map_cons, Letter.put]
      by_cases h1 : s = q <;> by_cases h2 : q = r <;> by_cases h3 : s = r <;>
        simp_all

theorem count_put_idx (q r s : ℕ) (l : List (Letter V)) :
    count r (l.map (Letter.put q (.idx s))) =
      (if q = r then 0 else count r l) + if s = r then count q l else 0 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rcases z with w | t
    · simpa [Letter.put] using ih
    · rw [List.map_cons, Letter.put]
      by_cases h1 : t = q <;> by_cases h2 : q = r <;> by_cases h3 : s = r <;>
        by_cases h4 : t = r <;> simp_all <;> omega

theorem Paired.count_one {q : ℕ} {l : List (Letter V)} (h : Paired (.idx q :: l)) :
    count q l = 1 := by
  have := h q
  rw [count_idx, ite_eq_left rfl] at this
  omega

/-- A pair of equal indices is removed. -/
theorem Paired.of_pair {q : ℕ} {l : List (Letter V)} (h : Paired (.idx q :: .idx q :: l)) :
    count q l = 0 ∧ Paired l := by
  have h0 : count q l = 0 := by
    have := h.count_one
    rw [count_idx, ite_eq_left rfl] at this
    omega
  refine ⟨h0, fun r => ?_⟩
  have := h r
  rw [count_idx, count_idx] at this
  split_ifs at this with e
  · exact .inl (e ▸ h0)
  · simpa using this

theorem paired_vec {v : V} {l : List (Letter V)} : Paired (.vec v :: l) ↔ Paired l := by
  simp [Paired]

theorem Paired.put {q : ℕ} {l : List (Letter V)} (h : Paired l) (v : V) :
    Paired (l.map (Letter.put q (.vec v))) := fun r => by
  rw [count_put_vec]
  split_ifs
  · exact .inl rfl
  · exact h r

theorem Paired.put_mark {q : ℕ} {l : List (Letter V)} (h : Paired (.idx q :: l)) (v : V) :
    Paired (l.map (Letter.put q (.vec v))) := fun r => by
  have := h r
  rw [count_put_vec]
  rw [count_idx] at this
  split_ifs at this ⊢
  · exact .inl rfl
  · simpa using this

theorem Paired.put_idx {q s : ℕ} {l : List (Letter V)} (h : Paired (.idx q :: .idx s :: l))
    (e : q ≠ s) : Paired (l.map (Letter.put q (.idx s))) := fun r => by
  have h1 := h r
  have h2 := h.count_one
  simp only [count_idx, count_put_idx] at h1 h2 ⊢
  rw [ite_eq_right (Ne.symm e)] at h2
  by_cases h3 : q = r
  · subst h3
    simp [Ne.symm e]
  · by_cases h4 : s = r <;> simp_all

theorem put_eq_self {q : ℕ} {z : Letter V} {l : List (Letter V)} (h : count q l = 0) :
    l.map (Letter.put q z) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with v | r
    · rw [List.map_cons, ih (by simpa using h)]; rfl
    · rw [count_idx] at h
      have h1 : r ≠ q := fun e => by simp [e] at h
      rw [List.map_cons, ih (by omega), Letter.put, ite_eq_right h1]

theorem Paired.joined {a z : Letter V} {m : List (Letter V)} (h : Paired (a :: z :: m)) :
    Paired (joined a z m) := by
  rcases a with v | q <;> rcases z with w | s
  · exact paired_vec.1 (paired_vec.1 h)
  · exact (paired_vec.1 h).put_mark v
  · exact (paired_vec.1 (h.perm (List.Perm.swap _ _ _))).put_mark w
  · by_cases e : q = s
    · subst e
      rw [FormalTrace.joined, put_eq_self h.of_pair.1]
      exact h.of_pair.2
    · exact h.put_idx e

/-- The paired letters `a`, `z` do not contain the index `q`, which stays marked. -/
theorem Paired.joined_mark {q : ℕ} {a z : Letter V} {m : List (Letter V)}
    (h : Paired (.idx q :: a :: z :: m)) (ha : a ≠ .idx q) (hz : z ≠ .idx q) :
    Paired (.idx q :: FormalTrace.joined a z m) := by
  have h1 : Paired (a :: z :: .idx q :: m) := h.perm
    ((List.Perm.swap a (.idx q) _).trans ((List.Perm.swap z (.idx q) m).cons a))
  have h2 := h1.joined
  rcases a with v | r <;> rcases z with w | s
  · exact h2
  all_goals
    simp only [ne_eq, Letter.idx.injEq] at ha hz
    simpa [FormalTrace.joined, Letter.put, Ne.symm ha, Ne.symm hz, eq_comm] using h2

theorem put_self (q : ℕ) (l : List (Letter V)) : l.map (Letter.put q (.idx q)) = l := by
  refine (List.map_congr_left fun z _ => ?_).trans l.map_id
  rcases z with v | r
  · rfl
  · by_cases h : r = q <;> simp [Letter.put, h]

/-- The letters `a`, `z` are paired and a vector is put at the place of another index. -/
theorem joined_put {q : ℕ} {a z : Letter V} (v : V) (m : List (Letter V)) (ha : a ≠ .idx q)
    (hz : z ≠ .idx q) : joined a z (m.map (Letter.put q (.vec v))) =
      (joined a z m).map (Letter.put q (.vec v)) := by
  rcases a with u | r <;> rcases z with w | s <;>
    simp only [joined, List.map_map, ne_eq, Letter.idx.injEq] at ha hz ⊢ <;>
    refine List.map_congr_left fun x _ => ?_ <;> rcases x with x | t <;>
    simp only [Function.comp_apply, Letter.put] <;> split_ifs <;> simp_all

theorem put_of_ne {q : ℕ} {z : Letter V} (y : Letter V) (hz : z ≠ .idx q) :
    Letter.put q y z = z := by
  rcases z with v | r
  · rfl
  · exact ite_eq_right fun e => hz (congrArg _ e)

theorem put_put (q r : ℕ) (z : Letter V) (l : List (Letter V)) (h : count r l = 0) :
    (l.map (Letter.put q (.idx r))).map (Letter.put r z) = l.map (Letter.put q z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with v | s
    · rw [List.map_cons, List.map_cons, List.map_cons, ih (by simpa using h)]; rfl
    · rw [count_idx] at h
      have h1 : s ≠ r := fun e => by simp [e] at h
      rw [List.map_cons, List.map_cons, List.map_cons, ih (by omega)]
      congr 1
      by_cases h2 : s = q <;> simp [Letter.put, h1, h2]

theorem put_idx_put (q r : ℕ) (v : V) (l : List (Letter V)) :
    (l.map (Letter.put q (.idx r))).map (Letter.put r (.vec v)) =
      (l.map (Letter.put q (.vec v))).map (Letter.put r (.vec v)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | t
  · rfl
  · by_cases h : t = q
    · rw [Function.comp_apply, Function.comp_apply, Letter.put, ite_eq_left h, Letter.put,
        ite_eq_left rfl, Letter.put, ite_eq_left h, Letter.put]
    · simp only [Function.comp_apply, Letter.put, ite_eq_right h]

theorem put_comm (q r : ℕ) (v : V) (l : List (Letter V)) :
    (l.map (Letter.put q (.vec v))).map (Letter.put r (.vec v)) =
      (l.map (Letter.put r (.vec v))).map (Letter.put q (.vec v)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rcases x with x | t
  · rfl
  · simp only [Function.comp_apply, Letter.put]
    split_ifs <;> simp only <;> split_ifs <;> rfl

theorem count_joined {q : ℕ} {a z : Letter V} (m : List (Letter V)) (ha : a ≠ .idx q)
    (hz : z ≠ .idx q) : count q (joined a z m) = count q (a :: z :: m) := by
  rcases a with v | r <;> rcases z with w | s <;> simp only [ne_eq, Letter.idx.injEq] at ha hz <;>
    simp only [joined, count_vec, count_idx, count_put_vec, count_put_idx, ite_eq_right ha,
      ite_eq_right hz, add_zero]

/-! ### Linearity -/

/-- **The trace is linear in the vector at one place**, which is marked here by the index `q`. -/
theorem letterTrace_put_sum {ι : Type*} (s : Finset ι) (d : R) {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) {v : V} {x : ι → R} {e : ι → V}
    (h : ∀ w, B v w = ∑ i ∈ s, x i * B (e i) w) (l : List (Letter V)) (q : ℕ)
    (hl : Paired (.idx q :: l)) : letterTrace d B (l.map (Letter.put q (.vec v))) =
      ∑ i ∈ s, x i * letterTrace d B (l.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing q with
  | h0 => have := hl q; simp at this
  | h a l ih =>
    have key (F : V → Letter V → List (Letter V) → R)
        (hF : ∀ z m, (z :: m).Perm l → F v z m = ∑ i ∈ s, x i * F (e i) z m) :
        -con (F v) l = ∑ i ∈ s, x i * -con (F (e i)) l := by
      rw [con_congr hF, con_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [con_mul, mul_neg]
    by_cases ha : a = .idx q
    · subst ha
      have h0 : count q l = 0 := hl.of_pair.1
      simp only [List.map_cons, Letter.put, ite_true, put_eq_self h0, letterTrace_cons]
      refine key (fun v z m => pairing d B (.vec v) z * letterTrace d B (joined (.vec v) z m))
        fun z m hm => ?_
      rcases z with w | r
      · simp only [pairing, joined, h w, Finset.sum_mul, mul_assoc]
      · simp only [pairing, joined, one_mul]
        exact ih m (length_lt_of_perm hm) r (hl.of_pair.2.perm hm.symm)
    · simp only [List.map_cons, put_of_ne _ ha, letterTrace_cons, con_map]
      refine key (fun v z m => pairing d B a (Letter.put q (.vec v) z) * letterTrace d B
        (joined a (Letter.put q (.vec v) z) (m.map (Letter.put q (.vec v))))) fun z m hm => ?_
      have hp : Paired (.idx q :: a :: z :: m) := hl.perm ((hm.symm.cons a).cons _)
      by_cases hz : z = .idx q
      · subst hz
        have hp' := hp.perm ((List.Perm.swap (.idx q) a m).cons _)
        have h0 : count q m = 0 := Nat.eq_zero_of_le_zero ((count_le_cons q a m).trans
          hp'.of_pair.1.le)
        simp only [Letter.put, ite_true, put_eq_self h0]
        rcases a with u | r
        · simp only [pairing, joined, hB u, h, Finset.sum_mul, mul_assoc]
        · simp only [pairing, joined, one_mul]
          exact ih m (length_lt_of_perm hm) r hp'.of_pair.2
      · simp only [put_of_ne _ hz, joined_put _ _ ha hz]
        rw [ih _ (by rw [length_joined]; exact length_lt_of_perm hm) q (hp.joined_mark ha hz),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The bound -/

/-- The product of the lengths of the vectors. -/
def weight (r : V → ℝ) (l : List (Letter V)) : ℝ :=
  (l.map fun | .vec v => r v | .idx _ => 1).prod

theorem weight_put {r : V → ℝ} {q : ℕ} (v : V) (l : List (Letter V)) :
    weight r (l.map (Letter.put q (.vec v))) = r v ^ count q l * weight r l := by
  induction l with
  | nil => simp [weight]
  | cons z l ih =>
    unfold weight at ih ⊢
    rcases z with w | s
    · simp only [List.map_cons, Letter.put, List.prod_cons, count_vec, ih]; ring
    · simp only [List.map_cons, Letter.put, List.prod_cons, count_idx, ih]
      split_ifs <;> simp [pow_succ]; ring

theorem weight_put_idx {r : V → ℝ} (q s : ℕ) (l : List (Letter V)) :
    weight r (l.map (Letter.put q (.idx s))) = weight r l := by
  unfold weight
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun z _ => ?_)
  rcases z with v | t
  · rfl
  · by_cases h : t = q <;> simp [Letter.put, h]

theorem weight_nonneg {r : V → ℝ} (hr : ∀ v, 0 ≤ r v) (l : List (Letter V)) : 0 ≤ weight r l := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rcases z with v | q
  · exact hr v
  · exact zero_le_one

/-- **The trace of a paired word is at most a constant times the product of the lengths** of its
vectors. The constant depends on the length of the word and on a bound of the dimension. -/
theorem norm_letterTrace_le (n : ℕ) (D : ℝ) : ∃ C, ∀ (d : ℂ) (B : V → V → ℂ) (r : V → ℝ),
    ‖d‖ ≤ D → (∀ v w, ‖B v w‖ ≤ r v * r w) → (∀ v, 0 ≤ r v) → ∀ l : List (Letter V),
      l.length ≤ n → Paired l → ‖letterTrace d B l‖ ≤
        C * (l.map fun | .vec v => r v | .idx _ => 1).prod := by
  suffices h : ∃ C, 0 ≤ C ∧ ∀ (d : ℂ) (B : V → V → ℂ) (r : V → ℝ),
      ‖d‖ ≤ D → (∀ v w, ‖B v w‖ ≤ r v * r w) → (∀ v, 0 ≤ r v) → ∀ l : List (Letter V),
        l.length ≤ n → Paired l → ‖letterTrace d B l‖ ≤ C * weight r l from
    h.imp fun C hC => hC.2
  induction n with
  | zero =>
    refine ⟨4, by norm_num, fun d B r _ _ _ l hl _ => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp [letterTrace_nil, weight]
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨4 + n * (max 1 D * C), by positivity, fun d B r hd hB hr l hl hp => ?_⟩
    rcases l with _ | ⟨a, l⟩
    · have : 0 ≤ n * (max 1 D * C) := by positivity
      simp [letterTrace_nil, weight, this]
    have hw := weight_nonneg hr (a :: l)
    have hln : (l.length : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hl
    rw [letterTrace_cons, norm_neg]
    refine (norm_con_le (K := max 1 D * C * weight r (a :: l)) fun z m hm => ?_).trans ?_
    · have hq : Paired (a :: z :: m) := hp.perm (hm.symm.cons a)
      have h1 := h d B r hd hB hr (joined a z m)
        (by have := length_lt_of_perm hm; rw [length_joined]; simp at hl; omega) hq.joined
      have hw' : weight r (a :: l) = weight r (a :: z :: m) :=
        ((hm.symm.cons a).map _).prod_eq
      have h3 : ‖pairing d B a z‖ * weight r (joined a z m) ≤ max 1 D * weight r (a :: z :: m) := by
        have w0 := weight_nonneg hr m
        have m1 : 1 ≤ max 1 D := le_max_left _ _
        have m2 : D ≤ max 1 D := le_max_right _ _
        rcases a with v | q <;> rcases z with w | s
        · have e : weight r (.vec v :: .vec w :: m) = r v * r w * weight r m := by
            simp [weight, mul_assoc]
          have := mul_nonneg (hr v) (hr w)
          rw [e]
          calc _ ≤ r v * r w * weight r m := mul_le_mul_of_nonneg_right (hB v w) w0
            _ ≤ _ := le_mul_of_one_le_left (by positivity) m1
        · have e : weight r (.vec v :: .idx s :: m) = r v * weight r m := by simp [weight]
          have c : count s m = 1 := (paired_vec.1 hq).count_one
          rw [e, joined, weight_put, c, pow_one, pairing_vec_idx, norm_one, one_mul]
          exact le_mul_of_one_le_left (mul_nonneg (hr v) w0) m1
        · have e : weight r (.idx q :: .vec w :: m) = r w * weight r m := by simp [weight]
          have c : count q m = 1 := (paired_vec.1 (hq.perm (List.Perm.swap _ _ _))).count_one
          rw [e, joined, weight_put, c, pow_one, pairing_idx_vec, norm_one, one_mul]
          exact le_mul_of_one_le_left (mul_nonneg (hr w) w0) m1
        · have e : weight r (.idx q :: .idx s :: m) = weight r m := by simp [weight]
          rw [e, joined, weight_put_idx, pairing]
          refine mul_le_mul_of_nonneg_right ?_ w0
          split_ifs
          · exact hd.trans m2
          · simp
      rw [norm_mul, hw']
      calc _ ≤ ‖pairing d B a z‖ * (C * weight r (joined a z m)) := by gcongr
        _ = C * (‖pairing d B a z‖ * weight r (joined a z m)) := by ring
        _ ≤ C * (max 1 D * weight r (a :: z :: m)) := by gcongr
        _ = _ := by ring
    · have h2 : 0 ≤ max 1 D * C * weight r (a :: l) := by positivity
      calc _ ≤ n * (max 1 D * C * weight r (a :: l)) := by gcongr
        _ ≤ _ := by nlinarith

/-! ### A contracted index as a sum over vectors -/

/-- **A contracted index is the sum over the vectors `e i`**, if they resolve the scalar product
and the sum of their squares is the dimension. -/
theorem letterTrace_index {ι : Type*} [Fintype ι] {d : R} {B : V → V → R}
    (hB : ∀ v w, B v w = B w v) {e : ι → V} (he : ∀ v w, B v w = ∑ i, B v (e i) * B (e i) w)
    (hd : ∑ i, B (e i) (e i) = d) (l : List (Letter V)) (hl : Paired l) (q : ℕ)
    (hq : count q l = 2) :
    letterTrace d B l = ∑ i, letterTrace d B (l.map (Letter.put q (.vec (e i)))) := by
  induction l using word_induction generalizing q with
  | h0 => simp at hq
  | h a l ih =>
    simp only [List.map_cons, letterTrace_cons, con_map]
    rw [Finset.sum_neg_distrib, ← con_sum]
    refine congrArg _ (con_congr fun z m hm => ?_)
    have hp : Paired (a :: z :: m) := hl.perm (hm.symm.cons a)
    have hq' : count q (a :: z :: m) = 2 := by rw [← hq, count_perm (hm.cons a)]
    have hlen := length_lt_of_perm hm
    by_cases ha : a = .idx q
    · subst ha
      by_cases hz : z = .idx q
      · subst hz
        simp only [Letter.put, ite_true, pairing, joined, put_eq_self hp.of_pair.1,
          ← Finset.sum_mul, hd]
      · rcases z with w | r
        · have h1 : Paired (.idx q :: m) := paired_vec.1 (hp.perm (List.Perm.swap _ _ _))
          simp only [Letter.put, ite_true, pairing, joined, one_mul]
          rw [letterTrace_put_sum Finset.univ d hB (x := fun i => B w (e i)) (he w) m q h1]
          exact Finset.sum_congr rfl fun i _ => by rw [hB]
        · have hr : q ≠ r := fun h => hz (h ▸ rfl)
          have h1 := hp.put_idx hr
          have h2 : count r (m.map (Letter.put q (.idx r))) = 2 := by
            have h3 := hp.count_one
            have h4 := (hp.perm (List.Perm.swap _ _ _)).count_one
            rw [count_idx, ite_eq_right (Ne.symm hr)] at h3
            rw [count_idx, ite_eq_right hr] at h4
            rw [count_put_idx, ite_eq_right hr, ite_eq_left rfl]
            omega
          simp only [Letter.put, ite_true, pairing, joined, ite_eq_right hr,
            ite_eq_right (Ne.symm hr), one_mul]
          rw [ih _ (by rw [List.length_map]; exact hlen) h1 r h2]
          refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
          exact put_idx_put _ _ _ _
    · by_cases hz : z = .idx q
      · subst hz
        have hp' := hp.perm (List.Perm.swap _ _ _)
        rcases a with v | r
        · have h1 : Paired (.idx q :: m) := paired_vec.1 hp
          simp only [Letter.put, ite_true, pairing, joined, one_mul]
          exact letterTrace_put_sum Finset.univ d hB (x := fun i => B v (e i)) (he v) m q h1
        · have hr : r ≠ q := fun h => ha (h ▸ rfl)
          have h1 := hp.put_idx hr
          have h2 : count q (m.map (Letter.put r (.idx q))) = 2 := by
            have h3 := hp.count_one
            have h4 := hp'.count_one
            rw [count_idx, ite_eq_right (Ne.symm hr)] at h3
            rw [count_idx, ite_eq_right hr] at h4
            rw [count_put_idx, ite_eq_right hr, ite_eq_left rfl]
            omega
          simp only [Letter.put, ite_true, pairing, joined, ite_eq_right hr, one_mul]
          rw [ih _ (by rw [List.length_map]; exact hlen) h1 q h2]
          refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
          rw [put_idx_put, put_comm]
      · have h2 : count q (joined a z m) = 2 := (count_joined m ha hz).trans hq'
        simp only [put_of_ne _ ha, put_of_ne _ hz, joined_put _ _ ha hz]
        rw [ih _ (by rw [length_joined]; exact hlen) hp.joined q h2, Finset.mul_sum]

end QED.DimReg.FormalTrace

end
