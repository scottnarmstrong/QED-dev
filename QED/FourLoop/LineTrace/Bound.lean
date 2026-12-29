/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Label
public import QED.DimReg.FormalTraceRing
public import QED.FourLoop.SetFour.TraceKernel

/-!
# Bounds for the traces of words

The trace of a word of lines and summed indices is a polynomial. Its degree in the dimension is at
most half the number of the indices, its degree in the labels is at most half the number of the
lines, and the sum of the absolute values of its coefficients has a simple bound.

* `fact2`: the number of the ways to form pairs;
* `bd_letterTrace`, `bd_wordTrace`: the bounds for the trace of a word;
* `Term.bound`, `bd_term`: the bounds for a word with its coefficient;
* `bd_result`: **the exponents and the coefficients of the result of a program**.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace

namespace QED.FourLoop.LineTrace

/-! ### Words of letters -/

/-- The number of the ways to form pairs of `n` letters. -/
def fact2 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * fact2 n

section Letters

variable {V : Type*}

/-- The number of the vectors in a word. -/
def nvec (l : List (Letter V)) : ℕ := (vecs l).length

/-- A new vector letter raises the number of vectors by one. -/
@[simp] theorem nvec_vec (v : V) (l : List (Letter V)) : nvec (.vec v :: l) = nvec l + 1 := rfl

/-- A new index letter does not change the number of vectors. -/
@[simp] theorem nvec_idx (q : ℕ) (l : List (Letter V)) : nvec (.idx q :: l) = nvec l := rfl

/-- A word has at most as many vectors as letters. -/
theorem nvec_le (l : List (Letter V)) : nvec l ≤ l.length := List.length_filterMap_le ..

/-- Putting a vector in the place of the index `q` adds the number of occurrences of `q` to the
number of vectors. -/
theorem nvec_put_vec (q : ℕ) (v : V) (l : List (Letter V)) :
    nvec (l.map (Letter.put q (.vec v))) = nvec l + count q l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with w | r
    · rw [List.map_cons, Letter.put, nvec_vec, nvec_vec, ih, count_vec]
      omega
    · rw [List.map_cons, Letter.put, count_idx]
      split_ifs
      · rw [nvec_vec, nvec_idx, ih]
        omega
      · rw [nvec_idx, nvec_idx, ih, add_zero]

/-- Giving the index `q` the name `r` does not change the number of vectors. -/
theorem nvec_put_idx (q r : ℕ) (l : List (Letter V)) :
    nvec (l.map (Letter.put q (.idx r))) = nvec l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with w | s
    · rw [List.map_cons, Letter.put, nvec_vec, nvec_vec, ih]
    · rw [List.map_cons, Letter.put]
      split_ifs <;> rw [nvec_idx, nvec_idx, ih]

/-- Words that are permutations of each other have the same number of vectors. -/
theorem nvec_perm {l m : List (Letter V)} (h : l.Perm m) : nvec l = nvec m :=
  (h.filterMap _).length_eq

/-- The bound for the trace of a word with `n` letters, `v` of them vectors. -/
def letterBound (μ n v : ℕ) : ℕ := 4 * (fact2 n * μ ^ (v / 2))

/-- One pair of letters: the degrees and the size of the product. -/
theorem bd_pair {Z μ : ℕ} {d : Lab} {B : V → V → Lab} (hd : Bd Z 1 0 1 d)
    {a z : Letter V} {m : List (Letter V)}
    (hB : ∀ v w, .vec v ∈ a :: z :: m → .vec w ∈ a :: z :: m → Bd Z 0 1 μ (B v w))
    (hp : Paired (a :: z :: m)) {x : Lab} {k : ℕ}
    (hx : Bd Z (((joined a z m).length - nvec (joined a z m)) / 2) (nvec (joined a z m) / 2)
      (4 * (k * μ ^ (nvec (joined a z m) / 2))) x) :
    Bd Z ((m.length + 2 - nvec (a :: z :: m)) / 2) (nvec (a :: z :: m) / 2)
      (4 * (k * μ ^ (nvec (a :: z :: m) / 2))) (pairing d B a z * x) := by
  have hl := length_joined a z m
  have h0 := nvec_le m
  rcases a with v | q <;> rcases z with w | r
  · rw [joined] at hx
    rw [nvec_vec, nvec_vec]
    refine ((hB v w (by simp) (by simp)).mul hx).mono (by omega) (by omega) ?_
    rw [show (nvec m + 1 + 1) / 2 = nvec m / 2 + 1 by omega, pow_succ]
    exact (by ring : μ * (4 * (k * μ ^ (nvec m / 2))) = 4 * (k * (μ ^ (nvec m / 2) * μ))).le
  · have h1 : count r m = 1 := (paired_vec.mp hp).count_one
    have h2 : nvec (joined (.vec v) (.idx r) m) = nvec m + 1 := by
      rw [joined, nvec_put_vec, h1]
    rw [h2, hl] at hx
    rw [nvec_vec, nvec_idx, pairing_vec_idx, one_mul]
    exact hx.mono (by omega) le_rfl le_rfl
  · have h1 : count q m = 1 := by
      have := hp.count_one
      rwa [count_vec] at this
    have h2 : nvec (joined (.idx q) (.vec w) m) = nvec m + 1 := by
      rw [joined, nvec_put_vec, h1]
    rw [h2, hl] at hx
    rw [nvec_idx, nvec_vec, pairing_idx_vec, one_mul]
    exact hx.mono (by omega) le_rfl le_rfl
  · have h2 : nvec (joined (.idx q) (.idx r) m) = nvec m := by rw [joined, nvec_put_idx]
    rw [h2, hl] at hx
    rw [nvec_idx, nvec_idx, pairing]
    split_ifs
    · exact (hd.mul hx).mono (by omega) (by omega) (by omega)
    · rw [one_mul]
      exact hx.mono (by omega) le_rfl le_rfl

/-- **The bound for the trace of a word of letters.** -/
theorem bd_letterTrace {Z μ : ℕ} {d : Lab} {B : V → V → Lab} (hd : Bd Z 1 0 1 d)
    (l : List (Letter V)) (hB : ∀ v w, .vec v ∈ l → .vec w ∈ l → Bd Z 0 1 μ (B v w))
    (hp : Paired l) : Bd Z ((l.length - nvec l) / 2) (nvec l / 2) (letterBound μ l.length (nvec l))
      (letterTrace d B l) := by
  induction l using word_induction with
  | h0 =>
    rw [letterTrace_nil]
    exact (bd_intCast Z 0 0 4).mono (Nat.zero_le _) (Nat.zero_le _)
      (by simp [letterBound, fact2, nvec, vecs])
  | h a l ih =>
    rcases Nat.eq_zero_or_pos l.length with h | h
    · obtain rfl := List.length_eq_zero_iff.mp h
      rw [letterTrace]
      exact bd_zero ..
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    have key (j : Fin l.length) : Bd Z (((a :: l).length - nvec (a :: l)) / 2)
        (nvec (a :: l) / 2) (4 * (fact2 n * μ ^ (nvec (a :: l) / 2)))
        ((-1) ^ (j.val + 1) * pairing d B a l[j] *
          letterTrace d B (joined a l[j] (l.eraseIdx j))) := by
      have h1 : (a :: l).Perm (a :: l[j] :: l.eraseIdx j) :=
        ((List.getElem_cons_eraseIdx_perm j.2).symm).cons a
      have h2 : (l.eraseIdx j).length = n := by rw [List.length_eraseIdx_of_lt j.2]; omega
      have h3 (v : V) (hv : .vec v ∈ a :: l[j] :: l.eraseIdx j) : Letter.vec v ∈ a :: l :=
        h1.mem_iff.mpr hv
      have h4 := ih (joined a l[j] (l.eraseIdx j)) (by rw [length_joined]; omega)
        (fun v w hv hw => hB v w (h3 v (mem_joined hv)) (h3 w (mem_joined hw)))
        (hp.perm h1).joined
      rw [letterBound, length_joined, h2] at h4
      have h5 := bd_pair (k := fact2 n) hd
        (fun v w hv hw => hB v w (h3 v hv) (h3 w hw)) (hp.perm h1)
        (by rw [length_joined, h2]; exact h4)
      rw [← nvec_perm h1, h2] at h5
      have h6 : (a :: l).length = n + 2 := by rw [List.length_cons, hn]
      rw [h6, mul_assoc]
      rcases neg_one_pow_eq_or Lab (j.val + 1) with e | e
      · rwa [e, one_mul]
      · rw [e, neg_one_mul]
        exact h5.neg
    rw [letterTrace]
    refine (bd_sum univ fun j _ => key j).mono le_rfl le_rfl ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, letterBound, List.length_cons, hn,
      fact2]
    exact (by ring : (n + 1) * (4 * (fact2 n * μ ^ (nvec (a :: l) / 2))) =
      4 * ((n + 1) * fact2 n * μ ^ (nvec (a :: l) / 2))).le

end Letters

/-! ### Words with lines -/

/-- The sum of the bounds over the choices of the vectors in `p` lines. -/
def lineBound (μ c : ℕ) : ℕ → ℕ → ℕ
  | 0, v => letterBound μ (c + v) v
  | p + 1, v => lineBound μ c p v + lineBound μ c p (v + 1)

/-- The vectors of the lines of a word. -/
def linesOf (w : List Item) : List (List (ℕ × ℤ)) := w.filterMap fun
  | .line v => some v
  | .idx _ => none

/-- A line adds no index to a word. -/
theorem indices_line (v : List (ℕ × ℤ)) (w : List Item) : indices (.line v :: w) = indices w := rfl

/-- An index letter adds its index to the indices of the word. -/
theorem indices_idx (q : ℕ) (w : List Item) : indices (.idx q :: w) = q :: indices w := rfl

/-- What is known about the words of letters in the expansion of a word. -/
structure Choice (w : List Item) (l : List (Letter (List (ℕ × ℤ)))) : Prop where
  mem : ∀ v, .vec v ∈ l → v ∈ linesOf w
  count : ∀ q, count q l = (indices w).count q
  le : nvec l ≤ (linesOf w).length
  length : l.length = (indices w).length + nvec l

/-- A sum over a list in which each entry is doubled, without and with the vector `u` in front,
splits into the two sums. -/
theorem sum_flat {V : Type*} (e : List (Lab × List (Letter V)))
    (f : List (Letter V) → Lab) (u : V) :
    ((e.flatMap fun t => [(1 * t.1, t.2), (-t.1, .vec u :: t.2)]).map fun t => t.1 * f t.2).sum =
      (e.map fun t => t.1 * f t.2).sum + -(e.map fun t => t.1 * f (.vec u :: t.2)).sum := by
  induction e with
  | nil => simp
  | cons t e ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    ring

/-- A sum over the expansion of a word. -/
theorem bd_expand {Z a n μ c : ℕ} (w : List Item) (f : List (Letter (List (ℕ × ℤ))) → Lab)
    (v : ℕ) (hf : ∀ l, Choice w l →
      Bd Z a n (letterBound μ (c + (nvec l + v)) (nvec l + v)) (f l)) :
    Bd Z a n (lineBound μ c (linesOf w).length v)
      ((expand 1 (w.map Item.factor)).map fun t => t.1 * f t.2).sum := by
  induction w generalizing f v with
  | nil =>
    have h := hf [] ⟨fun _ h => absurd h List.not_mem_nil, fun _ => rfl, le_rfl, rfl⟩
    simp only [List.map_nil, expand, List.map_cons, List.sum_cons, List.sum_nil, one_mul, add_zero]
    rwa [show nvec ([] : List (Letter (List (ℕ × ℤ)))) = 0 from rfl, zero_add] at h
  | cons z w ih =>
    cases z with
    | idx q =>
      have h := ih (fun l => f (.idx q :: l)) v fun l hl => hf (.idx q :: l)
        ⟨fun v hv => hl.mem v (by simpa using hv), fun r => by
          rw [count_idx, hl.count, indices_idx, List.count_cons]
          simp only [beq_iff_eq], hl.le, by
          rw [List.length_cons, hl.length, indices_idx, List.length_cons, nvec_idx]
          omega⟩
      rw [List.map_cons, Item.factor, expand, List.map_map]
      exact h
    | line u =>
      have h1 := ih f v fun l hl => hf l ⟨fun v hv => List.mem_cons_of_mem _ (hl.mem v hv),
        hl.count, hl.le.trans (Nat.le_succ _), hl.length⟩
      have h2 := ih (fun l => f (.vec u :: l)) (v + 1) fun l hl => by
        have h := hf (.vec u :: l) ⟨fun v hv => ?_, fun q => ?_, ?_, ?_⟩
        · rwa [nvec_vec, add_assoc, add_comm 1 v] at h
        · rcases List.mem_cons.mp hv with e | hv
          · obtain rfl := Letter.vec.inj e
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hl.mem v hv)
        · rw [count_vec, hl.count, indices_line]
        · exact Nat.succ_le_succ hl.le
        · rw [List.length_cons, hl.length, indices_line, nvec_vec, add_assoc]
      have h3 := h1.add h2.neg
      rw [show (linesOf (.line u :: w)).length = (linesOf w).length + 1 from rfl, lineBound]
      rw [List.map_cons, Item.factor, expand, sum_flat]
      exact h3

/-- **The bound for the trace of a word** with `p` lines and `c` letters that are indices. -/
theorem bd_wordTrace {Z μ : ℕ} {d : Lab} {B : List (ℕ × ℤ) → List (ℕ × ℤ) → Lab}
    (hd : Bd Z 1 0 1 d) (w : List Item) (hB : ∀ v ∈ linesOf w, ∀ u ∈ linesOf w, Bd Z 0 1 μ (B v u))
    {Q : List ℕ} (hQ : closed Q w = true) :
    Bd Z ((indices w).length / 2) ((linesOf w).length / 2)
      (lineBound μ (indices w).length (linesOf w).length 0)
      (wordTrace d B 1 (w.map Item.factor)) := by
  refine bd_expand w (letterTrace d B) 0 fun l hl => ?_
  have hp : Paired l := fun q => by
    obtain ⟨-, h1, h2⟩ := of_decide_eq_true hQ
    rw [hl.count]
    by_cases h : q ∈ Q
    · exact .inr (h1 q h)
    · exact .inl (List.count_eq_zero.mpr fun h' => h (h2 q h'))
  have h := bd_letterTrace (μ := μ) hd l (fun v u hv hu => hB v (hl.mem v hv) u (hl.mem u hu)) hp
  rw [add_zero, ← hl.length]
  exact h.mono (by have := hl.length; omega) (Nat.div_le_div_right hl.le) le_rfl

/-! ### The result of a program -/

/-- A polynomial in the dimension has the degree of its length minus one, and its size is at most
the sum of the absolute values of the coefficients. -/
theorem bd_polyAt {Z : ℕ} {d : Lab} (hd : Bd Z 1 0 1 d) (c : List ℤ) :
    Bd Z (c.length - 1) 0 (c.map Int.natAbs).sum (polyAt c d) := by
  induction c with
  | nil => exact bd_zero ..
  | cons a c ih =>
    change Bd Z c.length 0 _ ((a : Lab) + d * polyAt c d)
    rw [List.map_cons, List.sum_cons]
    refine ((bd_intCast Z 0 0 a).mono (Nat.zero_le _) le_rfl le_rfl).add ?_
    cases c with
    | nil =>
      change Bd Z _ _ _ (d * 0)
      rw [mul_zero]
      exact bd_zero ..
    | cons b c =>
      have h := hd.mul ih
      rw [one_mul] at h
      exact h.mono (by simp only [List.length_cons]; omega) le_rfl le_rfl

/-- The bound for the coefficient of a word. -/
def Term.coeffBound (t : Term) : ℕ := (t.c.map fun c => (c.map Int.natAbs).sum).prod

/-- The bound for the coefficients of a word with its coefficient, if the scalar products of the
lines have at most the size `μ`. -/
def Term.bound (μ : ℕ) (t : Term) : ℕ :=
  TraceKernel.force (indices t.w).length fun c => TraceKernel.force (linesOf t.w).length fun p =>
    t.coeffBound * lineBound μ c p 0

/-- `force n f` is `f n`. -/
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : TraceKernel.force n f = f n := by
  cases n <;> rfl

/-- The degree in the dimension. -/
def Term.degD (t : Term) : ℕ :=
  (t.c.map fun c => c.length - 1).sum + (indices t.w).length / 2

/-- The degree in the labels. -/
def Term.degX (t : Term) : ℕ := (linesOf t.w).length / 2

/-- The exponents of the labels in the denominator. -/
noncomputable def Term.den (t : Term) : Exps :=
  (t.d.map fun j => Finsupp.single (j + 1) (1 : ℤ)).sum

/-- The product of the inverse lines of a term is the monomial with negative exponents of the labels
in the list. -/
theorem prod_inv {G : Gram} (d : List ℕ) : (d.map (dataOf X G).inv).prod =
    (.single (-(d.map fun j => Finsupp.single (j + 1) (1 : ℤ)).sum) 1 : Lab) := by
  induction d with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, neg_zero]; rfl
  | cons j d ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons]
    change (.single (.single (j + 1) (-1)) 1 : Lab) * _ = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add, ← Finsupp.single_neg]

/-- **A word with its coefficient** is a monomial with negative exponents times a polynomial. -/
theorem bd_term {Z μ : ℕ} {G : Gram} (t : Term) (hB : ∀ v ∈ linesOf t.w, ∀ u ∈ linesOf t.w,
    Bd Z 0 1 μ ((dataOf X G).pair v u)) (hQ : closed t.q t.w = true) :
    ∃ y, Bd Z t.degD t.degX (t.bound μ) y ∧
      t.trace (dataOf X G) = .single (-t.den) 1 * y := by
  have hd : Bd Z 1 0 1 (dataOf X G).dim := bd_dim Z
  have h1 : Bd Z (t.c.map fun c => c.length - 1).sum 0 t.coeffBound
      (t.c.map fun c => polyAt c (dataOf X G).dim).prod := by
    rw [Term.coeffBound]
    induction t.c with
    | nil => exact bd_one ..
    | cons c l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact (bd_polyAt hd c).mul ih
  have h2 := h1.mul (bd_wordTrace hd t.w hB hQ)
  have h3 : t.bound μ = t.coeffBound * lineBound μ (indices t.w).length (linesOf t.w).length 0 := by
    rw [Term.bound, force_eq, force_eq]
  rw [h3]
  rw [zero_add] at h2
  refine ⟨(-1) ^ t.q.length * ((t.c.map fun c => polyAt c (dataOf X G).dim).prod *
    wordTrace (dataOf X G).dim (dataOf X G).pair 1 (t.w.map Item.factor)), ?_, ?_⟩
  rotate_left
  · rw [Term.trace, Term.coeff, prod_inv, Term.den]
    ring
  · rcases neg_one_pow_eq_or Lab t.q.length with e | e
    · rwa [e, one_mul]
    · rw [e, neg_one_mul]
      exact h2.neg

/-- The coefficients of the product with a monomial. -/
theorem coeff_shift (e m : Exps) (y : Lab) :
    ((.single (-e) 1 : Lab) * y).coeff m = y.coeff (m + e) := by
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := m + e)
    fun m' _ => ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩, one_mul]

/-- **The exponents and the coefficients of the result of a program.** -/
theorem bd_result {Z μ a n B : ℕ} {G : Gram} (hG : G.Symm) {l : List Ins} {ws : List Term}
    (hw : words l = some ws) (hB : ∀ t ∈ ws, ∀ v ∈ linesOf t.w, ∀ u ∈ linesOf t.w,
      Bd Z 0 1 μ ((dataOf X G).pair v u)) (ha : ∀ t ∈ ws, t.degD ≤ a) (hn : ∀ t ∈ ws, t.degX ≤ n)
    (hs : (ws.map (Term.bound μ)).sum ≤ B) (m : Exps) :
    4 * ((result (dataOf X G) l).coeff m).natAbs ≤ B ∧
      ((result (dataOf X G) l).coeff m ≠ 0 → ∃ t ∈ ws, Ok Z a n (m + t.den)) := by
  have hc : ∀ t ∈ ws, closed t.q t.w = true := by
    rw [words] at hw
    split at hw
    · split_ifs at hw with h
      obtain rfl := Option.some.inj hw
      exact h.2
    · exact absurd hw (by simp)
  choose! y hy1 hy2 using fun t (ht : t ∈ ws) => bd_term t (hB t ht) (hc t ht)
  have h1 : 4 * (result (dataOf X G) l).coeff m =
      (ws.map fun t => (y t).coeff (m + t.den)).sum := by
    have h := congrArg (fun x : Lab => x.coeff m) (trace_run (hG.data X) hw)
    have h4 : (4 : Lab) * result (dataOf X G) l = (4 : ℤ) • result (dataOf X G) l := by
      rw [zsmul_eq_mul]; rfl
    have h5 : ((4 : ℤ) • result (dataOf X G) l).coeff m = 4 * (result (dataOf X G) l).coeff m := rfl
    rw [← h5, ← h4]
    refine h.trans ?_
    clear h h4 h5 hw hs
    induction ws with
    | nil => rfl
    | cons t ws ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hy2 t List.mem_cons_self, coeff_shift]
      congr 1
      exact ih (fun t ht => hB t (List.mem_cons_of_mem _ ht))
        (fun t ht => ha t (List.mem_cons_of_mem _ ht))
        (fun t ht => hn t (List.mem_cons_of_mem _ ht))
        (fun t ht => hc t (List.mem_cons_of_mem _ ht))
        (fun t ht => hy1 t (List.mem_cons_of_mem _ ht))
        (fun t ht => hy2 t (List.mem_cons_of_mem _ ht))
  constructor
  · refine le_trans ?_ hs
    have h2 : 4 * ((result (dataOf X G) l).coeff m).natAbs =
        (4 * (result (dataOf X G) l).coeff m).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [h2, h1]
    clear h1 h2 hs hw
    induction ws with
    | nil => exact le_rfl
    | cons t ws ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      refine (Int.natAbs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (natAbs_coeff_le _ _).trans (hy1 t List.mem_cons_self).size
      · exact ih (fun t ht => hB t (List.mem_cons_of_mem _ ht))
          (fun t ht => ha t (List.mem_cons_of_mem _ ht))
          (fun t ht => hn t (List.mem_cons_of_mem _ ht))
          (fun t ht => hc t (List.mem_cons_of_mem _ ht))
          (fun t ht => hy1 t (List.mem_cons_of_mem _ ht))
          (fun t ht => hy2 t (List.mem_cons_of_mem _ ht))
  · intro h
    by_contra h2
    push Not at h2
    refine h ?_
    have h3 : (ws.map fun t => (y t).coeff (m + t.den)).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        by_contra h4
        exact h2 t ht (((hy1 t ht).ok _ h4).mono (ha t ht) (hn t ht))
    omega

end QED.FourLoop.LineTrace

end
