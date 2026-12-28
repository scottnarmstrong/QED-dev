/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSlope
public import QED.Algebra.CompactCert.Label

/-!
# All relations of a family from one table

For a family with `K` variables whose forms, together with the square of the external momentum,
span the products of the momenta, a table `Scal` writes `D` times each product `K_a K_b` as an
integer combination of the forms. One finite check (`Prob.scalOk`) then gives the relations of
integration by parts for all changes of a loop momentum by a momentum and for all labels.

* `Prob.ibp`: **the relation** for each index vector `n`, with the integers `relA`, `relM` and
  `relT`, which are functions of the table and of the numbers of the two momenta;
* `Prob.relTerms`, `Prob.relTerms_sum`: the same relation as a list of terms. The coefficients are
  affine functions of `n` in `1`, `d - 4` and `t`; terms with the coefficient `0` are left out;
* `Prob.slopeTerms`, `Prob.slopeTerms_sum`: the derivative in `t` as a list of terms;
* `Prob.packVal`, `shNum`: labels packed into one number with a digit of 4 bits for each power plus
  `6`, and above them the number of the family. `packVal_shift` says how a shift acts, and
  `Prob.relTerms_pack` is the relation for packed labels;
* `zero_mask`: the test for the lines with positive powers by one operation with bits.
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-! ### The table -/

/-- **The products of the momenta as combinations of the forms.** The row of the pair `a ≤ b` has
the number `b (b + 1) / 2 + a`. It has the coefficients of the forms and then the coefficient of
the square of the external momentum. All are multiplied by `D`. -/
structure Scal where
  /-- The common denominator. -/
  D : ℤ
  /-- The rows. -/
  T : List (List ℤ)

/-- The coefficient of number `c` in the row of the pair `a, b`. -/
def Scal.at (q : Scal) (a b c : ℕ) : ℤ :=
  (q.T.getD (bif Nat.ble a b then b * (b + 1) / 2 + a else a * (a + 1) / 2 + b) []).getD c 0

/-- The sum over the numbers below `n`. -/
def sumR (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

theorem sumR_eq (n : ℕ) (f : ℕ → ℤ) : sumR n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  rfl

/-- The number of the variables of a sector. -/
abbrev Sec.K (S : Sec) : ℕ := S.N + S.M

/-- **The check of the table**, for each pair of momenta and each entry of the matrices. -/
def Prob.scalOk (P : Prob) (k : ℕ) (q : Scal) : Bool :=
  let S := P.sec k
  decide (q.D ≠ 0) && (List.range (P.L + 1)).all fun a => (List.range (P.L + 1)).all fun b =>
    (List.range (P.L + 1)).all fun a' => (List.range (P.L + 1)).all fun b' =>
      decide (sumR S.K (fun c => q.at a b c * (S.var c).mat a' b') +
          (if a' = P.L ∧ b' = P.L then 2 * q.at a b S.K else 0) =
        q.D * ((if a' = a ∧ b' = b then 1 else 0) + if a' = b ∧ b' = a then 1 else 0))

/-! ### The coefficients -/

/-- `D` times the coefficient of the form `c` in the change of the form `h`, when the momentum `j`
is added to the loop momentum `i`. For `c = K` it is the coefficient of the external square. -/
def Prob.relA (P : Prob) (k : ℕ) (q : Scal) (i j h c : ℕ) : ℤ :=
  sumR (P.L + 1) fun b => ((P.sec k).var h).mat i b * q.at j b c

/-- The constant part of `D` times the constant in the change of the form `h`. -/
def Prob.relM (P : Prob) (k : ℕ) (q : Scal) (i j h : ℕ) : ℤ :=
  P.relA k q i j h (P.sec k).K * P.s₀ -
    sumR (P.sec k).K fun c => P.relA k q i j h c * ((P.sec k).var c).a

/-- The coefficient of `t` in `D` times the constant in the change of the form `h`. -/
def Prob.relT (P : Prob) (k : ℕ) (q : Scal) (i j h : ℕ) : ℤ :=
  P.relA k q i j h (P.sec k).K * P.s₁ -
    sumR (P.sec k).K fun c => P.relA k q i j h c * ((P.sec k).var c).b

section Relation

variable {P : Prob} {d t : ℝ} {k : ℕ} {q : Scal}

/-- The entries of the change of a form. -/
theorem Prob.relA_mat (h : P.scalOk k q = true) {i j : ℕ} (hj : j ≤ P.L) (v : ℕ)
    {a b : ℕ} (ha : a ≤ P.L) (hb : b ≤ P.L) :
    q.D * ((if b = j then ((P.sec k).var v).mat a i else 0) +
        if a = j then ((P.sec k).var v).mat i b else 0) =
      ∑ c : Fin (P.sec k).K, P.relA k q i j v c * ((P.sec k).var c).mat a b +
        if a = P.L ∧ b = P.L then 2 * P.relA k q i j v (P.sec k).K else 0 := by
  simp only [Prob.scalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff] at h
  have h1 (e : Fin (P.L + 1)) := h.2 j hj e (Nat.lt_succ_iff.1 e.2) a ha b hb
  simp only [sumR_eq] at h1
  have h2 := Finset.sum_congr rfl fun (e : Fin (P.L + 1)) (_ : e ∈ Finset.univ) =>
    congrArg (fun x => ((P.sec k).var v).mat i e * x) (h1 e)
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at h2
  rw [Finset.sum_comm] at h2
  have h3 : ∑ c : Fin (P.sec k).K, P.relA k q i j v c * ((P.sec k).var c).mat a b =
      ∑ c : Fin (P.sec k).K, ∑ e : Fin (P.L + 1),
        ((P.sec k).var v).mat i e * (q.at j e c * ((P.sec k).var c).mat a b) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Prob.relA, sumR_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h4 : (if a = P.L ∧ b = P.L then 2 * P.relA k q i j v (P.sec k).K else 0) =
      ∑ e : Fin (P.L + 1), ((P.sec k).var v).mat i e *
        (if a = P.L ∧ b = P.L then 2 * q.at j e (P.sec k).K else 0) := by
    rw [Prob.relA, sumR_eq]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    · simp
  rw [h3, h4, h2]
  have h5 (x : ℕ) (hx : x ≤ P.L) (p : Prop) [Decidable p] :
      ∑ e : Fin (P.L + 1), ((P.sec k).var v).mat i e *
        (q.D * if p ∧ x = (e : ℕ) then 1 else 0) =
          q.D * if p then ((P.sec k).var v).mat i x else 0 := by
    rw [Finset.sum_eq_single_of_mem ⟨x, Nat.lt_succ_of_le hx⟩ (Finset.mem_univ _) fun e _ he => ?_]
    · by_cases hp : p <;> simp [hp, mul_comm]
    · rw [ite_eq_right fun h => he (Fin.ext h.2.symm), mul_zero, mul_zero]
  have h6 := h5 b hb (a = j)
  have h7 := h5 a ha (b = j)
  simp only [and_comm (a := b = j)] at h7
  rw [h6, h7, ((P.sec k).var v).mat_comm i a]
  ring

/-- **The relation of integration by parts** for all labels of the family `k`, when the momentum
`j` is added to the loop momentum `i`. -/
theorem Prob.ibp (h : P.scalOk k q = true) (hF : P.Fine d t k) {i j : ℕ} (hi : i < P.L)
    (hj : j ≤ P.L) {n : Fin (P.sec k).K → ℤ} (hn : GaussForm.Off (P.sec k).lines n) :
    (if i = j then (q.D : ℂ) * d else 0) * P.val d t k n =
      ∑ v : Fin (P.sec k).K, (n v : ℂ) *
        (∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℂ) *
            P.val d t k (n + Pi.single v 1 - Pi.single c 1) +
          ((P.relM k q i j v : ℂ) + P.relT k q i j v * t) *
            P.val d t k (n + Pi.single v 1)) := by
  have hD : (q.D : ℝ) ≠ 0 := by
    simp only [Prob.scalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1
  let i' : Fin (P.L + 1) := ⟨i, hi.trans P.L.lt_succ_self⟩
  let j' : Fin (P.L + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let X : Matrix (Fin (P.L + 1)) (Fin (P.L + 1)) ℝ := single i' j' 1
  have hm : ((P.sec k).form P.L t).Move X
      (fun v c => (P.relA k q i j v c : ℝ) / q.D)
      (fun v => (P.relA k q i j v (P.sec k).K : ℝ) / q.D)
      fun v => -∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) / q.D *
        ((P.sec k).form P.L t).m c := by
    refine ⟨fun a => ?_, fun v => ?_, fun v => by ring⟩
    · exact single_apply_of_row_ne (fun h => hi.ne (congrArg Fin.val h)) _ _ _
    · ext a b
      have h4 : (((P.sec k).form P.L t).B v * X) a b = if (b : ℕ) = j then
          (((P.sec k).var v).mat a i : ℝ) / 2 else 0 := by
        split_ifs with hc
        · obtain rfl : b = j' := Fin.ext hc
          rw [mul_single_apply_same, mul_one, Sec.form_apply]
        · rw [mul_single_apply_of_ne _ _ _ _ _ fun h => hc (congrArg Fin.val h)]
      have h5 : (Xᵀ * ((P.sec k).form P.L t).B v) a b = if (a : ℕ) = j then
          (((P.sec k).var v).mat i b : ℝ) / 2 else 0 := by
        rw [show Xᵀ = single j' i' 1 from transpose_single _ _ _]
        split_ifs with hc
        · obtain rfl : a = j' := Fin.ext hc
          rw [single_mul_apply_same, one_mul, Sec.form_apply]
        · rw [single_mul_apply_of_ne _ _ _ _ _ fun h => hc (congrArg Fin.val h)]
      have h6 := congrArg (Int.cast (R := ℝ)) (P.relA_mat h (i := i) hj v
        (Nat.lt_succ_iff.1 a.2) (Nat.lt_succ_iff.1 b.2))
      have h7 : ∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) / q.D *
          ((((P.sec k).var c).mat a b : ℝ) / 2) =
            (∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) * ((P.sec k).var c).mat a b) /
              q.D / 2 := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [Matrix.add_apply, h4, h5, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        extSq_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, Sec.form_apply]
      rw [h7]
      push_cast at h6
      refine mul_left_cancel₀ hD ?_
      field_simp
      split_ifs at h6 ⊢ <;> linarith
  have h1 := hm.relation (d := d) (s := P.sq t)
    (single_apply_of_row_ne (fun h => hi.ne (congrArg Fin.val h)) _ _ _) hF.1 hF.2 hn
  have h2 : ∑ a : Fin P.L, X a.castSucc a.castSucc = if i = j then 1 else 0 := by
    have h3 (a : Fin P.L) (_ : a ∈ Finset.univ) (ha : a ≠ ⟨i, hi⟩) :
        X a.castSucc a.castSucc = 0 :=
      single_apply_of_row_ne
        (fun h => ha (Fin.ext (congrArg (Fin.val (n := P.L + 1)) h).symm)) _ _ _
    rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _) h3]
    simp only [X]
    rw [single_apply]
    refine if_congr ⟨fun h => (congrArg Fin.val h.2).symm, fun h => ⟨rfl, Fin.ext h.symm⟩⟩ rfl rfl
  rw [h2] at h1
  have hD' : (q.D : ℂ) ≠ 0 := by exact_mod_cast hD
  have h3 := congrArg (fun x => (q.D : ℂ) * x) h1
  refine Eq.trans ?_ (h3.trans ?_)
  · change _ = (q.D : ℂ) * (_ * P.val d t k n)
    split_ifs <;> push_cast <;> ring
  · rw [GaussForm.moveSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_left_comm, mul_add, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun c _ => ?_
      change (q.D : ℂ) * (_ * P.val d t k _) = _
      push_cast
      field_simp
    · change (q.D : ℂ) * (_ * P.val d t k _) = _
      rw [← mul_assoc]
      congr 1
      have h4 : (q.D : ℝ) * (P.sq t * ((P.relA k q i j v (P.sec k).K : ℝ) / q.D) +
          -∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) / q.D *
            ((P.sec k).form P.L t).m c) = P.relM k q i j v + P.relT k q i j v * t := by
        have h5 : ∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) / q.D *
            ((P.sec k).form P.L t).m c =
              (∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) * ((P.sec k).var c).a +
                (∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℝ) * ((P.sec k).var c).b) * t) /
                  q.D := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Sec.form_m]
          ring
        rw [h5, Prob.relM, Prob.relT, sumR_eq, sumR_eq, Prob.sq]
        push_cast
        field_simp
        ring
      exact_mod_cast congrArg (Complex.ofReal) h4

end Relation

/-! ### Lists of terms -/

section Terms

variable {K : ℕ}

/-- The sum of the terms of a relation at the index vector `n`, for the values `x`, `y` of the
first two variables. -/
noncomputable def termSum (ts : List Term) (I : (Fin K → ℤ) → ℂ) (x y : ℂ) (n : Fin K → ℤ) : ℂ :=
  (ts.map fun u => u.coeff x y 0 n * I (n + vec K u.sh)).sum

/-- The terms without the entries with the coefficient `0`. -/
def clean (ts : List Term) : List Term :=
  (ts.map fun u => ⟨u.op, u.sh, u.lin.filter fun w => decide (w.2.2 ≠ 0)⟩).filter
    fun u => !u.lin.isEmpty

theorem termSum_cons (u : Term) (ts : List Term) (I : (Fin K → ℤ) → ℂ) (x y : ℂ)
    (n : Fin K → ℤ) : termSum (u :: ts) I x y n =
      u.coeff x y 0 n * I (n + vec K u.sh) + termSum ts I x y n := by
  simp [termSum]

theorem termSum_append (a b : List Term) (I : (Fin K → ℤ) → ℂ) (x y : ℂ) (n : Fin K → ℤ) :
    termSum (a ++ b) I x y n = termSum a I x y n + termSum b I x y n := by simp [termSum]

theorem termSum_flatMap (f : ℕ → List Term) (I : (Fin K → ℤ) → ℂ) (x y : ℂ) (n : Fin K → ℤ) :
    ∀ l : List ℕ, termSum (l.flatMap f) I x y n = (l.map fun h => termSum (f h) I x y n).sum
  | [] => by simp [termSum]
  | h :: l => by
    rw [List.flatMap_cons, termSum_append, termSum_flatMap f I x y n l, List.map_cons,
      List.sum_cons]

theorem termSum_clean (ts : List Term) (I : (Fin K → ℤ) → ℂ) (x y : ℂ) (n : Fin K → ℤ) :
    termSum (clean ts) I x y n = termSum ts I x y n := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    have h1 : (⟨u.op, u.sh, u.lin.filter fun w => decide (w.2.2 ≠ 0)⟩ : Term).coeff x y 0 n =
        u.coeff x y 0 n := by
      simp only [Term.coeff]
      induction u.lin with
      | nil => rfl
      | cons w l ihl =>
        by_cases hw : w.2.2 = 0
        · rw [List.filter_cons_of_neg (by simp [hw]), ihl, List.map_cons, List.sum_cons, hw]
          simp
        · rw [List.filter_cons_of_pos (by simp [hw]), List.map_cons, List.map_cons,
            List.sum_cons, List.sum_cons, ihl]
    rw [termSum_cons, ← h1, ← ih, clean, clean, List.map_cons]
    by_cases h2 : u.lin.filter (fun w => decide (w.2.2 ≠ 0)) = []
    · rw [List.filter_cons_of_neg (by simp only [h2]; simp), h2]
      simp [Term.coeff]
    · rw [List.filter_cons_of_pos (by simpa using h2), termSum_cons]

theorem mem_clean {ts : List Term} {u : Term} (h : u ∈ clean ts) : ∃ v ∈ ts, u.sh = v.sh := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  exact ⟨v, hv, rfl⟩

theorem sum_range_map (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  rfl

/-- The shift `e_h - e_c`. The number `K` stands for the vector `0`. -/
def shE (K h c : ℕ) : List ℤ :=
  (List.range K).map fun j => (if j = h then 1 else 0) - if j = c then 1 else 0

theorem shE_getD (h c : ℕ) {j : ℕ} (hj : j < K) :
    (shE K h c).getD j 0 = (if j = h then 1 else 0) - if j = c then 1 else 0 := by
  simp [shE, List.getD_eq_getElem?_getD, hj]

theorem vec_shE (h c : Fin K) : vec K (shE K h c) = Pi.single h 1 - Pi.single c 1 := by
  funext j
  rw [vec, shE_getD _ _ j.2]
  simp [Pi.single_apply, Fin.ext_iff]

theorem vec_shE_up (h : Fin K) : vec K (shE K h K) = Pi.single h 1 := by
  funext j
  rw [vec, shE_getD _ _ j.2]
  simp [Pi.single_apply, Fin.ext_iff, j.2.ne]

theorem vec_shE_zero : vec K (shE K K K) = 0 := by
  funext j
  rw [vec, shE_getD _ _ j.2]
  simp

end Terms

/-- The relation, before the entries with the coefficient `0` are left out. -/
def Prob.relRaw (P : Prob) (k : ℕ) (q : Scal) (o i j : ℕ) : List Term :=
  let K := (P.sec k).K
  ⟨o, shE K K K, (if i = j then [(0, K, -4 * q.D), (1, K, -q.D)] else []) ++
      (List.range K).map fun h => (0, h, P.relA k q i j h h)⟩ ::
    (List.range K).flatMap fun h =>
      ⟨o, shE K h K, [(0, h, P.relM k q i j h), (2, h, P.relT k q i j h)]⟩ ::
        (List.range K).map fun c =>
          ⟨o, shE K h c, [(0, h, if c = h then 0 else P.relA k q i j h c)]⟩

/-- **The relation as a list of terms**, with the number `o`. An entry `(x, a, c)` of a coefficient
is `c n_a` times `1`, `d - 4` or `t` for `x = 0, 1, 2`. For `a = K` it has no factor `n_a`. Each
shift occurs once, and no coefficient is `0`. -/
def Prob.relTerms (P : Prob) (k : ℕ) (q : Scal) (o i j : ℕ) : List Term :=
  clean (P.relRaw k q o i j)

/-- **The derivative in `t` as a list of terms.** -/
def Prob.slopeTerms (P : Prob) (k o : ℕ) : List Term :=
  clean ((List.range (P.sec k).K).map fun h =>
    ⟨o, shE (P.sec k).K h (P.sec k).K, [(0, h, -((P.sec k).var h).b)]⟩)

section TermRelation

variable {P : Prob} {d t : ℝ} {k : ℕ} {q : Scal}

theorem comp_fin {K : ℕ} (n : Fin K → ℤ) (h : Fin K) : QED.Algebra.CompactCert.comp n h = n h := by
  simp [QED.Algebra.CompactCert.comp]

theorem comp_last {K : ℕ} (n : Fin K → ℤ) : QED.Algebra.CompactCert.comp n K = 1 := by
  simp [QED.Algebra.CompactCert.comp]

/-- **The terms are a relation** between the values of the family, for each index vector. -/
theorem Prob.relTerms_sum (h : P.scalOk k q = true) (hF : P.Fine d t k) (o : ℕ) {i j : ℕ}
    (hi : i < P.L) (hj : j ≤ P.L) {n : Fin (P.sec k).K → ℤ}
    (hn : GaussForm.Off (P.sec k).lines n) :
    termSum (P.relTerms k q o i j) (P.val d t k) ((d : ℂ) - 4) t n = 0 := by
  have h1 := P.ibp h hF hi hj hn
  rw [relTerms, termSum_clean, relRaw, termSum_cons, termSum_flatMap, sum_range_map,
    vec_shE_zero, add_zero]
  have h2 (v : Fin (P.sec k).K) : termSum (⟨o, shE (P.sec k).K v (P.sec k).K,
      [(0, (v : ℕ), P.relM k q i j v), (2, v, P.relT k q i j v)]⟩ ::
        (List.range (P.sec k).K).map fun c => ⟨o, shE (P.sec k).K v c,
          [(0, (v : ℕ), if c = v then 0 else P.relA k q i j v c)]⟩) (P.val d t k)
            ((d : ℂ) - 4) t n = (n v : ℂ) * (∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℂ) *
              P.val d t k (n + Pi.single v 1 - Pi.single c 1) +
          ((P.relM k q i j v : ℂ) + P.relT k q i j v * t) * P.val d t k (n + Pi.single v 1)) -
            (P.relA k q i j v v * n v : ℂ) * P.val d t k n := by
    rw [termSum_cons, termSum, List.map_map, sum_range_map, vec_shE_up]
    have h3 : ∑ c : Fin (P.sec k).K, (P.relA k q i j v c : ℂ) *
        P.val d t k (n + Pi.single v 1 - Pi.single c 1) =
          ∑ c : Fin (P.sec k).K, ((if (c : ℕ) = v then 0 else P.relA k q i j v c : ℤ) : ℂ) *
            P.val d t k (n + vec _ (shE (P.sec k).K v c)) +
              P.relA k q i j v v * P.val d t k n := by
      have h4 : (P.relA k q i j v v : ℂ) * P.val d t k n = ∑ c : Fin (P.sec k).K,
          if c = v then (P.relA k q i j v v : ℂ) * P.val d t k n else 0 := by simp
      rw [h4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c = v
      · subst hc
        simp
      · rw [ite_eq_right fun h => hc (Fin.ext h), ite_eq_right hc, add_zero, vec_shE,
          add_sub_assoc]
    rw [h3]
    simp only [Function.comp_apply, Term.coeff, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, comp_fin, var]
    rw [mul_add, mul_add, Finset.mul_sum]
    have h5 (c : Fin (P.sec k).K) :
        (((if (c : ℕ) = v then 0 else P.relA k q i j v c : ℤ) : ℂ) * n v * 1 + 0) *
          P.val d t k (n + vec _ (shE (P.sec k).K v c)) =
            n v * (((if (c : ℕ) = v then 0 else P.relA k q i j v c : ℤ) : ℂ) *
              P.val d t k (n + vec _ (shE (P.sec k).K v c))) := by ring
    refine (congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => h5 c)).trans ?_
    ring
  have h6 : (⟨o, shE (P.sec k).K (P.sec k).K (P.sec k).K,
      (if i = j then [(0, (P.sec k).K, -4 * q.D), (1, (P.sec k).K, -q.D)] else []) ++
        (List.range (P.sec k).K).map fun h => (0, h, P.relA k q i j h h)⟩ : Term).coeff
          ((d : ℂ) - 4) (t : ℂ) 0 n = -(if i = j then (q.D : ℂ) * d else 0) +
            ∑ v : Fin (P.sec k).K, (P.relA k q i j v v * n v : ℂ) := by
    rw [Term.coeff, List.map_append, List.sum_append, List.map_map, sum_range_map]
    congr 1
    · split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, comp_last, var]
        push_cast
        ring
      · simp
    · exact Finset.sum_congr rfl fun v _ => by simp [comp_fin, var]
  rw [Finset.sum_congr rfl fun v _ => h2 v, h6, Finset.sum_sub_distrib, ← h1, add_mul,
    Finset.sum_mul]
  ring

/-- **The derivative of a value in `t`**, as a sum of terms. -/
theorem Prob.slopeTerms_sum {D : ℤ} (h : P.Shell k 0 D) (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (o : ℕ) {n : Fin (P.sec k).K → ℤ} (hn : GaussForm.Off (P.sec k).lines n) :
    HasDerivAt (fun t => P.val d t k n)
      (termSum (P.slopeTerms k o) (P.val d t k) ((d : ℂ) - 4) t n) t := by
  refine (h.hasDerivAt hd h0 ht hn).congr_deriv ?_
  rw [slopeTerms, termSum_clean, termSum, List.map_map, sum_range_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, Term.coeff, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, comp_fin, var, vec_shE_up]
  push_cast
  ring

theorem mem_relTerms {o i j : ℕ} {u : Term} (h : u ∈ P.relTerms k q o i j) :
    ∃ a b, u.sh = shE (P.sec k).K a b := by
  obtain ⟨v, hv, hu⟩ := mem_clean h
  rw [hu]
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨_, _, rfl⟩
  · obtain ⟨a, -, hv⟩ := List.mem_flatMap.1 hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, rfl⟩
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
      exact ⟨_, _, rfl⟩

theorem mem_slopeTerms {o : ℕ} {u : Term} (h : u ∈ P.slopeTerms k o) :
    ∃ a b, u.sh = shE (P.sec k).K a b := by
  obtain ⟨v, hv, hu⟩ := mem_clean h
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  exact ⟨_, _, hu⟩

end TermRelation

/-! ### Packed labels -/

/-- The number `Σ sh_a 16^a` of a shift. -/
def shInt (sh : List ℤ) : ℤ := sh.foldr (fun s x => s + 16 * x) 0

/-- The number `16^N + Σ sh_a 16^a` of a shift. -/
def shNum (N : ℕ) (sh : List ℤ) : ℕ := (((16 ^ N : ℕ) : ℤ) + shInt sh).toNat

/-- A shift acts on the digits, if no digit leaves the range from `0` to `15`. -/
theorem shift_digits : ∀ (sh : List ℤ) (κ : ℕ),
    (∀ a < sh.length, 0 ≤ (dgt κ a : ℤ) + sh.getD a 0 ∧ (dgt κ a : ℤ) + sh.getD a 0 ≤ 15) →
      ∃ κ' : ℕ, (κ' : ℤ) = κ + shInt sh ∧ κ' / 16 ^ sh.length = κ / 16 ^ sh.length ∧
        ∀ a < sh.length, (dgt κ' a : ℤ) = dgt κ a + sh.getD a 0
  | [], κ, _ => ⟨κ, by simp [shInt], rfl, fun a ha => absurd ha a.not_lt_zero⟩
  | s :: sh, κ, h => by
    obtain ⟨l, h1, h2, h3⟩ := shift_digits sh (κ / 16) fun a ha => by
      have := h (a + 1) (by simpa using ha)
      rwa [dgt_succ, List.getD_cons_succ] at this
    have h0 := h 0 (by simp)
    rw [dgt_zero, List.getD_cons_zero] at h0
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = (κ % 16 : ℕ) + s :=
      ⟨((κ % 16 : ℕ) + s).toNat, Int.toNat_of_nonneg h0.1⟩
    have hc15 : c ≤ 15 := by omega
    have hdiv : (c + 16 * l) / 16 = l := by omega
    have h4 : shInt (s :: sh) = s + 16 * shInt sh := rfl
    refine ⟨c + 16 * l, by rw [h4]; omega, ?_, fun a ha => ?_⟩
    · rw [List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul, hdiv, h2,
        Nat.div_div_eq_div_mul]
    · rcases a with _ | a
      · rw [dgt_zero, dgt_zero, List.getD_cons_zero]
        omega
      · rw [dgt_succ, dgt_succ, List.getD_cons_succ, hdiv]
        exact h3 a (by simpa using ha)

/-- **The shift of a packed label.** -/
theorem label_shift {N κ : ℕ} {sh : List ℤ} (hN : sh.length = N)
    (h : ∀ a < N, 0 ≤ (dgt κ a : ℤ) + sh.getD a 0 ∧ (dgt κ a : ℤ) + sh.getD a 0 ≤ 15) :
    (κ + shNum N sh - 16 ^ N) / 16 ^ N = κ / 16 ^ N ∧
      idx N (κ + shNum N sh - 16 ^ N) = idx N κ + vec N sh := by
  subst hN
  obtain ⟨l, h1, h2, h3⟩ := shift_digits sh κ h
  have h4 : κ + shNum sh.length sh - 16 ^ sh.length = l := by
    have h5 := Nat.div_add_mod κ (16 ^ sh.length)
    have h6 := Nat.div_add_mod l (16 ^ sh.length)
    have h7 := Nat.mod_lt κ (show 0 < 16 ^ sh.length by positivity)
    rw [h2] at h6
    rw [shNum]
    omega
  rw [h4]
  refine ⟨h2, funext fun j => ?_⟩
  rw [idx, h3 j j.2, Pi.add_apply, idx, vec]
  ring

/-- **The value of a packed label**: `N` digits of 4 bits, the power plus `6`, and above them the
number of the family. -/
noncomputable def Prob.packVal (P : Prob) (N : ℕ) (d t : ℝ) (κ : ℕ) : ℂ :=
  P.val d t (κ / 16 ^ N) (idx _ κ)

/-- A packed label that may be shifted by one: the family is `k`, the digits are between `1` and
`14`, and the powers of the numerators are at most `0`. -/
structure Prob.Seed (P : Prob) (N k κ : ℕ) : Prop where
  sec : κ / 16 ^ N = k
  dig : ∀ a < N, 1 ≤ dgt κ a ∧ dgt κ a ≤ 14
  num : ∀ a < N, (P.sec k).N ≤ a → dgt κ a ≤ 6

section Pack

variable {P : Prob} {d t : ℝ} {k N κ : ℕ} {q : Scal}

theorem Prob.packVal_eq (hN : (P.sec k).K = N) (h : κ / 16 ^ N = k) :
    P.packVal N d t κ = P.val d t k (idx _ κ) := by
  subst hN
  rw [packVal, h]

/-- The powers of a packed label. -/
theorem Prob.Seed.off (h : P.Seed N k κ) (hN : (P.sec k).K = N) :
    GaussForm.Off (P.sec k).lines (idx (P.sec k).K κ) := by
  intro b hb
  rw [mem_range_lines, not_lt] at hb
  have := h.num b (b.2.trans_eq hN) hb
  simp only [idx]
  omega

/-- The value of a shifted packed label. -/
theorem Prob.packVal_shift (hN : (P.sec k).K = N) (h : P.Seed N k κ) (a b : ℕ) :
    P.packVal N d t (κ + shNum N (shE N a b) - 16 ^ N) =
      P.val d t k (idx _ κ + vec _ (shE N a b)) := by
  subst hN
  obtain ⟨h1, h2⟩ := label_shift (N := (P.sec k).K) (κ := κ) (sh := shE (P.sec k).K a b)
    (by simp [shE])
    fun c hc => by
      have := h.dig c hc
      rw [shE_getD a b hc]
      constructor <;> split_ifs <;> omega
  rw [packVal_eq rfl (h1.trans h.sec), h2]

theorem Prob.termSum_pack (hN : (P.sec k).K = N) (h : P.Seed N k κ) {ts : List Term}
    (hs : ∀ u ∈ ts, ∃ a b, u.sh = shE (P.sec k).K a b) (x y : ℂ) :
    (ts.map fun u => u.coeff x y 0 (idx N κ) *
      P.packVal N d t (κ + shNum N u.sh - 16 ^ N)).sum =
        termSum ts (P.val d t k) x y (idx _ κ) := by
  subst hN
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨a, b, hab⟩ := hs u hu
  rw [hab, packVal_shift rfl h]

/-- **The relation for packed labels.** -/
theorem Prob.relTerms_pack (hs : P.scalOk k q = true) (hF : P.Fine d t k)
    (hN : (P.sec k).K = N) (h : P.Seed N k κ) (o : ℕ) {i j : ℕ} (hi : i < P.L) (hj : j ≤ P.L) :
    ((P.relTerms k q o i j).map fun u => u.coeff ((d : ℂ) - 4) t 0 (idx N κ) *
      P.packVal N d t (κ + shNum N u.sh - 16 ^ N)).sum = 0 := by
  rw [termSum_pack hN h fun u hu => mem_relTerms hu]
  exact relTerms_sum hs hF o hi hj (h.off hN)

/-- **The derivative in `t` for packed labels.** -/
theorem Prob.slopeTerms_pack {D : ℤ} (hs : P.Shell k 0 D) (hd : Irr d) (h0 : 0 < d) (ht : 0 < t)
    (hN : (P.sec k).K = N) (h : P.Seed N k κ) (o : ℕ) :
    HasDerivAt (fun t => P.packVal N d t κ)
      ((P.slopeTerms k o).map fun u => u.coeff ((d : ℂ) - 4) t 0 (idx N κ) *
        P.packVal N d t (κ + shNum N u.sh - 16 ^ N)).sum t := by
  rw [termSum_pack hN h fun u hu => mem_slopeTerms hu]
  simp only [packVal_eq hN h.sec]
  exact slopeTerms_sum hs hd h0 ht o (h.off hN)

end Pack

/-! ### The test for zeros -/

/-- The number with `N` digits `1`. -/
def upNum (N : ℕ) : ℕ := (shInt (List.replicate N 1)).toNat

/-- The bit `8` in the digits below `N` whose bit in `z` is not set. -/
def outMask (N z : ℕ) : ℕ :=
  ((List.range N).map fun a => bif z.testBit a then 0 else 2 ^ (4 * a + 3)).foldr Nat.lor 0

theorem testBit_outMask {N z a : ℕ} (ha : a < N) (hz : z.testBit a = false) :
    (outMask N z).testBit (4 * a + 3) = true := by
  have h (l : List ℕ) (hl : a ∈ l) : ((l.map fun a => bif z.testBit a then 0 else
      2 ^ (4 * a + 3)).foldr Nat.lor 0).testBit (4 * a + 3) = true := by
    induction l with
    | nil => simp at hl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons]
      change (_ ||| _ : ℕ).testBit _ = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact .inl (by simp [hz])
      · exact .inr (ih hl)
  exact h _ (List.mem_range.2 ha)

/-- **The test for lines with positive powers**: the digits are at most `14`, and the number `κ`
with all digits raised by one has no bit in common with `m`. Then the digit `a` is at most `6` if
`m` has the bit `8` in this digit. -/
theorem zero_mask {N κ m : ℕ} (h : ∀ a < N, dgt κ a ≤ 14) (hm : Nat.land (κ + upNum N) m = 0)
    {a : ℕ} (ha : a < N) (hb : m.testBit (4 * a + 3) = true) : dgt κ a ≤ 6 := by
  have hg (a : ℕ) (ha : a < N) : (List.replicate N (1 : ℤ)).getD a 0 = 1 := by
    simp [List.getD_eq_getElem?_getD, ha]
  obtain ⟨l, h1, -, h3⟩ := shift_digits (List.replicate N 1) κ fun a ha => by
    rw [List.length_replicate] at ha
    have := h a ha
    rw [hg a ha]
    omega
  have h4 := h3 a (by simpa using ha)
  rw [hg a ha] at h4
  have hp : ∀ N, 0 ≤ shInt (List.replicate N 1) := by
    intro N
    induction N with
    | zero => exact le_rfl
    | succ N ih =>
      have : shInt (List.replicate (N + 1) 1) = 1 + 16 * shInt (List.replicate N 1) := rfl
      omega
  have h5 : κ + upNum N = l := by
    have := hp N
    rw [upNum]
    omega
  rw [h5] at hm
  have h6 : l.testBit (4 * a + 3) = false := by
    have h7 := congrArg (fun x => x.testBit (4 * a + 3)) hm
    change (l &&& m).testBit (4 * a + 3) = _ at h7
    rwa [Nat.testBit_and, hb, Bool.and_true, Nat.zero_testBit] at h7
  have h8 : l.testBit (4 * a + 3) = (dgt l a).testBit 3 := by
    rw [dgt, show 16 ^ a = 2 ^ (4 * a) by rw [pow_mul]; norm_num, show 16 = 2 ^ 4 by norm_num,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  rw [h8] at h6
  have h9 := dgt_lt l a
  generalize dgt l a = y at h4 h6 h9
  have : ∀ y < 16, y.testBit 3 = false → y ≤ 7 := by decide
  have := this y h9 h6
  omega

end QED.DimReg.GaussCert

end
