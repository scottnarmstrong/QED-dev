/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.TupleSum
public import QED.DimReg.GaussNumeratorLine
public import QED.DimReg.LineCheck

/-!
# Numerators bounded by lists of monomials

The lines are given by a list `V` of integer vectors, the external momentum last. A term is a
natural number times square roots of parameters, inverse square roots of parameters, and a power of
the inverse of the determinant `U` of the loop block. The numbers that a numerator inserts are
bounded by sums of such terms, which are computed from the vectors:

* `NumTerm`, `lval`: a term, and the value of a list of terms;
* `lmul`, `lscale`: products with the values;
* `rhoL`: the square root of the pairing of a form with itself, from a combination of the lines;
* `cenConst`: **the value at the centre by a constant**, from a check of all bases;
* `cenL`, `pairL`: **the value at the centre and the pairing by monomials divided by `U`**.
-/

@[expose] public section

open Matrix QED.DimReg.LineCone

namespace QED.DimReg.GaussCert

/-! ### Terms -/

/-- The term `c ∏ i ∈ up, √(x i) ∏ i ∈ dn, (√(x i))⁻¹ U ^ (-J)`. -/
structure NumTerm where
  /-- The coefficient. -/
  c : ℕ
  /-- The lines with a square root of the parameter. -/
  up : List ℕ
  /-- The lines with an inverse square root of the parameter. -/
  dn : List ℕ
  /-- The power of the inverse determinant. -/
  J : ℕ

/-- The value of a term at the parameters `y`, with the determinant `U`. -/
noncomputable def NumTerm.val (y : ℕ → ℝ) (U : ℝ) (t : NumTerm) : ℝ :=
  t.c * (t.up.map fun i => √(y i)).prod * (t.dn.map fun i => (√(y i))⁻¹).prod * U⁻¹ ^ t.J

/-- The value of a list of terms. -/
noncomputable def lval (y : ℕ → ℝ) (U : ℝ) (l : List NumTerm) : ℝ := (l.map (·.val y U)).sum

/-- The product of two terms. -/
def NumTerm.mul (s t : NumTerm) : NumTerm := ⟨s.c * t.c, s.up ++ t.up, s.dn ++ t.dn, s.J + t.J⟩

/-- The product of two lists of terms. -/
def lmul (l l' : List NumTerm) : List NumTerm := l.flatMap fun s => l'.map s.mul

/-- A multiple of a list of terms. -/
def lscale (a : ℕ) (l : List NumTerm) : List NumTerm := l.map fun t => ⟨a * t.c, t.up, t.dn, t.J⟩

section Value

variable {y : ℕ → ℝ} {U : ℝ}

theorem NumTerm.val_mul (s t : NumTerm) : (s.mul t).val y U = s.val y U * t.val y U := by
  simp only [NumTerm.val, NumTerm.mul, List.map_append, List.prod_append, Nat.cast_mul, pow_add]
  ring

theorem lval_append (l l' : List NumTerm) : lval y U (l ++ l') = lval y U l + lval y U l' := by
  simp [lval]

theorem lval_mul (l l' : List NumTerm) : lval y U (lmul l l') = lval y U l * lval y U l' := by
  induction l with
  | nil => simp [lval, lmul]
  | cons s l ih =>
    rw [show lmul (s :: l) l' = l'.map s.mul ++ lmul l l' from rfl, lval_append, ih]
    have h1 : lval y U (l'.map s.mul) = s.val y U * lval y U l' := by
      simp only [lval, List.map_map, Function.comp_def, NumTerm.val_mul, List.sum_map_mul_left]
    rw [h1]
    simp only [lval, List.map_cons, List.sum_cons]
    ring

theorem lval_scale (a : ℕ) (l : List NumTerm) : lval y U (lscale a l) = a * lval y U l := by
  simp only [lval, lscale, List.map_map, Function.comp_def, NumTerm.val, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  push_cast
  ring

theorem NumTerm.val_nonneg (hU : 0 ≤ U) (t : NumTerm) : 0 ≤ t.val y U := by
  refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) ?_)
    (pow_nonneg (inv_nonneg.2 hU) _)
  · refine List.prod_nonneg fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact Real.sqrt_nonneg _
  · refine List.prod_nonneg fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact inv_nonneg.2 (Real.sqrt_nonneg _)

theorem lval_nonneg (hU : 0 ≤ U) (l : List NumTerm) : 0 ≤ lval y U l := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
  exact t.val_nonneg hU

/-- The product of two bounds. -/
theorem abs_mul_le_lval {a b : ℝ} {l l' : List NumTerm} (ha : |a| ≤ lval y U l)
    (hb : |b| ≤ lval y U l') : |a * b| ≤ lval y U (lmul l l') := by
  rw [abs_mul, lval_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The sum of two bounds. -/
theorem abs_add_le_lval {a b : ℝ} {l l' : List NumTerm} (ha : |a| ≤ lval y U l)
    (hb : |b| ≤ lval y U l') : |a + b| ≤ lval y U (l ++ l') := by
  rw [lval_append]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

end Value

/-! ### The vectors and their determinants -/

/-- A list of integers as a vector. -/
def toVec (L : ℕ) (v : List ℤ) (j : Fin (L + 1)) : ℝ := (v.getD j 0 : ℝ)

/-- The first `L` entries. -/
def rowL (L : ℕ) (v : List ℤ) : List ℤ := (List.range L).map fun a => v.getD a 0

theorem detL_rows {n : ℕ} (f : Fin n → List ℤ) :
    ((detL n (List.ofFn fun k => rowL n (f k)) : ℤ) : ℝ) =
      (of fun k (j : Fin n) => ((f k).getD j 0 : ℝ)).det := by
  have h1 : (List.ofFn fun k => rowL n (f k)) =
      List.ofFn fun k => List.ofFn fun j : Fin n => (f k).getD j 0 := by
    refine congrArg List.ofFn (funext fun k => ?_)
    refine List.ext_getElem (by simp [rowL]) fun j h1 h2 => ?_
    simp [rowL]
  rw [h1]
  have h2 := detL_eq n fun k j => (f k).getD j 0
  rw [h2]
  exact (Int.castRingHom ℝ).map_det _

variable (L m : ℕ) (V : List (List ℤ))

/-- The vector of a line. -/
def vecL (i : ℕ) : List ℤ := V.getD i []

/-- The minor of a tuple of lines. -/
def minorL (s : List ℕ) : ℤ := detL L (s.map fun i => rowL L (vecL V i))

/-- The determinant of the lines of a tuple and the form `w`, with the external momentum. -/
def extL (w : List ℤ) (s : List ℕ) : ℤ :=
  detL (L + 1) ((s.map fun i => rowL (L + 1) (vecL V i)) ++ [rowL (L + 1) w])

/-- The determinant of the form `w` and the lines of a tuple, without the external momentum. -/
def conL (w : List ℤ) (s : List ℕ) : ℤ := detL L (rowL L w :: s.map fun i => rowL L (vecL V i))

/-- The terms of a list of tuples with coefficients. -/
def sqTerms (f : List ℕ → ℕ) (l : List (List ℕ)) : List NumTerm :=
  l.filterMap fun s => bif Nat.beq (f s) 0 then none else some ⟨f s, s ++ s, [], 1⟩

/-- **The terms for the value at the centre** of the form `w`. -/
def cenL (w : List ℤ) : List NumTerm :=
  sqTerms (fun s => (minorL L V s * extL L V w s).natAbs) ((List.range m).sublistsLen L)

/-- **The terms for the pairing** of the forms `w` and `z`. -/
def pairL (w z : List ℤ) : List NumTerm :=
  sqTerms (fun s => (conL L V w s * conL L V z s).natAbs) ((List.range m).sublistsLen (L - 1))

/-- The check that the value of the form `w` at the centre is at most `C`. -/
def cenConst (C : ℕ) (w : List ℤ) : Bool := ((List.range m).sublistsLen L).all fun s =>
  isZ (minorL L V s) || Nat.ble (extL L V w s).natAbs (C * (minorL L V s).natAbs)

/-- The check that the loop part of `w` is the combination of the lines with the coefficients
`c`. -/
def combOk (w c : List ℤ) : Bool := (List.range L).all fun a =>
  isZ (((List.range m).map fun i => c.getD i 0 * (vecL V i).getD a 0).sum - w.getD a 0)

/-- **The terms for the square root of the pairing** of a combination of the lines with itself. -/
def rhoL (c : List ℤ) : List NumTerm := (List.range m).filterMap fun i =>
  bif isZ (c.getD i 0) then none else some ⟨(c.getD i 0).natAbs, [], [i], 0⟩

/-! ### The bounds -/

variable {L m V} {x : Fin m → ℝ} {y : ℕ → ℝ}

theorem lval_sqTerms (hy : ∀ i, 0 < y i) {U : ℝ} (f : List ℕ → ℕ) (l : List (List ℕ)) :
    lval y U (sqTerms f l) = (l.map fun s => (f s : ℝ) * (s.map y).prod * U⁻¹).sum := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h2 : ((s ++ s).map fun i => √(y i)).prod = (s.map y).prod := by
      rw [List.map_append, List.prod_append, ← List.prod_map_mul]
      exact congrArg List.prod (List.map_congr_left fun i _ => Real.mul_self_sqrt (hy i).le)
    rw [List.map_cons, List.sum_cons, ← ih, sqTerms, List.filterMap_cons]
    by_cases h : f s = 0
    · simp [h, sqTerms]
    · have h1 : Nat.beq (f s) 0 = false := by
        rw [Bool.eq_false_iff]
        exact fun h' => h (Nat.eq_of_beq_eq_true h')
      simp only [h1, Bool.cond_false, lval, List.map_cons, List.sum_cons, NumTerm.val, h2,
        List.map_nil, List.prod_nil, mul_one, pow_one]
      rfl

theorem map_tupOf {A : Type*} {M : ℕ} {s : List ℕ} (hl : s.length = M) (f : ℕ → A) :
    s.map f = List.ofFn fun k : Fin M => f (tupOf M s k) := by
  subst hl
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.length_map] at h1
  simp [tupOf]

/-- The vectors of the lines. -/
def vecR (L m : ℕ) (V : List (List ℤ)) (i : Fin m) : Fin (L + 1) → ℝ := toVec L (vecL V i)

theorem minorL_eq {s : List ℕ} (hl : s.length = L) : (minorL L V s : ℝ) =
    (of fun k => loopVec (toVec L (vecL V (tupOf L s k)))).det := by
  rw [minorL, map_tupOf hl]
  exact detL_rows fun k => vecL V (tupOf L s k)

theorem extL_eq (w : List ℤ) {s : List ℕ} (hl : s.length = L) : (extL L V w s : ℝ) =
    (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ)
      (fun k => toVec L (vecL V (tupOf L s k))) (toVec L w))).det := by
  have h1 : (s.map fun i => rowL (L + 1) (vecL V i)) ++ [rowL (L + 1) w] =
      List.ofFn fun k : Fin (L + 1) => rowL (L + 1)
        ((Fin.snoc (α := fun _ => List ℤ) (fun k => vecL V (tupOf L s k)) w : _ → _) k) := by
    rw [List.ofFn_succ_last, map_tupOf hl]
    simp
  rw [extL, h1, detL_rows]
  refine congrArg det (Matrix.ext fun k j => ?_)
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [toVec]

theorem conL_eq {M : ℕ} (w : List ℤ) {s : List ℕ} (hl : s.length = M) :
    (conL (M + 1) V w s : ℝ) = (of (Fin.cons (loopVec (toVec (M + 1) w))
      fun k => loopVec (toVec (M + 1) (vecL V (tupOf M s k))))).det := by
  have h1 : rowL (M + 1) w :: s.map (fun i => rowL (M + 1) (vecL V i)) =
      List.ofFn fun k : Fin (M + 1) => rowL (M + 1)
        ((Fin.cons (α := fun _ => List ℤ) w (fun k => vecL V (tupOf M s k)) : _ → _) k) := by
    rw [List.ofFn_succ, map_tupOf hl]
    simp
  rw [conL, h1, detL_rows]
  refine congrArg det (Matrix.ext fun k j => ?_)
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [toVec, loopVec]

/-! ### Permutations of the rows -/

theorem abs_det_comp {n : ℕ} (f : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    |(of (f ∘ σ)).det| = |(of f).det| := by
  have h1 : of (f ∘ σ) = (of f).submatrix σ id := rfl
  rw [h1, det_permute, abs_mul]
  have h2 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h2, one_mul]

theorem abs_det_snoc_comp {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    |(of (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ) (f ∘ σ) w)).det| =
      |(of (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ) f w)).det| := by
  refine Eq.trans ?_ (abs_det_comp (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ) f w)
    ((finSuccEquivLast.trans σ.optionCongr).trans finSuccEquivLast.symm))
  refine congrArg (fun g => |det (of g)|) (funext fun k => ?_)
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp

theorem abs_det_cons_comp {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ) (w : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    |(of (Fin.cons w (f ∘ σ))).det| = |(of (Fin.cons w f)).det| := by
  refine Eq.trans ?_ (abs_det_comp (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) w f)
    (((finSuccEquiv n).trans σ.optionCongr).trans (finSuccEquiv n).symm))
  refine congrArg (fun g => |det (of g)|) (funext fun k => ?_)
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- The sum over the tuples of lines in the form of a list of terms. -/
theorem sum_prod_le_lval {M : ℕ} (hyx : ∀ i : Fin m, y i = x i) (hy : ∀ i, 0 < y i) {U : ℝ}
    (hU : 0 < U) {G : (Fin M → ℕ) → ℝ} (h0 : ∀ q, 0 ≤ G q)
    (hG : ∀ q, ¬ Function.Injective q → G q = 0)
    (hσ : ∀ q (σ : Equiv.Perm (Fin M)), G (q ∘ σ) = G q) {f : List ℕ → ℕ}
    (hf : ∀ s : List ℕ, s.length = M → (f s : ℝ) = G (tupOf M s)) {a : ℝ}
    (ha : M.factorial * (U * a) ≤ ∑ q : Fin M → Fin m, (∏ k, x (q k)) * G (fun k => q k)) :
    a ≤ lval y U (sqTerms f ((List.range m).sublistsLen M)) := by
  have hM : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have h1 := sum_tuple_le m M (F := fun q => (∏ k, y (q k)) * G q)
    (fun q => mul_nonneg (Finset.prod_nonneg fun k _ => (hy _).le) (h0 q))
    (fun q hq => by rw [hG q hq, mul_zero]) fun q σ => by
      rw [hσ]
      congr 1
      exact Equiv.prod_comp σ fun k => y (q k)
  simp only [hyx] at h1
  have h2 := le_of_mul_le_mul_left (ha.trans h1) hM
  rw [lval_sqTerms hy, ← mul_le_mul_iff_right₀ hU, ← List.sum_map_mul_left]
  refine h2.trans_eq (congrArg List.sum (List.map_congr_left fun s hs => ?_))
  have hl := (List.mem_sublistsLen.1 hs).2
  rw [hf s hl, map_tupOf hl, List.prod_ofFn]
  field_simp

section Bounds

/-- The quadratic form of the lines. -/
noncomputable def lineQ (L m : ℕ) (V : List (List ℤ)) (x : Fin m → ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := ∑ i, x i • vecMulVec (vecR L m V i) (vecR L m V i)

variable (hx : ∀ i, 0 < x i) (hyx : ∀ i : Fin m, y i = x i) (hy : ∀ i, 0 < y i)

include hx hyx hy

/-- **The value at the centre by monomials.** -/
theorem abs_centerVal_le_cenL (hU : 0 < (loopBlock (lineQ L m V x)).det) (w : List ℤ) :
    |centerVal (lineQ L m V x) (toVec L w)| ≤
      lval y (loopBlock (lineQ L m V x)).det (cenL L m V w) := by
  let G (q : Fin L → ℕ) : ℝ := |(of fun k => loopVec (toVec L (vecL V (q k)))).det| *
    |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ)
      (fun k => toVec L (vecL V (q k))) (toVec L w))).det|
  refine sum_prod_le_lval (M := L) (G := G) hyx hy hU (fun q => by positivity) (fun q hq => ?_)
    (fun q σ => ?_) (fun s hl => ?_) ?_
  · obtain ⟨a, b, h1, h2⟩ : ∃ a b, q a = q b ∧ a ≠ b := by
      simpa [Function.Injective] using hq
    have h3 : (of fun k => loopVec (toVec L (vecL V (q k)))).det = 0 :=
      det_zero_of_row_eq h2 (by funext c; simp [h1])
    simp only [G, h3, abs_zero, zero_mul]
  · exact congrArg₂ (· * ·) (abs_det_comp (fun k => loopVec (toVec L (vecL V (q k)))) σ)
      (abs_det_snoc_comp (fun k => toVec L (vecL V (q k))) (toVec L w) σ)
  · rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, minorL_eq hl, extL_eq w hl]
  · have hL : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
    rw [← abs_of_pos hL, ← abs_of_pos hU, ← abs_mul, ← abs_mul, det_mul_centerVal hU.ne', lineQ,
      factorial_mul_det_updateRow]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => (hx _).le)]
    rfl

/-- **The pairing by monomials.** -/
theorem abs_loopPair_le_pairL {M : ℕ} (hU : 0 < (loopBlock (lineQ (M + 1) m V x)).det)
    (w z : List ℤ) :
    |loopPair (lineQ (M + 1) m V x) (toVec (M + 1) w) (toVec (M + 1) z)| ≤
      lval y (loopBlock (lineQ (M + 1) m V x)).det (pairL (M + 1) m V w z) := by
  let D (w : List ℤ) (q : Fin M → ℕ) : ℝ := (of (Fin.cons (loopVec (toVec (M + 1) w))
    fun k => loopVec (toVec (M + 1) (vecL V (q k))))).det
  refine sum_prod_le_lval (M := M) (G := fun q => |D w q| * |D z q|) hyx hy hU
    (fun q => by positivity) (fun q hq => ?_) (fun q σ => ?_) (fun s hl => ?_) ?_
  · obtain ⟨a, b, h1, h2⟩ : ∃ a b, q a = q b ∧ a ≠ b := by
      simpa [Function.Injective] using hq
    have h3 : D w q = 0 := det_zero_of_row_eq (i := a.succ) (j := b.succ)
      (fun h => h2 (Fin.succ_injective _ h)) (by funext c; simp [h1])
    rw [h3, abs_zero, zero_mul]
  · have h (w : List ℤ) : |D w (q ∘ σ)| = |D w q| :=
      abs_det_cons_comp (fun k => loopVec (toVec (M + 1) (vecL V (q k)))) _ σ
    rw [h, h]
  · rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, conL_eq w hl, conL_eq z hl]
  · have hM : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
    have h1 : loopBlock (lineQ (M + 1) m V x) =
        ∑ i, x i • vecMulVec (loopVec (vecR (M + 1) m V i)) (loopVec (vecR (M + 1) m V i)) := by
      ext a b
      simp [lineQ, loopBlock, loopVec, Matrix.sum_apply, vecMulVec_apply]
    have h2 : (loopBlock (lineQ (M + 1) m V x)).det *
        loopPair (lineQ (M + 1) m V x) (toVec (M + 1) w) (toVec (M + 1) z) =
          loopVec (toVec (M + 1) w) ⬝ᵥ (loopBlock (lineQ (M + 1) m V x)).adjugate *ᵥ
            loopVec (toVec (M + 1) z) := by
      rw [loopPair, Matrix.inv_def, Matrix.smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv',
        smul_eq_mul, mul_inv_cancel_left₀ hU.ne']
    rw [← abs_of_pos hM, ← abs_of_pos hU, ← abs_mul, ← abs_mul, h2, h1, factorial_mul_adjugate]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => (hx _).le)]
    rfl

omit hyx hy in
/-- **The value at the centre by a constant.** -/
theorem abs_centerVal_le_of_cenConst (hU : 0 < (loopBlock (lineQ L m V x)).det) {C : ℕ}
    {w : List ℤ} (h : cenConst L m V C w = true) :
    |centerVal (lineQ L m V x) (toVec L w)| ≤ C := by
  refine abs_centerVal_le_of_bases (fun i => (hx i).le) rfl hU fun q hq => ?_
  have hinj : Function.Injective fun k => (q k : ℕ) := fun a b hab => by
    by_contra h2
    refine hq (det_zero_of_row_eq h2 ?_)
    have h3 : q a = q b := Fin.ext hab
    funext c
    simp [h3]
  obtain ⟨hs, σ, h1⟩ := exists_mem_sublistsLen q hinj
  generalize (List.range m).filter (fun i => decide (∃ k, (q k : ℕ) = i)) = s at hs h1
  have hl := (List.mem_sublistsLen.1 hs).2
  have h2 : |(of fun k => loopVec (vecR L m V (q k))).det| = |(minorL L V s : ℝ)| := by
    rw [minorL_eq hl, ← abs_det_comp (fun k => loopVec (toVec L (vecL V (tupOf L s k)))) σ]
    refine congrArg (fun f => |det (of f)|) (funext fun k => ?_)
    exact congrArg (fun i => loopVec (toVec L (vecL V i))) (congrFun h1 k)
  have h3 : |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ)
      (fun k => vecR L m V (q k)) (toVec L w))).det| = |(extL L V w s : ℝ)| := by
    rw [extL_eq w hl, ← abs_det_snoc_comp (fun k => toVec L (vecL V (tupOf L s k))) _ σ]
    refine congrArg (fun f => |det (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) f (toVec L w)))|)
      (funext fun k => ?_)
    exact congrArg (fun i => toVec L (vecL V i)) (congrFun h1 k)
  rw [h2, h3]
  have h4 := List.all_eq_true.1 h s hs
  rw [Bool.or_eq_true, isZ_eq, decide_eq_true_eq] at h4
  rcases h4 with h4 | h4
  · refine absurd ?_ hq
    rw [← abs_eq_zero, h2, h4]
    simp
  · have h5 : ((extL L V w s).natAbs : ℝ) ≤ C * (minorL L V s).natAbs := by
      exact_mod_cast Nat.le_of_ble_eq_true h4
    rwa [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h5

omit hy in
/-- **The square root of the pairing** of a combination of the lines with itself. -/
theorem sqrt_loopPair_le_rhoL (hU : 0 < (loopBlock (lineQ L m V x)).det) {w c : List ℤ}
    (h : combOk L m V w c = true) (U : ℝ) :
    √(loopPair (lineQ L m V x) (toVec L w) (toVec L w)) ≤ lval y U (rhoL m c) := by
  have hsum {A : Type} [AddCommMonoid A] (f : ℕ → A) :
      ((List.range m).map f).sum = ∑ i : Fin m, f i := by
    rw [← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp) fun k h1 h2 => by simp)
  have h1 : loopVec (toVec L w) = ∑ i : Fin m, (c.getD i 0 : ℝ) • loopVec (vecR L m V i) := by
    funext a
    have h2 := List.all_eq_true.1 h a (List.mem_range.2 a.2)
    rw [isZ_eq, decide_eq_true_eq, sub_eq_zero, hsum] at h2
    have h3 := congrArg (Int.cast (R := ℝ)) h2
    push_cast at h3
    simp only [loopVec, toVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecR]
    exact h3.symm
  refine (sqrt_loopPair_self_le_of_comb hx hU.ne' h1).trans (le_of_eq ?_)
  have h2 (l : List ℕ) : lval y U (l.filterMap fun i => bif isZ (c.getD i 0) then none else
      some (⟨(c.getD i 0).natAbs, [], [i], 0⟩ : NumTerm)) =
        (l.map fun i => |(c.getD i 0 : ℝ)| * (√(y i))⁻¹).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      by_cases h : c.getD i 0 = 0
      · rw [List.filterMap_cons_none (by rw [isZ_eq, decide_eq_true h, Bool.cond_true]), h]
        simp
      · rw [List.filterMap_cons_some (by rw [isZ_eq, decide_eq_false h, Bool.cond_false])]
        simp only [lval, List.map_cons, List.sum_cons, NumTerm.val, List.map_nil,
          List.prod_nil, List.prod_cons, mul_one, pow_zero, Nat.cast_natAbs, Int.cast_abs]
  rw [rhoL, h2, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hyx, Real.sqrt_eq_rpow, Real.rpow_neg (hx i).le]

end Bounds

end QED.DimReg.GaussCert
