/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.NumTerm

/-!
# The bound of one and two numerators by lists of monomials

* `PAlt`, `CAlt`: the possible bounds of a pairing and of a value at the centre, with their checks
  and their lists of terms;
* `PAlt.abs_le`, `CAlt.abs_le`: **these bounds**;
* `NumOne`, `NumTwo`: the choice of the bounds for one and for two numerators, with the lists of
  terms for the coefficients of the powers of `d - 4`;
* `NumOne.abs_le`, `NumTwo.abs_le`: the bounds of these coefficients;
* `two_mul_insFac`, `four_mul_ins`: the factors as polynomials in `d - 4`.
-/

@[expose] public section

open Matrix QED.DimReg.LineCone

namespace QED.DimReg.GaussCert

/-! ### Pairings and values at the centre -/

/-- A bound of a pairing. -/
inductive PAlt where
  /-- By monomials divided by the determinant. -/
  | mono
  /-- By the square roots, with the forms as combinations of the lines. -/
  | rep (c c' : List ℤ)

/-- A bound of a value at the centre. -/
inductive CAlt where
  /-- By a constant. -/
  | const (C : ℕ)
  /-- By monomials divided by the determinant. -/
  | mono
  /-- By the parameters of the lines with the external momentum: the form and these lines as
  combinations of the lines. -/
  | ext (c : List ℤ) (es : List (List ℤ))

variable (L m : ℕ) (V : List (List ℤ))

/-- The check of the bound of a pairing. -/
def PAlt.ok (w z : List ℤ) : PAlt → Bool
  | .mono => true
  | .rep c c' => combOk L m V w c && combOk L m V z c'

/-- The terms of the bound of a pairing. -/
def PAlt.terms (w z : List ℤ) : PAlt → List NumTerm
  | .mono => pairL L m V w z
  | .rep c c' => lmul (rhoL m c) (rhoL m c')

/-- The component of a line along the external momentum. -/
def extC (i : ℕ) : ℤ := (vecL V i).getD L 0

/-- The terms for the lines with the external momentum. -/
def extTerms (es : List (List ℤ)) : List NumTerm := (List.range m).flatMap fun i =>
  bif isZ (extC L V i) then [] else
    lmul [⟨(extC L V i).natAbs, [i, i], [], 0⟩] (rhoL m (es.getD i []))

/-- The check of the bound of a value at the centre. -/
def CAlt.ok (w : List ℤ) : CAlt → Bool
  | .const C => cenConst L m V C w
  | .mono => true
  | .ext c es => isZ (w.getD L 0) && (combOk L m V w c && (List.range m).all fun i =>
      isZ (extC L V i) || combOk L m V (vecL V i) (es.getD i []))

/-- The terms of the bound of a value at the centre. -/
def CAlt.terms (w : List ℤ) : CAlt → List NumTerm
  | .const C => [⟨C, [], [], 0⟩]
  | .mono => cenL L m V w
  | .ext c es => lmul (rhoL m c) (extTerms L m V es)

variable {L m V} {x : Fin m → ℝ} {y : ℕ → ℝ}

theorem lval_const (U : ℝ) (C : ℕ) : lval y U [⟨C, [], [], 0⟩] = C := by
  simp [lval, NumTerm.val]

theorem posDef_lineQ (hx : ∀ i, 0 < x i) (hU : 0 < (loopBlock (lineQ L m V x)).det) :
    (loopBlock (lineQ L m V x)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext a b
    exact (isSymm_sum_vecMulVec (vecR L m V) x).apply _ _
  · rw [star_trivial, lineQ, dotProduct_loopBlock_sum]
    refine (Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)).lt_of_ne fun h => hz ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hx i).le (sq_nonneg _)).1 h.symm
    refine eq_zero_of_mulVec_eq_zero hU.ne' ?_
    have h2 : loopBlock (lineQ L m V x) =
        ∑ i, x i • vecMulVec (loopVec (vecR L m V i)) (loopVec (vecR L m V i)) := by
      ext a b
      simp [lineQ, loopBlock, loopVec, Matrix.sum_apply, vecMulVec_apply]
    rw [h2, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h3 := (mul_eq_zero.1 (h1 i hi)).resolve_left (hx i).ne'
    rw [smul_mulVec, vecMulVec_mulVec, pow_eq_zero_iff two_ne_zero |>.1 h3]
    simp

section Bounds

variable (hx : ∀ i, 0 < x i) (hyx : ∀ i : Fin m, y i = x i) (hy : ∀ i, 0 < y i)
  (hU : 0 < (loopBlock (lineQ L m V x)).det)

include hx hyx hy hU

/-- **The bound of a pairing.** -/
theorem PAlt.abs_le {w z : List ℤ} {p : PAlt} (h : p.ok L m V w z = true) :
    |loopPair (lineQ L m V x) (toVec L w) (toVec L z)| ≤
      lval y (loopBlock (lineQ L m V x)).det (p.terms L m V w z) := by
  cases p with
  | mono =>
    cases L with
    | zero =>
      rw [loopPair, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
      exact lval_nonneg hU.le _
    | succ M => exact abs_loopPair_le_pairL hx hyx hy hU w z
  | rep c c' =>
    rw [PAlt.ok, Bool.and_eq_true] at h
    refine (abs_loopPair_le (isSymm_sum_vecMulVec _ _) (posDef_lineQ hx hU) _ _).trans ?_
    rw [PAlt.terms, lval_mul]
    exact mul_le_mul (sqrt_loopPair_le_rhoL hx hyx hU h.1 _) (sqrt_loopPair_le_rhoL hx hyx hU h.2 _)
      (Real.sqrt_nonneg _) (lval_nonneg hU.le _)

/-- **The bound of a value at the centre.** -/
theorem CAlt.abs_le {w : List ℤ} {p : CAlt} (h : p.ok L m V w = true) :
    |centerVal (lineQ L m V x) (toVec L w)| ≤
      lval y (loopBlock (lineQ L m V x)).det (p.terms L m V w) := by
  cases p with
  | const C =>
    rw [CAlt.terms, lval_const]
    exact abs_centerVal_le_of_cenConst hx hU h
  | mono => exact abs_centerVal_le_cenL hx hyx hy hU w
  | ext c es =>
    simp only [CAlt.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      isZ_eq, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine (abs_centerVal_le_of_ext hx (posDef_lineQ hx hU) (w := toVec L w) ?_).trans ?_
    · rw [toVec, Fin.val_last, h1, Int.cast_zero]
    rw [CAlt.terms, lval_mul]
    refine mul_le_mul (sqrt_loopPair_le_rhoL hx hyx hU h2 _) ?_ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hx i).le (Real.sqrt_nonneg _))) (lval_nonneg hU.le _)
    have h4 (l : List ℕ) (f : ℕ → List NumTerm) (U : ℝ) :
        lval y U (l.flatMap f) = (l.map fun i => lval y U (f i)).sum := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.flatMap_cons, lval_append, ih, List.map_cons, List.sum_cons]
    have h5 (f : ℕ → ℝ) : ((List.range m).map f).sum = ∑ i : Fin m, f i := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp) fun k h1 h2 => by simp)
    rw [extTerms, h4, h5]
    refine Finset.sum_le_sum fun i _ => ?_
    have h6 : vecR L m V i (Fin.last L) = extC L V i := by simp [vecR, toVec, extC]
    rw [h6]
    by_cases h7 : extC L V i = 0
    · rw [isZ_eq, decide_eq_true h7, Bool.cond_true, h7]
      simp [lval]
    · rw [isZ_eq, decide_eq_false h7, Bool.cond_false, lval_mul]
      have h8 := sqrt_loopPair_le_rhoL hx hyx hU ((h3 i i.2).resolve_left h7)
        (loopBlock (lineQ L m V x)).det
      have h9 : lval y (loopBlock (lineQ L m V x)).det
          [⟨(extC L V i).natAbs, [i, i], [], 0⟩] = |(extC L V i : ℝ)| * x i := by
        simp [lval, NumTerm.val, hyx, Real.mul_self_sqrt (hx i).le, Nat.cast_natAbs]
      rw [h9, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (hx i).le) (abs_nonneg _)

end Bounds

/-! ### One and two numerators -/

/-- The choice for one numerator `w w'`. -/
structure NumOne where
  /-- The pairing of the two forms. -/
  p : PAlt
  /-- The value of the first form at the centre. -/
  c : CAlt
  /-- The value of the second form at the centre. -/
  c' : CAlt

/-- The check of the choice. -/
def NumOne.ok (L m : ℕ) (V : List (List ℤ)) (w w' : List ℤ) (o : NumOne) : Bool :=
  o.p.ok L m V w w' && (o.c.ok L m V w && o.c'.ok L m V w')

/-- The terms for the part of twice the factor that does not contain `d - 4`. The constant of the
numerator is `a`. -/
def NumOne.main (L m : ℕ) (V : List (List ℤ)) (a : ℕ) (w w' : List ℤ) (o : NumOne) :
    List NumTerm :=
  ⟨2 * a, [], [], 0⟩ :: (lscale 4 (o.p.terms L m V w w') ++
    lscale 2 (lmul (o.c.terms L m V w) (o.c'.terms L m V w')))

/-- Twice the factor of one numerator at `d = 4` and `s = -1`. -/
noncomputable def oneMain (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (a : ℝ)
    (w w' : Fin (L + 1) → ℝ) : ℝ :=
  2 * a + (4 * loopPair Q w w' + -(2 * (centerVal Q w * centerVal Q w')))

/-- The pairings between two numerators, the part with the dimension. -/
noncomputable def crossP (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (w w' z z' : Fin (L + 1) → ℝ) : ℝ :=
  loopPair Q w z * loopPair Q w' z' + loopPair Q w z' * loopPair Q w' z

/-- The pairings between two numerators, the part with values at the centre. -/
noncomputable def crossC (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (w w' z z' : Fin (L + 1) → ℝ) : ℝ :=
  loopPair Q w z * (centerVal Q w' * centerVal Q z') +
    (loopPair Q w z' * (centerVal Q w' * centerVal Q z) +
      (loopPair Q w' z * (centerVal Q w * centerVal Q z') +
        loopPair Q w' z' * (centerVal Q w * centerVal Q z)))

/-- The choice for two numerators `w w'` and `z z'`. -/
structure NumTwo where
  /-- The first numerator. -/
  o : NumOne
  /-- The second numerator. -/
  o' : NumOne
  /-- The pairing of `w` and `z`. -/
  p₁ : PAlt
  /-- The pairing of `w` and `z'`. -/
  p₂ : PAlt
  /-- The pairing of `w'` and `z`. -/
  p₃ : PAlt
  /-- The pairing of `w'` and `z'`. -/
  p₄ : PAlt

namespace NumTwo

variable (L m : ℕ) (V : List (List ℤ)) (a a' : ℕ) (w w' z z' : List ℤ) (e : NumTwo)

/-- The check of the choice. -/
def ok : Bool :=
  e.o.ok L m V w w' && (e.o'.ok L m V z z' && (e.p₁.ok L m V w z && (e.p₂.ok L m V w z' &&
    (e.p₃.ok L m V w' z && e.p₄.ok L m V w' z'))))

/-- The terms of `crossP`. -/
def cp : List NumTerm :=
  lmul (e.p₁.terms L m V w z) (e.p₄.terms L m V w' z') ++
    lmul (e.p₂.terms L m V w z') (e.p₃.terms L m V w' z)

/-- The terms of `crossC`. -/
def cc : List NumTerm :=
  lmul (e.p₁.terms L m V w z) (lmul (e.o.c'.terms L m V w') (e.o'.c'.terms L m V z')) ++
    (lmul (e.p₂.terms L m V w z') (lmul (e.o.c'.terms L m V w') (e.o'.c.terms L m V z)) ++
      (lmul (e.p₃.terms L m V w' z) (lmul (e.o.c.terms L m V w) (e.o'.c'.terms L m V z')) ++
        lmul (e.p₄.terms L m V w' z') (lmul (e.o.c.terms L m V w) (e.o'.c.terms L m V z))))

/-- The terms for four times the factor, the part without `d - 4`. -/
def main₀ : List NumTerm :=
  lmul (e.o.main L m V a w w') (e.o'.main L m V a' z z') ++
    (lscale 4 (e.cp L m V w w' z z') ++ lscale 2 (e.cc L m V w w' z z'))

/-- The terms for the coefficient of `d - 4`. -/
def main₁ : List NumTerm :=
  lmul (e.o.main L m V a w w') (e.o'.p.terms L m V z z') ++
    (lmul (e.o.p.terms L m V w w') (e.o'.main L m V a' z z') ++ e.cp L m V w w' z z')

/-- The terms for the coefficient of `(d - 4)²`. -/
def main₂ : List NumTerm := lmul (e.o.p.terms L m V w w') (e.o'.p.terms L m V z z')

end NumTwo

theorem two_mul_insFac {K : ℕ} (E : GaussForm L K) (d a : ℝ) (w w' : Fin (L + 1) → ℝ)
    (z : Fin K → ℝ) : 2 * E.insFac d (-1) a w w' z =
      oneMain (E.Q z) a w w' + (d - 4) * loopPair (E.Q z) w w' := by
  rw [GaussForm.insFac, oneMain]
  ring

theorem four_mul_ins {K : ℕ} (E : GaussForm L K) (hE : ∀ h, (E.B h).IsSymm) (d a a' : ℝ)
    (w w' z z' : Fin (L + 1) → ℝ) (y : Fin K → ℝ) :
    4 * (E.insFac d (-1) a w w' y * E.insFac d (-1) a' z z' y + E.insCross d (-1) w w' z z' y) =
      (oneMain (E.Q y) a w w' * oneMain (E.Q y) a' z z' +
          (4 * crossP (E.Q y) w w' z z' + -(2 * crossC (E.Q y) w w' z z'))) +
        (d - 4) * ((oneMain (E.Q y) a w w' * loopPair (E.Q y) z z' +
          (loopPair (E.Q y) w w' * oneMain (E.Q y) a' z z' + crossP (E.Q y) w w' z z')) +
            (d - 4) * (loopPair (E.Q y) w w' * loopPair (E.Q y) z z')) := by
  have h1 := two_mul_insFac E d a w w' y
  have h2 := two_mul_insFac E d a' z z' y
  have hQ := GaussForm.isSymm_Q_of_symm hE y
  have h3 : 4 * (E.insFac d (-1) a w w' y * E.insFac d (-1) a' z z' y) =
      (2 * E.insFac d (-1) a w w' y) * (2 * E.insFac d (-1) a' z z' y) := by ring
  rw [mul_add, h3, h1, h2, GaussForm.insCross, crossP, crossC, loopPair_comm hQ z' w',
    loopPair_comm hQ z w']
  ring

section Choice

variable (hx : ∀ i, 0 < x i) (hyx : ∀ i : Fin m, y i = x i) (hy : ∀ i, 0 < y i)
  (hU : 0 < (loopBlock (lineQ L m V x)).det)

include hx hyx hy hU

/-- **The bound for one numerator.** -/
theorem NumOne.abs_le {a : ℕ} {w w' : List ℤ} {o : NumOne} (h : o.ok L m V w w' = true) :
    |oneMain (lineQ L m V x) a (toVec L w) (toVec L w')| ≤
      lval y (loopBlock (lineQ L m V x)).det (o.main L m V a w w') := by
  simp only [NumOne.ok, Bool.and_eq_true] at h
  have h1 := PAlt.abs_le hx hyx hy hU h.1
  have h2 := abs_mul_le_lval (CAlt.abs_le hx hyx hy hU h.2.1) (CAlt.abs_le hx hyx hy hU h.2.2)
  rw [NumOne.main, ← List.singleton_append, lval_append, lval_append, lval_const, lval_scale,
    lval_scale, oneMain]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ((abs_add_le _ _).trans ?_))
  · push_cast
    exact abs_of_nonneg (by positivity)
  · rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- **The bounds for two numerators.** -/
theorem NumTwo.abs_le {a a' : ℕ} {w w' z z' : List ℤ} {e : NumTwo}
    (h : e.ok L m V w w' z z' = true) :
    let Q := lineQ L m V x
    |oneMain Q a (toVec L w) (toVec L w') * oneMain Q a' (toVec L z) (toVec L z') +
      (4 * crossP Q (toVec L w) (toVec L w') (toVec L z) (toVec L z') +
        -(2 * crossC Q (toVec L w) (toVec L w') (toVec L z) (toVec L z')))| ≤
          lval y (loopBlock Q).det (e.main₀ L m V a a' w w' z z') ∧
    |oneMain Q a (toVec L w) (toVec L w') * loopPair Q (toVec L z) (toVec L z') +
      (loopPair Q (toVec L w) (toVec L w') * oneMain Q a' (toVec L z) (toVec L z') +
        crossP Q (toVec L w) (toVec L w') (toVec L z) (toVec L z'))| ≤
          lval y (loopBlock Q).det (e.main₁ L m V a a' w w' z z') ∧
    |loopPair Q (toVec L w) (toVec L w') * loopPair Q (toVec L z) (toVec L z')| ≤
      lval y (loopBlock Q).det (e.main₂ L m V w w' z z') := by
  intro Q
  simp only [NumTwo.ok, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have o1 := NumOne.abs_le hx hyx hy hU (a := a) h1
  have o2 := NumOne.abs_le hx hyx hy hU (a := a') h2
  simp only [NumOne.ok, Bool.and_eq_true] at h1 h2
  have q1 := PAlt.abs_le hx hyx hy hU h1.1
  have q2 := PAlt.abs_le hx hyx hy hU h2.1
  have c1 := CAlt.abs_le hx hyx hy hU h1.2.1
  have c2 := CAlt.abs_le hx hyx hy hU h1.2.2
  have c3 := CAlt.abs_le hx hyx hy hU h2.2.1
  have c4 := CAlt.abs_le hx hyx hy hU h2.2.2
  have p1 := PAlt.abs_le hx hyx hy hU h3
  have p2 := PAlt.abs_le hx hyx hy hU h4
  have p3 := PAlt.abs_le hx hyx hy hU h5
  have p4 := PAlt.abs_le hx hyx hy hU h6
  have hp : |crossP Q (toVec L w) (toVec L w') (toVec L z) (toVec L z')| ≤
      lval y (loopBlock Q).det (e.cp L m V w w' z z') :=
    abs_add_le_lval (abs_mul_le_lval p1 p4) (abs_mul_le_lval p2 p3)
  have hc : |crossC Q (toVec L w) (toVec L w') (toVec L z) (toVec L z')| ≤
      lval y (loopBlock Q).det (e.cc L m V w w' z z') :=
    abs_add_le_lval (abs_mul_le_lval p1 (abs_mul_le_lval c2 c4))
      (abs_add_le_lval (abs_mul_le_lval p2 (abs_mul_le_lval c2 c3))
        (abs_add_le_lval (abs_mul_le_lval p3 (abs_mul_le_lval c1 c4))
          (abs_mul_le_lval p4 (abs_mul_le_lval c1 c3))))
  refine ⟨abs_add_le_lval (abs_mul_le_lval o1 o2) (abs_add_le_lval ?_ ?_),
    abs_add_le_lval (abs_mul_le_lval o1 q2) (abs_add_le_lval (abs_mul_le_lval q1 o2) hp),
    abs_mul_le_lval q1 q2⟩
  · rw [lval_scale, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  · rw [lval_scale, abs_neg, abs_mul, abs_two]
    push_cast
    exact mul_le_mul_of_nonneg_left hc (by norm_num)

end Choice

end QED.DimReg.GaussCert
