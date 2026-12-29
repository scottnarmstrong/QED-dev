/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LabelIntegral
public import QED.DimReg.GaussNumeratorLine

/-!
# The quadratic form of the lines: its minimum and its centre

* `centerVal_sub_sq_le`: the value of a form at the centre by the Cauchy-Schwarz inequality, if the
  form is a combination of the lines;
* `abs_mul_centerVal_le`: the value of a line at the centre by monomials;
* `labDens_eq`: **the integrand of a label** at `p² = -(1 - t)`: the exponent is affine in `t`, and
  so is the numerator.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

variable {L m : ℕ}

/-- The quadratic form of the lines `u` with the parameters `x`. -/
def lineQ (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  ∑ i, x i • vecMulVec (u i) (u i)

/-- The weight of a label: the powers of the parameters and of the determinant at `d = 4`. -/
def wgt (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) *
    (loopBlock (lineQ u x)).det ^ (-2 : ℝ)

/-- The sum of the parameters of the electrons. -/
def mass (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : ℝ := ∑ i, u i (Fin.last L) ^ 2 * x i

variable {L m : ℕ}

/-- The Schur complement is the weighted sum of squares of the lines at the centre. -/
theorem schur_eq_sum_center_sq (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (h : (loopBlock (lineQ u x)).det ≠ 0) :
    schur (lineQ u x) = ∑ i, x i * centerVal (lineQ u x) (u i) ^ 2 := by
  let Q := lineQ u x
  let b : Fin L → ℝ := fun j => Q j.castSucc (Fin.last L)
  let z := (loopBlock Q)⁻¹ *ᵥ b
  have hb : b = ∑ i, (x i * u i (Fin.last L)) • QED.DimReg.loopVec (u i) := by
    funext j
    simp only [b, Q, lineQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Finset.sum_apply, Pi.smul_apply, QED.DimReg.loopVec, smul_eq_mul]
    exact sum_congr rfl fun i _ => by ring
  have hcross : b ⬝ᵥ z =
      ∑ i, x i * u i (Fin.last L) * (QED.DimReg.loopVec (u i) ⬝ᵥ z) := by
    rw [hb, sum_dotProduct]
    exact sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have hloop : b ⬝ᵥ z = ∑ i, x i * (QED.DimReg.loopVec (u i) ⬝ᵥ z) ^ 2 := by
    rw [← dotProduct_loopBlock_sum]
    change b ⬝ᵥ z = z ⬝ᵥ loopBlock Q *ᵥ z
    rw [show loopBlock Q *ᵥ z = b by
      rw [show z = (loopBlock Q)⁻¹ *ᵥ b from rfl, mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]]
    exact dotProduct_comm _ _
  have hlast : Q (Fin.last L) (Fin.last L) = ∑ i, x i * u i (Fin.last L) ^ 2 := by
    simp only [Q, lineQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, sq]
  change Q (Fin.last L) (Fin.last L) - b ⬝ᵥ z =
    ∑ i, x i * (u i (Fin.last L) - QED.DimReg.loopVec (u i) ⬝ᵥ z) ^ 2
  calc
    _ = Q (Fin.last L) (Fin.last L) - 2 * (b ⬝ᵥ z) + b ⬝ᵥ z := by ring
    _ = _ := by
      nth_rewrite 1 [hcross]
      rw [hlast, hloop, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring

/-- A linear combination of lines evaluates at the centre with the same coefficients. -/
theorem center_sub_eq_sum (u : Fin m → Fin (L + 1) → ℝ) (x c : Fin m → ℝ)
    (w : Fin (L + 1) → ℝ) (a : ℝ)
    (hw : ∀ j, w j = ∑ i, c i * u i j + if j = Fin.last L then a else 0) :
    centerVal (lineQ u x) w - a = ∑ i, c i * centerVal (lineQ u x) (u i) := by
  let z := (loopBlock (lineQ u x))⁻¹ *ᵥ fun j : Fin L => lineQ u x j.castSucc (Fin.last L)
  have hloop : QED.DimReg.loopVec w = ∑ i, c i • QED.DimReg.loopVec (u i) := by
    funext j
    simpa [QED.DimReg.loopVec, (Fin.castSucc_lt_last j).ne, Finset.sum_apply] using hw j.castSucc
  change w (Fin.last L) - QED.DimReg.loopVec w ⬝ᵥ z - a =
    ∑ i, c i * (u i (Fin.last L) - QED.DimReg.loopVec (u i) ⬝ᵥ z)
  rw [hw, ite_eq_left rfl, hloop, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, mul_sub, sum_sub_distrib]
  ring

/-- The value at the centre of a form `w` that is a combination of the lines, up to a
multiple `a` of the external momentum. For `w = 0` and `a = -1` this is a lower bound of `schur`. -/
theorem centerVal_sub_sq_le :
  ∀ (L m : ℕ) (u : Fin m → Fin (L + 1) → ℝ) (x c : Fin m → ℝ) (w : Fin (L + 1) → ℝ) (a : ℝ),
    (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
    (∀ j, w j = ∑ i, c i * u i j + if j = Fin.last L then a else 0) →
    0 ≤ schur (lineQ u x) ∧
      (centerVal (lineQ u x) w - a) ^ 2 ≤ schur (lineQ u x) * ∑ i, c i ^ 2 / x i := by
  intro L m u x c w a hx hp hw
  rw [center_sub_eq_sum u x c w a hw, schur_eq_sum_center_sq u x hp.det_pos.ne']
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _), ?_⟩
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (hx i).le (sq_nonneg _))
    (fun i _ => div_nonneg (sq_nonneg _) (hx i).le) (fun i _ => le_of_eq ?_)
  field_simp [(hx i).ne']

/-- The determinant of the rows of a tuple with the distinguished line appended. -/
private noncomputable def snocDet (u : Fin m → Fin (L + 1) → ℝ) (i : Fin m)
    (q : Fin L → Fin m) : ℝ :=
  (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun j => u (q j)) (u i))).det

/-- The weighted squared minor for a tuple of full length. -/
private noncomputable def tupleTerm (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (q : Fin (L + 1) → Fin m) : ℝ :=
  (∏ k, x (q k)) * (of fun k => u (q k)).det ^ 2

/-- Restricting the last row to line `i` gives the sum with that line appended. -/
private theorem sum_tuples_last (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (i : Fin m) :
    (∑ q : Fin (L + 1) → Fin m, if q (Fin.last L) = i then tupleTerm u x q else 0) =
      x i * ∑ q : Fin L → Fin m, (∏ k, x (q k)) * snocDet u i q ^ 2 := by
  rw [← (Fin.snocEquiv (fun _ => Fin m)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [ite_true, tupleTerm, Fin.prod_univ_castSucc, Fin.snocEquiv_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  change ((∏ k, x (q k)) * x i) * (of (u ∘ Fin.snoc q i)).det ^ 2 = _
  rw [Fin.comp_snoc, Function.comp_def, snocDet]
  ring

/-- Swapping two tuple positions preserves its weight and squared determinant. -/
private theorem sum_tuples_at (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) (i : Fin m)
    (j : Fin (L + 1)) :
    (∑ q : Fin (L + 1) → Fin m, if q j = i then tupleTerm u x q else 0) =
      ∑ q : Fin (L + 1) → Fin m, if q (Fin.last L) = i then tupleTerm u x q else 0 := by
  let e := Equiv.swap j (Fin.last L)
  rw [← (e.arrowCongr (Equiv.refl (Fin m))).sum_comp
    (fun q => if q j = i then tupleTerm u x q else 0)]
  refine sum_congr rfl fun q _ => ?_
  change (if q (e.symm j) = i then tupleTerm u x (q ∘ e.symm) else 0) = _
  have hj : e.symm j = Fin.last L := by simp [e]
  have hterm : tupleTerm u x (q ∘ e.symm) = tupleTerm u x q := by
    unfold tupleTerm
    rw [show (∏ k, x ((q ∘ e.symm) k)) = ∏ k, x (q k) from
      e.symm.prod_comp (fun k => x (q k))]
    congr 1
    rw [← sq_abs, ← sq_abs ((of fun k => u (q k)).det)]
    congr 1
    exact abs_det_submatrix_equiv_equiv e.symm (Equiv.refl _) (of fun k => u (q k))
  rw [hj, hterm]

/-- Full tuples contribute at most once to the sum over occurrences of a fixed line. -/
private theorem sum_tuples_occurrences_le (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i : Fin m) :
    (∑ j : Fin (L + 1), ∑ q : Fin (L + 1) → Fin m,
      if q j = i then tupleTerm u x q else 0) ≤ ∑ q, tupleTerm u x q := by
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  by_cases hd : (of fun k => u (q k)).det = 0
  · simp [tupleTerm, hd]
  have hq : Function.Injective q := by
    intro j k he
    by_contra hne
    exact hd (det_zero_of_row_eq hne (congrArg u he))
  by_cases hi : ∃ j, q j = i
  · obtain ⟨j, hj⟩ := hi
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => by
      exact ite_eq_right (fun he => hk (hq (he.trans hj.symm)))), ite_eq_left hj]
  · have hj : ∀ j, q j ≠ i := fun j he => hi ⟨j, he⟩
    simp only [hj, ite_false, sum_const_zero]
    exact mul_nonneg (prod_nonneg fun k _ => hx _) (sq_nonneg _)

/-- Cauchy–Binet bounds the fixed-line sum after accounting for every possible row position. -/
private theorem snoc_sum_le_det (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i : Fin m) :
    x i * (∑ q : Fin L → Fin m, (∏ k, x (q k)) * snocDet u i q ^ 2) ≤
      (L.factorial : ℝ) * (lineQ u x).det := by
  have hn : 0 < (L : ℝ) + 1 := by positivity
  have hdet : ((L : ℝ) + 1) * ((L.factorial : ℝ) * (lineQ u x).det) =
      ∑ q, tupleTerm u x q := by
    rw [← mul_assoc, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ]
    exact LineCone.factorial_mul_det u x
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [hdet, ← sum_tuples_last u x i]
  refine le_trans (le_of_eq ?_) (sum_tuples_occurrences_le u x hx i)
  calc
    _ = ∑ _ : Fin (L + 1),
        ∑ q : Fin (L + 1) → Fin m, if q (Fin.last L) = i then tupleTerm u x q else 0 := by
      simp [nsmul_eq_mul]
    _ = _ := sum_congr rfl fun j _ => (sum_tuples_at u x i j).symm

/-- For a line without the external momentum, the value at the centre times the parameter is
at most `C` times `schur`, if this holds for the determinants. -/
theorem abs_mul_centerVal_le :
  ∀ (L m : ℕ) (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) (i : Fin m) (C : ℝ),
    (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef → 0 ≤ C → u i (Fin.last L) = 0 →
    (∀ q : Fin L → Fin m, |(of fun k => QED.DimReg.loopVec (u (q k))).det| *
        |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) (u i))).det| ≤
      C * (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun k => u (q k)) (u i))).det ^ 2) →
    |x i * centerVal (lineQ u x) (u i)| ≤ C * schur (lineQ u x) := by
  intro L m u x i C hx hp hC _ hminor
  let Q := lineQ u x
  let W (q : Fin L → Fin m) := ∏ k, x (q k)
  let D (q : Fin L → Fin m) := (of fun k => QED.DimReg.loopVec (u (q k))).det
  have hdet : 0 < (loopBlock Q).det := hp.det_pos
  have hf : 0 < (L.factorial : ℝ) := by exact_mod_cast L.factorial_pos
  have hcenter : (L.factorial : ℝ) * ((loopBlock Q).det * centerVal Q (u i)) =
      ∑ q, W q * (D q * snocDet u i q) := by
    rw [det_mul_centerVal hdet.ne']
    exact factorial_mul_det_updateRow x u (u i)
  have hsum : |∑ q, W q * (D q * snocDet u i q)| ≤
      C * ∑ q, W q * snocDet u i q ^ 2 := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    have hW : 0 ≤ W q := prod_nonneg fun k _ => (hx (q k)).le
    rw [abs_mul, abs_of_nonneg hW, abs_mul, mul_left_comm C (W q)]
    exact mul_le_mul_of_nonneg_left (hminor q) hW
  have hschur : (loopBlock Q).det * schur Q = Q.det :=
    det_loopBlock_mul_schur (isSymm_sum_vecMulVec u x) hdet.ne'
  change |x i * centerVal Q (u i)| ≤ C * schur Q
  apply (mul_le_mul_iff_left₀ (mul_pos hf hdet)).mp
  calc
    _ = x i * |∑ q, W q * (D q * snocDet u i q)| := by
      rw [← hcenter]
      simp only [abs_mul, abs_of_pos hf, abs_of_pos hdet, abs_of_pos (hx i)]
      ring
    _ ≤ x i * (C * ∑ q, W q * snocDet u i q ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (hx i).le
    _ = C * (x i * ∑ q, W q * snocDet u i q ^ 2) := by rw [mul_left_comm]
    _ ≤ C * ((L.factorial : ℝ) * Q.det) :=
      mul_le_mul_of_nonneg_left (snoc_sum_le_det u x (fun j => (hx j).le) i) hC
    _ = _ := by rw [← hschur]; ring

/-- Zero extension leaves the quadratic form of exactly the selected lines. -/
private theorem label_form {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (z : ℝ)
    (x : Fin m → ℝ) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true) :
    ((P.sec k).form P.L z).Q (ext P k f x) = lineQ (P.vecs k ∘ f) x := by
  rw [ext, Q_extend, lineQ]
  exact sum_congr rfl fun i _ => congrArg (x i • ·) (Sec.form_line (hl i))

/-- The constant term of the selected lines is their external square weighted by the parameters. -/
private theorem label_mass {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (z : ℝ)
    (x : Fin m → ℝ)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    ∑ h, ext P k f x h * ((P.sec k).form P.L z).m h =
      mass (P.vecs k ∘ f) x := by
  rw [ext, sum_extend_mul, mass]
  refine sum_congr rfl fun i _ => ?_
  have ha : (((P.sec k).var (f i)).a : ℝ) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
    simpa only [Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ℝ)) (hm i).2
  rw [Sec.form_m]
  change x i * ((((P.sec k).var (f i)).a : ℝ) + ((P.sec k).var (f i)).b * z) = _
  rw [ha, (hm i).1, Int.cast_zero, zero_mul, add_zero, mul_comm]

/-- The integrand of a label at `p² = -(1 - t)`, for lines on the mass shell: the exponent is
`-(mass - schur) - t schur`, and the numerator is affine in `t`. -/
theorem labDens_eq :
  ∀ (P : Prob) (k m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ) (t : ℝ) (x : Fin m → ℝ),
    P.s₀ = 0 → P.s₁ = -1 → (∀ i, 0 < x i) →
    (∀ i, ((P.sec k).var (f i)).isLine P.L = true) →
    (∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) →
    (labDens P k f p none 4 (1 - t) x = wgt (P.vecs k ∘ f) p x *
      Real.exp (-(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x)) -
        t * schur (lineQ (P.vecs k ∘ f) x))) ∧
    ∀ b : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var b).a = 0 → ((P.sec k).var b).b = 0 →
      let Q := lineQ (P.vecs k ∘ f) x
      let v := toVec P.L ((P.sec k).var b).u
      let w := toVec P.L ((P.sec k).var b).v
      labDens P k f p (some b) 4 (1 - t) x = wgt (P.vecs k ∘ f) p x *
        ((2 * loopPair Q v w - centerVal Q v * centerVal Q w) +
          t * (centerVal Q v * centerVal Q w)) * Real.exp (-(mass (P.vecs k ∘ f) x - schur Q) -
            t * schur Q)
 := by
  intro P k m f p t x hs₀ hs₁ _ hl hm
  have hsq : P.sq (1 - t) = t - 1 := by rw [Prob.sq, hs₀, hs₁]; ring
  have hgauss (d : ℝ) :
      ((P.sec k).form P.L (1 - t)).gauss d (P.sq (1 - t)) (ext P k f x) =
        (loopBlock (lineQ (P.vecs k ∘ f) x)).det ^ (-d / 2) *
          Real.exp (-(mass (P.vecs k ∘ f) x - schur (lineQ (P.vecs k ∘ f) x)) -
            t * schur (lineQ (P.vecs k ∘ f) x)) := by
    rw [gauss, hsq, label_form f _ x hl, label_mass f _ x hm]
    congr 2
    ring
  constructor
  · rw [labDens, numFac, one_mul, hgauss, wgt]
    rw [show (-(4 : ℝ) / 2) = -2 by norm_num]
    ring
  · intro b ha hb
    dsimp only
    rw [labDens, numFac, hgauss, wgt, insFac, hsq, label_form f _ x hl,
      Sec.form_m, ha, hb]
    rw [show (-(4 : ℝ) / 2) = -2 by norm_num]
    push_cast
    ring

end

end QED.FourLoop.Ends

end
