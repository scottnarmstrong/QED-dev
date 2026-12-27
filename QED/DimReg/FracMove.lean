/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracChange
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Integration by parts for rational functions of the scalar products

* `derivFld`: a derivation of the polynomials as a derivation of the field;
* `shift j a`: the derivation of the change `k j ↦ k j + ε k a` of a loop momentum;
* `value_shift`: **integration by parts**. The value of `shift j a x` is `-d` times the value of
  `x` if `a = j`, and `0` otherwise.
-/

@[expose] public section

open Matrix Set QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open MvPolynomial (X C monomial rename)

namespace QED.DimReg.Frac

variable {L N : ℕ}

/-! ### Derivations of the field -/

/-- A derivation as a homomorphism to the dual numbers. -/
noncomputable def dualHom (D : Derivation ℝ (Pol L) (Pol L)) : Pol L →+* DualNumber (Fld L) where
  toFun q := TrivSqZeroExt.inl (toFld L q) + TrivSqZeroExt.inr (toFld L (D q))
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext
    · simp
    · simp [mul_comm]
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

theorem isUnit_dualHom (D : Derivation ℝ (Pol L) (Pol L)) (y : nonZeroDivisors (Pol L)) :
    IsUnit (dualHom D y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have h : toFld L y ≠ 0 := (map_ne_zero_iff _ toFld_injective).2 (nonZeroDivisors.ne_zero y.2)
  simpa [dualHom] using h

/-- The homomorphism of the field to the dual numbers. -/
noncomputable def dualFld (D : Derivation ℝ (Pol L) (Pol L)) : Fld L →+* DualNumber (Fld L) :=
  IsLocalization.lift (M := nonZeroDivisors (Pol L)) (isUnit_dualHom D)

theorem dualFld_toFld (D : Derivation ℝ (Pol L) (Pol L)) (q : Pol L) :
    dualFld D (toFld L q) = dualHom D q := IsLocalization.lift_eq _ q

theorem fst_dualFld (D : Derivation ℝ (Pol L) (Pol L)) (x : Fld L) : (dualFld D x).fst = x := by
  have h : (TrivSqZeroExt.fstHom ℝ (Fld L) (Fld L)).toRingHom.comp (dualFld D) =
      RingHom.id (Fld L) := IsFractionRing.ringHom_ext (A := Pol L) fun q => by
    change (dualFld D (toFld L q)).fst = toFld L q
    rw [dualFld_toFld]
    simp [dualHom]
  exact DFunLike.congr_fun h x

/-- **A derivation of the polynomials as a derivation of the field.** -/
noncomputable def derivFld (D : Derivation ℝ (Pol L) (Pol L)) : Derivation ℝ (Fld L) (Fld L) :=
  Derivation.mk'
    { toFun := fun x => (dualFld D x).snd
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        have h : dualFld D (algebraMap ℝ (Fld L) r) =
            TrivSqZeroExt.inl (algebraMap ℝ (Fld L) r) := by
          have h1 : algebraMap ℝ (Fld L) r = toFld L (C r) := ((toFld L).commutes r).symm
          rw [h1, dualFld_toFld]
          simp [dualHom, MvPolynomial.derivation_C]
        rw [Algebra.smul_def, map_mul, h]
        simp [Algebra.smul_def] }
    fun x y => by simp [fst_dualFld, mul_comm]

theorem derivFld_toFld (D : Derivation ℝ (Pol L) (Pol L)) (q : Pol L) :
    derivFld D (toFld L q) = toFld L (D q) := by
  change (dualFld D (toFld L q)).snd = _
  rw [dualFld_toFld]
  simp [dualHom]

/-- The derivative of a product of powers. -/
theorem deriv_prod_zpow (D : Derivation ℝ (Fld L) (Fld L)) {ι : Type*} (S : Finset ι)
    {θ : ι → Fld L} (hθ : ∀ i, θ i ≠ 0) (n : ι → ℤ) : D (∏ i ∈ S, θ i ^ n i) =
      ∑ h ∈ S, (n h : Fld L) * (D (θ h) * (θ h)⁻¹) * ∏ i ∈ S, θ i ^ n i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, zpow_sub_one₀ (hθ a), Finset.mul_sum,
      add_comm]
    congr 1
    · simp only [zsmul_eq_mul, smul_eq_mul]
      ring
    · exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Shifts of a loop momentum -/

/-- The derivation of `k j ↦ k j + ε k a` on polynomials. -/
noncomputable def shiftP (j : Fin L) (a : Fin (L + 1)) : Derivation ℝ (Pol L) (Pol L) :=
  MvPolynomial.mkDerivation ℝ fun p => (if p.1.1 = j.castSucc then dotP a p.1.2 else 0) +
    if p.1.2 = j.castSucc then dotP p.1.1 a else 0

theorem shiftP_dotP (j : Fin L) (a b c : Fin (L + 1)) : shiftP j a (dotP b c) =
    (if b = j.castSucc then dotP a c else 0) + if c = j.castSucc then dotP b a else 0 := by
  by_cases h : b = Fin.last L ∧ c = Fin.last L
  · obtain ⟨rfl, rfl⟩ := h
    rw [dotP_last, MvPolynomial.derivation_C, ite_eq_right (Fin.castSucc_lt_last j).ne',
      ite_eq_right (Fin.castSucc_lt_last j).ne', add_zero]
  · rw [dotP, dite_eq_right h, shiftP, MvPolynomial.mkDerivation_X]
    rcases le_total b c with h1 | h1
    · simp only [min_eq_left h1, max_eq_right h1]
    · simp only [min_eq_right h1, max_eq_left h1]
      rw [add_comm, dotP_comm c a, dotP_comm a b]

/-- The matrix of `k j ↦ k a`. -/
noncomputable def shiftMat (j : Fin L) (a : Fin (L + 1)) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  single j.castSucc a 1

theorem shiftP_quadP (j : Fin L) (a : Fin (L + 1)) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    shiftP j a (quadP Q) = quadP (Q * shiftMat j a + (shiftMat j a)ᵀ * Q) := by
  have h1 (b c : Fin (L + 1)) : (Q * shiftMat j a) b c = if c = a then Q b j.castSucc else 0 := by
    split_ifs with h
    · simp [shiftMat, h]
    · simp [shiftMat, Matrix.mul_apply, Ne.symm h]
  have h2 (b c : Fin (L + 1)) : ((shiftMat j a)ᵀ * Q) b c =
      if b = a then Q j.castSucc c else 0 := by
    split_ifs with h
    · simp [shiftMat, h]
    · simp [shiftMat, Matrix.mul_apply, Ne.symm h]
  simp only [quadP, Matrix.add_apply, h1, h2, C.map_add, add_mul, Finset.sum_add_distrib, map_sum,
    Derivation.leibniz, MvPolynomial.derivation_C, add_zero, smul_eq_mul, shiftP_dotP,
    mul_add, apply_ite C, C.map_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  simp

/-- **The derivation** of `k j ↦ k j + ε k a` on the field. -/
noncomputable def shift (j : Fin L) (a : Fin (L + 1)) : Derivation ℝ (Fld L) (Fld L) :=
  derivFld (shiftP j a)

theorem shift_dot (j : Fin L) (a b c : Fin (L + 1)) : shift j a (dot b c) =
    (if b = j.castSucc then dot a c else 0) + if c = j.castSucc then dot b a else 0 := by
  rw [shift, dot, derivFld_toFld, shiftP_dotP, map_add]
  split_ifs <;> simp [dot]

/-! ### Integration by parts -/

variable {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}

/-- The variables of the form in the field. -/
noncomputable def varF (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ)
    (h : Fin (N + Fintype.card (Pair L))) : Fld L :=
  toFld L (quadP ((uni u m).B h) + C ((uni u m).m h))

theorem varF_line (i : Fin N) : varF u m (uniLines L N i) = line u m i := by
  rw [varF, uni_line, uni_mass, line, lineP]

theorem varF_pair (p : Pair L) : varF u m (pairVar p) = toFld L (X p) := by
  rw [varF, uni_pair, uni_pair_mass, quadP_symUnit, C.map_zero, add_zero]

theorem varF_ne_zero (h : OnShell u m) (b) : varF u m b ≠ 0 := by
  rcases eq_line_or_pair b with ⟨i, rfl⟩ | ⟨p, rfl⟩
  · rw [varF_line]; exact line_ne_zero h i
  · rw [varF_pair]; exact (map_ne_zero_iff _ toFld_injective).2 (MvPolynomial.X_ne_zero p)

/-- A product over the variables of the form. -/
theorem prod_uni {V : Type*} [CommMonoid V] (F : Fin (N + Fintype.card (Pair L)) → V) :
    ∏ h, F h = (∏ i, F (uniLines L N i)) * ∏ p, F (pairVar p) := by
  rw [Fin.prod_univ_add, ← (pairs L).symm.prod_comp]
  rfl

/-- **The value of a label** of the form is the value of the product of its variables. -/
theorem val_uni (h : Shell u m) (hd : Irr d) {ν : Fin (N + Fintype.card (Pair L)) → ℤ}
    (hν : Off (uniLines L N) ν) : (uni u m).val (uniLines L N) d (-1) ν =
      value u m d (∏ b, varF u m b ^ (-ν b)) := by
  classical
  let n (i : Fin N) : ℤ := ν (uniLines L N i)
  let α : Pair L →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => (-ν (pairVar p)).toNat
  have h1 : ν = fun b => lineLab n b - (α.mapDomain pairVar) b := by
    funext b
    rcases eq_line_or_pair b with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · rw [lineLab_line, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ =>
        pairVar_notMem p ⟨i, hp.symm⟩]
      simp [n]
    · have := hν _ (pairVar_notMem p)
      rw [lineLab_pair, Finsupp.mapDomain_apply_of_injective pairVar_injective]
      simp only [α, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
  have h2 : word u m d n (monomial α 1) = (uni u m).val (uniLines L N) d (-1) ν := by
    rw [word, MvPolynomial.rename_monomial, polyVal_monomial, Complex.ofReal_one, one_mul, ← h1]
  rw [← h2, ← value_word h hd, prod_uni, mul_comm]
  congr 2
  · exact Finset.prod_congr rfl fun i _ => by rw [varF_line]
  · rw [MvPolynomial.monomial_eq, C.map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    have := hν _ (pairVar_notMem p)
    rw [varF_pair, map_pow, ← zpow_natCast]
    congr 1
    simp only [α, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega

/-- The coefficients of the move. -/
noncomputable def moveC (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (j : Fin L)
    (a : Fin (L + 1)) (h b : Fin (N + Fintype.card (Pair L))) : ℝ :=
  Fin.addCases (fun _ => 0) (fun p => coef ((uni u m).B h * shiftMat j a +
    (shiftMat j a)ᵀ * (uni u m).B h) (pairs L p)) b

theorem moveC_line (j : Fin L) (a : Fin (L + 1)) (h) (i : Fin N) :
    moveC u m j a h (uniLines L N i) = 0 := by simp [moveC, uniLines]

theorem moveC_pair (j : Fin L) (a : Fin (L + 1)) (h) (p : Pair L) :
    moveC u m j a h (pairVar p) = coef ((uni u m).B h * shiftMat j a +
      (shiftMat j a)ᵀ * (uni u m).B h) p := by simp [moveC, pairVar]

theorem move_symm (j : Fin L) (a : Fin (L + 1)) (h) : ((uni u m).B h * shiftMat j a +
    (shiftMat j a)ᵀ * (uni u m).B h).IsSymm := by
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    (uni_symm (u := u) (m := m) h).eq]
  exact add_comm _ _

/-- The change of a loop momentum as a move. -/
theorem move_shift (j : Fin L) (a : Fin (L + 1)) : (uni u m).Move (shiftMat j a) (moveC u m j a)
    (fun h => ((uni u m).B h * shiftMat j a + (shiftMat j a)ᵀ * (uni u m).B h) (Fin.last L)
      (Fin.last L)) 0 := by
  refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
  · simp [shiftMat, (Fin.castSucc_lt_last j).ne]
  · rw [sum_uni]
    simp only [moveC_line, moveC_pair, zero_smul, Finset.sum_const_zero, zero_add, uni_pair]
    exact eq_sum_coef (move_symm j a h)
  · rw [sum_uni]
    simp [moveC_line]

/-- The derivative of a variable of the form. -/
theorem shift_varF (j : Fin L) (a : Fin (L + 1)) (h) : shift j a (varF u m h) =
    ∑ b, algebraMap ℝ (Fld L) (moveC u m j a h b) * varF u m b + algebraMap ℝ (Fld L)
      (-1 * ((uni u m).B h * shiftMat j a + (shiftMat j a)ᵀ * (uni u m).B h) (Fin.last L)
        (Fin.last L)) := by
  have hC (r : ℝ) : toFld L (C r) = algebraMap ℝ (Fld L) r := (toFld L).commutes r
  rw [shift, varF, derivFld_toFld, map_add, MvPolynomial.derivation_C, add_zero, shiftP_quadP,
    quadP_eq (move_symm j a h), sum_uni]
  simp only [moveC_line, moveC_pair, varF_pair, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
    map_add, map_sum, map_mul (toFld L), hC, neg_one_mul]

/-- **Integration by parts.** -/
theorem value_shift (h : Shell u m) (hd : Irr d) (j : Fin L) (a : Fin (L + 1)) {x : Fld L}
    (hx : x ∈ reg u m univ) : value u m d (shift j a x) =
      -((if a = j.castSucc then d else 0 : ℝ) • value u m d x) := by
  classical
  let F : Fld L →ₗ[ℝ] ℂ := value u m d ∘ₗ (shift j a).toLinearMap
  let G : Fld L →ₗ[ℝ] ℂ := -((if a = j.castSucc then d else 0 : ℝ) • value u m d)
  suffices F x = G x from this
  refine linear_ext h.on (fun n α _ => ?_) hx
  let ν (b) : ℤ := lineLab (fun i => (n i : ℤ)) b - (α.mapDomain (pairVar (N := N))) b
  have hνl (i : Fin N) : ν (uniLines L N i) = n i := by
    simp only [ν]
    rw [lineLab_line, Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ =>
      pairVar_notMem p ⟨i, hp.symm⟩]
    simp
  have hνp (p : Pair L) : ν (pairVar p) = -α p := by
    simp only [ν]
    rw [lineLab_pair, Finsupp.mapDomain_apply_of_injective pairVar_injective, zero_sub]
  have hν : Off (uniLines L N) ν := fun b hb => by
    rcases eq_line_or_pair b with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact absurd ⟨i, rfl⟩ hb
    · rw [hνp]; omega
  have h1 : toFld L (monomial α 1) * ∏ i, line u m i ^ (-(n i : ℤ)) =
      ∏ b, varF u m b ^ (-ν b) := by
    rw [prod_uni, mul_comm]
    simp only [hνl, hνp, varF_line, varF_pair, neg_neg, zpow_natCast]
    rw [MvPolynomial.monomial_eq, C.map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp
  rw [h1]
  have h2 := (move_shift (u := u) (m := m) j a).relation
    (by simp [shiftMat, (Fin.castSucc_lt_last j).ne])
      (h.lines (-1)) (h.valued hd) hν
  have h3 : ∑ i : Fin L, shiftMat j a i.castSucc i.castSucc = if a = j.castSucc then 1 else 0 := by
    split_ifs with h
    · simp [shiftMat, h, single_apply]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [shiftMat, single_apply, ite_eq_right]
      rintro ⟨h4, h5⟩
      exact h (h5.trans h4.symm)
  -- one term of the relation
  have h4 (b : Fin (N + Fintype.card (Pair L))) (hb : ν b ≠ 0) (c : Fin _ → ℤ)
      (hc : ∀ b, 0 ≤ c b) : (uni u m).val (uniLines L N) d (-1) (ν + Pi.single b 1 - c) =
        value u m d ((varF u m b)⁻¹ * (∏ b, varF u m b ^ (-ν b)) * ∏ b, varF u m b ^ c b) := by
    rw [val_uni h hd fun b' hb' => ?_]
    · congr 1
      have h5 : (varF u m b)⁻¹ = ∏ b', varF u m b' ^ (-(Pi.single b 1 : _ → ℤ) b') := by
        rw [Finset.prod_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
        simp
      rw [h5, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b' _ => ?_
      have h6 := varF_ne_zero h.on b'
      rw [← zpow_add₀ h6, ← zpow_add₀ h6]
      congr 1
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    · have h5 := hν b' hb'
      have h6 := hc b'
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
      split_ifs with h7
      · subst h7; omega
      · omega
  set x := ∏ b, varF u m b ^ (-ν b)
  have h5 : shift j a x = -∑ h, (ν h : ℝ) • (∑ b, moveC u m j a h b •
      ((varF u m h)⁻¹ * x * varF u m b) + (-1 * ((uni u m).B h * shiftMat j a +
        (shiftMat j a)ᵀ * (uni u m).B h) (Fin.last L) (Fin.last L)) • ((varF u m h)⁻¹ * x)) := by
    simp only [x]
    rw [deriv_prod_zpow _ _ (varF_ne_zero h.on), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [shift_varF]
    have h6 : ∑ b', moveC u m j a b b' • ((varF u m b)⁻¹ * (∏ b, varF u m b ^ (-ν b)) *
        varF u m b') = (varF u m b)⁻¹ * (∏ b, varF u m b ^ (-ν b)) *
          ∑ b', algebraMap ℝ (Fld L) (moveC u m j a b b') * varF u m b' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by rw [Algebra.smul_def]; ring
    rw [h6]
    simp only [Algebra.smul_def, map_intCast]
    push_cast
    ring
  have h6 : F x = -(uni u m).moveSum (uniLines L N) d (-1) (moveC u m j a) (fun h =>
      ((uni u m).B h * shiftMat j a + (shiftMat j a)ᵀ * (uni u m).B h) (Fin.last L)
        (Fin.last L)) 0 ν := by
    change value u m d (shift j a x) = _
    rw [h5, map_neg, map_sum, moveSum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_add, map_sum, Complex.real_smul, Complex.ofReal_intCast]
    by_cases hb : ν b = 0
    · simp [hb]
    congr 2
    · refine Finset.sum_congr rfl fun b' _ => ?_
      rw [h4 b hb (Pi.single b' 1) fun i => by
        rw [Pi.single_apply]; split_ifs <;> simp, map_smul, Complex.real_smul]
      congr 3
      rw [Finset.prod_eq_single b' (fun i _ hi => by simp [hi]) (by simp)]
      simp
    · have h7 := h4 b hb 0 fun _ => le_rfl
      simp only [sub_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at h7
      rw [h7, map_smul, Complex.real_smul]
      simp
  rw [h6, ← h2, h3, val_uni h hd hν]
  change _ = -((if a = j.castSucc then d else 0 : ℝ) • value u m d x)
  rw [Complex.real_smul]
  split_ifs <;> simp [x]

end QED.DimReg.Frac

end
