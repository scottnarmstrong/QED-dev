/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracVal

/-!
# Values of a form as values of rational functions, and changes of the momenta

* `polyVal_eq_value`: **each form** whose lines are lines of `u` after a change of the momenta has
  the values `value u m d` of the rational functions of its labels;
* `subst R`: the change of the momenta `R` in the field; `value_subst`: **the value does not
  change** if `R` takes the lines in the denominator to lines.
-/

@[expose] public section

open Matrix Set QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open MvPolynomial (X C aeval monomial rename)

namespace QED.DimReg.Frac

variable {L N N' K : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}

/-! ### Values of a form -/

/-- A matrix that fixes the external momentum up to the sign. -/
structure FixExt (A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : Prop where
  last : ∀ j : Fin L, A (Fin.last L) j.castSucc = 0
  ext : A (Fin.last L) (Fin.last L) ^ 2 = 1

theorem FixExt.extSq {A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (h : FixExt A) :
    Aᵀ * extSq L * A = extSq L := by
  ext i j
  have h1 : (Aᵀ * QED.DimReg.extSq L * A) i j = A (Fin.last L) i * A (Fin.last L) j := by
    simp [QED.DimReg.extSq, Matrix.mul_apply, single_apply, ite_and]
  rw [h1]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [QED.DimReg.extSq, ← sq, h.ext]
    · simp [QED.DimReg.extSq, h.last, (Fin.castSucc_lt_last j).ne']
  · simp [QED.DimReg.extSq, h.last, (Fin.castSucc_lt_last i).ne']

theorem polyVal_sub_lines {E : GaussForm L K} {g : Fin N ↪ Fin K} {g' : Fin N' ↪ Fin K} {s : ℝ}
    (hv : E.Valued g d s) (hd : 0 < d) (h : E.Lines g s) (h' : E.Lines g' s)
    (hr : range g' ⊆ range g) {n : Fin K → ℤ} (hn : Off g' n) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n q = E.polyVal g' d s n q := by
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [(hv.val_sub hd h h' hr (n := fun b => n b - α b) fun b hb => ?_).1]
  have := hn b hb
  change n b - (α b : ℤ) ≤ 0
  omega

variable {E : GaussForm L K} {g : Fin N' ↪ Fin K} {f : Fin N' ↪ Fin N}
  {A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {Q : Fin K → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}

/-- The product over the lines `f` as a product over all lines. -/
theorem prod_extend (F : Fin N → ℤ → Fld L) (hF : ∀ i, F i 0 = 1) (n : Fin N' → ℤ) :
    ∏ i, F i (Function.extend f n 0 i) = ∏ i, F (f i) (n i) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map f)) (fun i _ hi => ?_),
    Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ => by rw [f.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    exact hF i

open Classical in
/-- **Values of a form.** The lines `g` of the form `E` are lines of `u` after the change `A` of the
momenta. The variable `h` of `E` is the quadratic form `Q h` and a constant. -/
theorem polyVal_eq_value (h : Shell u m) (hd : Irr d) (hd0 : 0 < d) (hA : FixExt A)
    (hdet : |(loopBlock A).det| = 1) (hQ : ∀ h, (Q h).IsSymm) (hB : ∀ h, E.B h = Aᵀ * Q h * A)
    (hline : ∀ i, Q (g i) = vecMulVec (u (f i)) (u (f i))) (hm : ∀ i, E.m (g i) = m (f i))
    (hb : ∃ b, IsBase (loopPart (u ∘ f)) b) {n : Fin K → ℤ} (hn : ∀ b ∉ range g, n b = 0)
    (q : MvPolynomial (Fin K) ℝ) : E.polyVal g d (-1) n q =
      value u m d (aeval (fun h => toFld L (quadP (Q h) + C (E.m h))) q *
        ∏ i, line u m (f i) ^ (-n (g i))) := by
  let g' : Fin N' ↪ Fin (N + Fintype.card (Pair L)) := f.trans (uniLines L N)
  have hr : range g' ⊆ range (uniLines L N) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hm' : (fun i => (uni u m).m (g' i)) = m ∘ f := funext fun i => uni_mass (f i)
  have hl' : (uni u m).Lines g' (-1) := OnShell.lines (u := u ∘ f) (g := g')
    (by rw [hm']; exact h.on.comp f) uni_symm (fun i => uni_line (f i)) hb (-1)
  have hv' : (uni u m).Valued g' d (-1) := OnShell.valued hd (u := u ∘ f) (g := g')
    (by rw [hm']; exact h.on.comp f) (by rw [hm']; exact h.signs.comp f.injective) uni_symm
      (fun i => uni_line (f i)) hb
  -- the change of the variables
  let Λ (b : Fin K) : Fin (N + Fintype.card (Pair L)) → ℝ :=
    if hb : b ∈ range g then Pi.single (g' hb.choose) 1 else
      Fin.addCases (fun _ => 0) fun j => coef (Q b) (pairs L j)
  let e (b : Fin K) : ℝ := if b ∈ range g then 0 else Q b (Fin.last L) (Fin.last L)
  let w (b : Fin K) : ℝ := if b ∈ range g then 0 else E.m b
  have hΛ (i : Fin N') : Λ (g i) = Pi.single (g' i) 1 := by
    have h1 : g i ∈ range g := ⟨i, rfl⟩
    simp only [Λ, dite_eq_left h1, g.injective h1.choose_spec]
  have hΛ1 {b : Fin K} (hb : b ∉ range g) (i : Fin N) : Λ b (uniLines L N i) = 0 := by
    simp only [Λ, dite_eq_right hb]
    simp [uniLines]
  have hΛ2 {b : Fin K} (hb : b ∉ range g) (p : Pair L) : Λ b (pairVar p) = coef (Q b) p := by
    simp only [Λ, dite_eq_right hb]
    simp [pairVar]
  have he {b : Fin K} (hb : b ∉ range g) : e b = Q b (Fin.last L) (Fin.last L) := ite_eq_right hb
  have hw {b : Fin K} (hb : b ∉ range g) : w b = E.m b := ite_eq_right hb
  have he0 (i : Fin N') : e (g i) = 0 := ite_eq_left ⟨i, rfl⟩
  have hw0 (i : Fin N') : w (g i) = 0 := ite_eq_left ⟨i, rfl⟩
  have hC : Change E (uni u m) g g' A Λ e w := by
    refine ⟨hA.last, hA.ext, hdet, fun b => ?_, fun b => ?_, fun i b => ?_, he0, hw0⟩
    · by_cases hb : b ∈ range g
      · obtain ⟨i, rfl⟩ := hb
        rw [hΛ, he0, zero_smul, add_zero, hB, hline]
        simp [Pi.single_apply, ite_smul, g']
      · have h1 : Q b = _ := eq_sum_coef (hQ b)
        rw [sum_uni, he hb, hB]
        simp only [hΛ1 hb, hΛ2 hb, zero_smul, Finset.sum_const_zero, zero_add, uni_pair]
        conv_lhs => rw [h1]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA.extSq]
    · by_cases hb : b ∈ range g
      · obtain ⟨i, rfl⟩ := hb
        rw [hΛ, hw0, hm]
        simp [Pi.single_apply, g']
      · rw [sum_uni, hw hb]
        simp [hΛ1 hb]
    · rw [hΛ, Pi.single_apply]
  have hcf {b : Fin K} (hb : b ∉ range g) : changeForm Λ (fun b => -1 * e b + w b) b =
      rename pairVar (quadP (Q b) + C (E.m b)) := by
    have h1 : rename (pairVar (N := N)) (quadP (Q b) + C (E.m b)) = _ := (map_add _ _ _).trans
      (congrArg₂ (· + ·) (rename_quadP (N := N) (hQ b)) (MvPolynomial.rename_C _ _))
    rw [h1, changeForm, sum_uni, he hb, hw hb]
    simp only [hΛ1 hb, hΛ2 hb, C.map_zero, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
      one_mul, MvPolynomial.C_add, add_assoc]
  -- both sides are linear
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [polyVal_add, hp, hq, map_add, add_mul, map_add]
  | monomial α r =>
    have h1 : (monomial α r : MvPolynomial (Fin K) ℝ) = r • monomial α 1 := by
      simp [MvPolynomial.smul_monomial]
    rw [h1, polyVal_smul, map_smul, smul_mul_assoc, map_smul]
    congr 1
    let ν (i : Fin N') : ℤ := n (g i) - α (g i)
    let n' : Fin N → ℤ := Function.extend f ν 0
    have hn' : ∀ b ∉ range g', lineLab (L := L) n' b = 0 := fun b hb => by
      rcases eq_line_or_pair b with ⟨j, rfl⟩ | ⟨p, rfl⟩
      · rw [lineLab_line]
        refine Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hb ⟨i, ?_⟩
        rw [← hi]
        rfl
      · exact lineLab_pair _ _
    have h2 := hC.val_eq hd0 hl' hv' (n := fun b => n b - α b) (fun b hb => by
      have := hn b hb
      change n b - (α b : ℤ) ≤ 0
      omega) (n' := lineLab n') (fun i => by
        change lineLab n' (uniLines L N (f i)) = _
        rw [lineLab_line]
        exact f.injective.extend_apply _ _ _) hn'
    have h3 : ∏ b with b ∉ range g, changeForm Λ (fun b => -1 * e b + w b) b ^
        (-(n b - (α b : ℤ))).toNat =
          rename pairVar (∏ b with b ∉ range g, (quadP (Q b) + C (E.m b)) ^ α b) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hb' := (Finset.mem_filter.1 hb).2
      have := hn b hb'
      rw [hcf hb', map_pow]
      congr 1
      omega
    rw [h3, ← polyVal_sub_lines (h.valued hd) hd0 (h.lines (-1)) hl' hr
      (fun b hb => (hn' b hb).le)] at h2
    rw [polyVal_monomial, Complex.ofReal_one, one_mul, h2]
    change word u m d n' _ = _
    rw [← value_word h hd]
    congr 1
    rw [prod_extend (fun i k => line u m i ^ (-k)) (by simp), MvPolynomial.aeval_monomial, map_one,
      one_mul, Finsupp.prod_fintype _ _ (by simp),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b => b ∈ range g)]
    have h4 : Finset.univ.filter (fun b => b ∈ range g) = Finset.univ.map g := by
      ext b; simp
    rw [h4, Finset.prod_map, mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hline, hm, ← lineP, ← line, ← zpow_natCast, ← zpow_add₀ (line_ne_zero h.on _)]
      congr 1
      simp only [ν]
      ring
    · simp only [map_prod, map_pow]

/-! ### Changes of the momenta -/

/-- The change `R` of the momenta in the scalar products. -/
noncomputable def substP (R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : Pol L →ₐ[ℝ] Pol L :=
  aeval fun p => ∑ i, ∑ j, C (R p.1.1 i * R p.1.2 j) * dotP i j

variable {R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}

theorem substP_dotP (hR : FixExt R) (a b : Fin (L + 1)) :
    substP R (dotP a b) = ∑ i, ∑ j, C (R a i * R b j) * dotP i j := by
  by_cases h : a = Fin.last L ∧ b = Fin.last L
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Fin.sum_univ_castSucc, hR.last, zero_mul, mul_zero, C.map_zero,
      Finset.sum_const_zero, zero_add, ← sq, hR.ext, C.map_one, one_mul, dotP_last]
    exact (substP R).commutes (-1)
  · rw [dotP, dite_eq_right h, substP, MvPolynomial.aeval_X]
    rcases le_total a b with h1 | h1
    · simp only [min_eq_left h1, max_eq_right h1]
    · simp only [min_eq_right h1, max_eq_left h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (R b j), dotP_comm]

theorem substP_quadP (hR : FixExt R) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    substP R (quadP Q) = quadP (Rᵀ * Q * R) := by
  have hC (r : ℝ) : substP R (C r) = C r := (substP R).commutes r
  simp only [quadP, map_sum, map_mul, hC, substP_dotP hR, Matrix.mul_apply, transpose_apply,
    Finset.mul_sum, Finset.sum_mul, map_sum C]
  have h1 (F : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → Pol L) :
      ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ b, ∑ a, F a b i j := by
    calc _ = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem quadP_single (a b : Fin (L + 1)) : quadP (single a b 1) = dotP a b := by
  rw [quadP, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc.symm]
  · simp
  · intro c _ hc; simp [hc.symm]
  · simp

theorem quadP_symUnit (p : Pair L) : quadP (symUnit p) = X p := by
  have h1 (r : ℝ) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : quadP (r • Q) = C r * quadP Q := by
    simp only [quadP, Matrix.smul_apply, smul_eq_mul, C.map_mul, Finset.mul_sum, mul_assoc]
  rw [symUnit, h1, quadP_add, quadP_single, quadP_single, dotP_comm p.1.2, dotP_pair, ← two_mul,
    ← mul_assoc, ← map_ofNat C 2, ← C.map_mul]
  norm_num

theorem substP_comp (hR : FixExt R) (hA : FixExt A) (h : R * A = 1) (q : Pol L) :
    substP A (substP R q) = q := by
  have h1 : (substP A).comp (substP R) = AlgHom.id ℝ (Pol L) := by
    refine MvPolynomial.algHom_ext fun p => ?_
    have h2 : (X p : Pol L) = quadP (single p.1.1 p.1.2 1) := by rw [quadP_single, dotP_pair]
    rw [AlgHom.comp_apply, h2, substP_quadP hR, substP_quadP hA, AlgHom.id_apply,
      show Aᵀ * (Rᵀ * single p.1.1 p.1.2 1 * R) * A = (R * A)ᵀ * single p.1.1 p.1.2 1 * (R * A) by
        rw [transpose_mul]; simp only [Matrix.mul_assoc], h]
    simp
  exact DFunLike.congr_fun h1 q

/-- **The change `R` of the momenta** in the field; the zero map on scalar products if `R` is not
invertible. -/
noncomputable def subst (R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (h : Function.Injective (substP R)) : Fld L →ₐ[ℝ] Fld L :=
  IsFractionRing.liftAlgHom (g := (toFld L).comp (substP R)) (toFld_injective.comp h)

theorem substP_injective (hR : FixExt R) (hA : FixExt A) (h : R * A = 1) :
    Function.Injective (substP R) :=
  Function.LeftInverse.injective (g := substP A) (substP_comp hR hA h)

variable {hi : Function.Injective (substP R)}

theorem subst_toFld (q : Pol L) : subst R hi (toFld L q) = toFld L (substP R q) :=
  IsFractionRing.lift_algebraMap (g := ((toFld L).comp (substP R)).toRingHom)
    (toFld_injective.comp hi) q

theorem subst_dot (hR : FixExt R) (a b : Fin (L + 1)) : subst R hi (dot a b) =
    ∑ i, ∑ j, algebraMap ℝ (Fld L) (R a i * R b j) * dot i j := by
  have hC (r : ℝ) : toFld L (C r) = algebraMap ℝ (Fld L) r := (toFld L).commutes r
  rw [dot, subst_toFld, substP_dotP hR]
  simp only [map_sum, map_mul (toFld L), hC, dot]

/-- The form of a line after a change of the momenta. -/
theorem vecMulVec_change (v : Fin (L + 1) → ℝ) :
    Rᵀ * vecMulVec v v * R = vecMulVec (v ᵥ* R) (v ᵥ* R) := by
  rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]

theorem subst_line (hR : FixExt R) {i j : Fin N}
    (h : vecMulVec (u i ᵥ* R) (u i ᵥ* R) = vecMulVec (u j) (u j)) (hm : m i = m j) :
    subst R hi (line u m i) = line u m j := by
  have hC (r : ℝ) : substP R (C r) = C r := (substP R).commutes r
  rw [line, subst_toFld, lineP, map_add, hC, substP_quadP hR, vecMulVec_change, h, hm, ← lineP,
    ← line]

/-- **The value does not change** under a change of the momenta that takes the lines `f` to the
lines `f'`, for each function whose denominator is a product of lines `f`. -/
theorem value_subst (h : Shell u m) (hd : Irr d) (hd0 : 0 < d) (hR : FixExt R) (hA : FixExt A)
    (hRA : R * A = 1) (hdet : |(loopBlock A).det| = 1) {f f' : Fin N' ↪ Fin N}
    (hf : ∀ i, vecMulVec (u (f i) ᵥ* R) (u (f i) ᵥ* R) = vecMulVec (u (f' i)) (u (f' i)))
    (hm : ∀ i, m (f i) = m (f' i)) (hb : ∃ b, IsBase (loopPart (u ∘ f)) b)
    (hb' : ∃ b, IsBase (loopPart (u ∘ f')) b) {x : Fld L} (hx : x ∈ reg u m (range f)) :
    value u m d (subst R hi x) = value u m d x := by
  classical
  obtain ⟨n, q, h1, rfl⟩ := exists_eq_of_mem h.on hx
  let g : Fin N' ↪ Fin (N + Fintype.card (Pair L)) := f.trans (uniLines L N)
  let ν : Fin (N + Fintype.card (Pair L)) → ℤ := lineLab fun i => (n i : ℤ)
  have hν : ∀ b ∉ range g, ν b = 0 := fun b hb => by
    rcases eq_line_or_pair b with ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp only [ν, lineLab_line]
      exact_mod_cast h1 j fun ⟨i, hi⟩ => hb ⟨i, by rw [← hi]; rfl⟩
    · exact lineLab_pair _ _
  have hν' (i : Fin N') : ν (g i) = n (f i) := lineLab_line _ _
  have hAR : A * R = 1 := mul_eq_one_comm.1 hRA
  have hfix1 : FixExt (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :=
    ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp⟩
  have hdet1 : |(loopBlock (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)).det| = 1 := by
    rw [show loopBlock (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) = 1 from
      submatrix_one _ (Fin.castSucc_injective L)]
    simp
  have e1 := polyVal_eq_value (E := uni u m) (g := g) (f := f) (Q := (uni u m).B) h hd hd0 hfix1
    hdet1 uni_symm (by simp) (fun i => uni_line (f i)) (fun i => uni_mass (f i)) hb hν
      (rename pairVar q)
  have e2 := polyVal_eq_value (E := uni u m) (g := g) (f := f') (A := A)
    (Q := fun b => Rᵀ * (uni u m).B b * R) h hd hd0 hA hdet
      (fun b => by simp [IsSymm, transpose_mul, (uni_symm b).eq, Matrix.mul_assoc])
      (fun b => by
        rw [show Aᵀ * (Rᵀ * (uni u m).B b * R) * A = (R * A)ᵀ * (uni u m).B b * (R * A) by
          rw [transpose_mul]; simp only [Matrix.mul_assoc], hRA]
        simp)
      (fun i => by
        change Rᵀ * (uni u m).B (uniLines L N (f i)) * R = _
        rw [uni_line, vecMulVec_change, hf])
      (fun i => (uni_mass (f i)).trans (hm i)) hb' hν (rename pairVar q)
  have h2 (F : Pair L → Pol L) (q : Pol L) :
      aeval (fun p => toFld L (F p)) q = toFld L (aeval F q) :=
    (MvPolynomial.comp_aeval_apply _ _ _).symm
  have h3 : aeval (fun p : Pair L => (X p : Pol L)) q = q := MvPolynomial.aeval_X_left_apply q
  have h4 : aeval (fun p : Pair L => quadP (Rᵀ * symUnit p * R)) q = substP R q := by
    rw [substP]
    congr 2
    funext p
    rw [← substP_quadP hR, quadP_symUnit, substP, MvPolynomial.aeval_X]
  rw [MvPolynomial.aeval_rename] at e1 e2
  simp only [Function.comp_def, uni_pair, uni_pair_mass, C.map_zero, add_zero, h2, quadP_symUnit,
    h3, h4, hν'] at e1 e2
  have h5 (k : Fin N → ℕ) (hk : ∀ i ∉ range f, k i = 0) (F : Fin N → ℕ → Fld L)
      (hF : ∀ i, F i 0 = 1) : ∏ i, F i (k i) = ∏ i, F (f i) (k (f i)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map f)) (fun i _ hi => ?_),
      Finset.prod_map]
    rw [hk i (by simpa using hi)]
    exact hF i
  rw [h5 n h1 (fun i k => line u m i ^ (-(k : ℤ))) (by simp), ← e1, e2, map_mul, subst_toFld,
    map_prod]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, subst_line hR (hf i) (hm i)]

end QED.DimReg.Frac

end
