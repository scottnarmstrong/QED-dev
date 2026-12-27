/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracForm

/-!
# Values as a linear map on the rational functions of the scalar products

`Fld L` is the field of rational functions in the scalar products of `L` loop momenta and the
external momentum. A numerator over powers of lines has a combination of values. This combination
depends only on the rational function (`word_line_mul`), so there is one linear map `value u m d`
with these values (`value_word`). Identities between integrands can then be used under `value`.

* `dot`, `line`: scalar products and lines in the field;
* `reg u m S`: the algebra of the functions whose denominators are lines of `S`;
* `value`, `value_word`: the linear map.
-/

@[expose] public section

open Matrix Set QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open MvPolynomial (X C)

namespace QED.DimReg.Frac

variable {L N : ℕ}

/-- The rational functions in the scalar products. -/
abbrev Fld (L : ℕ) := FractionRing (Pol L)

/-- A polynomial as an element of the field. -/
noncomputable def toFld (L : ℕ) : Pol L →ₐ[ℝ] Fld L := IsScalarTower.toAlgHom ℝ (Pol L) (Fld L)

theorem toFld_injective : Function.Injective (toFld L) := IsFractionRing.injective (Pol L) (Fld L)

/-- The scalar product of two momenta. -/
noncomputable def dot (a b : Fin (L + 1)) : Fld L := toFld L (dotP a b)

theorem dot_comm (a b : Fin (L + 1)) : dot a b = dot b a := by rw [dot, dotP_comm, dot]

theorem dot_last : dot (Fin.last L) (Fin.last L) = -1 := by
  rw [dot, dotP_last]
  simp

/-- A line as a rational function. -/
noncomputable def line (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (i : Fin N) : Fld L :=
  toFld L (lineP u m i)

variable {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}

theorem line_eq (i : Fin N) : line u m i =
    ∑ a, ∑ b, algebraMap ℝ (Fld L) (u i a * u i b) * dot a b + algebraMap ℝ (Fld L) (m i) := by
  have hC (r : ℝ) : toFld L (C r) = algebraMap ℝ (Fld L) r := (toFld L).commutes r
  simp only [line, lineP, quadP, map_add, map_sum, map_mul, hC, dot, vecMulVec_apply]

theorem lineP_ne_zero (h : OnShell u m) (i : Fin N) : lineP u m i ≠ 0 := fun h0 => by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.loop i)
  have hQ : (vecMulVec (u i) (u i)).IsSymm := by simp [IsSymm, transpose_vecMulVec]
  let p : Pair L := ⟨(j.castSucc, j.castSucc), le_rfl, (Fin.castSucc_lt_last j).ne⟩
  have h1 (x : Pair L → ℝ) : ∑ p, coef (vecMulVec (u i) (u i)) p * x p +
      (-vecMulVec (u i) (u i) (Fin.last L) (Fin.last L) + m i) = 0 := by
    have h2 := congrArg (MvPolynomial.eval x) h0
    rw [lineP, quadP_eq hQ] at h2
    simpa [add_assoc] using h2
  have h2 := h1 0
  have h3 := h1 (Pi.single p 1)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h2
  rw [h2, add_zero] at h3
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h3
  simp only [coef, p, ite_true, vecMulVec_apply, mul_self_eq_zero] at h3
  exact hj h3

theorem line_ne_zero (h : OnShell u m) (i : Fin N) : line u m i ≠ 0 :=
  (map_ne_zero_iff _ toFld_injective).2 (lineP_ne_zero h i)

/-! ### The linear map -/

theorem word_line_pow (h : Shell u m) (hd : Irr d) (n : Fin N → ℤ) (i : Fin N) (k : ℕ)
    (q : Pol L) : word u m d n (lineP u m i ^ k * q) = word u m d (n - Pi.single i (k : ℤ)) q := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, word_line_mul h hd, ih]
    congr 1
    rw [sub_sub, ← Pi.single_add]
    push_cast
    rw [add_comm (1 : ℤ)]

/-- **Lines in the numerator cancel.** -/
theorem word_prod_mul (h : Shell u m) (hd : Irr d) (n : Fin N → ℤ) (k : Fin N → ℕ) (q : Pol L) :
    word u m d n ((∏ i, lineP u m i ^ k i) * q) = word u m d (fun i => n i - k i) q := by
  classical
  have h1 (S : Finset (Fin N)) (n : Fin N → ℤ) : word u m d n ((∏ i ∈ S, lineP u m i ^ k i) * q) =
      word u m d (n - ∑ i ∈ S, Pi.single i (k i : ℤ)) q := by
    induction S using Finset.induction_on generalizing n with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, word_line_pow h hd, ih, sub_sub]
  rw [h1]
  congr 1
  rw [Finset.univ_sum_single fun i => (k i : ℤ)]
  rfl

/-- `word` as a linear map. -/
noncomputable def wordLin (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d : ℝ) (n : Fin N → ℤ) :
    Pol L →ₗ[ℝ] ℂ where
  toFun := word u m d n
  map_add' := word_add n
  map_smul' := word_smul n

/-- The combination of values depends only on the rational function. -/
theorem exists_value (h : Shell u m) (hd : Irr d) : ∃ V : Fld L →ₗ[ℝ] ℂ,
    ∀ (n : Fin N → ℤ) (q : Pol L), V (toFld L q * ∏ i, line u m i ^ (-n i)) = word u m d n q := by
  classical
  let F : ((Fin N → ℤ) →₀ Pol L) →ₗ[ℝ] Fld L := Finsupp.lsum ℝ fun n =>
    (LinearMap.mulRight ℝ (∏ i, line u m i ^ (-n i))) ∘ₗ (toFld L).toLinearMap
  let G : ((Fin N → ℤ) →₀ Pol L) →ₗ[ℝ] ℂ := Finsupp.lsum ℝ fun n => wordLin u m d n
  have hF (x : (Fin N → ℤ) →₀ Pol L) :
      F x = ∑ n ∈ x.support, toFld L (x n) * ∏ i, line u m i ^ (-n i) := by
    simp [F, Finsupp.lsum_apply, Finsupp.sum]
  have hG (x : (Fin N → ℤ) →₀ Pol L) : G x = ∑ n ∈ x.support, word u m d n (x n) := by
    simp [G, Finsupp.lsum_apply, Finsupp.sum, wordLin]
  have hker : LinearMap.ker F ≤ LinearMap.ker G := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    let M (i : Fin N) : ℤ := ∑ n ∈ x.support, |n i|
    have hM (n) (hn : n ∈ x.support) (i : Fin N) : n i ≤ M i := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun n : Fin N → ℤ => |n i|) (fun _ _ => abs_nonneg _) hn)
    let P (n : Fin N → ℤ) : Pol L := ∏ i, lineP u m i ^ (M i - n i).toNat
    have h1 (n) (hn : n ∈ x.support) : word u m d n (x n) = word u m d M (P n * x n) := by
      rw [word_prod_mul h hd]
      congr 1
      funext i
      have := hM n hn i
      omega
    have h2 : ∑ n ∈ x.support, P n * x n = 0 := by
      refine toFld_injective ?_
      rw [map_zero, map_sum, ← mul_zero (∏ i, line u m i ^ M i), ← hx, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [map_mul, map_prod, mul_comm, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hM n hn i
      rw [← zpow_add₀ (line_ne_zero h.on i), map_pow, ← zpow_natCast, ← line]
      congr 1
      omega
    have h3 := map_sum (wordLin u m d M) (fun n => P n * x n) x.support
    rw [h2, map_zero] at h3
    rw [hG, Finset.sum_congr rfl h1]
    exact h3.symm
  obtain ⟨V, hV⟩ := LinearMap.exists_extend
    (((LinearMap.ker F).liftQ G hker) ∘ₗ F.quotKerEquivRange.symm.toLinearMap)
  refine ⟨V, fun n q => ?_⟩
  let x : (Fin N → ℤ) →₀ Pol L := Finsupp.single n q
  have h1 : F x = toFld L q * ∏ i, line u m i ^ (-n i) := by
    simp [F, x, Finsupp.lsum_apply]
  have h2 : G x = word u m d n q := by
    exact (Finsupp.lsum_single ℝ _ n q).trans rfl
  have h3 := LinearMap.congr_fun hV ⟨F x, LinearMap.mem_range_self F x⟩
  have h4 : F.quotKerEquivRange.symm ⟨F x, LinearMap.mem_range_self F x⟩ =
      (LinearMap.ker F).mkQ x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h4, Submodule.mkQ_apply,
    Submodule.liftQ_apply, Submodule.subtype_apply] at h3
  rw [← h1, h3, h2]

open Classical in
/-- **The value of a rational function** of the scalar products, whose denominator is a product of
lines. -/
noncomputable def value (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d : ℝ) :
    Fld L →ₗ[ℝ] ℂ :=
  if h : ∃ V : Fld L →ₗ[ℝ] ℂ, ∀ (n : Fin N → ℤ) (q : Pol L),
    V (toFld L q * ∏ i, line u m i ^ (-n i)) = word u m d n q then h.choose else 0

theorem value_word (h : Shell u m) (hd : Irr d) (n : Fin N → ℤ) (q : Pol L) :
    value u m d (toFld L q * ∏ i, line u m i ^ (-n i)) = word u m d n q := by
  rw [value, dite_eq_left (exists_value h hd)]
  exact (exists_value h hd).choose_spec n q

/-! ### Functions with lines in the denominator -/

/-- **The functions whose denominators are lines of `S`.** -/
def reg (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (S : Set (Fin N)) :
    Subalgebra ℝ (Fld L) where
  carrier := {f | ∃ (n : Fin N → ℕ) (q : Pol L), (∀ i ∉ S, n i = 0) ∧
    f * ∏ i, line u m i ^ n i = toFld L q}
  mul_mem' := by
    rintro f g ⟨n, q, h1, h2⟩ ⟨n', q', h1', h2'⟩
    refine ⟨n + n', q * q', fun i hi => by simp [h1 i hi, h1' i hi], ?_⟩
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, ← h2, ← h2']
    ring
  add_mem' := by
    rintro f g ⟨n, q, h1, h2⟩ ⟨n', q', h1', h2'⟩
    refine ⟨n + n', q * ∏ i, lineP u m i ^ n' i + q' * ∏ i, lineP u m i ^ n i,
      fun i hi => by simp [h1 i hi, h1' i hi], ?_⟩
    have h3 (k : Fin N → ℕ) : toFld L (∏ i, lineP u m i ^ k i) = ∏ i, line u m i ^ k i := by
      simp only [map_prod, map_pow, line]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_add, map_mul, h3, ← h2, ← h2']
    ring
  algebraMap_mem' r := ⟨0, C r, fun _ _ => rfl, by simp⟩

variable {S : Set (Fin N)}

theorem toFld_mem (q : Pol L) : toFld L q ∈ reg u m S := ⟨0, q, fun _ _ => rfl, by simp⟩

theorem dot_mem (a b : Fin (L + 1)) : dot a b ∈ reg u m S := toFld_mem _

theorem line_mem (i : Fin N) : line u m i ∈ reg u m S := toFld_mem _

theorem line_inv_mem (h : OnShell u m) {i : Fin N} (hi : i ∈ S) : (line u m i)⁻¹ ∈ reg u m S := by
  classical
  refine ⟨Pi.single i 1, 1, fun j hj => Pi.single_eq_of_ne (fun e => hj (by rwa [e])) _, ?_⟩
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp [line_ne_zero h i]

theorem reg_mono {T : Set (Fin N)} (h : S ⊆ T) : reg u m S ≤ reg u m T :=
  fun _ ⟨n, q, h1, h2⟩ => ⟨n, q, fun i hi => h1 i fun h' => hi (h h'), h2⟩

/-- An element of `reg` as a numerator over powers of the lines. -/
theorem exists_eq_of_mem (h : OnShell u m) {f : Fld L} (hf : f ∈ reg u m S) :
    ∃ (n : Fin N → ℕ) (q : Pol L), (∀ i ∉ S, n i = 0) ∧
      f = toFld L q * ∏ i, line u m i ^ (-(n i : ℤ)) := by
  obtain ⟨n, q, h1, h2⟩ := hf
  refine ⟨n, q, h1, ?_⟩
  rw [← h2, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
  intro i _
  rw [← zpow_natCast, ← zpow_add₀ (line_ne_zero h i), add_neg_cancel, zpow_zero]

/-- **Two linear maps on `reg`** agree if they agree on monomials over powers of the lines. -/
theorem linear_ext (h : OnShell u m) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {F G : Fld L →ₗ[ℝ] W} (hFG : ∀ (n : Fin N → ℕ) (α : Pair L →₀ ℕ), (∀ i ∉ S, n i = 0) →
      F (toFld L (MvPolynomial.monomial α 1) * ∏ i, line u m i ^ (-(n i : ℤ))) =
        G (toFld L (MvPolynomial.monomial α 1) * ∏ i, line u m i ^ (-(n i : ℤ))))
    {f : Fld L} (hf : f ∈ reg u m S) : F f = G f := by
  obtain ⟨n, q, h1, rfl⟩ := exists_eq_of_mem h hf
  clear hf
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, map_add, hp, hq]
  | monomial α r =>
    have h2 : (MvPolynomial.monomial α r : Pol L) = r • MvPolynomial.monomial α 1 := by
      simp [MvPolynomial.smul_monomial]
    rw [h2, map_smul, smul_mul_assoc, map_smul, map_smul, hFG n α h1]

end QED.DimReg.Frac

end
