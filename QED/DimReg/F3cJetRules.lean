/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetFamily
import QED.DimReg.OrthantFTC

/-!
# Multiplication and derivative rules for the jets of a family with numerators

For the label `n` of a `JetFamily`, nonpositive off the face, `jetT n d λ` is the functional
`m ↦ (-1)^k (1/∏Γ(ν)) ∫ x^(ν-1) (∂^k m)` on symbols, with `k = -n` off the face and
`(ν, d) = (n + λ w, d + 2 h λ)` on the face. In all `K` variables alike, with `ν_b = n_b` off the
face:

* `jetT_X_mul`: `T(n; x_a m) = ν_a T(n + e_a; m)`;
* `eventually_jetT_jetDer`: `T(n; ∂_a m) = -T(n - e_a; m)` for `re λ` large;
* `eventually_jetT_jetKer`: `T(n; (P s + z + s ∂_s) m) = 0`, `z = d/2`, for `re λ` large;
* `eventually_jetIline_eq`: the normalized integral `jetIline n d` is
  `Γ(d/2) / Γ(Lp d/2 - |ν|) · T(n; 1)` for `re λ` large.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane poch Irr analyticAt_poch
  inv_Gamma_eq_poch eventually_re_gt eventuallyEq_nhdsNE_of_atRe mul_inv_Gamma_add_one)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

namespace JetFamily

open LineFamily (natZ)

variable (A : JetFamily N K)

/-! ### The integral of a symbol on the face -/

open Classical in
/-- The continued integral `∫ x^(ν-1) m` over the face, `ν = n + λ w`. -/
noncomputable def jetInt (n : Fin N → ℤ) (d l : ℂ) : JetSym K →ₗ[ℂ] ℂ :=
  jetLin fun α => if A.OnFace α then
    fallC (-(lineD A.F.h d l / 2)) (α none) *
      A.F.Jline (n + natZ (A.faceExp α)) (d + 2 * α none) l else 0

/-- The integrand of `jetInt`. -/
noncomputable def jetIntegrand (n : Fin N → ℤ) (d l : ℂ) (m : JetSym K) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (lineNu A.F.w n l i - 1)) *
    jetEv A.P (lineD A.F.h d l / 2) (fun k => (mellinZeroExtend A.g x k : ℂ)) m

open Classical in
theorem jetIntegrand_eq (n : Fin N → ℤ) (d l : ℂ) (m : JetSym K) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : A.jetIntegrand n d l m x = ∑ α ∈ m.support, m.coeff α *
      (if A.OnFace α then fallC (-(lineD A.F.h d l / 2)) (α none) *
        lpIntegrand (fun x => A.F.S.G.eval x) (lineNu A.F.w (n + natZ (A.faceExp α)) l)
          (lineD A.F.h (d + 2 * α none) l) x else 0) := by
  have hx' := mem_posOrthant.mp hx
  rw [jetIntegrand, jetEv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hp : (∏ b, (mellinZeroExtend A.g x b : ℂ) ^ α (some b)) =
      if A.OnFace α then ∏ i, (x i : ℂ) ^ A.faceExp α i else 0 := by
    have h := congrArg (fun t : ℝ => (t : ℂ))
      (prod_pow_mellinZeroExtend A.g x fun b => α (some b))
    simp only [ofReal_prod, ofReal_pow, apply_ite (fun t : ℝ => (t : ℂ)), ofReal_zero] at h
    exact h.trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)
  rw [hp, A.face]
  by_cases hα : A.OnFace α
  · rw [ite_eq_left hα, ite_eq_left hα]
    have h1 (i : Fin N) : (x i : ℂ) ^ (lineNu A.F.w (n + natZ (A.faceExp α)) l i - 1) =
        (x i : ℂ) ^ (lineNu A.F.w n l i - 1) * (x i : ℂ) ^ A.faceExp α i := by
      rw [show lineNu A.F.w (n + natZ (A.faceExp α)) l i - 1 =
          lineNu A.F.w n l i - 1 + (A.faceExp α i : ℕ) by simp [lineNu, natZ]; ring,
        cpow_add _ _ (ofReal_ne_zero.mpr (hx' i).ne'), cpow_natCast]
    simp only [lpIntegrand, h1, Finset.prod_mul_distrib]
    rw [show -(lineD A.F.h (d + 2 * α none) l / 2) = -(lineD A.F.h d l / 2) - (α none : ℂ) by
      simp only [lineD]; ring]
    ring
  · rw [ite_eq_right hα, ite_eq_right hα]
    ring

theorem eventually_jetInt (n : Fin N → ℤ) (d : ℂ) (m : JetSym K) : ∀ᶠ l in atRe,
    IntegrableOn (A.jetIntegrand n d l m) (posOrthant N) ∧
      ∫ x in posOrthant N, A.jetIntegrand n d l m x = A.jetInt n d l m := by
  classical
  have h := (eventually_all_finite m.support.finite_toSet).2 fun α _ =>
    A.F.eventually_Jline_eq (n + natZ (A.faceExp α)) (d + 2 * α none)
  filter_upwards [h] with l hl
  have hi : ∀ α ∈ m.support, IntegrableOn (fun x => m.coeff α *
      (if A.OnFace α then fallC (-(lineD A.F.h d l / 2)) (α none) *
        lpIntegrand (fun x => A.F.S.G.eval x) (lineNu A.F.w (n + natZ (A.faceExp α)) l)
          (lineD A.F.h (d + 2 * α none) l) x else 0)) (posOrthant N) := by
    intro α hα
    by_cases h' : A.OnFace α
    · simp only [h', ite_true]
      exact ((hl α hα).1.const_mul _).const_mul _
    · simp only [h', ite_false, mul_zero]
      exact integrableOn_zero
  constructor
  · refine (integrableOn_congr_fun (fun x hx => A.jetIntegrand_eq n d l m hx)
      (measurableSet_posOrthant N)).2 ?_
    exact integrable_finsetSum _ hi
  · rw [setIntegral_congr_fun (measurableSet_posOrthant N) fun x hx =>
      A.jetIntegrand_eq n d l m hx, integral_finsetSum _ hi, jetInt, jetLin_apply]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_const_mul]
    by_cases h' : A.OnFace α
    · simp only [h', ite_true]
      rw [integral_const_mul, ← (hl α hα).2, lpIntegral]
    · simp only [h', ite_false, integral_zero]

theorem jetInt_X_face (n : Fin N → ℤ) (d l : ℂ) (i : Fin N) (m : JetSym K) :
    A.jetInt n d l (X (some (A.g i)) * m) = A.jetInt (n + Pi.single i 1) d l m := by
  classical
  induction m using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial α c =>
    rw [X, monomial_mul_monomial, one_mul, jetInt, jetInt, jetLin_monomial, jetLin_monomial]
    have h1 : A.OnFace (Finsupp.single (some (A.g i)) 1 + α) ↔ A.OnFace α := by
      refine forall₂_congr fun b hb => ?_
      have : some (A.g i) ≠ some b := fun h => hb ⟨i, Option.some.inj h⟩
      simp [this]
    have h2 : n + natZ (A.faceExp (Finsupp.single (some (A.g i)) 1 + α)) =
        n + Pi.single i 1 + natZ (A.faceExp α) := by
      funext j
      simp only [Pi.add_apply, natZ, faceExp, Finsupp.add_apply, Finsupp.single_apply,
        Option.some.injEq, A.g.injective.eq_iff, Pi.single_apply, eq_comm (a := j)]
      split_ifs <;> push_cast <;> ring
    simp only [h1, h2, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add]

theorem jetInt_X_off (n : Fin N → ℤ) (d l : ℂ) {b : Fin K} (hb : b ∉ Set.range A.g)
    (m : JetSym K) : A.jetInt n d l (X (some b) * m) = 0 := by
  classical
  induction m using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial α c =>
    rw [X, monomial_mul_monomial, one_mul, jetInt, jetLin_monomial, ite_eq_right, mul_zero]
    intro h
    simpa using h b hb

theorem eval_face_pos {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    eval (fun k => (mellinZeroExtend A.g x k : ℂ)) A.P ∈ slitPlane := by
  rw [A.face]
  exact ofReal_mem_slitPlane.mpr (A.F.pos x hx)

theorem eventually_jetInt_jetKer (n : Fin N → ℤ) (d : ℂ) (m : JetSym K) : ∀ᶠ l in atRe,
    A.jetInt n d l (jetKer A.P (lineD A.F.h d l / 2) m) = 0 := by
  filter_upwards [A.eventually_jetInt n d (jetC A.P * jetS * m), A.eventually_jetInt n d m,
    A.eventually_jetInt n d (jetS * pderiv none m)] with l h1 h2 h3
  have he : jetKer A.P (lineD A.F.h d l / 2) m = jetC A.P * jetS * m +
      (lineD A.F.h d l / 2) • m + jetS * pderiv none m := by
    rw [jetKer, smul_eq_C_mul]
  have hz : ∀ x ∈ posOrthant N, A.jetIntegrand n d l (jetC A.P * jetS * m) x +
      (lineD A.F.h d l / 2) * A.jetIntegrand n d l m x +
      A.jetIntegrand n d l (jetS * pderiv none m) x = 0 := by
    intro x hx
    have h := jetEv_jetKer A.P (lineD A.F.h d l / 2) (slitPlane_ne_zero (A.eval_face_pos hx)) m
    rw [he, map_add, map_add, map_smul, smul_eq_mul] at h
    simp only [jetIntegrand]
    linear_combination (∏ i, (x i : ℂ) ^ (lineNu A.F.w n l i - 1)) * h
  rw [he, map_add, map_add, map_smul, smul_eq_mul, ← h1.2, ← h2.2, ← h3.2, ← integral_const_mul,
    ← integral_add h1.1 (h2.1.const_mul _)]
  refine (integral_add (h1.1.add (h2.1.const_mul _)) h3.1).symm.trans ?_
  exact (setIntegral_congr_fun (measurableSet_posOrthant N) hz).trans (by simp)

theorem update_mellinZeroExtend (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    (fun k => (mellinZeroExtend A.g (Function.update x i t) k : ℂ)) =
      Function.update (fun k => (mellinZeroExtend A.g x k : ℂ)) (A.g i) (t : ℂ) := by
  funext k
  by_cases hk : k ∈ Set.range A.g
  · obtain ⟨j, rfl⟩ := hk
    rw [mellinZeroExtend_apply]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (A.g.injective.ne hj),
        mellinZeroExtend_apply]
  · rw [mellinZeroExtend_off _ _ hk, Function.update_of_ne fun h => hk ⟨i, h.symm⟩,
      mellinZeroExtend_off _ _ hk]

theorem jetIntegrand_lower (n : Fin N → ℤ) (d l : ℂ) (i : Fin N) (m : JetSym K)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    A.jetIntegrand (n - Pi.single i 1) d l m x = (x i : ℂ)⁻¹ * A.jetIntegrand n d l m x := by
  have hx' := mem_posOrthant.mp hx
  have h (j : Fin N) : (x j : ℂ) ^ (lineNu A.F.w (n - Pi.single i 1) l j - 1) =
      (if j = i then (x i : ℂ)⁻¹ else 1) * (x j : ℂ) ^ (lineNu A.F.w n l j - 1) := by
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, show lineNu A.F.w (n - Pi.single j 1) l j - 1 =
        -1 + (lineNu A.F.w n l j - 1) by simp [lineNu]; ring,
        cpow_add _ _ (ofReal_ne_zero.mpr (hx' j).ne'), cpow_neg_one]
    · simp [lineNu, hj]
  simp only [jetIntegrand, h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true, mul_assoc]

/-- **Integration by parts** in a variable of the face. -/
theorem eventually_jetInt_jetDer (n : Fin N → ℤ) (d : ℂ) (i : Fin N) (m : JetSym K) :
    ∀ᶠ l in atRe, A.jetInt n d l (jetDer A.P (A.g i) m) =
      -(lineNu A.F.w n l i - 1) * A.jetInt (n - Pi.single i 1) d l m := by
  filter_upwards [A.eventually_jetInt n d (jetDer A.P (A.g i) m),
    A.eventually_jetInt (n - Pi.single i 1) d m] with l h1 h2
  have h := integral_posOrthant_eq_zero_of_hasDerivAt i (φ := A.jetIntegrand n d l m)
    (φ' := fun x => (lineNu A.F.w n l i - 1) * A.jetIntegrand (n - Pi.single i 1) d l m x +
      A.jetIntegrand n d l (jetDer A.P (A.g i) m) x) (fun x hx => ?_)
    ((h2.1.const_mul _).add h1.1) ?_
  · rw [integral_add (h2.1.const_mul _) h1.1, integral_const_mul, h1.2, h2.2] at h
    linear_combination h
  · have hx' := mem_posOrthant.mp hx
    set R : ℂ := ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ (lineNu A.F.w n l j - 1)
    set c : ℂ := lineNu A.F.w n l i - 1
    have hfun : (fun t => A.jetIntegrand n d l m (Function.update x i t)) = fun t : ℝ =>
        ((t : ℂ) ^ c * R) * jetEv A.P (lineD A.F.h d l / 2)
          (Function.update (fun k => (mellinZeroExtend A.g x k : ℂ)) (A.g i) (t : ℂ)) m := by
      funext t
      rw [jetIntegrand, A.update_mellinZeroExtend, ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ i), Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hxi : (x i : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (hx' i)
    have hA := (((hasDerivAt_id' (x i : ℂ)).cpow_const (c := c) hxi).mul_const R)
    have hB := hasDerivAt_jetEv A.P (lineD A.F.h d l / 2) (A.eval_face_pos hx) (A.g i) m
    rw [mellinZeroExtend_apply] at hB
    have hu : Function.update (fun k => (mellinZeroExtend A.g x k : ℂ)) (A.g i) (x i : ℂ) =
        fun k => (mellinZeroExtend A.g x k : ℂ) := by
      rw [← A.update_mellinZeroExtend, Function.update_eq_self]
    have hAB := (hA.fun_mul hB).comp_ofReal
    rw [hfun]
    refine hAB.congr_deriv ?_
    have h0 : (x i : ℂ) ≠ 0 := slitPlane_ne_zero hxi
    have h1 : (x i : ℂ) ^ (c - 1) = (x i : ℂ)⁻¹ * (x i : ℂ) ^ c := by
      rw [show c - 1 = -1 + c by ring, cpow_add _ _ h0, cpow_neg_one]
    rw [hu, A.jetIntegrand_lower n d l i m hx, h1, jetIntegrand, jetIntegrand,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [c, R]
    ring
  · refine h2.1.congr_fun (fun x hx => ?_) (measurableSet_posOrthant N)
    rw [A.jetIntegrand_lower n d l i m hx, real_smul, ofReal_inv]

/-! ### The functional at a label -/

/-- The label is nonpositive off the face. -/
def Off (n : Fin K → ℤ) : Prop := ∀ b ∉ Set.range A.g, n b ≤ 0

open Classical in
/-- The order of the derivative off the face. -/
noncomputable def offPart (n : Fin K → ℤ) (b : Fin K) : ℕ :=
  if b ∈ Set.range A.g then 0 else negPart n b

/-- The exponents `ν = n + λ w`, with `w = 0` off the face. -/
noncomputable def nuAll (n : Fin K → ℤ) (l : ℂ) (b : Fin K) : ℂ :=
  n b + lineFaceSlope A.g A.F.w b * l

theorem nuAll_face (n : Fin K → ℤ) (l : ℂ) (i : Fin N) :
    A.nuAll n l (A.g i) = lineNu A.F.w (n ∘ A.g) l i := by
  simp [nuAll, lineNu]

theorem nuAll_off (n : Fin K → ℤ) (l : ℂ) {b : Fin K} (hb : b ∉ Set.range A.g) :
    A.nuAll n l b = n b := by
  simp [nuAll, lineFaceSlope_off _ _ _ hb]

theorem sum_nuAll (n : Fin K → ℤ) (l : ℂ) :
    ∑ b, A.nuAll n l b = ∑ b, (n b : ℂ) + ∑ i, A.F.w i * l := by
  classical
  simp only [nuAll, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map A.g)) (fun b _ hb => by
    rw [lineFaceSlope_off _ _ _ (by simpa using hb)]; simp), Finset.sum_map]
  simp

/-- The functional `m ↦ (-1)^k (1/∏Γ(ν)) ∫ x^(ν-1) ∂^k m` at the label `n`. -/
noncomputable def jetT (n : Fin K → ℤ) (d l : ℂ) : JetSym K →ₗ[ℂ] ℂ :=
  ((-1) ^ (∑ b, A.offPart n b) * ∏ i, (Gamma (lineNu A.F.w (n ∘ A.g) l i))⁻¹) •
    (A.jetInt (n ∘ A.g) d l).comp (jetPow A.P (A.offPart n))

theorem jetT_apply (n : Fin K → ℤ) (d l : ℂ) (m : JetSym K) : A.jetT n d l m =
    (-1) ^ (∑ b, A.offPart n b) * (∏ i, (Gamma (lineNu A.F.w (n ∘ A.g) l i))⁻¹) *
      A.jetInt (n ∘ A.g) d l (jetPow A.P (A.offPart n) m) := rfl

theorem add_single_comp (n : Fin K → ℤ) (i : Fin N) (c : ℤ) :
    (n + Pi.single (A.g i) c) ∘ A.g = n ∘ A.g + Pi.single i c := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem add_single_comp_off (n : Fin K → ℤ) {b : Fin K} (hb : b ∉ Set.range A.g) (c : ℤ) :
    (n + Pi.single b c) ∘ A.g = n ∘ A.g := by
  funext j
  have : A.g j ≠ b := fun h => hb ⟨j, h⟩
  simp [this]

theorem offPart_add_face (n : Fin K → ℤ) (i : Fin N) (c : ℤ) :
    A.offPart (n + Pi.single (A.g i) c) = A.offPart n := by
  funext b
  unfold offPart
  split_ifs with h
  · rfl
  · have : b ≠ A.g i := fun h' => h ⟨i, h'.symm⟩
    simp [negPart, this]

theorem prod_inv_Gamma_raise (n : Fin N → ℤ) (l : ℂ) (i : Fin N) :
    ∏ j, (Gamma (lineNu A.F.w n l j))⁻¹ = lineNu A.F.w n l i *
      ∏ j, (Gamma (lineNu A.F.w (n + Pi.single i 1) l j))⁻¹ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · rw [show lineNu A.F.w (n + Pi.single i 1) l i = lineNu A.F.w n l i + 1 by
      simp [lineNu]; ring, mul_inv_Gamma_add_one]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [lineNu, Finset.ne_of_mem_erase hj]

/-- **Multiplication by `x_a` raises `ν_a`.** -/
theorem jetT_X_mul {n : Fin K → ℤ} (hn : A.Off n) (d l : ℂ) (a : Fin K) (m : JetSym K) :
    A.jetT n d l (X (some a) * m) = A.nuAll n l a * A.jetT (n + Pi.single a 1) d l m := by
  rw [jetT_apply, jetT_apply, jetPow_X_mul, map_add, map_smul, smul_eq_mul]
  by_cases ha : a ∈ Set.range A.g
  · obtain ⟨i, rfl⟩ := ha
    have h0 : A.offPart n (A.g i) = 0 := ite_eq_left ⟨i, rfl⟩
    rw [jetInt_X_face, h0, A.offPart_add_face, A.add_single_comp, A.nuAll_face,
      A.prod_inv_Gamma_raise _ l i]
    push_cast
    ring
  · rw [A.jetInt_X_off _ _ _ ha, A.nuAll_off _ _ ha, A.add_single_comp_off _ ha]
    have hk : A.offPart n a = (-n a).toNat := ite_eq_right ha
    have hna := hn a ha
    rcases Nat.eq_zero_or_pos (A.offPart n a) with h0 | h0
    · have : n a = 0 := by omega
      simp [h0, this]
    · have h1 : A.offPart (n + Pi.single a 1) = A.offPart n - Pi.single a 1 := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp only [offPart, ha, ite_false, negPart, Pi.add_apply, Pi.single_eq_same,
            Pi.sub_apply]
          omega
        · simp [offPart, negPart, hb]
      have h2 : ∑ b, A.offPart n b = ∑ b, A.offPart (n + Pi.single a 1) b + 1 := by
        rw [h1]
        have : A.offPart n = A.offPart n - Pi.single a 1 + Pi.single a 1 := by
          funext b
          by_cases hb : b = a
          · subst hb; simp; omega
          · simp [hb]
        conv_lhs => rw [this]
        simp [Finset.sum_add_distrib]
      have h3 : ((A.offPart n a : ℕ) : ℂ) = -(n a : ℂ) := by
        have : ((A.offPart n a : ℕ) : ℤ) = -n a := by omega
        exact_mod_cast this
      rw [h1] at h2 ⊢
      rw [h2, h3, pow_succ]
      ring

/-- **The derivative `∂_a` lowers `ν_a`**, for `re λ` large. -/
theorem eventually_jetT_jetDer {n : Fin K → ℤ} (hn : A.Off n) (d : ℂ) (a : Fin K)
    (m : JetSym K) : ∀ᶠ l in atRe,
    A.jetT n d l (jetDer A.P a m) = -A.jetT (n - Pi.single a 1) d l m := by
  have hs : n - Pi.single a 1 = n + Pi.single a (-1) := by
    rw [sub_eq_add_neg, Pi.single_neg]
  have hc : jetPow A.P (A.offPart n) (jetDer A.P a m) =
      jetDer A.P a (jetPow A.P (A.offPart n) m) := by
    rw [← jetPow_add_single, jetPow_single_add]
  by_cases ha : a ∈ Set.range A.g
  · obtain ⟨i, rfl⟩ := ha
    filter_upwards [A.eventually_jetInt_jetDer (n ∘ A.g) d i (jetPow A.P (A.offPart n) m)]
      with l hl
    have hs' : n ∘ A.g - Pi.single i 1 = n ∘ A.g + Pi.single i (-1) := by
      rw [sub_eq_add_neg, Pi.single_neg]
    have h1 := A.prod_inv_Gamma_raise (n ∘ A.g - Pi.single i 1) l i
    rw [sub_add_cancel] at h1
    have h2 : lineNu A.F.w (n ∘ A.g - Pi.single i 1) l i = lineNu A.F.w (n ∘ A.g) l i - 1 := by
      simp [lineNu]; ring
    rw [jetT_apply, jetT_apply, hc, hl, hs, A.offPart_add_face, A.add_single_comp, ← hs', h1, h2]
    ring
  · refine Eventually.of_forall fun l => ?_
    have hna := hn a ha
    have h1 : A.offPart (n + Pi.single a (-1)) = A.offPart n + Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp only [offPart, ha, ite_false, negPart, Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [offPart, negPart, hb]
    rw [jetT_apply, jetT_apply, hs, h1, A.add_single_comp_off _ ha, jetPow_add_single]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, pow_succ]
    ring

theorem eventually_jetT_jetKer (n : Fin K → ℤ) (d : ℂ) (m : JetSym K) : ∀ᶠ l in atRe,
    A.jetT n d l (jetKer A.P (lineD A.F.h d l / 2) m) = 0 := by
  filter_upwards [A.eventually_jetInt_jetKer (n ∘ A.g) d (jetPow A.P (A.offPart n) m)] with l hl
  rw [jetT_apply, jetPow_jetKer, hl, mul_zero]

end JetFamily

end QED.DimReg.F3cJet
