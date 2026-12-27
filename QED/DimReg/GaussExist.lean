/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSmooth
public import QED.DimReg.GaussRep
public import QED.DimReg.WeightSchwinger
import QED.DimReg.DilAvg

/-!
# Each label has a value

A `Family E g s` is the certificate for a set of lines `g`: a family of exponents with rows, and
real coefficients, such that the two polynomials of the lines without numerators are the parts `U`
and `Φ` of the family.

* `Family.valued`: for irrational `d > 0` each label of the lines `g` has a value, with any
  numerators and also if powers of lines are at most `0`;
* `Family.val_eq`: without numerators and for positive powers the value is, up to Gamma factors,
  the continued integral `WeightFamily.Jline`.
-/

@[expose] public section

open Matrix Set MvPolynomial MeasureTheory QED.DimReg.F3cJet QED.DimReg.ThreeLoop QED.DimReg.Sector
open QED.DimReg.DilVal QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussForm

variable {L K N : ℕ}

/-- **The certificate of a set of lines**: a family with real coefficients whose parts are the two
polynomials of the lines without numerators. -/
structure Family (E : GaussForm L K) (g : Fin N ↪ Fin K) (s : ℝ) where
  /-- The exponents, the rows and the coefficients. -/
  W : WeightFamily N
  /-- The two parts of the polynomial. -/
  S : W.Split
  l_eq : S.l = L
  evalU : ∀ x ∈ orth (Fin N), (loopBlock (E.Q (mellinZeroExtend g x))).det = S.evU x
  evalΦ : ∀ x ∈ orth (Fin N), (loopBlock (E.Q (mellinZeroExtend g x))).det *
    (∑ i, x i * E.m (g i) + s * schur (E.Q (mellinZeroExtend g x))) = S.evΦ x

variable {E : GaussForm L K} {g : Fin N ↪ Fin K} {d s : ℝ}

theorem sum_extend_mul (x : Fin N → ℝ) (m : Fin K → ℝ) :
    ∑ h, mellinZeroExtend g x h * m h = ∑ i, x i * m (g i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) (fun b _ hb => by
    rw [mellinZeroExtend_off _ _ (by simpa using hb), zero_mul]), Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [mellinZeroExtend_apply]

theorem isSymm_Q (hE : ∀ h, (E.B h).IsSymm) (y : Fin K → ℝ) : (E.Q y).IsSymm := by
  simp only [Q, IsSymm, transpose_sum, transpose_smul]
  exact Finset.sum_congr rfl fun h _ => by rw [(hE h).eq]

/-- The function `gauss` without numerators. -/
theorem Family.gauss_eq (A : E.Family g s) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    E.gauss d s (mellinZeroExtend g x) =
      A.S.evU x ^ (-(d / 2)) * Real.exp (-(A.S.evΦ x / A.S.evU x)) := by
  have hU := A.S.U_pos hx
  rw [gauss, sum_extend_mul, A.evalU x hx, ← A.evalΦ x hx, A.evalU x hx,
    mul_div_cancel_left₀ _ hU.ne', neg_div, neg_add']

theorem Family.expo_eq (A : E.Family g s) (hE : ∀ h, (E.B h).IsSymm) {x : Fin N → ℝ}
    (hx : x ∈ orth (Fin N)) :
    E.expo s (mellinZeroExtend g x) = Real.exp (-(A.S.evΦ x / A.S.evU x)) := by
  have hU := A.S.U_pos hx
  have h1 := det_loopBlock_mul_schur (isSymm_Q hE (mellinZeroExtend g x))
    (by rw [A.evalU x hx]; exact hU.ne')
  rw [expo, sum_extend_mul, eval_polyU, eval_polyV, ← h1, A.evalU x hx,
    mul_div_cancel_left₀ _ hU.ne', ← A.evalΦ x hx, A.evalU x hx, mul_div_cancel_left₀ _ hU.ne',
    neg_add']

/-- A polynomial times a power of `U` times the exponential has a value. -/
theorem Family.exists_hasVal_term (A : E.Family g s) (hE : ∀ h, (E.B h).IsSymm) (hd : Irr d)
    (q : MvPolynomial (Fin K) ℝ) (a : ℕ) {p : Fin N → ℤ} (hp : ∀ i, 1 ≤ p i) :
    ∃ v, HasVal (fun x => (∏ i, (x i : ℂ) ^ (p i - 1)) * ((eval (mellinZeroExtend g x) q *
      eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2) - a) *
        E.expo s (mellinZeroExtend g x) : ℝ) : ℂ)) v := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨v, hv⟩ := hq
    obtain ⟨w, hw⟩ := hr
    refine ⟨v + w, (hv.add hw).congr fun x _ => ?_⟩
    rw [map_add]
    push_cast
    ring
  | monomial α c =>
    obtain ⟨v, hv⟩ := A.S.exists_hasVal (n := fun i => p i + (α (g i) : ℕ)) (d := d + 2 * a)
      (fun i => (hp i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))
      (by simpa using irr_add_two_mul hd a)
    refine ⟨_, (hv.const_mul (if ∀ b ∉ range g, α b = 0 then (c : ℂ) else 0)).congr
      fun x hx => ?_⟩
    have h1 : eval (mellinZeroExtend g x) (monomial α c) =
        c * if ∀ b ∉ range g, α b = 0 then ∏ i, x i ^ α (g i) else 0 := by
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
        prod_pow_mellinZeroExtend g x fun b => α b]
    have h2 (i : Fin N) : (x i : ℂ) ^ (p i + (α (g i) : ℕ) - 1 : ℤ) =
        (x i : ℂ) ^ (p i - 1) * (x i : ℂ) ^ α (g i) := by
      rw [add_sub_right_comm, zpow_add₀ (Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne'),
        zpow_natCast]
    rw [h1, A.expo_eq hE hx, eval_polyU, A.evalU x hx, WeightFamily.Split.schw,
      show -((d + 2 * a) / 2) = -(d / 2) - a by ring]
    change _ * ((_ * A.S.evU x ^ _ * _ : ℝ) : ℂ) = _
    split_ifs
    · simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_zpow, Complex.ofReal_pow,
        h2, Finset.prod_mul_distrib]
      ring
    · simp

/-- Each lifted density has a value. -/
theorem Family.exists_hasVal_dens (A : E.Family g s) (hl : E.Lines g s) (hd : Irr d)
    {n : Fin K → ℤ} {k : Fin K → ℕ} (hk : Lift g n k) : ∃ v, HasVal (E.dens g d s n k) v := by
  obtain ⟨l, h1, -⟩ := E.exists_rep d s hl.symm k
  have h2 : ∃ v, HasVal (fun x => (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1)) *
      (E.rep d s l (mellinZeroExtend g x) : ℂ)) v := by
    clear h1
    induction l with
    | nil => exact ⟨0, HasVal.zero.congr fun x _ => by simp [rep]⟩
    | cons t l ih =>
      obtain ⟨v, hv⟩ := A.exists_hasVal_term hl.symm hd t.1 t.2 hk.one_le
      obtain ⟨w, hw⟩ := ih
      refine ⟨v + w, (hv.add hw).congr fun x _ => ?_⟩
      simp only [rep, List.map_cons, List.sum_cons]
      push_cast
      ring
  obtain ⟨v, hv⟩ := h2
  refine ⟨_, (hv.const_mul (∏ i, (Complex.Gamma (n (g i) + k (g i)))⁻¹)).congr fun x hx => ?_⟩
  have h3 : 0 < eval (mellinZeroExtend g x) E.polyU := by
    rw [eval_polyU]; exact hl.mem_dom (mem_orth.1 hx)
  rw [dens, h1 _ h3, Finset.prod_mul_distrib]
  ring

/-! ### Independence of the lift -/

theorem continuousOn_dens (hl : E.Lines g s) (n : Fin K → ℤ) (k : Fin K → ℕ) :
    ContinuousOn (E.dens g d s n k) (orth (Fin N)) := by
  refine ContinuousOn.mul (continuousOn_finsetProd _ fun i _ => ?_) ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn.zpow₀ _
      fun x hx => Or.inl (Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne')).mul continuousOn_const
  · have h1 : Continuous fun x : Fin N → ℝ => mellinZeroExtend g x := by
      refine continuous_pi fun b => ?_
      by_cases hb : b ∈ range g
      · obtain ⟨i, rfl⟩ := hb
        simpa only [mellinZeroExtend_apply] using continuous_apply i
      · simpa only [mellinZeroExtend_off g _ hb] using continuous_const
    exact ((E.smooth_gauss d s).insPow k).contDiffOn.continuousOn.comp h1.continuousOn
      fun x hx => hl.mem_dom (mem_orth.1 hx)

theorem extend_update (x : Fin N → ℝ) (i : Fin N) (r : ℝ) :
    mellinZeroExtend g (Function.update x i r) =
      Function.update (mellinZeroExtend g x) (g i) r := by
  funext b
  by_cases hb : b ∈ range g
  · obtain ⟨j, rfl⟩ := hb
    rw [mellinZeroExtend_apply]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (g.injective.ne hj),
        mellinZeroExtend_apply]
  · rw [mellinZeroExtend_off _ _ hb, Function.update_of_ne fun h => hb ⟨i, h.symm⟩,
      mellinZeroExtend_off _ _ hb]

/-- The derivative of a density in the parameter of a line. -/
theorem hasDerivAt_dens (hl : E.Lines g s) {n : Fin K → ℤ} {k : Fin K → ℕ} (hk : Lift g n k)
    (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    HasDerivAt (fun r : ℝ => E.dens g d s n k (Function.update x i r))
      ((x i : ℂ)⁻¹ * (((n (g i) + k (g i) : ℂ) - 1) * E.dens g d s n k x -
        (n (g i) + k (g i)) * E.dens g d s n (k + Pi.single (g i) 1) x)) (x i) := by
  have hx0 : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne'
  have hsm := E.smooth_gauss d s
  have hdom := hl.mem_dom (mem_orth.1 hx)
  set R : ℂ := ∏ j ∈ Finset.univ.erase i, (x j : ℂ) ^ (n (g j) + k (g j) - 1) *
    (Complex.Gamma (n (g j) + k (g j)))⁻¹
  set P : ℤ := n (g i) + k (g i)
  have hP : (P : ℂ) = n (g i) + k (g i) := by simp [P]
  have hP0 : (P : ℂ) ≠ 0 := by
    have := hk.one_le i
    exact_mod_cast (show P ≠ 0 by omega)
  have h1 (r : ℝ) : E.dens g d s n k (Function.update x i r) =
      ((r : ℂ) ^ (P - 1) * (Complex.Gamma P)⁻¹ * R) *
        insPow k (fun y => (E.gauss d s y : ℂ))
          (Function.update (mellinZeroExtend g x) (g i) r) := by
    rw [dens, extend_update, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, hP]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : E.dens g d s n (k + Pi.single (g i) 1) x =
      ((x i : ℂ) ^ P * (Complex.Gamma (P + 1))⁻¹ * R) *
        insPow (k + Pi.single (g i) 1) (fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x) := by
    rw [dens, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 2
    · simp only [Pi.add_apply, Pi.single_eq_same, hP, P]
      push_cast
      congr 2 <;> ring_nf
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [g.injective.ne (Finset.ne_of_mem_erase hj)]
  have h3 := hasDerivAt_comp_update ((hsm.insPow k).differentiableAt hdom).hasFDerivAt (g i)
  rw [mellinZeroExtend_apply] at h3
  have h4 := ((((hasDerivAt_zpow (P - 1) (x i : ℂ) (Or.inl hx0)).comp_ofReal).mul_const
    (Complex.Gamma P)⁻¹).mul_const R).mul h3
  have h5 := h1 (x i)
  rw [Function.update_eq_self] at h5
  have h6 : Function.update (mellinZeroExtend g x) (g i) (x i) = mellinZeroExtend g x := by
    rw [← extend_update, Function.update_eq_self]
  have h7 : fderiv ℝ (insPow k fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x)
      (Pi.single (g i) 1) =
        -insPow (k + Pi.single (g i) 1) (fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x) := by
    rw [← hsm.ins_insPow k (g i) hdom, (hsm.insPow k).ins_eq (g i) hdom, neg_neg]
  refine (h4.congr_of_eventuallyEq (.of_forall fun r => h1 r)).congr_deriv ?_
  rw [h5, h2, h7, h6, Complex.Gamma_add_one _ hP0, ← hP, zpow_sub_one₀ hx0, zpow_sub_one₀ hx0]
  have h8 : (x i : ℂ) ^ P = (x i : ℂ) ^ (P - 1) * x i := by
    rw [zpow_sub_one₀ hx0, inv_mul_cancel_right₀ hx0]
  push_cast
  field_simp
  ring

/-- One more derivative in the variable of a line does not change the value. -/
theorem hasVal_dens_succ (hl : E.Lines g s) {n : Fin K → ℤ} {k : Fin K → ℕ} (hk : Lift g n k)
    (i : Fin N) {v w : ℂ} (h : HasVal (E.dens g d s n k) v)
    (h' : HasVal (E.dens g d s n (k + Pi.single (g i) 1)) w) : v = w := by
  let p : ℂ := n (g i) + k (g i)
  have hp : p ≠ 0 := by
    have := hk.one_le i
    have h1 : p = ((n (g i) + k (g i) : ℤ) : ℂ) := by simp [p]
    rw [h1]
    exact_mod_cast (show (n (g i) + k (g i) : ℤ) ≠ 0 by omega)
  let f' : (Fin N → ℝ) → ℂ := fun x =>
    (p - 1) * E.dens g d s n k x + -p * E.dens g d s n (k + Pi.single (g i) 1) x
  have h1 : HasVal f' ((p - 1) * v + -p * w) := (h.const_mul _).add (h'.const_mul _)
  have hc : ContinuousOn f' (orth (Fin N)) :=
    (continuousOn_const.mul (continuousOn_dens hl n k)).add
      (continuousOn_const.mul (continuousOn_dens hl n _))
  have h2 := hasVal_of_hasDerivAt (g := E.dens g d s n k) (Pi.single i 1) one_ne_zero hc
    (fun x hx u hu => ?_) h1
  · have h3 := h.unique h2
    rw [Complex.ofReal_one, div_one] at h3
    have h4 : p * v = p * w := by linear_combination h3
    exact mul_left_cancel₀ hp h4
  · have hu0 : 0 < u := one_pos.trans_le hu.1
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    have hs1 : ∑ j, (Pi.single i 1 : Fin N → ℤ) j = 1 := by simp
    have hpt (u : ℝ) : (fun j => u ^ (Pi.single i 1 : Fin N → ℤ) j * x j) =
        Function.update x i (u * x i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hdil (f : (Fin N → ℝ) → ℂ) (u : ℝ) : dil (Pi.single i 1) u f x =
        u * f (Function.update x i (u * x i)) := by
      rw [dil, hs1, zpow_one, hpt]
    have hz : Function.update x i (u * x i) ∈ orth (Fin N) := by
      rw [mem_orth]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using mul_pos hu0 (mem_orth.1 hx j)
      · simpa [hj] using mem_orth.1 hx j
    have h3 := hasDerivAt_dens (d := d) hl hk i hz
    simp only [Function.update_idem, Function.update_self] at h3
    have h4 := h3.scomp u ((hasDerivAt_id' u).mul_const (x i))
    refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hu0] with r hr
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      rw [hdil, Real.rpow_neg_one, Complex.ofReal_inv, inv_mul_cancel_left₀ hr']
      rfl
    · have hxi : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne'
      rw [hdil, Real.rpow_sub_one hu0.ne', Real.rpow_neg_one]
      simp only [f', p, Complex.real_smul]
      push_cast
      field_simp
      ring

/-- The value does not depend on the lift. -/
theorem hasVal_dens_of_lift (A : E.Family g s) (hl : E.Lines g s) (hd : Irr d) {n : Fin K → ℤ}
    {k k' : Fin K → ℕ} (hk : Lift g n k) (hk' : Lift g n k') {v : ℂ}
    (h : HasVal (E.dens g d s n k) v) : HasVal (E.dens g d s n k') v := by
  classical
  let e (r : Fin N → ℕ) : Fin K → ℕ := ∑ i, Pi.single (g i) (r i)
  have he (r : Fin N → ℕ) (i : Fin N) : e r (g i) = r i := by
    simp only [e, Finset.sum_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne (g.injective.ne hj.symm) _)
      (by simp), Pi.single_eq_same]
  have he' (r : Fin N → ℕ) (b : Fin K) (hb : b ∉ range g) : e r b = 0 := by
    simp only [e, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun h => hb ⟨j, h.symm⟩) _
  -- raising the orders on the lines keeps the value
  have key {k : Fin K → ℕ} (hk : Lift g n k) {v : ℂ} (h : HasVal (E.dens g d s n k) v)
      (r : Fin N → ℕ) : HasVal (E.dens g d s n (k + e r)) v := by
    have hL (r : Fin N → ℕ) : Lift g n (k + e r) := by
      refine ⟨fun i => ?_, fun b hb => ?_⟩
      · have := hk.one_le i
        simp only [Pi.add_apply]
        push_cast
        omega
      · simpa [he' r b hb] using hk.off b hb
    induction r using jet_nat_induction with
    | h0 =>
      have h0 : e 0 = 0 := by simp [e]
      rwa [h0, add_zero]
    | h1 r i ih =>
      have h1 : k + e (r + Pi.single i 1) = k + e r + Pi.single (g i) 1 := by
        rw [add_assoc]
        congr 1
        funext b
        by_cases hb : b ∈ range g
        · obtain ⟨j, rfl⟩ := hb
          rw [Pi.add_apply, he, he, Pi.add_apply]
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, g.injective.ne hj]
        · rw [Pi.add_apply, he' _ _ hb, he' _ _ hb, Pi.single_eq_of_ne fun h => hb ⟨i, h.symm⟩,
            add_zero]
      rw [h1]
      obtain ⟨w, hw⟩ := A.exists_hasVal_dens (d := d) hl hd (h1 ▸ hL (r + Pi.single i 1))
      rwa [hasVal_dens_succ hl (hL r) i ih hw]
  obtain ⟨w, hw⟩ := A.exists_hasVal_dens (d := d) hl hd hk'
  have h1 := key hk h (k' ∘ g)
  have h2 := key hk' hw (k ∘ g)
  have h3 : k + e (k' ∘ g) = k' + e (k ∘ g) := by
    funext b
    by_cases hb : b ∈ range g
    · obtain ⟨j, rfl⟩ := hb
      simp [he, add_comm]
    · have := hk.off b hb
      have := hk'.off b hb
      simp only [Pi.add_apply, he' _ _ hb]
      omega
  rw [h3] at h1
  rwa [h1.unique h2]

/-- **Existence of values**, for all labels of the lines `g`, with numerators. -/
theorem Family.valued (A : E.Family g s) (hl : E.Lines g s) (hd : Irr d) : E.Valued g d s := by
  intro n hn
  obtain ⟨k, hk⟩ := exists_lift hn
  obtain ⟨v, hv⟩ := A.exists_hasVal_dens hl hd hk
  exact ⟨v, fun k' hk' => hasVal_dens_of_lift A hl hd hk hk' hv⟩

/-- **The value without numerators**, for positive powers of the lines, as a continued integral. -/
theorem Family.val_eq (A : E.Family g s) (hl : E.Lines g s) (hd : Irr d) (h0 : 0 < d)
    {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (g i)) (hn' : ∀ b ∉ range g, n b = 0) :
    E.val g d s n = Real.Gamma (d / 2) /
        Real.Gamma ((L + 1) * (d / 2) - ∑ i, (n (g i) : ℝ)) *
      (∏ i, (Complex.Gamma (n (g i)))⁻¹) * A.W.Jline (fun i => n (g i)) d 0 := by
  have hoff : Off g n := fun b hb => (hn' b hb).le
  have hk : Lift g n 0 := ⟨fun i => by simpa using hn i, fun b hb => by simpa using hn' b hb⟩
  have h1 := A.S.hasVal_schw (n := fun i => n (g i)) hn hd h0
  have h2 := (h1.const_mul (∏ i, (Complex.Gamma (n (g i)))⁻¹)).congr
    (g' := E.dens g d s n 0) fun x hx => by
      have h3 : insPow 0 (fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x) =
          (E.gauss d s (mellinZeroExtend g x) : ℂ) := by rw [insPow_zero]
      rw [dens, h3, A.gauss_eq hx, WeightFamily.Split.schw]
      change _ * ((_ * A.S.evU x ^ _ * _ : ℝ) : ℂ) = _
      simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Finset.prod_mul_distrib,
        Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_zpow]
      ring
  rw [((A.valued hl hd).isVal hoff 0 hk).unique h2, FacetFamily.Split.s, A.S.Lp_eq, A.l_eq]
  push_cast
  ring

end QED.DimReg.GaussForm
