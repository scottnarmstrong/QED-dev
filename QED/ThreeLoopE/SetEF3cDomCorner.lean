/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomFacts
public import QED.ThreeLoopE.SetEF3cDomClass
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numerator at a corner

The facts of `CNumFacts` are carried over to the numerator in the covariances of a corner. The part
of degree `6` in the covariances of the inner blocks, evaluated without the covariances of `k₁`, is
the leading part `cLeadP`. The main result `cCorner_bound` bounds the numerator minus its leading
part by a checked class of monomials.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial SetEOv

/-! ### Lower bounds for weights -/

/-- The weight of a monomial. -/
@[expose] def cWt (w : Fin 10 → ℤ) (m : Fin 10 →₀ ℕ) : ℤ := ∑ i, (m i : ℤ) * w i

/-- Every monomial has weight at least `k`. -/
@[expose] def CLb (w : Fin 10 → ℤ) (k : ℤ) (p : MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ m ∈ p.support, k ≤ cWt w m

section

variable {w : Fin 10 → ℤ} {k l : ℤ} {p q : MvPolynomial (Fin 10) ℤ}

theorem cWt_add (m n : Fin 10 →₀ ℕ) : cWt w (m + n) = cWt w m + cWt w n := by
  simp [cWt, add_mul, Finset.sum_add_distrib]

theorem CLb.zero : CLb w k 0 := by simp [CLb]

theorem CLb.add (hp : CLb w k p) (hq : CLb w k q) : CLb w k (p + q) := fun m hm => by
  rcases Finset.mem_union.1 (support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem CLb.neg (hp : CLb w k p) : CLb w k (-p) := fun m hm => hp m (by simpa using hm)

theorem CLb.sub (hp : CLb w k p) (hq : CLb w k q) : CLb w k (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem CLb.mul (hp : CLb w k p) (hq : CLb w l q) : CLb w (k + l) (p * q) := fun m hm => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hm)
  rw [cWt_add]; exact add_le_add (hp a ha) (hq b hb)

theorem CLb.const (c : ℤ) : CLb w 0 (C c) := fun m hm => by
  classical
  have h : m = 0 := by
    by_contra h
    exact (mem_support_iff.1 hm) (by rw [coeff_C, ite_eq_right (Ne.symm h)])
  simp [h, cWt]

theorem CLb.X {i : Fin 10} (h : k ≤ w i) : CLb w k (X i) := fun m hm => by
  classical
  have h' : m = Finsupp.single i 1 := by
    by_contra h'
    exact (mem_support_iff.1 hm) (by rw [coeff_X, ite_eq_right (Ne.symm h')])
  rw [h', cWt, Finset.sum_eq_single i]
  · simpa using h
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem CLb.const_mul (c : ℤ) (hp : CLb w k p) : CLb w k (C c * p) := by
  simpa using (CLb.const (w := w) c).mul hp

theorem CLb.pow (hp : CLb w k p) (n : ℕ) : CLb w (n * k) (p ^ n) := by
  induction n with
  | zero => simpa using CLb.const (w := w) 1
  | succ n ih =>
    have := ih.mul hp
    rw [pow_succ]; convert this using 1; push_cast; ring

theorem CLb.prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) (g : ι → ℤ)
    (h : ∀ i ∈ s, CLb w (g i) (f i)) : CLb w (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CLb.const (w := w) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CLb.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ s, CLb w k (f i)) : CLb w k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CLb.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CLb.mono (hp : CLb w k p) (h : l ≤ k) : CLb w l p := fun m hm => h.trans (hp m hm)

/-- A substitution which does not lower the weights of the variables keeps a lower bound. -/
theorem CLb.aeval {φ : Fin 10 → MvPolynomial (Fin 10) ℤ} (hφ : ∀ i, CLb w (w i) (φ i))
    (hp : CLb w k p) : CLb w k (MvPolynomial.aeval φ p) := by
  rw [aeval_def, eval₂_eq']
  refine CLb.sum _ _ fun m hm => ?_
  have h := CLb.prod Finset.univ (fun i => φ i ^ m i) (fun i => (m i : ℤ) * w i)
    fun i _ => (hφ i).pow (m i)
  exact (CLb.const_mul _ h).mono (hp m hm)

end

/-- The weight conditions under which the corner substitution keeps lower bounds. -/
theorem CLb.corner {w : Fin 10 → ℤ} {k : ℤ} {p : MvPolynomial (Fin 10) ℤ} (hp : CLb w k p)
    (μ ν : ℤ) (h43 : w 4 ≤ w 3) (h45 : w 4 ≤ w 5) (h64 : w 6 ≤ w 4) (h67 : w 6 ≤ w 7)
    (h63 : w 6 ≤ w 3) (h65 : w 6 ≤ w 5) (h68 : w 6 ≤ w 8) (h75 : w 7 ≤ w 5) (h78 : w 7 ≤ w 8) :
    CLb w k (cCorner μ ν p) := by
  refine CLb.aeval (fun i => ?_) hp
  have two : (2 : MvPolynomial (Fin 10) ℤ) = C 2 := (map_ofNat C 2).symm
  fin_cases i
  · exact CLb.X le_rfl
  · exact CLb.X le_rfl
  · exact CLb.X le_rfl
  · exact CLb.X le_rfl
  · exact ((CLb.X le_rfl).sub (CLb.const_mul _ (CLb.X h43))).sub (CLb.const_mul _ (CLb.X h45))
  · exact CLb.X le_rfl
  · change CLb w (w 6) (MvPolynomial.X 6 - 2 * C μ * MvPolynomial.X 4 -
      2 * C ν * MvPolynomial.X 7 + C (μ ^ 2) * MvPolynomial.X 3 +
      2 * C (μ * ν) * MvPolynomial.X 5 + C (ν ^ 2) * MvPolynomial.X 8)
    simp only [two, ← C_mul]
    exact ((((CLb.X le_rfl).sub (CLb.const_mul _ (CLb.X h64))).sub
      (CLb.const_mul _ (CLb.X h67))).add (CLb.const_mul _ (CLb.X h63))).add
        (CLb.const_mul _ (CLb.X h65)) |>.add (CLb.const_mul _ (CLb.X h68))
  · exact ((CLb.X le_rfl).sub (CLb.const_mul _ (CLb.X h75))).sub (CLb.const_mul _ (CLb.X h78))
  · exact CLb.X le_rfl
  · exact CLb.X le_rfl

section

variable {N : MvPolynomial (Fin 10) ℤ} (H : CNumFacts N) (μ ν : ℤ)
include H

theorem CNumFacts.corner_deg : ∀ m ∈ (cCorner μ ν N).support,
    m 3 + m 4 + m 5 + m 6 + m 7 + m 8 ≤ 6 := fun m hm => by
  have h : CLb ![0, 0, 0, -1, -1, -1, -1, -1, -1, 0] (-6) N := fun m hm => by
    have := H.deg m hm
    simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; omega
  have := h.corner μ ν (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) m hm
  simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero] at this; simp at this; omega

theorem CNumFacts.corner_one : ∀ m ∈ (cCorner μ ν N).support, 1 ≤ m 0 + (m 3 + m 4 + m 5) :=
    fun m hm => by
  have h : CLb ![1, 0, 0, 1, 1, 1, 0, 0, 0, 0] 1 N := fun m hm => by
    have := H.one m hm
    simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; omega
  have := h.corner μ ν (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) m hm
  simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero] at this; simp at this; omega

theorem CNumFacts.corner_soft : ∀ m ∈ (cCorner μ ν N).support,
    5 ≤ m 0 + m 1 + m 2 + 2 * (m 3 + m 4 + m 5 + m 6 + m 7 + m 8) := fun m hm => by
  have h : CLb ![1, 1, 1, 2, 2, 2, 2, 2, 2, 0] 5 N := fun m hm => by
    have := H.soft m hm
    simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; omega
  have := h.corner μ ν (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) m hm
  simp only [cWt, Fin.sum_univ_succ, Fin.sum_univ_zero] at this; simp at this; omega

end

/-! ### The part of degree six -/

/-- The point `p` with the covariances of the inner blocks multiplied by the variable. -/
noncomputable def cScal (p : Fin 10 → ℂ) (i : Fin 10) : Polynomial ℂ :=
  if i = 6 ∨ i = 7 ∨ i = 8 then Polynomial.C (p i) * Polynomial.X else Polynomial.C (p i)

private theorem scal_prod (p : Fin 10 → ℂ) (m : Fin 10 →₀ ℕ) : ∏ i, cScal p i ^ m i =
    Polynomial.C (∏ i, p i ^ m i) * Polynomial.X ^ (m 6 + m 7 + m 8) := by
  have h : ∀ i : Fin 10, cScal p i ^ m i = Polynomial.C (p i ^ m i) *
      Polynomial.X ^ (if i = 6 ∨ i = 7 ∨ i = 8 then m i else 0) := fun i => by
    unfold cScal; split <;> simp [mul_pow]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
    show Finset.univ.filter (fun i : Fin 10 => i = 6 ∨ i = 7 ∨ i = 8) = {6, 7, 8} by decide]
  simp [add_assoc]

/-- The coefficient of order six is the sum of the monomials of degree six. -/
theorem cScal_coeff (p : Fin 10 → ℂ) (M : MvPolynomial (Fin 10) ℤ) :
    (aeval (cScal p) M).coeff 6 = ∑ m ∈ M.support.filter (fun m => m 6 + m 7 + m 8 = 6),
      (M.coeff m : ℂ) * ∏ i, p i ^ m i := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scal_prod, eq_intCast, ← Polynomial.C_eq_intCast, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- The covariances of the momenta of the block in terms of those of a corner, without `k₁`. -/
@[expose] noncomputable def cUncorner (ν : ℤ) (p : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![p 0, p 1, p 2, 0, 0, 0, p 6 - 2 * ν * p 7 + ν ^ 2 * p 8, p 7 - ν * p 8, p 8, p 9]

private theorem scal_corner {p : Fin 10 → ℂ} (h3 : p 3 = 0) (h4 : p 4 = 0) (h5 : p 5 = 0)
    (μ ν : ℤ) (M : MvPolynomial (Fin 10) ℤ) :
    aeval (cScal p) (cCorner μ ν M) = aeval (cScal (cUncorner ν p)) M := by
  rw [cCorner, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  have two : (2 : Polynomial ℂ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  fin_cases i <;> simp [cScal, cUncorner, h3, h4, h5, Fin.ext_iff, two] <;> ring

private theorem scal_dim (p : Fin 10 → ℂ) (l : List ℤ) :
    aeval (cScal p) (cDim l) = Polynomial.C (aeval p (cDim l)) := by
  induction l with
  | nil => simp [cDim]
  | cons a l ih =>
    have e : cDim (a :: l) = C a + X 9 * cDim l := rfl
    simp [e, ih, cScal, Fin.ext_iff]

/-- The leading part is homogeneous. -/
private theorem scal_lead (p : Fin 10 → ℂ) : aeval (cScal p) cLeadP =
    Polynomial.C (aeval p cLeadP) * Polynomial.X ^ 6 := by
  have s0 : cScal p 0 = Polynomial.C (p 0) := by simp [cScal, Fin.ext_iff]
  have s6 : cScal p 6 = Polynomial.C (p 6) * Polynomial.X := by simp [cScal]
  have s7 : cScal p 7 = Polynomial.C (p 7) * Polynomial.X := by simp [cScal]
  have s8 : cScal p 8 = Polynomial.C (p 8) * Polynomial.X := by simp [cScal]
  have s9 : cScal p 9 = Polynomial.C (p 9) := by simp [cScal, Fin.ext_iff]
  have h : ∀ T : List (ℕ × ℕ × ℕ × List ℤ), (∀ r ∈ T, r.1 + r.2.1 + r.2.2.1 = 6) →
      aeval (cScal p) (T.map fun r => cDim r.2.2.2 *
        (X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1)).sum =
      Polynomial.C (aeval p (T.map fun r => cDim r.2.2.2 *
        (X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1)).sum) * Polynomial.X ^ 6 := by
    intro T hT
    induction T with
    | nil => simp
    | cons r T ih =>
      have hr := hT r (by simp)
      have ih := ih fun r hr => hT r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons, List.sum_cons, map_add, add_mul, ih]
      congr 1
      simp only [map_mul, map_pow, scal_dim, aeval_X, s6, s7, s8, mul_pow]
      rw [← hr, pow_add, pow_add]
      ring
  have h' := h cGTable (by decide)
  rw [cLeadP, map_mul, h', ← mul_assoc]
  congr 1
  rw [map_mul (aeval p), Polynomial.C_mul]
  congr 1
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, aeval_X, s0, s9]

/-- **The part of degree six without the covariances of `k₁` is the leading part.** -/
theorem CNumFacts.top_eq {N : MvPolynomial (Fin 10) ℤ} (H : CNumFacts N) {p : Fin 10 → ℂ}
    (h3 : p 3 = 0) (h4 : p 4 = 0) (h5 : p 5 = 0) (μ ν : ℤ) :
    ∑ m ∈ (cCorner μ ν N).support.filter (fun m => m 6 + m 7 + m 8 = 6),
      ((cCorner μ ν N).coeff m : ℂ) * ∏ i, p i ^ m i = aeval (cUncorner ν p) cLeadP := by
  rw [← cScal_coeff, scal_corner h3 h4 h5]
  have e : N = (N - cLeadP) + cLeadP := by ring
  rw [e, map_add, Polynomial.coeff_add, cScal_coeff, scal_lead]
  rw [Finset.sum_eq_zero, zero_add]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro m hm
    have := Finset.mem_filter.1 hm
    have := H.lead m this.1
    omega

/-! ### Bounds -/

/-- The point with the means and covariances `c` and the dimension `d`. -/
@[expose] noncomputable def cVal (d : ℂ) (c : ℕ → ℝ) (j : Fin 10) : ℂ :=
  if j = 9 then d else (c j : ℂ)

private theorem val_prod (d : ℂ) (c : ℕ → ℝ) (m : Fin 10 →₀ ℕ) : ∏ i, cVal d c i ^ m i =
    d ^ m 9 * ((c 0 ^ m 0 * (c 1 ^ m 1 * c 2 ^ m 2) * (c 3 ^ m 3 * (c 4 ^ m 4 * (c 5 ^ m 5 *
      (c 6 ^ m 6 * (c 7 ^ m 7 * (c 8 ^ m 8 * 1)))))) : ℝ) : ℂ) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, cVal]
  simp [Fin.ext_iff]
  ring

section

variable {ι : Type*} {S : Set ι} {L : ι → List ℝ} {N : MvPolynomial (Fin 10) ℤ} {μ ν : ℤ}
  {l₃ l₆ l₈ : ℕ} {R : List (List ℤ)} {d : ι → ℂ} {v : ℕ → ι → ℝ}

private theorem coef_le {a : ℤ} {z : ℂ} {n : ℕ} (hz : ‖z‖ ≤ 5) {x y : ℝ} (h : |x| ≤ y) :
    ‖(a : ℂ) * (z ^ n * (x : ℂ))‖ ≤ ‖(a : ℂ)‖ * 5 ^ n * y := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (norm_nonneg _)) h (abs_nonneg _) (by positivity)

/-- **The numerator minus its leading part is bounded by the class.** Here `c` are the means and
covariances of the corner, and `c'` those without the last block. -/
theorem CNumFacts.corner_bound (H : CNumFacts N) (D : CDiag μ ν N)
    (hl₃ : (if μ = 0 then 4 else 3) ≤ l₃) (hl₆ : 4 ≤ l₆) (hl₈ : (if ν = 0 then 4 else 3) ≤ l₈)
    {zl soft : Bool} (h : ovClsOk l₃ l₆ l₈ zl soft R = true) (HS : OvSizes S L zl soft v)
    {c c' r : ℕ → ι → ℝ} (hd : ∀ i ∈ S, ‖d i‖ ≤ 5) (hc : ∀ k, ∀ i ∈ S, |c k i| ≤ v k i)
    (hc' : ∀ k, ∀ i ∈ S, |c' k i| ≤ v k i) (hr : ∀ k, ∀ i ∈ S, |c k i - c' k i| ≤ r k i)
    (hrT : ∀ k, 6 ≤ k → k ≤ 8 → OvLe S L (r k) (ovSzT k)) (hs : ∀ k ≤ 2, ∀ i ∈ S, c' k i = c k i)
    (h0 : ∀ k, 3 ≤ k → k ≤ 5 → ∀ i ∈ S, c' k i = 0) :
    OvLe S L (fun i => ‖aeval (cVal (d i) (c · i)) (cCorner μ ν N) -
      aeval (cUncorner ν (cVal (d i) (c' · i))) cLeadP‖) R := by
  classical
  set M := cCorner μ ν N with hM
  set T := M.support.filter (fun m => m 6 + m 7 + m 8 = 6) with hT
  set T' := M.support.filter (fun m => ¬ m 6 + m 7 + m 8 = 6) with hT'
  have dg := H.corner_deg μ ν; have on := H.corner_one μ ν; have so := H.corner_soft μ ν
  rw [← hM] at dg on so
  have pw : ∀ k n, ∀ i ∈ S, |c k i ^ n| ≤ v k i ^ n := fun k n i hi => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc k i hi) n
  have low : ∀ m ∈ T', OvLe S L (fun i => ‖(M.coeff m : ℂ) * ∏ j, cVal (d i) (c · i) j ^ m j‖) R :=
    fun m hm => by
    obtain ⟨hm, h6⟩ := Finset.mem_filter.1 hm
    have a1 := dg m hm; have a2 := on m hm; have a3 := so m hm
    refine (HS.low_bound h (n₀ := m 0) (n₁ := m 1) (n₂ := m 2) a1 ((D.diag₁ m hm).trans hl₃)
      ((D.diag₂ m hm).trans hl₆) ((D.diag₃ m hm).trans hl₈) (by omega) (fun _ => a2)
      (fun _ => a3)).const_mul (K := ‖(M.coeff m : ℂ)‖ * 5 ^ m 9) (by positivity) fun i hi => ?_
    rw [val_prod]
    refine coef_le (hd i hi) ?_
    have p : ∀ k n, 0 ≤ v k i ^ n := fun k n => pow_nonneg (HS.nonneg k i hi) n
    have q := fun k => pw k (m ⟨k % 10, Nat.mod_lt _ (by norm_num)⟩) i hi
    have p0 := p 0 (m 0); have p1 := p 1 (m 1); have p2 := p 2 (m 2); have p3 := p 3 (m 3)
    have p4 := p 4 (m 4); have p5 := p 5 (m 5); have p6 := p 6 (m 6); have p7 := p 7 (m 7)
    have p8 := p 8 (m 8)
    simp only [abs_mul, abs_one]
    refine mul_le_mul (mul_le_mul (pw 0 _ i hi) (mul_le_mul (pw 1 _ i hi) (pw 2 _ i hi)
      (abs_nonneg _) p1) (by positivity) p0) (mul_le_mul (pw 3 _ i hi) (mul_le_mul (pw 4 _ i hi)
      (mul_le_mul (pw 5 _ i hi) (mul_le_mul (pw 6 _ i hi) (mul_le_mul (pw 7 _ i hi) (mul_le_mul
      (pw 8 _ i hi) le_rfl zero_le_one p8) (by positivity) p7) (by positivity) p6) (by positivity)
      p5) (by positivity) p4) (by positivity) p3) (by positivity) (by positivity)
  have top : ∀ m ∈ T, OvLe S L (fun i => ‖(M.coeff m : ℂ) * (∏ j, cVal (d i) (c · i) j ^ m j -
      ∏ j, cVal (d i) (c' · i) j ^ m j)‖) R := fun m hm => by
    obtain ⟨hm, h6⟩ := Finset.mem_filter.1 hm
    have a1 := dg m hm; have a2 := on m hm
    have e3 : m 3 = 0 := by omega
    have e4 : m 4 = 0 := by omega
    have e5 : m 5 = 0 := by omega
    refine (HS.top_bound h (n₀ := m 0) (n₁ := m 1) (n₂ := m 2) h6 ((D.diag₂ m hm).trans hl₆)
      ((D.diag₃ m hm).trans hl₈) (fun _ => by omega) hc hc' hr hrT).const_mul
      (K := ‖(M.coeff m : ℂ)‖ * 5 ^ m 9) (by positivity) fun i hi => ?_
    rw [val_prod, val_prod, ← mul_sub, ← Complex.ofReal_sub]
    refine coef_le (hd i hi) ?_
    simp only [hs 0 (by norm_num) i hi, hs 1 (by norm_num) i hi, hs 2 le_rfl i hi, e3, e4, e5]
    rw [show ∀ x a b a' b' g g' : ℝ, x * (c 3 i ^ 0 * (c 4 i ^ 0 * (c 5 i ^ 0 * (a * (b *
        (g * 1)))))) - x * (c' 3 i ^ 0 * (c' 4 i ^ 0 * (c' 5 i ^ 0 * (a' * (b' * (g' * 1)))))) =
        x * (a * b * g - a' * b' * g') from fun x a b a' b' g g' => by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simp only [abs_mul]
    have p : ∀ k n, 0 ≤ v k i ^ n := fun k n => pow_nonneg (HS.nonneg k i hi) n
    have p0 := p 0 (m 0); have p1 := p 1 (m 1)
    exact mul_le_mul (pw 0 _ i hi) (mul_le_mul (pw 1 _ i hi) (pw 2 _ i hi) (abs_nonneg _) p1)
      (by positivity) p0
  refine ((OvLe.sum T top).add (OvLe.sum T' low)).mono fun i hi => ?_
  have e1 : aeval (cVal (d i) (c · i)) M = ∑ m ∈ T, (M.coeff m : ℂ) *
      ∏ j, cVal (d i) (c · i) j ^ m j + ∑ m ∈ T', (M.coeff m : ℂ) *
        ∏ j, cVal (d i) (c · i) j ^ m j := by
    rw [hT, hT', Finset.sum_filter_add_sum_filter_not, aeval_def, eval₂_eq']
    simp
  have z3 : cVal (d i) (c' · i) 3 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 3 le_rfl (by norm_num) i hi
  have z4 : cVal (d i) (c' · i) 4 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 4 (by norm_num) (by norm_num) i hi
  have z5 : cVal (d i) (c' · i) 5 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 5 (by norm_num) (by norm_num) i hi
  have e2 := H.top_eq z3 z4 z5 μ ν
  rw [← e2, e1, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq ?_))
    (norm_sum_le _ _))
  exact Finset.sum_congr rfl fun m _ => by rw [mul_sub]

/-- **The leading part is bounded by the list of leading monomials.** -/
theorem CNumFacts.lead_bound (H : CNumFacts N) (D : CDiag μ ν N) (hl₆ : 4 ≤ l₆)
    (hl₈ : (if ν = 0 then 4 else 3) ≤ l₈) (h : ovLeadOk l₆ l₈ R = true)
    (hL : ∀ i ∈ S, ∀ x ∈ (L i).drop 3, x ≤ 0) (hv0 : ∀ k, ∀ i ∈ S, 0 ≤ v k i)
    (hv : ∀ k, 6 ≤ k → k ≤ 8 → OvLe S L (v k) (ovSz₀ k)) {c : ℕ → ι → ℝ}
    (hd : ∀ i ∈ S, ‖d i‖ ≤ 5) (hc : ∀ k, 6 ≤ k → ∀ i ∈ S, |c k i| ≤ v k i)
    (hs : ∀ k ≤ 2, ∀ i ∈ S, |c k i| ≤ 1) (h0 : ∀ k, 3 ≤ k → k ≤ 5 → ∀ i ∈ S, c k i = 0) :
    OvLe S L (fun i => ‖aeval (cUncorner ν (cVal (d i) (c · i))) cLeadP‖) R := by
  classical
  set M := cCorner μ ν N with hM
  set T := M.support.filter (fun m => m 6 + m 7 + m 8 = 6) with hT
  have dg := H.corner_deg μ ν
  rw [← hM] at dg
  have top : ∀ m ∈ T, OvLe S L (fun i => ‖(M.coeff m : ℂ) *
      ∏ j, cVal (d i) (c · i) j ^ m j‖) R := fun m hm => by
    obtain ⟨hm, h6⟩ := Finset.mem_filter.1 hm
    have a1 := dg m hm
    have e3 : m 3 = 0 := by omega
    have e4 : m 4 = 0 := by omega
    have e5 : m 5 = 0 := by omega
    refine (ovLead_bound h hL hv0 hv h6 ((D.diag₂ m hm).trans hl₆)
      ((D.diag₃ m hm).trans hl₈)).const_mul (K := ‖(M.coeff m : ℂ)‖ * 5 ^ m 9) (by positivity)
        fun i hi => ?_
    rw [val_prod]
    refine coef_le (hd i hi) ?_
    have q : ∀ k ≤ 2, ∀ n, |c k i| ^ n ≤ 1 := fun k hk n =>
      pow_le_one₀ (abs_nonneg _) (hs k hk i hi)
    have pw : ∀ k, 6 ≤ k → ∀ n, |c k i| ^ n ≤ v k i ^ n := fun k hk n =>
      pow_le_pow_left₀ (abs_nonneg _) (hc k hk i hi) n
    have p : ∀ k n, 0 ≤ v k i ^ n := fun k n => pow_nonneg (hv0 k i hi) n
    have p6 := p 6 (m 6); have p7 := p 7 (m 7); have p8 := p 8 (m 8)
    simp only [e3, e4, e5, abs_mul, abs_pow, abs_one, pow_zero, one_mul]
    have q1 : |c 0 i| ^ m 0 * (|c 1 i| ^ m 1 * |c 2 i| ^ m 2) ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) (q 0 (by norm_num) _)).trans
        ((mul_le_of_le_one_left (by positivity) (q 1 (by norm_num) _)).trans (q 2 le_rfl _))
    refine (mul_le_of_le_one_left (by positivity) q1).trans ?_
    exact mul_le_mul (pw 6 le_rfl _) (mul_le_mul (pw 7 (by norm_num) _) (mul_le_mul
      (pw 8 (by norm_num) _) le_rfl zero_le_one p8) (by positivity) p7) (by positivity) p6
  refine (OvLe.sum T top).mono fun i hi => ?_
  have z3 : cVal (d i) (c · i) 3 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 3 le_rfl (by norm_num) i hi
  have z4 : cVal (d i) (c · i) 4 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 4 (by norm_num) (by norm_num) i hi
  have z5 : cVal (d i) (c · i) 5 = 0 := by
    simpa [cVal, Fin.ext_iff] using h0 5 (by norm_num) (by norm_num) i hi
  rw [← H.top_eq z3 z4 z5 μ ν]
  exact norm_sum_le _ _

end

end QED.ThreeLoopE.SetEF3c
