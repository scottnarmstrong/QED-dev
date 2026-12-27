/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerJet
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated derivatives of smooth functions

On an open set where `f` is smooth, the operators `ins i = -∂ᵢ` keep smoothness (`Smooth.ins`) and
commute (`Smooth.ins_comm`). So the iterated derivatives do not depend on the order
(`Smooth.ins_insPow`), and polynomials in the operators act on `f` (`insPoly`).

`Smooth.insPow_affine`: if `f y = exp (-w y) f' (Λᵀ y)`, then `ins b` acts on `f` as the linear
form `∑ a, Λ b a • ins a + w b` acts on `f'`.
-/

@[expose] public section

open Set MvPolynomial QED.DimReg QED.DimReg.ThreeLoop

namespace QED.DimReg.F3cJet

variable {K K' : ℕ}

/-- The derivative in one coordinate from the Fréchet derivative. -/
theorem hasDerivAt_comp_update {f : (Fin K → ℝ) → ℂ} {f' : (Fin K → ℝ) →L[ℝ] ℂ}
    {y : Fin K → ℝ} (h : HasFDerivAt f f' y) (i : Fin K) :
    HasDerivAt (fun r => f (Function.update y i r)) (f' (Pi.single i 1)) (y i) := by
  have h1 : HasFDerivAt f f' (Function.update y i (y i)) := by rwa [Function.update_eq_self]
  exact h1.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))

/-- `f` is smooth on the open set `Ω`, in the strong sense of `⊤`: real analytic. -/
structure Smooth (Ω : Set (Fin K → ℝ)) (f : (Fin K → ℝ) → ℂ) : Prop where
  isOpen : IsOpen Ω
  contDiffOn : ContDiffOn ℝ ⊤ f Ω

namespace Smooth

variable {Ω : Set (Fin K → ℝ)} {f f' : (Fin K → ℝ) → ℂ}

theorem differentiableAt (h : Smooth Ω f) {y : Fin K → ℝ} (hy : y ∈ Ω) :
    DifferentiableAt ℝ f y :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)

theorem ins_eq (h : Smooth Ω f) (i : Fin K) {y : Fin K → ℝ} (hy : y ∈ Ω) :
    ins i f y = -fderiv ℝ f y (Pi.single i 1) := by
  rw [F3cJet.ins, (hasDerivAt_comp_update (h.differentiableAt hy).hasFDerivAt i).deriv]

theorem congr (h : Smooth Ω f) (e : EqOn f' f Ω) : Smooth Ω f' :=
  ⟨h.isOpen, h.contDiffOn.congr e⟩

theorem ins (h : Smooth Ω f) (i : Fin K) : Smooth Ω (ins i f) := by
  refine congr (f := fun y => -fderiv ℝ f y (Pi.single i 1)) ⟨h.isOpen, ?_⟩
    fun y hy => h.ins_eq i hy
  exact ((h.contDiffOn.fderiv_of_isOpen h.isOpen (by simp)).clm_apply contDiffOn_const).neg

theorem ins_congr (h : IsOpen Ω) (e : EqOn f' f Ω) (i : Fin K) :
    EqOn (F3cJet.ins i f') (F3cJet.ins i f) Ω := fun y hy => by
  have h1 : Filter.Tendsto (Function.update y i) (nhds (y i)) (nhds y) := by
    simpa using (continuous_const.update i continuous_id :
      Continuous (Function.update y i)).tendsto (y i)
  exact congrArg _ (Filter.EventuallyEq.deriv_eq
    ((h1.eventually (h.mem_nhds hy)).mono fun r hr => e hr))

theorem ins_comm (h : Smooth Ω f) (i j : Fin K) :
    EqOn (F3cJet.ins i (F3cJet.ins j f)) (F3cJet.ins j (F3cJet.ins i f)) Ω := by
  have key (i j : Fin K) {y : Fin K → ℝ} (hy : y ∈ Ω) :
      F3cJet.ins i (F3cJet.ins j f) y =
        fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single j 1) := by
    rw [ins_congr (f := fun y => -fderiv ℝ f y (Pi.single j 1)) h.isOpen
      (fun y hy => h.ins_eq j hy) i hy]
    have h1 := (h.contDiffOn.fderiv_of_isOpen (m := ⊤) h.isOpen (by simp)).contDiffAt
      (h.isOpen.mem_nhds hy)
    have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y => -fderiv ℝ f y (Pi.single j 1))
        (-(ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1 : Fin K → ℝ)).comp
          (fderiv ℝ (fderiv ℝ f) y)) y :=
      ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1 : Fin K → ℝ)).hasFDerivAt.comp y
        h2).neg
    rw [F3cJet.ins, (hasDerivAt_comp_update h3 i).deriv]
    simp
  intro y hy
  rw [key i j hy, key j i hy]
  have h1 : IsSymmSndFDerivAt ℝ f y :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  exact h1 _ _

theorem iterate (h : Smooth Ω f) (i : Fin K) (n : ℕ) : Smooth Ω ((F3cJet.ins i)^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.ins i

theorem ins_iterate (h : Smooth Ω f) (i j : Fin K) (n : ℕ) :
    EqOn (F3cJet.ins i ((F3cJet.ins j)^[n] f)) ((F3cJet.ins j)^[n] (F3cJet.ins i f)) Ω := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ((h.iterate j n).ins_comm i j).trans (ins_congr h.isOpen ih j)

theorem iterate_congr (h : IsOpen Ω) (e : EqOn f' f Ω) (i : Fin K) (n : ℕ) :
    EqOn ((F3cJet.ins i)^[n] f') ((F3cJet.ins i)^[n] f) Ω := by
  induction n with
  | zero => exact e
  | succ n ih => simp only [Function.iterate_succ_apply']; exact ins_congr h ih i

theorem insPow (h : Smooth Ω f) (k : Fin K → ℕ) : Smooth Ω (insPow k f) := by
  unfold F3cJet.insPow
  induction List.finRange K with
  | nil => exact h
  | cons i l ih => exact ih.iterate i (k i)

/-- **One more derivative** in any variable. -/
theorem ins_insPow (h : Smooth Ω f) (k : Fin K → ℕ) (a : Fin K) :
    EqOn (F3cJet.ins a (F3cJet.insPow k f)) (F3cJet.insPow (k + Pi.single a 1) f) Ω := by
  let G (k : Fin K → ℕ) (l : List (Fin K)) : (Fin K → ℝ) → ℂ :=
    l.foldr (fun i g => (F3cJet.ins i)^[k i] g) f
  have hG (k : Fin K → ℕ) (l : List (Fin K)) : Smooth Ω (G k l) := by
    induction l with
    | nil => exact h
    | cons i l ih => exact ih.iterate i (k i)
  have h0 (l : List (Fin K)) (hl : a ∉ l) : G (k + Pi.single a 1) l = G k l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi : i ≠ a := fun e => hl (e ▸ List.mem_cons_self)
      simp only [G, List.foldr_cons] at ih ⊢
      rw [ih fun h' => hl (List.mem_cons_of_mem i h')]
      simp [hi]
  have h1 (l : List (Fin K)) (hn : l.Nodup) (hl : a ∈ l) :
      EqOn (F3cJet.ins a (G k l)) (G (k + Pi.single a 1) l) Ω := by
    induction l with
    | nil => simp at hl
    | cons i l ih =>
      rw [List.nodup_cons] at hn
      by_cases hi : a = i
      · subst hi
        have e : G (k + Pi.single a 1) (a :: l) = F3cJet.ins a (G k (a :: l)) := by
          change (F3cJet.ins a)^[(k + Pi.single a 1 : Fin K → ℕ) a] (G (k + Pi.single a 1) l) =
            F3cJet.ins a ((F3cJet.ins a)^[k a] (G k l))
          rw [h0 l hn.1]
          simp only [Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
        rw [e]
        exact fun _ _ => rfl
      · have hl' : a ∈ l := (List.mem_cons.1 hl).resolve_left hi
        have e : (k + Pi.single a 1 : Fin K → ℕ) i = k i := by simp [Ne.symm hi]
        change EqOn (F3cJet.ins a ((F3cJet.ins i)^[k i] (G k l)))
          ((F3cJet.ins i)^[(k + Pi.single a 1 : Fin K → ℕ) i] (G (k + Pi.single a 1) l)) Ω
        rw [e]
        exact ((hG k l).ins_iterate a i (k i)).trans
          (iterate_congr h.isOpen (ih hn.2 hl') i (k i))
  exact h1 _ (List.nodup_finRange K) (List.mem_finRange a)

/-- The derivative of a product with a coordinate. -/
theorem ins_mul_coord (h : Smooth Ω f) (i j : Fin K) {y : Fin K → ℝ} (hy : y ∈ Ω) :
    F3cJet.ins i (fun y => (y j : ℂ) * f y) y =
      (y j : ℂ) * F3cJet.ins i f y - if i = j then f y else 0 := by
  have h2 := hasDerivAt_comp_update (h.differentiableAt hy).hasFDerivAt i
  have h3 : HasDerivAt (fun r => ((Function.update y i r j : ℝ) : ℂ))
      (if i = j then 1 else 0) (y i) := by
    by_cases hij : i = j
    · subst hij
      simpa using (hasDerivAt_id' (y i)).ofReal_comp
    · simpa [hij, Ne.symm hij] using hasDerivAt_const (y i) (y j : ℂ)
  have h4 := (h3.fun_mul h2).deriv
  rw [F3cJet.ins, F3cJet.ins, h2.deriv]
  simp only [Function.update_eq_self] at h4
  rw [h4]
  split_ifs <;> ring

theorem mul_coord (h : Smooth Ω f) (j : Fin K) : Smooth Ω fun y => (y j : ℂ) * f y :=
  ⟨h.isOpen, (Complex.ofRealCLM.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j).contDiff).contDiffOn.mul
      h.contDiffOn⟩

/-- **The iterated derivatives of a product with a coordinate.** -/
theorem insPow_mul_coord (h : Smooth Ω f) (k : Fin K → ℕ) (j : Fin K) :
    EqOn (F3cJet.insPow k fun y => (y j : ℂ) * f y)
      (fun y => (y j : ℂ) * F3cJet.insPow k f y -
        k j * F3cJet.insPow (k - Pi.single j 1) f y) Ω := by
  induction k using jet_nat_induction with
  | h0 =>
    intro y _
    have h0 (f : (Fin K → ℝ) → ℂ) : F3cJet.insPow 0 f = f := by
      unfold F3cJet.insPow
      induction List.finRange K with
      | nil => rfl
      | cons i l ih => rw [List.foldr_cons, ih]; rfl
    simp [h0]
  | h1 k a ih =>
    intro y hy
    have h1 := h.insPow k
    have h2 := h.insPow (k - Pi.single j 1)
    rw [← (h.mul_coord j).ins_insPow k a hy, ins_congr h.isOpen ih a hy]
    have h3 := (h1.mul_coord j).differentiableAt hy
    have h4 := h2.differentiableAt hy
    have h5 : F3cJet.ins a (fun y => (y j : ℂ) * F3cJet.insPow k f y -
        k j * F3cJet.insPow (k - Pi.single j 1) f y) y =
        F3cJet.ins a (fun y => (y j : ℂ) * F3cJet.insPow k f y) y -
          k j * F3cJet.ins a (F3cJet.insPow (k - Pi.single j 1) f) y := by
      have hu {u : (Fin K → ℝ) → ℂ} (h : DifferentiableAt ℝ u y) :
          DifferentiableAt ℝ (fun r => u (Function.update y a r)) (y a) :=
        (hasDerivAt_comp_update h.hasFDerivAt a).differentiableAt
      simp only [F3cJet.ins]
      rw [deriv_fun_sub (hu h3) ((hu h4).const_mul _), deriv_const_mul _ (hu h4)]
      ring
    rw [h5, h1.ins_mul_coord a j hy, h.ins_insPow k a hy, h.ins_insPow _ a hy]
    by_cases haj : a = j
    · subst haj
      have e1 : k + Pi.single a 1 - Pi.single a 1 = k := by funext c; simp
      rcases Nat.eq_zero_or_pos (k a) with h0 | h0
      · simp [h0, e1]
      · have e2 : k - Pi.single a 1 + Pi.single a 1 = k := by
          funext c
          by_cases hc : c = a
          · subst hc; simp; omega
          · simp [hc]
        simp only [e1, e2, ite_true, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
        ring
    · have e : k - Pi.single j 1 + Pi.single a 1 = k + Pi.single a 1 - Pi.single j 1 := by
        funext c
        by_cases hc : c = j
        · subst hc; simp [Ne.symm haj]
        · simp [hc]
      simp [haj, Ne.symm haj, e]

end Smooth

theorem insPow_zero (f : (Fin K → ℝ) → ℂ) : insPow 0 f = f := by
  unfold insPow
  induction List.finRange K with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih]; rfl

/-! ### Polynomials in the operators -/

/-- The action of a polynomial in the operators `ins` on `f`, at a point. -/
noncomputable def insPoly (f : (Fin K → ℝ) → ℂ) (y : Fin K → ℝ) :
    MvPolynomial (Fin K) ℝ →ₗ[ℝ] ℂ :=
  (basisMonomials (Fin K) ℝ).constr ℝ fun α => insPow (fun b => α b) f y

theorem insPoly_monomial (f : (Fin K → ℝ) → ℂ) (y : Fin K → ℝ) (α : Fin K →₀ ℕ) (r : ℝ) :
    insPoly f y (monomial α r) = r * insPow (fun b => α b) f y := by
  have h := (basisMonomials (Fin K) ℝ).constr_basis ℝ
    (fun α => insPow (fun b => α b) f y) α
  rw [coe_basisMonomials] at h
  rw [show (monomial α r : MvPolynomial (Fin K) ℝ) = r • monomial α 1 by simp [smul_monomial],
    map_smul, Complex.real_smul]
  exact congrArg ((r : ℂ) * ·) h

theorem insPoly_apply (f : (Fin K → ℝ) → ℂ) (y : Fin K → ℝ) (q : MvPolynomial (Fin K) ℝ) :
    insPoly f y q = ∑ α ∈ q.support, (q.coeff α : ℂ) * insPow (fun b => α b) f y := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => insPoly_monomial f y α _

namespace Smooth

variable {Ω : Set (Fin K → ℝ)} {f : (Fin K → ℝ) → ℂ}

theorem insPoly (h : Smooth Ω f) (q : MvPolynomial (Fin K) ℝ) :
    Smooth Ω fun y => insPoly f y q := by
  refine ⟨h.isOpen, ?_⟩
  simp only [insPoly_apply]
  exact ContDiffOn.sum fun α _ => contDiffOn_const.mul (h.insPow _).contDiffOn

/-- Multiplication by a variable is one more derivative. -/
theorem ins_insPoly (h : Smooth Ω f) (q : MvPolynomial (Fin K) ℝ) (a : Fin K)
    {y : Fin K → ℝ} (hy : y ∈ Ω) :
    F3cJet.ins a (fun y => F3cJet.insPoly f y q) y = F3cJet.insPoly f y (X a * q) := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, ← hp, ← hq, (h.insPoly p).ins_eq a hy, (h.insPoly q).ins_eq a hy,
      (h.insPoly (p + q)).ins_eq a hy]
    simp only [map_add]
    rw [fderiv_fun_add ((h.insPoly p).differentiableAt hy) ((h.insPoly q).differentiableAt hy)]
    simp only [_root_.add_apply]
    ring
  | monomial α r =>
    have h1 := h.insPow fun b => α b
    simp only [insPoly_monomial]
    have h2 : (X a : MvPolynomial (Fin K) ℝ) * monomial α r =
        monomial (α + Finsupp.single a 1) r := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    have h3 : (fun b => (α + Finsupp.single a 1 : Fin K →₀ ℕ) b) =
        (fun b => α b) + Pi.single a 1 := by
      funext b
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [h2, insPoly_monomial, h3, ← h.ins_insPow _ a hy]
    simp only [F3cJet.ins, deriv_const_mul_field]
    ring

/-- **An affine change of the variables**: the derivatives of `exp (-w y) f (Λᵀ y)`. -/
theorem insPow_affine {f : (Fin K' → ℝ) → ℂ} {Ω : Set (Fin K' → ℝ)} (h : Smooth Ω f)
    (Λ : Fin K → Fin K' → ℝ) (w : Fin K → ℝ) (k : Fin K → ℕ) {y : Fin K → ℝ}
    (hy : (fun a => ∑ b, y b * Λ b a) ∈ Ω) :
    F3cJet.insPow k (fun y => (Real.exp (-∑ b, y b * w b) : ℂ) * f fun a => ∑ b, y b * Λ b a) y =
      (Real.exp (-∑ b, y b * w b) : ℂ) * F3cJet.insPoly f (fun a => ∑ b, y b * Λ b a)
        (∏ b, (∑ a, C (Λ b a) * X a + C (w b)) ^ k b) := by
  classical
  let T (y : Fin K → ℝ) (a : Fin K') : ℝ := ∑ b, y b * Λ b a
  have hT : Continuous T := by fun_prop
  have hO : IsOpen (T ⁻¹' Ω) := h.isOpen.preimage hT
  let G (q : MvPolynomial (Fin K') ℝ) (y : Fin K → ℝ) : ℂ :=
    (Real.exp (-∑ b, y b * w b) : ℂ) * F3cJet.insPoly f (T y) q
  have hG (q : MvPolynomial (Fin K') ℝ) (i : Fin K) (y : Fin K → ℝ) (hy : T y ∈ Ω) :
      F3cJet.ins i (G q) y = G ((∑ a, C (Λ i a) * X a + C (w i)) * q) y := by
    have hq := h.insPoly q
    have h1 (r : ℝ) (b : Fin K) :
        Function.update y i r b = y b + (r - y i) * if b = i then 1 else 0 := by
      by_cases hb : b = i
      · subst hb; simp
      · simp [hb]
    have h2 : HasDerivAt (fun r => T (Function.update y i r)) (Λ i) (y i) := by
      refine hasDerivAt_pi.2 fun a => ?_
      have h3 : (fun r => T (Function.update y i r) a) = fun r => T y a + (r - y i) * Λ i a := by
        funext r
        simp only [T, h1, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h3]
      simpa using (((hasDerivAt_id' (y i)).sub_const (y i)).mul_const (Λ i a)).const_add (T y a)
    have h4 : HasDerivAt (fun r => ((Real.exp (-∑ b, Function.update y i r b * w b) : ℝ) : ℂ))
        ((Real.exp (-∑ b, y b * w b) * -w i : ℝ) : ℂ) (y i) := by
      have h3 : (fun r => -∑ b, Function.update y i r b * w b) =
          fun r => -(∑ b, y b * w b + (r - y i) * w i) := by
        funext r
        simp only [h1, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h5 : HasDerivAt (fun r => -∑ b, Function.update y i r b * w b) (-w i) (y i) := by
        rw [h3]
        exact ((((hasDerivAt_id' (y i)).sub_const (y i)).mul_const (w i)).const_add
          (∑ b, y b * w b)).fun_neg.congr_deriv (by simp)
      simpa using h5.exp.ofReal_comp
    have h5 : HasFDerivAt (fun z => F3cJet.insPoly f z q)
        (fderiv ℝ (fun z => F3cJet.insPoly f z q) (T y)) (T (Function.update y i (y i))) := by
      rw [Function.update_eq_self]
      exact (hq.differentiableAt hy).hasFDerivAt
    have h6 := (h4.fun_mul (h5.comp_hasDerivAt (y i) h2)).deriv
    have h7 : fderiv ℝ (fun z => F3cJet.insPoly f z q) (T y) (Λ i) =
        -∑ a, (Λ i a : ℂ) * F3cJet.insPoly f (T y) (X a * q) := by
      have h8 : Λ i = ∑ a, Λ i a • (Pi.single a 1 : Fin K' → ℝ) := by
        funext a
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h8, map_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, ← h.ins_insPoly q a hy, hq.ins_eq a hy, Complex.real_smul]
      ring
    have h9 : F3cJet.insPoly f (T y) ((∑ a, C (Λ i a) * X a + C (w i)) * q) =
        ∑ a, (Λ i a : ℂ) * F3cJet.insPoly f (T y) (X a * q) +
          (w i : ℂ) * F3cJet.insPoly f (T y) q := by
      rw [add_mul, Finset.sum_mul, map_add, map_sum]
      simp only [mul_assoc, ← smul_eq_C_mul (_ * _), ← smul_eq_C_mul q, map_smul,
        Complex.real_smul]
    simp only [Function.comp_def, Function.update_eq_self] at h6
    rw [h7] at h6
    rw [F3cJet.ins]
    simp only [G]
    rw [h6, h9]
    push_cast
    ring
  refine insPow_induction (ι := Unit) (p := fun k F => ∀ y, T y ∈ Ω →
    F () y = G (∏ b, (∑ a, C (Λ b a) * X a + C (w b)) ^ k b) y) (fun k i F hF y hy => ?_)
    (f := fun _ y => (Real.exp (-∑ b, y b * w b) : ℂ) * f (T y)) (fun y _ => ?_) k y hy
  · refine (ins_congr hO (fun y hy => hF y hy) i hy).trans ((hG _ i y hy).trans ?_)
    congr 1
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · have h1 : (1 : MvPolynomial (Fin K') ℝ) = monomial 0 1 := rfl
    have h2 : (fun b => (0 : Fin K' →₀ ℕ) b) = (0 : Fin K' → ℕ) := rfl
    simp only [G, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [h1, insPoly_monomial, h2, insPow_zero]
    simp

end Smooth

end QED.DimReg.F3cJet
