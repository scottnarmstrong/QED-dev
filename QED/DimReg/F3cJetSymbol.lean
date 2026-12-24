/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFaceDeriv
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Symbols of the derivatives of a power of a polynomial

For a polynomial `P` in `K` variables, `JetSym K` is the polynomial ring in the same variables and
one more, `s`; the symbol `Q s ^ j` stands for the function
`(-z)(-z-1)⋯(-z-j+1) P ^ (-z-j) Q` (`jetEv`). In this normalization the partial derivative in the
variable `b` acts by the operator `jetDer P b = ∂_b + (∂_b P) s`, which does not depend on `z`
(`hasDerivAt_jetEv`). These operators commute (`jetDer_comm`), and the operator
`jetKer P z = P s + z + s ∂_s` commutes with them and evaluates to `0` (`jetEv_jetKer`).
`jetPow P k` is the composition of the derivatives with multiplicities `k`.
-/

@[expose] public section

open MvPolynomial QED.DimReg.ThreeLoop

namespace QED.DimReg.F3cJet

variable {K : ℕ}

/-- The symbols: polynomials in the variables `x_b` (`some b`) and `s` (`none`). -/
abbrev JetSym (K : ℕ) := MvPolynomial (Option (Fin K)) ℂ

/-- A polynomial as a symbol without `s`. -/
noncomputable abbrev jetC (Q : MvPolynomial (Fin K) ℂ) : JetSym K := rename some Q

/-- The variable `s`. -/
noncomputable abbrev jetS : JetSym K := X none

/-- Induction on symbols through the products `Q s ^ j`. -/
theorem jetSym_induction {p : JetSym K → Prop}
    (h : ∀ (Q : MvPolynomial (Fin K) ℂ) (j : ℕ), p (jetC Q * jetS ^ j))
    (ha : ∀ m m', p m → p m' → p (m + m')) (m : JetSym K) : p m := by
  induction m using MvPolynomial.induction_on' with
  | add p q hp hq => exact ha _ _ hp hq
  | monomial α c =>
    have := h (monomial α.some c) (α none)
    rwa [show (monomial α c : JetSym K) = jetC (monomial α.some c) * jetS ^ (α none) from ?_]
    have he : Finsupp.mapDomain some α.some + Finsupp.single none (α none) = α := by
      ext i
      cases i with
      | none => simp [Finsupp.mapDomain_of_notMem_range]
      | some b => simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    rw [jetC, rename_monomial, jetS, X_pow_eq_monomial, monomial_mul_monomial, mul_one, he]

/-- The derivative `∂_b + (∂_b P) s`. -/
noncomputable def jetDer (P : MvPolynomial (Fin K) ℂ) (b : Fin K) : Module.End ℂ (JetSym K) :=
  (pderiv (some b)).toLinearMap + LinearMap.mulLeft ℂ (jetC (pderiv b P) * jetS)

theorem jetDer_apply (P : MvPolynomial (Fin K) ℂ) (b : Fin K) (m : JetSym K) :
    jetDer P b m = pderiv (some b) m + jetC (pderiv b P) * jetS * m := rfl

theorem pderiv_jetC (b : Fin K) (Q : MvPolynomial (Fin K) ℂ) :
    pderiv (some b) (jetC Q) = jetC (pderiv b Q) :=
  pderiv_rename (Option.some_injective _) b Q

theorem pderiv_none_jetC (Q : MvPolynomial (Fin K) ℂ) : pderiv none (jetC Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p i hp => simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_zero, add_zero,
      pderiv_X_of_ne (Option.some_ne_none i), ]

theorem jetDer_comm (P : MvPolynomial (Fin K) ℂ) (a b : Fin K) :
    Commute (jetDer P a) (jetDer P b) := by
  refine LinearMap.ext fun m => ?_
  simp only [Module.End.mul_apply, jetDer_apply, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_jetC, pderiv_X_of_ne (Option.some_ne_none _).symm, pderiv_comm (some a) (some b) m,
    pderiv_comm a b P]
  ring

/-- `∂_a x_b = x_b ∂_a + δ_{ab}`. -/
theorem jetDer_X_mul (P : MvPolynomial (Fin K) ℂ) (a b : Fin K) (m : JetSym K) :
    jetDer P a (X (some b) * m) = X (some b) * jetDer P a m + if a = b then m else 0 := by
  classical
  simp only [jetDer_apply, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
    Option.some.injEq]
  split_ifs with h1 h2 h2 <;> first | (exact absurd h1.symm h2) | (exact absurd h2.symm h1) | ring

/-- The operator `P s + z + s ∂_s`, which evaluates to `0`. -/
noncomputable def jetKer (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (m : JetSym K) : JetSym K :=
  jetC P * jetS * m + C z * m + jetS * pderiv none m

theorem jetDer_jetKer (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (b : Fin K) (m : JetSym K) :
    jetDer P b (jetKer P z m) = jetKer P z (jetDer P b m) := by
  simp only [jetDer_apply, jetKer, map_add, Derivation.leibniz, smul_eq_mul, pderiv_jetC,
    pderiv_none_jetC, pderiv_X_of_ne (Option.some_ne_none _).symm, pderiv_C, pderiv_X_self,
    pderiv_comm (some b) none m]
  ring

/-! ### Iterated derivatives -/

theorem jetPow_comm (P : MvPolynomial (Fin K) ℂ) : Pairwise fun a b =>
    ∀ (x y : Multiplicative ℕ), Commute (powersHom _ (jetDer P a) x)
      (powersHom _ (jetDer P b) y) := fun a b _ x y => by
  simpa only [powersHom_apply] using (jetDer_comm P a b).pow_pow _ _

/-- The composition of the derivatives with multiplicities `k`. -/
noncomputable def jetPow (P : MvPolynomial (Fin K) ℂ) (k : Fin K → ℕ) :
    Module.End ℂ (JetSym K) :=
  MonoidHom.noncommPiCoprod (fun b => powersHom _ (jetDer P b)) (jetPow_comm P)
    fun b => Multiplicative.ofAdd (k b)

theorem jetPow_add (P : MvPolynomial (Fin K) ℂ) (k k' : Fin K → ℕ) :
    jetPow P (k + k') = jetPow P k * jetPow P k' := by
  unfold jetPow
  rw [← map_mul]
  rfl

theorem jetPow_single (P : MvPolynomial (Fin K) ℂ) (a : Fin K) (j : ℕ) :
    jetPow P (Pi.single a j) = jetDer P a ^ j := by
  unfold jetPow
  have h : (fun b => Multiplicative.ofAdd ((Pi.single a j : Fin K → ℕ) b)) =
      Pi.mulSingle a (Multiplicative.ofAdd j) := by
    funext b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  rw [h, MonoidHom.noncommPiCoprod_mulSingle, powersHom_apply, toAdd_ofAdd]

@[simp] theorem jetPow_zero (P : MvPolynomial (Fin K) ℂ) : jetPow P 0 = 1 := by
  unfold jetPow
  exact map_one _

theorem jetPow_add_single (P : MvPolynomial (Fin K) ℂ) (k : Fin K → ℕ) (a : Fin K)
    (m : JetSym K) : jetPow P (k + Pi.single a 1) m = jetPow P k (jetDer P a m) := by
  rw [jetPow_add, jetPow_single, pow_one, Module.End.mul_apply]

theorem jetPow_single_add (P : MvPolynomial (Fin K) ℂ) (k : Fin K → ℕ) (a : Fin K)
    (m : JetSym K) : jetPow P (k + Pi.single a 1) m = jetDer P a (jetPow P k m) := by
  rw [add_comm, jetPow_add, jetPow_single, pow_one, Module.End.mul_apply]

/-- Induction on multiplicities. -/
theorem jet_nat_induction {p : (Fin K → ℕ) → Prop} (h0 : p 0)
    (h1 : ∀ k a, p k → p (k + Pi.single a 1)) (k : Fin K → ℕ) : p k := by
  suffices H : ∀ n, ∀ k : Fin K → ℕ, ∑ a, k a = n → p k from H _ k rfl
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by
      funext a
      exact (Finset.sum_eq_zero_iff.1 hk) a (Finset.mem_univ a)
    exact this ▸ h0
  | succ n ih =>
    intro k hk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hk.trans_ne n.succ_ne_zero)
    have he : k = (k - Pi.single a 1) + Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst hb; simp; omega
      · simp [hb]
    rw [he]
    refine h1 _ _ (ih _ ?_)
    rw [he] at hk
    simpa [Finset.sum_add_distrib] using hk

theorem jetPow_jetKer (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (k : Fin K → ℕ) (m : JetSym K) :
    jetPow P k (jetKer P z m) = jetKer P z (jetPow P k m) := by
  induction k using jet_nat_induction generalizing m with
  | h0 => simp
  | h1 k a ih => rw [jetPow_add_single, jetDer_jetKer, ih, jetPow_add_single]

/-- Leibniz rule for multiplication by a variable. -/
theorem jetPow_X_mul (P : MvPolynomial (Fin K) ℂ) (k : Fin K → ℕ) (b : Fin K) (m : JetSym K) :
    jetPow P k (X (some b) * m) =
      X (some b) * jetPow P k m + (k b : ℂ) • jetPow P (k - Pi.single b 1) m := by
  induction k using jet_nat_induction generalizing m with
  | h0 => simp
  | h1 k a ih =>
    rw [jetPow_add_single, jetDer_X_mul, map_add, ih, jetPow_add_single]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      rcases Nat.eq_zero_or_pos (k a) with h0 | h0
      · have hk : k + Pi.single a 1 - Pi.single a 1 = k := by funext c; simp
        simp [h0, hk]
      · have hk : k - Pi.single a 1 + Pi.single a 1 = k := by
          funext c
          by_cases hc : c = a
          · subst hc; simp; omega
          · simp [hc]
        have hk' : k + Pi.single a 1 - Pi.single a 1 = k := by funext c; simp
        rw [← jetPow_add_single P (k - Pi.single a 1), hk, hk']
        simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    · have hk : k + Pi.single a 1 - Pi.single b 1 = k - Pi.single b 1 + Pi.single a 1 := by
        funext c
        by_cases hc : c = b
        · subst hc; simp [Ne.symm hab]
        · simp [hc]
      rw [ite_eq_right hab, map_zero, add_zero, hk, jetPow_add_single]
      simp [Ne.symm hab]

/-! ### Evaluation -/

/-- The function with symbol `m`: `Q s ^ j ↦ (-z)⋯(-z-j+1) P ^ (-z-j) Q` at the point `y`. -/
noncomputable def jetEv (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ) :
    JetSym K →ₗ[ℂ] ℂ :=
  (basisMonomials (Option (Fin K)) ℂ).constr ℂ fun α =>
    fallC (-z) (α none) * (eval y P) ^ (-z - (α none : ℂ)) * ∏ b, y b ^ α (some b)

theorem jetEv_monomial (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ)
    (α : Option (Fin K) →₀ ℕ) (c : ℂ) : jetEv P z y (monomial α c) =
      c * (fallC (-z) (α none) * (eval y P) ^ (-z - (α none : ℂ)) * ∏ b, y b ^ α (some b)) := by
  have h := (basisMonomials (Option (Fin K)) ℂ).constr_basis ℂ (fun α =>
    fallC (-z) (α none) * (eval y P) ^ (-z - (α none : ℂ)) * ∏ b, y b ^ α (some b)) α
  rw [coe_basisMonomials] at h
  rw [show (monomial α c : JetSym K) = c • monomial α 1 by simp [smul_monomial], map_smul,
    smul_eq_mul]
  exact congrArg (c * ·) h

theorem jetEv_mul_pow (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ)
    (Q : MvPolynomial (Fin K) ℂ) (j : ℕ) : jetEv P z y (jetC Q * jetS ^ j) =
      eval y Q * (fallC (-z) j * (eval y P) ^ (-z - (j : ℂ))) := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [jetC, map_add, add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial α c =>
    rw [jetC, rename_monomial, jetS, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      jetEv_monomial, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    have h0 : (Finsupp.mapDomain some α + Finsupp.single none j : Option (Fin K) →₀ ℕ) none =
        j := by
      simp [Finsupp.mapDomain_of_notMem_range]
    have h1 (b : Fin K) :
        (Finsupp.mapDomain some α + Finsupp.single none j : Option (Fin K) →₀ ℕ) (some b) =
          α b := by
      simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    simp only [h0, h1]
    ring

theorem jetEv_one (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ) :
    jetEv P z y 1 = (eval y P) ^ (-z) := by
  have h := jetEv_mul_pow P z y 1 0
  simpa [fallC_zero] using h

theorem jetEv_X_mul (P : MvPolynomial (Fin K) ℂ) (z : ℂ) (y : Fin K → ℂ) (b : Fin K)
    (m : JetSym K) : jetEv P z y (X (some b) * m) = y b * jetEv P z y m := by
  induction m using jetSym_induction with
  | h Q j =>
    have : (X (some b) : JetSym K) * (jetC Q * jetS ^ j) = jetC (X b * Q) * jetS ^ j := by
      simp only [jetC, map_mul, rename_X]; ring
    rw [this, jetEv_mul_pow, jetEv_mul_pow, map_mul, eval_X]
    ring
  | ha m m' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]

theorem jetEv_jetKer (P : MvPolynomial (Fin K) ℂ) (z : ℂ) {y : Fin K → ℂ} (hy : eval y P ≠ 0)
    (m : JetSym K) : jetEv P z y (jetKer P z m) = 0 := by
  induction m using jetSym_induction with
  | h Q j =>
    have : jetKer P z (jetC Q * jetS ^ j) =
        jetC (P * Q) * jetS ^ (j + 1) + (z + j) • (jetC Q * jetS ^ j) := by
      simp only [jetKer, Derivation.leibniz, Derivation.leibniz_pow, pderiv_none_jetC, jetC,
        map_mul, pderiv_X_self, smul_eq_mul, add_smul, smul_eq_C_mul, map_natCast]
      rcases j with _ | j
      · simp; ring
      · simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring
    rw [this, map_add, map_smul, jetEv_mul_pow, jetEv_mul_pow, map_mul, fallC_succ, smul_eq_mul]
    have hp : eval y P * eval y P ^ (-z - ((j + 1 : ℕ) : ℂ)) = eval y P ^ (-z - (j : ℂ)) := by
      conv_lhs => rw [← Complex.cpow_one (eval y P), Complex.cpow_one, mul_comm]
      rw [show -z - (j : ℂ) = -z - ((j + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
        Complex.cpow_add _ _ hy, Complex.cpow_one]
    rw [← hp]
    ring
  | ha m m' h h' =>
    have : jetKer P z (m + m') = jetKer P z m + jetKer P z m' := by
      simp only [jetKer, map_add]; ring
    rw [this, map_add, h, h', add_zero]

theorem hasDerivAt_eval_update_complex (P : MvPolynomial (Fin K) ℂ) (y : Fin K → ℂ) (i : Fin K)
    (t : ℂ) : HasDerivAt (fun s => eval (Function.update y i s) P)
      (eval (Function.update y i t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on generalizing t with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa only [map_add] using (hp t).fun_add (hq t)
  | mul_X p j hp =>
    have hX : HasDerivAt (fun s => Function.update y i s j)
        (eval (Function.update y i t) (pderiv i (X j))) t := by
      by_cases hj : j = i
      · subst hj; simpa using hasDerivAt_id' t
      · simpa [hj, pderiv_X_of_ne hj] using hasDerivAt_const t (y j)
    have := (hp t).fun_mul hX
    simp only [map_mul, eval_X, Derivation.leibniz, map_add, smul_eq_mul]
    convert this using 1
    ring

/-- **The derivative of the function with symbol `m`** in the variable `a` has the symbol
`jetDer P a m`. -/
theorem hasDerivAt_jetEv (P : MvPolynomial (Fin K) ℂ) (z : ℂ) {y : Fin K → ℂ}
    (hy : eval y P ∈ Complex.slitPlane) (a : Fin K) (m : JetSym K) :
    HasDerivAt (fun t => jetEv P z (Function.update y a t) m) (jetEv P z y (jetDer P a m))
      (y a) := by
  induction m using jetSym_induction with
  | h Q j =>
    have hs : jetDer P a (jetC Q * jetS ^ j) =
        jetC (pderiv a Q) * jetS ^ j + jetC (pderiv a P * Q) * jetS ^ (j + 1) := by
      simp only [jetDer_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_jetC,
        pderiv_X_of_ne (Option.some_ne_none _).symm, smul_eq_mul, jetC, map_mul]
      ring
    rw [hs, map_add, jetEv_mul_pow, jetEv_mul_pow, map_mul, fallC_succ]
    simp only [jetEv_mul_pow]
    have hQ := hasDerivAt_eval_update_complex Q y a (y a)
    have hP := hasDerivAt_eval_update_complex P y a (y a)
    rw [Function.update_eq_self] at hQ hP
    have hG := hP.cpow_const (c := -z - (j : ℂ)) (by rwa [Function.update_eq_self])
    rw [Function.update_eq_self] at hG
    have H := hQ.fun_mul (hG.const_mul (fallC (-z) j))
    refine H.congr_deriv ?_
    rw [Function.update_eq_self]
    rw [show -z - ((j + 1 : ℕ) : ℂ) = -z - (j : ℂ) - 1 by push_cast; ring]
    ring
  | ha m m' h h' => simpa only [map_add] using h.fun_add h'

/-! ### Degrees -/

/-- Every monomial `x ^ α s ^ j` of the symbol satisfies `|α| + κ ≤ L j`. -/
def JetDeg (L κ : ℕ) (m : JetSym K) : Prop :=
  ∀ α ∈ m.support, (∑ b, α (some b)) + κ ≤ L * α none

theorem JetDeg.add {L κ : ℕ} {m m' : JetSym K} (h : JetDeg L κ m) (h' : JetDeg L κ m') :
    JetDeg L κ (m + m') := by
  classical
  intro α hα
  rcases Finset.mem_union.1 (support_add hα) with hα | hα
  · exact h α hα
  · exact h' α hα

theorem JetDeg.jetDer {L κ : ℕ} {m : JetSym K} (h : JetDeg L κ m)
    {P : MvPolynomial (Fin K) ℂ} (hP : ∀ α ∈ P.support, ∑ b, α b ≤ L) (a : Fin K) :
    JetDeg L (κ + 1) (jetDer P a m) := by
  classical
  have hpd {σ : Type} [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℂ) (i : σ) (α : σ →₀ ℕ)
      (hα : α ∈ (pderiv i Q).support) : α + Finsupp.single i 1 ∈ Q.support := by
    rw [mem_support_iff, coeff_pderiv] at hα
    exact mem_support_iff.2 (left_ne_zero_of_mul hα)
  rw [jetDer_apply]
  refine JetDeg.add (fun α hα => ?_) fun α hα => ?_
  · have := h _ (hpd m (some a) α hα)
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Option.some.injEq, reduceCtorEq, ite_false, add_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    omega
  · obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hα)
    have h1 := h γ hγ
    obtain ⟨β', hβ', δ, hδ, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hβ)
    rw [jetS, support_X, Finset.mem_singleton] at hδ
    subst hδ
    rw [jetC, support_rename_of_injective (Option.some_injective _), Finset.mem_image] at hβ'
    obtain ⟨u, hu, rfl⟩ := hβ'
    have h2 := hP _ (hpd P a u hu)
    have hn : (Finsupp.mapDomain some u : Option (Fin K) →₀ ℕ) none = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, reduceCtorEq, ite_false, add_zero, hn,
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _)] at h2 ⊢
    rw [mul_add, mul_add]
    omega

theorem jetDeg_jetPow {L : ℕ} {P : MvPolynomial (Fin K) ℂ}
    (hP : ∀ α ∈ P.support, ∑ b, α b ≤ L) (k : Fin K → ℕ) :
    JetDeg L (∑ b, k b) (jetPow P k 1) := by
  induction k using jet_nat_induction with
  | h0 =>
    intro α hα
    have : α = 0 := by
      by_contra h
      exact mem_support_iff.1 hα (by simp [coeff_one, Ne.symm h])
    simp [this]
  | h1 k a ih =>
    rw [jetPow_single_add]
    simpa [Finset.sum_add_distrib] using ih.jetDer hP a

end QED.DimReg.F3cJet
