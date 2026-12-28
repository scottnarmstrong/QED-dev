/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolFamily
public import QED.DimReg.JetBound

/-!
# Holomorphic extensions of the integrals with numerators

* `ExtC`: all coefficients of a polynomial that depends on `(d, t)` have holomorphic extensions;
  this holds then also for the symbol `jetPow` of the derivatives;
* `JetParams.exists_ext_jetJ`: the integrals with numerators have holomorphic extensions after
  multiplication by a power of `d - 4`;
* `JetParams.isBigO_jetJ_of_support`: they are bounded, if the integrals at the labels that occur in
  the symbol are bounded.
-/

@[expose] public section

open Filter Topology Asymptotics MvPolynomial
open QED.DimReg.F3cJet
open QED.DimReg.LineCont.WeightFamily (Params)
open QED.DimReg.TwoLoopSESector (poch)

namespace QED.DimReg.LineCont.JetBound

variable {K : ℕ} {l : Filter ℝ} {t₀ : ℝ}

/-- All coefficients have holomorphic extensions. -/
def ExtC {σ : Type*} (l : Filter ℝ) (t₀ : ℝ) (m : ℝ × ℝ → MvPolynomial σ ℂ) : Prop :=
  ∀ α, Ext l t₀ 0 fun x => (m x).coeff α

theorem ExtC.add {σ : Type*} {m m' : ℝ × ℝ → MvPolynomial σ ℂ} (h : ExtC l t₀ m)
    (h' : ExtC l t₀ m') : ExtC l t₀ fun x => m x + m' x := fun α => by
  refine ((h α).add (h' α)).congr (.of_forall fun x => ?_)
  beta_reduce
  rw [AddMonoidAlgebra.coeff_add]
  rfl

theorem ExtC.mul {σ : Type*} {m m' : ℝ × ℝ → MvPolynomial σ ℂ} (h : ExtC l t₀ m)
    (h' : ExtC l t₀ m') : ExtC l t₀ fun x => m x * m' x := fun α => by
  classical
  simp only [coeff_mul]
  exact Ext.sum _ fun p _ => (h p.1).mul_left (h' p.2)

theorem ExtC.pderiv {σ : Type*} {m : ℝ × ℝ → MvPolynomial σ ℂ} (h : ExtC l t₀ m) (i : σ) :
    ExtC l t₀ fun x => MvPolynomial.pderiv i (m x) := fun α => by
  simp only [coeff_pderiv]
  exact (h (α + Finsupp.single i 1)).mul_left (.const _)

theorem extC_const {σ : Type*} (m : MvPolynomial σ ℂ) : ExtC l t₀ fun _ => m := fun _ => .const _

theorem ExtC.jetC {Q : ℝ × ℝ → MvPolynomial (Fin K) ℂ} (h : ExtC l t₀ Q) :
    ExtC l t₀ fun x => F3cJet.jetC (Q x) := fun α => by
  by_cases hα : ∃ β : Fin K →₀ ℕ, Finsupp.mapDomain some β = α
  · obtain ⟨β, rfl⟩ := hα
    simpa only [F3cJet.jetC, coeff_rename_mapDomain _ (Option.some_injective _)] using h β
  · have h0 : ∀ x, (F3cJet.jetC (Q x)).coeff α = 0 := fun x =>
      coeff_rename_eq_zero _ _ _ fun β hβ => absurd ⟨β, hβ⟩ hα
    simpa only [h0] using Ext.zero

/-- **The coefficients of the symbol** have holomorphic extensions if those of `P` have. -/
theorem extC_jetPow {P : ℝ × ℝ → MvPolynomial (Fin K) ℂ} (hP : ExtC l t₀ P) (k : Fin K → ℕ) :
    ExtC l t₀ fun x => jetPow (P x) k 1 := by
  induction k using jet_nat_induction with
  | h0 => simpa only [jetPow_zero, Module.End.one_apply] using extC_const 1
  | h1 k a ih =>
    simp only [jetPow_single_add, jetDer_apply]
    exact (ih.pderiv (some a)).add (((hP.pderiv a).jetC.mul (extC_const _)).mul ih)

namespace JetParams

variable {N : ℕ} {F : FacetFamily N}

/-- One finite set of exponents for the symbols at all parameters. -/
theorem exists_support {X : Type*} {L : Filter X} {A : Params F L} (J : JetParams A K)
    (n : Fin K → ℤ) : ∃ S : Finset (Option (Fin K) →₀ ℕ),
      ∀ x, (jetPow (J.P x) (negPart n) 1).support ⊆ S := by
  classical
  refine fin_jetPow ⟨(J.E.map fun e => Finsupp.equivFunOnFinite.symm (exF K e)).toFinset,
    fun x β hβ => ?_⟩ (negPart n)
  obtain ⟨e, he, h1⟩ := J.exps x β hβ
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, ?_⟩)
  rw [h1]
  exact Finsupp.equivFunOnFinite.symm_apply_apply β

/-- The factor of a monomial of the symbol, without the integral. -/
noncomputable def factor {X : Type*} {L : Filter X} {A : Params F L} (J : JetParams A K)
    (n : Fin K → ℤ) (α : Option (Fin K) →₀ ℕ) (d : ℂ) : ℂ :=
  (-1) ^ α none * poch (F.Lp * d / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b)) *
    (∏ i, poch (n (J.g i) : ℂ) (α (some (J.g i)))) *
      (Complex.Gamma ((d + 2 * (α none : ℕ)) / 2) *
        ∏ i, (Complex.Gamma ((n (J.g i) + (α (some (J.g i)) : ℤ) : ℤ) : ℂ))⁻¹)

theorem factor_differentiableAt {X : Type*} {L : Filter X} {A : Params F L} (J : JetParams A K)
    (n : Fin K → ℤ) (α : Option (Fin K) →₀ ℕ) :
    ∀ᶠ d in 𝓝 (4 : ℂ), DifferentiableAt ℂ (J.factor n α) d := by
  have h4 : ∀ᶠ d : ℂ in 𝓝 (4 : ℂ), 0 < ((d + 2 * (α none : ℕ)) / 2).re := by
    have h1 : Continuous fun d : ℂ => ((d + 2 * (α none : ℕ)) / 2).re := by fun_prop
    refine h1.continuousAt.eventually_const_lt ?_
    have h2 : ((4 : ℂ) + 2 * (α none : ℕ)) / 2 = ((2 + α none : ℝ) : ℂ) := by push_cast; ring
    beta_reduce
    rw [h2, Complex.ofReal_re]
    positivity
  filter_upwards [h4] with d hd
  have h1 : DifferentiableAt ℂ (fun d : ℂ => Complex.Gamma ((d + 2 * (α none : ℕ)) / 2)) d := by
    refine DifferentiableAt.comp d (Complex.differentiableAt_Gamma _ fun m hm => ?_) (by fun_prop)
    rw [hm] at hd
    simp only [Complex.neg_re, Complex.natCast_re, Left.neg_pos_iff] at hd
    exact absurd hd (not_lt.2 (Nat.cast_nonneg m))
  have h2 : DifferentiableAt ℂ (fun d : ℂ => poch (F.Lp * d / 2 - ∑ b, (n b : ℂ))
      (F.Lp * α none - (∑ b, α (some b) + ∑ b, negPart n b))) d := by
    unfold poch
    fun_prop
  unfold factor
  exact (((differentiableAt_const _).mul h2).mul_const _).mul (h1.mul_const _)

open Classical in
/-- The integral with numerators as a sum over a fixed finite set of exponents. -/
theorem jetJ_eq_sum {X : Type*} {L : Filter X} {A : Params F L} (J : JetParams A K)
    (n : Fin K → ℤ) {S : Finset (Option (Fin K) →₀ ℕ)}
    (hS : ∀ x, (jetPow (J.P x) (negPart n) 1).support ⊆ S) (x : X) :
    J.jetJ n x = ∑ α ∈ S, if ∀ b ∉ Set.range J.g, α (some b) = 0 then
      (-1) ^ (∑ b, negPart n b) * (jetPow (J.P x) (negPart n) 1).coeff α * J.factor n α (A.y x) *
        A.normJ (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) x else 0 := by
  rw [jetJ, jetLin_apply, Finset.mul_sum]
  refine (Finset.sum_subset (hS x) fun α _ hα => ?_).trans (Finset.sum_congr rfl fun α _ => ?_)
  · rw [notMem_support_iff.1 hα, zero_mul, mul_zero]
  · split
    · rw [factor, valJ]
      push_cast
      ring
    · rw [mul_zero, mul_zero]

/-- **The integrals with numerators** have holomorphic extensions after multiplication by a power
of `d - 4`. -/
theorem exists_ext_jetJ [l.NeBot] {A : Params F (l ×ˢ 𝓝 t₀)} (J : JetParams A K) (hl : l ≤ 𝓝 4)
    (hy : ∀ x, A.y x = x.1) (hc : ∀ t ∈ F.G, Ext l t₀ 0 fun x => (A.c x t.1 : ℂ))
    (hP : ExtC l t₀ J.P) {n : Fin K → ℤ} (hn : ∀ i, 1 ≤ n (J.g i)) :
    ∃ m, Ext l t₀ m (J.jetJ n) := by
  classical
  obtain ⟨S, hS⟩ := J.exists_support n
  have h1 (α : Option (Fin K) →₀ ℕ) := Params.exists_ext_normJ hl hy hc
    (n := fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (fun i => by have := hn i; omega) (α none)
  choose e he using h1
  refine ⟨∑ α ∈ S, e α, ?_⟩
  rw [funext (J.jetJ_eq_sum n hS)]
  refine Ext.sum _ fun α hα => ?_
  by_cases h2 : ∀ b ∉ Set.range J.g, α (some b) = 0
  · simp only [ite_eq_left h2]
    refine Ext.mul_left (((Ext.const _).mul_left (extC_jetPow hP (negPart n) α)).mul_left ?_)
      ((he α).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα))
    simp only [hy]
    exact .left (J.factor_differentiableAt n α)
  · simp only [ite_eq_right h2]
    exact .zero

/-- **Bounded integrals with numerators**: it is enough that the integrals at the labels that occur
in the symbol are bounded. -/
theorem isBigO_jetJ_of_support {X : Type*} {L : Filter X} {A : Params F L} (J : JetParams A K)
    {n : Fin K → ℤ}
    (hb : ∀ α : Option (Fin K) →₀ ℕ, (∃ x, α ∈ (jetPow (J.P x) (negPart n) 1).support) →
      (∀ b ∉ Set.range J.g, α (some b) = 0) →
        A.normJ (fun i => n (J.g i) + (α (some (J.g i)) : ℤ)) (α none) =O[L] fun _ => (1 : ℂ)) :
    J.jetJ n =O[L] fun _ => (1 : ℂ) := by
  classical
  obtain ⟨S, hS⟩ := J.exists_support n
  rw [funext (J.jetJ_eq_sum n hS)]
  refine IsBigO.fun_sum fun α _ => ?_
  by_cases h2 : ∀ b ∉ Set.range J.g, α (some b) = 0
  swap
  · simpa only [ite_eq_right h2] using isBigO_zero _ L
  simp only [ite_eq_left h2]
  by_cases h3 : ∃ x, α ∈ (jetPow (J.P x) (negPart n) 1).support
  swap
  · have h4 (x : X) : (jetPow (J.P x) (negPart n) 1).coeff α = 0 :=
      notMem_support_iff.1 fun h => h3 ⟨x, h⟩
    simpa only [h4, mul_zero, zero_mul] using isBigO_zero _ L
  have h4 := hb α h3 h2
  have h5 := A.isBigO_one_of_continuous
    (J.factor_differentiableAt n α).self_of_nhds.continuousAt
  simpa only [one_mul, mul_assoc] using
    (((bdd_jetPow J.bdd (negPart n) α).const_mul_left ((-1) ^ (∑ b, negPart n b))).mul h5).mul h4

end JetParams

end QED.DimReg.LineCont.JetBound

end
