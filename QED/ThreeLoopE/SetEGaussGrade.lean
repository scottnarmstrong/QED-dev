/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussScalar
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Gradings of the Gaussian mean and changes of the loop momenta

This file is independent of the family.

**Grading.** Give the loop momentum `k_a` a weight `ω a`; then `s_a` has weight `ω a`, `c_ab` has
weight `ω a + ω b` and `d` has weight `0` (`gWt ω`). The Gaussian mean `gE` preserves this weight
(`gE_support`). Degree bounds of the Gaussian mean therefore follow from the degrees of the
integrand in the loop momenta, before integration.

**Change of loop momenta.** `gPhi A` is the substitution `k_a = Σ_b A a b k'_b`. It commutes with
the Gaussian mean (`gPhi_gE`), and it turns the integrand for the lines `L` into the one for
the lines `gAct L A` (`gPhi_gScal`).
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert

/-- The weights of the ten variables for the weights `ω` of the loop momenta. -/
def gWt (ω : Fin 3 → ℕ) : Fin 10 → ℕ := gTen ω (fun a b => ω a + ω b) 0

/-! ### Supports of images -/

/-- A relation between the monomials of `F P` and those of `P`, from the case of a monomial. -/
theorem support_of_monomial (F : MvPolynomial (Fin 10) ℤ →+ MvPolynomial (Fin 10) ℤ)
    {r : (Fin 10 →₀ ℕ) → (Fin 10 →₀ ℕ) → Prop}
    (h : ∀ m c, ∀ n ∈ (F (monomial m c)).support, r n m) {P : MvPolynomial (Fin 10) ℤ}
    {n : Fin 10 →₀ ℕ} (hn : n ∈ (F P).support) : ∃ m ∈ P.support, r n m := by
  classical
  rw [P.as_sum, map_sum] at hn
  obtain ⟨m, hm, h'⟩ := Finset.mem_biUnion.1 (support_sum hn)
  exact ⟨m, hm, h m _ n h'⟩

/-- All monomials have weight at most `n`. -/
def LeWt (w : Fin 10 → ℕ) (n : ℕ) (P : MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ m ∈ P.support, Finsupp.weight w m ≤ n

section LeWt
variable {w : Fin 10 → ℕ} {n k : ℕ} {P Q : MvPolynomial (Fin 10) ℤ}

theorem LeWt.mono (h : LeWt w n P) (hk : n ≤ k) : LeWt w k P := fun m hm => (h m hm).trans hk

theorem LeWt.add (h : LeWt w n P) (h' : LeWt w n Q) : LeWt w n (P + Q) := fun m hm => by
  classical
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  exacts [h m hm, h' m hm]

theorem LeWt.mul (h : LeWt w n P) (h' : LeWt w k Q) : LeWt w (n + k) (P * Q) := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q hm)
  rw [map_add]
  exact add_le_add (h a ha) (h' b hb)

theorem leWt_C (c : ℤ) : LeWt w 0 (C c) := fun m hm => by
  classical
  rw [mem_support_iff, coeff_C] at hm
  have : 0 = m := by by_contra h0; exact hm (ite_eq_right h0)
  simp [← this]

theorem leWt_X (x : Fin 10) : LeWt w (w x) (X x) := fun m hm => by
  classical
  rw [mem_support_iff, coeff_X] at hm
  have : Finsupp.single x 1 = m := by by_contra h0; exact hm (ite_eq_right h0)
  simp [← this, Finsupp.weight_single]

theorem LeWt.C_mul_X (c : ℤ) {x : Fin 10} (h : w x ≤ n) : LeWt w n (C c * X x) :=
  ((leWt_C c).mul (leWt_X x)).mono (by omega)

end LeWt

/-- A substitution whose values have at most the weights of the variables does not raise the
weight. -/
theorem aeval_support {w w' : Fin 10 → ℕ} {f : Fin 10 → MvPolynomial (Fin 10) ℤ}
    (h : ∀ x, LeWt w' (w x) (f x)) {P : MvPolynomial (Fin 10) ℤ} {n : Fin 10 →₀ ℕ}
    (hn : n ∈ (aeval f P).support) :
    ∃ m ∈ P.support, Finsupp.weight w' n ≤ Finsupp.weight w m := by
  refine support_of_monomial (aeval f : _ →ₐ[ℤ] _).toRingHom.toAddMonoidHom
    (r := fun n m => Finsupp.weight w' n ≤ Finsupp.weight w m) (fun m c => ?_) hn
  have key : ∃ m' c', monomial m c = monomial m' c' ∧
      LeWt w' (Finsupp.weight w m') (aeval f (monomial m c)) := by
    refine induction_on_monomial (motive := fun p => ∃ m' c', p = monomial m' c' ∧
      LeWt w' (Finsupp.weight w m') (aeval f p)) (fun a => ⟨0, a, rfl, ?_⟩) ?_ m c
    · rw [map_zero, show aeval f (C a) = C a from (aeval f).commutes a]; exact leWt_C a
    · rintro p x ⟨m', c', rfl, hp⟩
      refine ⟨m' + Finsupp.single x 1, c', by simp [monomial_add_single], ?_⟩
      rw [map_mul, aeval_X, map_add, Finsupp.weight_single, one_smul]
      exact hp.mul (h x)
  obtain ⟨m', c', he, hm⟩ := key
  by_cases hc : c = 0
  · intro n hn; simp [hc] at hn
  · rcases (monomial_eq_monomial_iff _ _ _ _).1 he with ⟨rfl, _⟩ | ⟨h0, _⟩
    exacts [hm, absurd h0 hc]

/-! ### The grading of the Gaussian mean -/

private theorem der_monomial {w : Fin 10 → ℕ} {k : ℕ}
    {D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)}
    (h : ∀ x, IsWeightedHomogeneous w (D (X x)) (w x + k)) (m : Fin 10 →₀ ℕ) (c : ℤ) :
    IsWeightedHomogeneous w (D (monomial m c)) (Finsupp.weight w m + k) := by
  have key : ∃ m' c', monomial m c = monomial m' c' ∧
      IsWeightedHomogeneous w (D (monomial m c)) (Finsupp.weight w m' + k) := by
    refine induction_on_monomial (motive := fun p => ∃ m' c', p = monomial m' c' ∧
      IsWeightedHomogeneous w (D p) (Finsupp.weight w m' + k)) (fun a => ⟨0, a, rfl, ?_⟩) ?_ m c
    · rw [show D (C a) = 0 from D.map_algebraMap a]; exact isWeightedHomogeneous_zero _ _ _
    · rintro p x ⟨m', c', rfl, hp⟩
      refine ⟨m' + Finsupp.single x 1, c', by simp [monomial_add_single], ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.weight_single, one_smul]
      refine IsWeightedHomogeneous.add ?_ ?_
      · rw [add_assoc]; exact (isWeightedHomogeneous_monomial w m' c' rfl).mul (h x)
      · rw [show Finsupp.weight w m' + w x + k = w x + (Finsupp.weight w m' + k) by ring]
        exact (isWeightedHomogeneous_X ℤ w x).mul hp
  obtain ⟨m', c', he, hm⟩ := key
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact isWeightedHomogeneous_zero _ _ _
  · rcases (monomial_eq_monomial_iff _ _ _ _).1 he with ⟨rfl, _⟩ | ⟨h0, _⟩
    exacts [hm, absurd h0 hc]

private theorem gFst_hom {w : Fin 10 → ℕ} {k n : ℕ} {a Q : MvPolynomial (Fin 10) ℤ}
    {D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)}
    (ha : IsWeightedHomogeneous w a k)
    (h : ∀ x, IsWeightedHomogeneous w (D (X x)) (w x + k)) (hQ : IsWeightedHomogeneous w Q n) :
    IsWeightedHomogeneous w (gFst a D Q) (n + k) := by
  rw [gFst_apply]
  refine IsWeightedHomogeneous.add (by rw [add_comm n]; exact ha.mul hQ) ?_
  rw [Q.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  rw [← hQ (mem_support_iff.1 hm)]
  exact der_monomial h m _

private theorem hom_S (ω : Fin 3 → ℕ) (a : Fin 3) :
    IsWeightedHomogeneous (gWt ω) (gSv (gBas a)) (ω a) := by
  rw [gSv_bas]
  have := isWeightedHomogeneous_X ℤ (gWt ω) (![0, 1, 2] a)
  revert this; fin_cases a <;> exact id

private theorem hom_C (ω : Fin 3 → ℕ) (a b : Fin 3) :
    IsWeightedHomogeneous (gWt ω) (gCv (gBas a) (gBas b)) (ω a + ω b) := by
  rw [gCv_bas]
  have := isWeightedHomogeneous_X ℤ (gWt ω)
    ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) a b)
  revert this; fin_cases a <;> fin_cases b <;> first | exact id | (rw [add_comm]; exact id)

/-- The insertion of a scalar product raises the weight by its own weight. -/
theorem gLet_hom (ω : Fin 3 → ℕ) (x : Fin 10) {Q : MvPolynomial (Fin 10) ℤ} {n : ℕ}
    (hQ : IsWeightedHomogeneous (gWt ω) Q n) :
    IsWeightedHomogeneous (gWt ω) (gLet x Q) (n + gWt ω x) := by
  have hd : IsWeightedHomogeneous (gWt ω) (X 9 : MvPolynomial (Fin 10) ℤ) 0 :=
    isWeightedHomogeneous_X ℤ (gWt ω) 9
  have hU : ∀ a, IsWeightedHomogeneous (gWt ω) (gInU (gBas a) Q) (n + ω a) := fun a => by
    refine gFst_hom (hom_S ω a).neg (fun x => ?_) hQ
    rw [gDU_X]
    revert x
    refine (gTen_forall (p := fun x y => IsWeightedHomogeneous (gWt ω) y (gWt ω x + ω a))).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | exact isWeightedHomogeneous_zero _ _ _ | (rw [add_comm]; exact hom_C ω a _)
  have hQ' : ∀ a b, IsWeightedHomogeneous (gWt ω) (gInQ (gBas a) (gBas b) Q)
      (n + (ω a + ω b)) := fun a b => by
    refine gFst_hom (IsWeightedHomogeneous.sub (by simpa using hd.mul (hom_C ω a b))
      ((hom_S ω a).mul (hom_S ω b))) (fun x => ?_) hQ
    rw [gDQ_X]
    have h1 : ∀ c, IsWeightedHomogeneous (gWt ω) (gCv (gBas a) (gBas c) * gSv (gBas b) +
        gCv (gBas b) (gBas c) * gSv (gBas a)) (ω c + (ω a + ω b)) := fun c =>
      IsWeightedHomogeneous.add
        (by convert (hom_C ω a c).mul (hom_S ω b) using 1; ring)
        (by convert (hom_C ω b c).mul (hom_S ω a) using 1; ring)
    have h2 : ∀ c e, IsWeightedHomogeneous (gWt ω) (gCv (gBas a) (gBas c) * gCv (gBas b) (gBas e) +
        gCv (gBas b) (gBas c) * gCv (gBas a) (gBas e)) (ω c + ω e + (ω a + ω b)) := fun c e =>
      IsWeightedHomogeneous.add
        (by convert (hom_C ω a c).mul (hom_C ω b e) using 1; ring)
        (by convert (hom_C ω b c).mul (hom_C ω a e) using 1; ring)
    revert x
    exact (gTen_forall (p := fun x y => IsWeightedHomogeneous (gWt ω) y
      (gWt ω x + (ω a + ω b)))).2 ⟨h1 0, h1 1, h1 2, h2 0 0, h2 0 1, h2 0 2, h2 1 1, h2 1 2,
        h2 2 2, isWeightedHomogeneous_zero _ _ _⟩
  revert x
  refine (gTen_forall (p := fun x (A : Module.End ℤ _) =>
    IsWeightedHomogeneous (gWt ω) (A Q) (n + gWt ω x))).2
    ⟨hU 0, hU 1, hU 2, hQ' 0 0, hQ' 0 1, hQ' 0 2, hQ' 1 1, hQ' 1 2, hQ' 2 2, ?_⟩
  rw [gFst_apply, Derivation.zero_apply, add_zero, add_comm]
  exact hd.mul hQ

/-- The Gaussian mean of a monomial has the weight of the monomial. -/
theorem gE_monomial_hom (ω : Fin 3 → ℕ) (m : Fin 10 →₀ ℕ) (c : ℤ) :
    IsWeightedHomogeneous (gWt ω) (gE (monomial m c)) (Finsupp.weight (gWt ω) m) := by
  have key : ∃ m' c', monomial m c = monomial m' c' ∧
      IsWeightedHomogeneous (gWt ω) (gE (monomial m c)) (Finsupp.weight (gWt ω) m') := by
    refine induction_on_monomial (motive := fun p => ∃ m' c', p = monomial m' c' ∧
      IsWeightedHomogeneous (gWt ω) (gE p) (Finsupp.weight (gWt ω) m'))
      (fun a => ⟨0, a, rfl, ?_⟩) ?_ m c
    · rw [gE_apply, gEnd_C, mul_one, map_zero]; exact isWeightedHomogeneous_C _ _
    · rintro p x ⟨m', c', rfl, hp⟩
      refine ⟨m' + Finsupp.single x 1, c', by simp [monomial_add_single], ?_⟩
      rw [mul_comm, gE_X_mul, map_add, Finsupp.weight_single, one_smul]
      exact gLet_hom ω x hp
  obtain ⟨m', c', he, hm⟩ := key
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact isWeightedHomogeneous_zero _ _ _
  · rcases (monomial_eq_monomial_iff _ _ _ _).1 he with ⟨rfl, _⟩ | ⟨h0, _⟩
    exacts [hm, absurd h0 hc]

/-- **The Gaussian mean preserves the weights of the loop momenta.** -/
theorem gE_support (ω : Fin 3 → ℕ) {P : MvPolynomial (Fin 10) ℤ} {n : Fin 10 →₀ ℕ}
    (hn : n ∈ (gE P).support) :
    ∃ m ∈ P.support, Finsupp.weight (gWt ω) n = Finsupp.weight (gWt ω) m :=
  support_of_monomial gE.toAddMonoidHom
    (r := fun n m => Finsupp.weight (gWt ω) n = Finsupp.weight (gWt ω) m)
    (fun m c _ hn => gE_monomial_hom ω m c (mem_support_iff.1 hn)) hn

/-! ### Changes of the loop momenta -/

/-- The coefficients of `v·k` in the new momenta. -/
def gActV (v : Fin 3 → ℤ) (A : Fin 3 → Fin 3 → ℤ) : Fin 3 → ℤ := fun b => ∑ a, v a * A a b

/-- The lines in the new momenta. -/
def gAct (L : Fin 9 → Fin 3 → ℤ) (A : Fin 3 → Fin 3 → ℤ) : Fin 9 → Fin 3 → ℤ :=
  fun i => gActV (L i) A

/-- The substitution `k_a = Σ_b A a b k'_b`. -/
noncomputable def gPhi (A : Fin 3 → Fin 3 → ℤ) :
    MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval (gTen (fun a => gSv (A a)) (fun a b => gCv (A a) (A b)) (X 9))

variable (A : Fin 3 → Fin 3 → ℤ)

theorem gPhi_X (x : Fin 10) :
    gPhi A (X x) = gTen (fun a => gSv (A a)) (fun a b => gCv (A a) (A b)) (X 9) x := aeval_X _ _

theorem gPhi_C (n : ℤ) : gPhi A (C n) = C n := (gPhi A).commutes n

theorem gPhi_gSv (v : Fin 3 → ℤ) : gPhi A (gSv v) = gSv (gActV v A) := by
  have h : ∀ a, gPhi A (gVarS a) = gSv (A a) := fun a => by
    rw [gVarS, gPhi_X]; fin_cases a <;> rfl
  simp only [gSv, map_sum, map_mul, gPhi_C, h]
  simp only [gActV, Fin.sum_univ_three, C_add, C_mul]; ring

theorem gPhi_gCv (v w : Fin 3 → ℤ) : gPhi A (gCv v w) = gCv (gActV v A) (gActV w A) := by
  have h : ∀ a b, gPhi A (gVarC a b) = gCv (A a) (A b) := fun a b => by
    rw [gVarC, gPhi_X]; fin_cases a <;> fin_cases b <;> first | rfl | exact gCv_comm _ _
  rw [gCv]
  simp only [map_sum, map_mul, gPhi_C, h]
  simp only [gCv, gActV, Fin.sum_univ_three, C_add, C_mul]; ring

theorem gPhi_d : gPhi A (X 9) = X 9 := gPhi_X A 9

private theorem gPhi_der {D E : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)}
    (h : ∀ x, gPhi A (D (X x)) = E (gPhi A (X x))) (Q : MvPolynomial (Fin 10) ℤ) :
    gPhi A (D Q) = E (gPhi A Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [gPhi_C, show D (C a) = 0 from D.map_algebraMap a, show E (C a) = 0 from
      E.map_algebraMap a, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp => simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, h]

theorem gPhi_gInU (v : Fin 3 → ℤ) (Q : MvPolynomial (Fin 10) ℤ) :
    gPhi A (gInU v Q) = gInU (gActV v A) (gPhi A Q) := by
  rw [gInU, gInU, gFst_apply, gFst_apply, map_add, map_mul, map_neg, gPhi_gSv,
    gPhi_der A (E := gDU (gActV v A))]
  rw [gX_eq_ten]
  refine (gTen_forall (p := fun _ y => gPhi A (gDU v y) = gDU (gActV v A) (gPhi A y))).2 ?_
  simp [gDU_gSv, gDU_gCv, gDU_d, gPhi_gSv, gPhi_gCv, gPhi_d]

theorem gPhi_gInQ (v w : Fin 3 → ℤ) (Q : MvPolynomial (Fin 10) ℤ) :
    gPhi A (gInQ v w Q) = gInQ (gActV v A) (gActV w A) (gPhi A Q) := by
  rw [gInQ, gInQ, gFst_apply, gFst_apply, map_add, map_mul, map_sub, map_mul, map_mul, gPhi_gSv,
    gPhi_gSv, gPhi_gCv, gPhi_d, gPhi_der A (E := gDQ (gActV v A) (gActV w A))]
  rw [gX_eq_ten]
  refine (gTen_forall (p := fun _ y => gPhi A (gDQ v w y) =
    gDQ (gActV v A) (gActV w A) (gPhi A y))).2 ?_
  simp [gDQ_gSv, gDQ_gCv, gDQ_d, gPhi_gSv, gPhi_gCv, gPhi_d]

/-- **The Gaussian mean commutes with a change of the loop momenta.** -/
theorem gPhi_gE (P : MvPolynomial (Fin 10) ℤ) : gPhi A (gE P) = gE (gPhi A P) := by
  have hb : ∀ a, gActV (gBas a) A = A a := fun a => by
    funext b; simp [gActV, gBas]
  induction P using MvPolynomial.induction_on with
  | C a => rw [gPhi_C, gE_apply, gEnd_C, mul_one, gPhi_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    rw [mul_comm, gE_X_mul, map_mul, gE_mul, ← hp, gPhi_X]
    revert x
    refine (gTen_forall (p := fun x (B : Module.End ℤ _) => gPhi A (B (gE p)) =
      gEnd (gTen (fun a => gSv (A a)) (fun a b => gCv (A a) (A b)) (X 9) x)
        (gPhi A (gE p)))).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 3 exact (gPhi_gInU A _ _).trans (by rw [hb, ← gEnd_gSv]; rfl)
    iterate 6 exact (gPhi_gInQ A _ _ _).trans (by simp only [hb]; rw [← gEnd_gCv]; rfl)
    refine Eq.trans ?_ (gEnd_d _).symm
    rw [gFst_apply, Derivation.zero_apply, add_zero, map_mul, gPhi_d]

theorem gPhi_gDim (p : Poly) : gPhi A (gDim p) = gDim p := by
  induction p with
  | nil => exact map_zero _
  | cons a p ih =>
    have h : gDim (a :: p) = C a + X 9 * gDim p := rfl
    rw [h, map_add, map_mul, gPhi_C, gPhi_d, ih]

/-- The integrand in the new momenta. -/
theorem gPhi_gScal {ι : Type*} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : ι → ℤ)
    (kk : ι → Fin 9 → ℕ) (T : List (ι × Poly)) :
    gPhi A (gScal L e sg kk T) = gScal (gAct L A) e sg kk T := by
  rw [gScal, map_list_sum, List.map_map, gScal]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have h2 : ∀ i, (2 * C (e i) : MvPolynomial (Fin 10) ℤ) = C (2 * e i) := fun i => by simp
  simp only [Function.comp_apply, map_mul, gPhi_C, gPhi_gDim, gDenPow, map_prod, map_pow, gDen, h2,
    map_sub, gPhi_gCv, gPhi_gSv, gAct]

end QED.ThreeLoopE.SetEGauss
