/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import Mathlib.Algebra.MvPolynomial.Derivation
import QED.DimReg.OrthantFTC
import Mathlib.Tactic.FieldSimp

/-!
# Integration by parts for ultraviolet letters at fixed photon parameters

An ultraviolet block with `n` electron lines has a first Symanzik polynomial `U` and covariances
`R i j` of its lines, functions of the electron parameters `x`. `Block` records what is needed: the
derivatives of `U` and `R`, the bounds of `R i j` and `x i * R i j`, and the convergence of the
integral of `U ^ (-s)`.

The polynomials in the atoms `x i * R i j` and `R i j` are bounded, and `x k ∂ₖ` maps them to such
polynomials (`dil`). So the integral of a total derivative vanishes for every such polynomial
(`Block.integral_ibp`), and every letter that is such a polynomial times `U ^ (-s)` converges
(`Block.integrableOn`).
-/

@[expose] public section

open MeasureTheory Set MvPolynomial QED.DimReg.DilVal

namespace QED.ThreeLoopE.Sharp

variable {n : ℕ}

/-- The atoms: `inl (i, j)` is `x i * R i j`, and `inr (i, j)` is `R i j`. -/
abbrev Atom (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- The atom `x i * R i j`. -/
noncomputable abbrev xR (i j : Fin n) : MvPolynomial (Atom n) ℝ := X (.inl (i, j))

/-- The atom `R i j`. -/
noncomputable abbrev cR (i j : Fin n) : MvPolynomial (Atom n) ℝ := X (.inr (i, j))

/-- The operator `x k ∂ₖ` on the polynomials in the atoms. -/
noncomputable def dil (k : Fin n) :
    Derivation ℝ (MvPolynomial (Atom n) ℝ) (MvPolynomial (Atom n) ℝ) :=
  mkDerivation ℝ fun
    | .inl (i, j) => (if i = k then xR i j else 0) - xR i k * xR k j
    | .inr (i, j) => -(cR i k * xR k j)

/-- An ultraviolet block at fixed photon parameters. -/
structure Block (n : ℕ) where
  /-- The first Symanzik polynomial. -/
  U : (Fin n → ℝ) → ℝ
  /-- The covariances of the lines. -/
  R : Fin n → Fin n → (Fin n → ℝ) → ℝ
  /-- A bound of the atoms. -/
  B : ℝ
  /-- The integral of `U ^ (-s)` converges for `s` above this number. -/
  s₀ : ℝ
  U_pos : ∀ x ∈ orth (Fin n), 0 < U x
  cont_U : ContinuousOn U (orth (Fin n))
  cont_R : ∀ i j, ContinuousOn (R i j) (orth (Fin n))
  deriv_U : ∀ x ∈ orth (Fin n), ∀ k,
    HasDerivAt (fun t => U (Function.update x k t)) (U x * R k k x) (x k)
  deriv_R : ∀ x ∈ orth (Fin n), ∀ i j k,
    HasDerivAt (fun t => R i j (Function.update x k t)) (-(R i k x * R k j x)) (x k)
  bound_R : ∀ x ∈ orth (Fin n), ∀ i j, |R i j x| ≤ B
  bound_X : ∀ x ∈ orth (Fin n), ∀ i j, |x i * R i j x| ≤ B
  conv : ∀ s, s₀ < s → IntegrableOn (fun x => U x ^ (-s)) (orth (Fin n))

namespace Block

variable (S : Block n)

/-- The values of the atoms. -/
def pt (x : Fin n → ℝ) : Atom n → ℝ
  | .inl (i, j) => x i * S.R i j x
  | .inr (i, j) => S.R i j x

theorem hasDerivAt_pt {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (k : Fin n)
    (P : MvPolynomial (Atom n) ℝ) : HasDerivAt (fun t => aeval (S.pt (Function.update x k t)) P)
      ((x k)⁻¹ * aeval (S.pt x) (dil k P)) (x k) := by
  have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x k) a
  | add P Q hP hQ => simpa only [map_add, mul_add] using hP.fun_add hQ
  | mul_X P j hP =>
    have hj : HasDerivAt (fun t => S.pt (Function.update x k t) j)
        ((x k)⁻¹ * aeval (S.pt x) (dil k (X j))) (x k) := by
      rcases j with ⟨i, j⟩ | ⟨i, j⟩
      · have h1 : HasDerivAt (fun t => Function.update x k t i) (if i = k then 1 else 0) (x k) := by
          by_cases hi : i = k
          · subst hi; simpa using hasDerivAt_id' (x i)
          · simpa [hi] using hasDerivAt_const (x k) (x i)
        refine (h1.fun_mul (S.deriv_R x hx i j k)).congr_deriv ?_
        by_cases hi : i = k
        · subst hi; simp [dil, pt, mkDerivation_X]; field_simp; ring
        · simp [dil, pt, mkDerivation_X, hi]; field_simp
      · refine (S.deriv_R x hx i j k).congr_deriv ?_
        simp [dil, pt, mkDerivation_X]; field_simp
    simp only [map_mul, aeval_X]
    refine (hP.fun_mul hj).congr_deriv ?_
    simp only [Function.update_eq_self, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X]
    ring

theorem bounded (P : MvPolynomial (Atom n) ℝ) :
    ∃ C, ∀ x ∈ orth (Fin n), |aeval (S.pt x) P| ≤ C := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, fun x _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    refine ⟨p + q, fun x hx => ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))
  | mul_X P j hP =>
    obtain ⟨p, hp⟩ := hP
    refine ⟨p * S.B, fun x hx => ?_⟩
    rw [map_mul, aeval_X, abs_mul]
    refine mul_le_mul (hp x hx) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hp x hx))
    rcases j with ⟨i, j⟩ | ⟨i, j⟩
    exacts [S.bound_X x hx i j, S.bound_R x hx i j]

theorem continuousOn (P : MvPolynomial (Atom n) ℝ) :
    ContinuousOn (fun x => aeval (S.pt x) P) (orth (Fin n)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuousOn_const
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | mul_X P j hP =>
    simp only [map_mul, aeval_X]
    refine hP.mul ?_
    rcases j with ⟨i, j⟩ | ⟨i, j⟩
    exacts [(continuous_apply i).continuousOn.mul (S.cont_R i j), S.cont_R i j]

/-- **Convergence** of a polynomial in the atoms times a power of `U`. -/
theorem integrableOn (P : MvPolynomial (Atom n) ℝ) {s : ℝ} (hs : S.s₀ < s) :
    IntegrableOn (fun x => aeval (S.pt x) P * S.U x ^ (-s)) (orth (Fin n)) := by
  obtain ⟨C, hC⟩ := S.bounded P
  refine Integrable.bdd_mul (S.conv s hs)
    ((S.continuousOn P).aestronglyMeasurable measurableSet_orth) (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  exact hC x hx

/-- The total derivative in the parameter `k` of `x k * P * U ^ (-s)`. -/
noncomputable def ibp (s : ℝ) (k : Fin n) (P : MvPolynomial (Atom n) ℝ) :
    MvPolynomial (Atom n) ℝ :=
  P + dil k P - C s * xR k k * P

/-- **Integration by parts** in one electron parameter. -/
theorem integral_ibp (P : MvPolynomial (Atom n) ℝ) {s : ℝ} (hs : S.s₀ < s) (k : Fin n) :
    ∫ x in orth (Fin n), aeval (S.pt x) (ibp s k P) * S.U x ^ (-s) = 0 := by
  refine QED.DimReg.integral_posOrthant_eq_zero_of_hasDerivAt k
    (φ := fun x => x k * (aeval (S.pt x) P * S.U x ^ (-s))) (fun x hx => ?_)
    (S.integrableOn _ hs) ?_
  · have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    have hU := S.U_pos x hx
    have h1 := (S.deriv_U x hx k).rpow_const (p := -s) (.inl (by simpa using hU.ne'))
    have h2 := (hasDerivAt_id' (x k)).fun_mul ((S.hasDerivAt_pt hx k P).fun_mul h1)
    simp only [Function.update_eq_self] at h2
    simp only [Function.update_self]
    refine h2.congr_deriv ?_
    rw [Real.rpow_sub_one hU.ne']
    simp [ibp, pt]
    field_simp
    ring
  · refine (S.integrableOn P hs).congr_fun (fun x hx => ?_) measurableSet_orth
    have h0 : x k ≠ 0 := (mem_orth.1 hx k).ne'
    simp [h0]

end Block

end QED.ThreeLoopE.Sharp
