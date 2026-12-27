/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.FlavourNest

/-!
# Group I(c): the two-loop density as a sum over the flavours

`flavourStatement` proves `FlavourStatement`. The steps are

* `mass_part`: the mass class of `qDens` for the electron with its Pauli-Villars copies;
* `qDens_eq`: `qDens` for these flavours as real nested integrals plus the mass class;
* `massShare_eq`: the density of the mass counterterm in units of the electron mass.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS QED.WickModel QED.OrderNine
open QED.GradedProof.RPi4
open QED.Integration.Feynman (simplexSet simplexPoint)
open scoped Real

namespace QED.FourLoop.DressedLoop.Flavour

noncomputable section

variable {X : Params}

/-! ### The flavours -/

theorem sum_flavors {A : Type*} [AddCommMonoid A] (G : Fin 3 ⊕ Fin 0 × Fin 3 → A) :
    ∑ f, G f = G (.inl 0) + G (.inl 1) + G (.inl 2) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  simp

theorem coeffs (X : Params) : (flavors X).coeff (.inl 0) = 1 ∧ (flavors X).coeff (.inl 1) = X.c₁ ∧
    (flavors X).coeff (.inl 2) = X.c₂ := ⟨rfl, rfl, rfl⟩

theorem masses (X : Params) : (flavors X).mass (.inl 0) = X.m ∧ (flavors X).mass (.inl 1) = X.M₁ ∧
    (flavors X).mass (.inl 2) = X.M₂ := ⟨rfl, rfl, rfl⟩

theorem mass_ge (h : Regulated X) (g : Fin 3 ⊕ Fin 0 × Fin 3) : X.m ≤ (flavors X).mass g := by
  obtain ⟨m0, m1, m2⟩ := masses X
  rcases g with i | ⟨i, _⟩
  · fin_cases i
    · exact m0.ge
    · exact h.h₁.le.trans m1.ge
    · exact h.h₂.le.trans m2.ge
  · exact i.elim0

theorem rep_eq (f : Fin 3 ⊕ Fin 0 × Fin 3) : Graded.leptonRep f = .inl 0 := by
  rcases f with i | ⟨i, _⟩
  · rfl
  · exact i.elim0

theorem charge_sum (h : Regulated X) : ∑ f, (flavors X).coeff f = 0 := by
  obtain ⟨c0, c1, c2⟩ := coeffs X
  rw [sum_flavors, c0, c1, c2]
  exact h.ha

theorem mass_sum (h : Regulated X) :
    ∑ f, (flavors X).coeff f * (flavors X).mass f ^ 2 = 0 := by
  obtain ⟨c0, c1, c2⟩ := coeffs X
  obtain ⟨m0, m1, m2⟩ := masses X
  rw [sum_flavors, c0, c1, c2, m0, m1, m2, one_mul]
  exact h.hb

/-! ### The density with the tilt -/

/-- The mass derivative of the one-loop bubble, summed over the flavours. -/
def bubble (X : Params) (s : ℝ) : ℝ :=
  ∑ f, (flavors X).coeff f * ksDm (s / (flavors X).mass f ^ 2)

theorem filter_all (b : Fin 3 ⊕ Fin 0 × Fin 3) (hb : Graded.leptonRep b = b) :
    Finset.univ.filter (fun f : Fin 3 ⊕ Fin 0 × Fin 3 => Graded.leptonRep f = b) =
      Finset.univ :=
  Finset.filter_true_of_mem fun f _ => by rw [← hb, rep_eq, rep_eq]

/-- **The mass class of the density** for the electron with its Pauli-Villars copies. -/
theorem mass_part (h : Regulated X) {c s u : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hs2 : s < 2 * c ^ 2) :
    -Complex.I / ((c ^ 2 : ℝ) : ℂ) * ∑ g, (sigma X.e ((flavors X).mass g) u : ℂ) *
        fLim (flavors X) Graded.leptonRep X.e (Pi.single g 1) (tiltVec c s) 2 3 =
      ((sigma X.e X.m u * (X.e ^ 2 / (4 * π ^ 2) * bubble X s) : ℝ) : ℂ) := by
  have hm2 : 0 < X.m ^ 2 := pow_pos h.hm 2
  have hk : -(4 * X.m ^ 2) < Minkowski.dot (tiltVec c s) (tiltVec c s) := by
    rw [dot_tiltVec hs2.le]
    linarith
  have hg : ∀ g, fLim (flavors X) Graded.leptonRep X.e (Pi.single g 1) (tiltVec c s) 2 3 =
      (((Pi.single g 1 : Fin 3 ⊕ Fin 0 × Fin 3 → ℝ) (.inl 0) : ℝ) : ℂ) * Complex.I *
        ((X.e ^ 2 / (4 * π ^ 2) : ℝ) : ℂ) * ((tiltVec c s 2 * tiltVec c s 3 : ℝ) : ℂ) *
        ∑ f, (((flavors X).coeff f * ksDm (Minkowski.dot (tiltVec c s) (tiltVec c s) /
          (flavors X).mass f ^ 2) : ℝ) : ℂ) := fun g =>
    ksMass_fLim (flavors X) Graded.leptonRep h.hm (mass_ge h)
      (fun f => by rw [rep_eq, rep_eq])
      (fun b hb => by rw [filter_all b hb]; exact charge_sum h)
      (fun b hb => by rw [filter_all b hb]; exact mass_sum h) (charge_sum h)
      h.he (Pi.single g 1) (fun f => by rw [rep_eq]) hk
  simp only [hg, dot_tiltVec hs2.le, ksD_tiltVec_mul]
  rw [sum_flavors, (masses X).1, ← Complex.ofReal_sum]
  have hb : ∑ f, (flavors X).coeff f * ksDm (s / (flavors X).mass f ^ 2) = bubble X s := rfl
  rw [hb]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [Pi.single_eq_same, ne_eq, Sum.inl.injEq, Fin.reduceEq, not_false_eq_true,
    Pi.single_eq_of_ne, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, Complex.ofReal_one,
    one_mul]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- **The density of the electron with its Pauli-Villars copies** as real nested integrals. -/
theorem qDens_eq (h : Regulated X) {c s u : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hs2 : s < 2 * c ^ 2)
    (hu : 0 < u) :
    qDens (flavors X) Graded.leptonRep X.e X.m c s u =
      ((π ^ 4 * X.e ^ 4 / (2 * π) ^ 8 *
          (2 * ksDNestA (flavors X) u s + ksDNestB (flavors X) u s) +
        sigma X.e X.m u * (X.e ^ 2 / (4 * π ^ 2) * bubble X s) : ℝ) : ℂ) := by
  have hk : -(2 * X.m) ^ 2 < Minkowski.dot (tiltVec c s) (tiltVec c s) := by
    rw [dot_tiltVec hs2.le]
    nlinarith [pow_pos h.hm 2]
  have hA := (ksN_vDens_VA (flavors X) (charge_sum h) (mass_sum h) h.hm (mass_ge h) X.e hk hu).2
  have hB := (ksN_vDens_VB (flavors X) (charge_sum h) (mass_sum h) h.hm (mass_ge h) X.e hk hu).2
  have hC := (ksN_vDens_VC (flavors X) (charge_sum h) (mass_sum h) h.hm (mass_ge h) X.e hk hu).2
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [qDens, hA, hB, hC, mul_add, mass_part h hc hs hs2, ksN_nestA_eq, ksN_nestB_eq,
    ksN_faceIdKV, ksD_ksNestA _ _ hs2.le, ksD_ksNestB _ _ hs2.le]
  push_cast
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

/-! ### The statement -/

/-- The density of the mass counterterm in units of the electron mass. -/
theorem massShare_eq {e m u : ℝ} :
    sigma e m (m ^ 2 * u) = -(e ^ 2 / (8 * π ^ 2)) * (massShare u / m ^ 2) := by
  rw [sigma, massShare, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [div_div]
  congr 1
  ring

theorem bubble_eq (h : Regulated X) (s : ℝ) : bubble X (X.m ^ 2 * s) =
    ksDm s + X.c₁ * ksDm (s / (X.M₁ ^ 2 / X.m ^ 2)) + X.c₂ * ksDm (s / (X.M₂ ^ 2 / X.m ^ 2)) := by
  have hm := h.hm.ne'
  obtain ⟨c0, c1, c2⟩ := coeffs X
  obtain ⟨m0, m1, m2⟩ := masses X
  rw [bubble, sum_flavors, c0, c1, c2, m0, m1, m2, one_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hm), div_div_eq_mul_div, div_div_eq_mul_div, mul_comm s]

/-- The classes of one flavour of mass `M`, in units of a mass `m`. -/
theorem flavour_scale {m M s u : ℝ} (hm : 0 < m) (hM : 0 < M) (hs : 0 ≤ s) (hu : 0 < u) :
    2 * (nestA M (m ^ 2 * u) (m ^ 2 * s) - nestA M (m ^ 2 * u) 0) +
        (nestB M (m ^ 2 * u) (m ^ 2 * s) - nestB M (m ^ 2 * u) 0) =
      16 / m ^ 2 * (unitClasses (s / (M ^ 2 / m ^ 2)) (u / (M ^ 2 / m ^ 2)) / (M ^ 2 / m ^ 2)) := by
  rw [unitClasses_eq (by positivity) (by positivity), nestA_scale hM.ne', nestA_scale hM.ne' _ 0,
    nestB_scale hM.ne', nestB_scale hM.ne' _ 0, zero_div,
    show m ^ 2 * u / M ^ 2 = u / (M ^ 2 / m ^ 2) by field_simp,
    show m ^ 2 * s / M ^ 2 = s / (M ^ 2 / m ^ 2) by field_simp]
  field_simp

/-- **`FlavourStatement`**: the two-loop density at the fermion regulators is the signed sum over
the flavours of the rescaled classes at mass `1`, minus the common mass counterterm. -/
theorem flavourStatement : FlavourStatement := by
  intro X h s u hs hu
  have hm := h.hm
  have hM₁ : 0 < X.M₁ := hm.trans h.h₁
  have hM₂ : 0 < X.M₂ := hm.trans h.h₂
  have hmu : 0 < X.m ^ 2 * u := by positivity
  have hms : 0 ≤ X.m ^ 2 * s := by positivity
  have hpos : ∀ f, 0 < (flavors X).mass f := fun f => hm.trans_le (mass_ge h f)
  obtain ⟨c0, c1, c2⟩ := coeffs X
  obtain ⟨m0, m1, m2⟩ := masses X
  have b0 : bubble X 0 = 0 := by simp [bubble, ksDm_zero]
  have k0 := flavour_scale hm hm hs hu
  have k1 := flavour_scale hm hM₁ hs hu
  have k2 := flavour_scale hm hM₂ hs hu
  rw [div_self (pow_ne_zero 2 hm.ne'), div_one, div_one, div_one] at k0
  dsimp only
  rw [twoLoopDensity, qDens_eq h (ksD_tilt_pos _) hms (ksD_lt_tilt _) hmu,
    qDens_eq h (ksD_tilt_pos _) le_rfl (ksD_lt_tilt _) hmu, ← Complex.ofReal_sub,
    Complex.ofReal_re, b0, bubble_eq h, massShare_eq,
    ksDNestA_eq_sum _ hpos hmu hms, ksDNestB_eq_sum _ hpos hmu hms,
    ksDNestA_eq_sum _ hpos hmu le_rfl, ksDNestB_eq_sum _ hpos hmu le_rfl]
  simp only [sum_flavors, c0, c1, c2, m0, m1, m2]
  generalize ksDm s + X.c₁ * ksDm (s / (X.M₁ ^ 2 / X.m ^ 2)) +
    X.c₂ * ksDm (s / (X.M₂ ^ 2 / X.m ^ 2)) = b
  have he := h.he
  have hπ := Real.pi_ne_zero
  generalize unitClasses s u = a0 at k0 ⊢
  generalize unitClasses (s / (X.M₁ ^ 2 / X.m ^ 2)) (u / (X.M₁ ^ 2 / X.m ^ 2)) /
    (X.M₁ ^ 2 / X.m ^ 2) = a1 at k1 ⊢
  generalize unitClasses (s / (X.M₂ ^ 2 / X.m ^ 2)) (u / (X.M₂ ^ 2 / X.m ^ 2)) /
    (X.M₂ ^ 2 / X.m ^ 2) = a2 at k2 ⊢
  have e0 : a0 = X.m ^ 2 / 16 * (16 / X.m ^ 2 * a0) := by field_simp
  have e1 : a1 = X.m ^ 2 / 16 * (16 / X.m ^ 2 * a1) := by field_simp
  have e2 : a2 = X.m ^ 2 / 16 * (16 / X.m ^ 2 * a2) := by field_simp
  rw [e0, e1, e2, ← k0, ← k1, ← k2]
  field_simp
  ring

end

end QED.FourLoop.DressedLoop.Flavour

end
