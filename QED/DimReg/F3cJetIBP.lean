/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetNorm
public import QED.DimReg.ThreeLoopTmplLP

/-!
# Integration-by-parts relations for the values of a family with numerators

A term of an integration-by-parts relation is `D d I(ν)`, `c ν_a I(ν + e_a - e_b)` or
`c ν_a I(ν + e_a)` (`JetTerm`); for the Euclidean values the last kind changes sign. Each of them
is `-Γ(d/2)/Γ(Lp d/2 - |ν|) · T(ν; s Q)` for a polynomial `Q` (`JetTerm.poly`) which does not
depend on `ν` or `d`. So the relation holds at every label that is nonpositive off the face as
soon as these polynomials add up to `0` (`JetFamily.jetVal_ibp`), an identity between `P` and its
first derivatives.
-/

@[expose] public section

open Complex Filter Topology Set MvPolynomial QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe Irr mul_inv_Gamma_add_one)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-- A term of an integration-by-parts relation: `none` is `D d I(ν)`, `some (c, a, some b)` is
`c ν_a I(ν + e_a - e_b)` and `some (c, a, none)` is `c ν_a I(ν + e_a)`. -/
abbrev JetTerm (K : ℕ) := Option (ℤ × Fin K × Option (Fin K))

/-- The label of a term at `ν = n`. -/
def JetTerm.lab (n : Fin K → ℤ) : JetTerm K → Fin K → ℤ
  | none => n
  | some (_, a, some b) => n + Pi.single a 1 - Pi.single b 1
  | some (_, a, none) => n + Pi.single a 1

/-- The coefficient of a term for the Euclidean values. -/
def JetTerm.coef (D : ℤ) (ν : Fin K → ℂ) (d : ℂ) : JetTerm K → ℂ
  | none => D * d
  | some (c, a, some _) => c * ν a
  | some (c, a, none) => -(c * ν a)

/-- The polynomial of a term. -/
noncomputable def JetTerm.poly (D : ℤ) (L : ℕ) (P : MvPolynomial (Fin K) ℂ) :
    JetTerm K → MvPolynomial (Fin K) ℂ
  | none => C (2 * D : ℂ) * P
  | some (c, a, some b) => C (c : ℂ) * (X a * pderiv b P)
  | some (c, a, none) => -(C (c : ℂ) * (X a * (C (L : ℂ) * P - ∑ b, X b * pderiv b P)))

namespace JetFamily

variable (A : JetFamily N K)

theorem jetDer_one (P : MvPolynomial (Fin K) ℂ) (b : Fin K) :
    jetDer P b 1 = jetC (pderiv b P) * jetS := by
  rw [jetDer_apply, Derivation.map_one_eq_zero, zero_add, mul_one]

theorem off_add_or {n : Fin K → ℤ} (hn : A.Off n) (a : Fin K) :
    A.Off (n + Pi.single a 1) ∨ ∀ l, A.nuAll n l a = 0 := by
  by_cases h : a ∉ Set.range A.g ∧ n a = 0
  · exact Or.inr fun l => by rw [A.nuAll_off _ _ h.1, h.2, Int.cast_zero]
  · refine Or.inl fun c hc => ?_
    have h1 := hn c hc
    by_cases hca : c = a
    · subst hca
      have : n c ≠ 0 := fun h' => h ⟨hc, h'⟩
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simpa [hca] using h1

theorem off_sub_single {n : Fin K → ℤ} (hn : A.Off n) (b : Fin K) :
    A.Off (n - Pi.single b 1) := fun c hc => by
  have h1 := hn c hc
  by_cases hcb : c = b
  · subst hcb
    simp only [Pi.sub_apply, Pi.single_eq_same]
    omega
  · simpa [hcb] using h1

theorem nuAll_add_single (n : Fin K → ℤ) (a : Fin K) (c : ℤ) (l : ℂ) :
    ∑ b, A.nuAll (n + Pi.single a c) l b = ∑ b, A.nuAll n l b + c := by
  have h : ∑ b, (((n + Pi.single a c : Fin K → ℤ) b : ℤ) : ℂ) = ∑ b, (n b : ℂ) + c := by
    have h' : ∑ b, (n + Pi.single a c : Fin K → ℤ) b = ∑ b, n b + c := by
      simp [Finset.sum_add_distrib]
    exact_mod_cast h'
  rw [sum_nuAll, sum_nuAll, h]
  ring

/-- **Each term** of the relation is `-Γ(d/2)/Γ(Lp d/2 - |ν|) · T(ν; s Q)`. -/
theorem eventually_jetTerm {n : Fin K → ℤ} (hn : A.Off n) (d : ℂ) (D : ℤ) (t : JetTerm K) :
    ∀ᶠ l in atRe, t.coef D (A.nuAll n l) (lineD A.F.h d l) * A.jetIline (t.lab n) d l =
      -(Gamma (lineD A.F.h d l / 2) *
        (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b))⁻¹) *
        A.jetT n d l (jetC (t.poly D A.F.Lp A.P) * jetS) := by
  rcases t with _ | ⟨c, a, _ | b⟩
  · filter_upwards [A.eventually_jetIline_eq hn d, A.eventually_jetT_jetKer n d 1] with l h1 h2
    have he : jetKer A.P (lineD A.F.h d l / 2) 1 =
        jetC A.P * jetS + (lineD A.F.h d l / 2) • (1 : JetSym K) := by
      simp [jetKer, smul_eq_C_mul]
    have hp : jetC (JetTerm.poly D A.F.Lp A.P none) * jetS =
        (2 * D : ℂ) • (jetC A.P * jetS) := by
      simp only [JetTerm.poly, jetC, map_mul, rename_C, smul_eq_C_mul]
      ring
    rw [he, map_add, map_smul, smul_eq_mul] at h2
    rw [hp, map_smul, smul_eq_mul, JetTerm.coef, JetTerm.lab, h1]
    linear_combination (2 * D : ℂ) * (Gamma (lineD A.F.h d l / 2) *
      (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b))⁻¹) * h2
  · rcases A.off_add_or hn a with ho | ho
    · filter_upwards [A.eventually_jetIline_eq ho d,
        A.eventually_jetT_jetKer n d (X (some a)), A.eventually_jetT_euler hn d (X (some a))]
        with l h1 h2 h3
      have hr := A.jetT_X_mul hn d l a 1
      rw [mul_one] at hr
      have he : jetKer A.P (lineD A.F.h d l / 2) (X (some a)) =
          X (some a) * (jetC A.P * jetS) + (lineD A.F.h d l / 2) • (X (some a) : JetSym K) := by
        simp [jetKer, smul_eq_C_mul, pderiv_X_of_ne (Option.some_ne_none a)]
        ring
      have he' : ∑ b, X (some b) * jetDer A.P b (X (some a)) = X (some a) +
          X (some a) * (jetC (∑ b, X b * pderiv b A.P) * jetS) := by
        have hb (b : Fin K) : X (some b) * jetDer A.P b (X (some a)) =
            (if b = a then X (some a) else 0) +
              X (some a) * (jetC (X b * pderiv b A.P) * jetS) := by
          have h := jetDer_X_mul A.P b a 1
          rw [mul_one, jetDer_one] at h
          rw [h]
          simp only [jetC, map_mul, rename_X]
          split_ifs with h'
          · subst h'; ring
          · ring
        rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ a), ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
      have hp : jetC (JetTerm.poly D A.F.Lp A.P (some (c, a, none))) * jetS =
          (c : ℂ) • (X (some a) * (jetC (∑ b, X b * pderiv b A.P) * jetS)) -
            (c * A.F.Lp : ℂ) • (X (some a) * (jetC A.P * jetS)) := by
        simp only [JetTerm.poly, jetC, map_mul, map_neg, map_sub, rename_C, rename_X,
          smul_eq_C_mul]
        ring
      rw [he, map_add, map_smul, smul_eq_mul] at h2
      rw [he', map_add] at h3
      rw [hp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, JetTerm.coef, JetTerm.lab,
        h1, A.nuAll_add_single n a 1 l]
      have hG := mul_inv_Gamma_add_one
        (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, A.nuAll n l b + (1 : ℤ)))
      rw [show A.F.Lp * lineD A.F.h d l / 2 - (∑ b, A.nuAll n l b + (1 : ℤ)) + 1 =
        A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b by push_cast; ring] at hG
      rw [← hG]
      push_cast
      set G := (Gamma (A.F.Lp * lineD A.F.h d l / 2 - ∑ b, A.nuAll n l b))⁻¹
      linear_combination (c * Gamma (lineD A.F.h d l / 2) * G *
        (A.F.Lp * lineD A.F.h d l / 2 - (∑ b, A.nuAll n l b + 1))) * hr +
        c * Gamma (lineD A.F.h d l / 2) * G * h3 -
        c * A.F.Lp * Gamma (lineD A.F.h d l / 2) * G * h2
    · refine Eventually.of_forall fun l => ?_
      have hp : jetC (JetTerm.poly D A.F.Lp A.P (some (c, a, none))) * jetS =
          X (some a) * (jetC (-(C (c : ℂ) * (C (A.F.Lp : ℂ) * A.P -
            ∑ b, X b * pderiv b A.P))) * jetS) := by
        simp only [JetTerm.poly, jetC, map_mul, map_neg, rename_X]
        ring
      rw [hp, A.jetT_X_mul hn, JetTerm.coef, ho l]
      ring
  · have hp : jetC (JetTerm.poly D A.F.Lp A.P (some (c, a, some b))) * jetS =
        X (some a) * ((c : ℂ) • jetDer A.P b 1) := by
      rw [jetDer_one]
      simp only [JetTerm.poly, jetC, map_mul, rename_C, rename_X, smul_eq_C_mul]
      ring
    rcases A.off_add_or hn a with ho | ho
    · filter_upwards [A.eventually_jetIline_eq (A.off_sub_single ho b) d,
        A.eventually_jetT_jetDer ho d b 1] with l h1 h2
      have hs : ∑ b', A.nuAll (n + Pi.single a 1 - Pi.single b 1) l b' =
          ∑ b, A.nuAll n l b := by
        rw [sub_eq_add_neg, ← Pi.single_neg, A.nuAll_add_single, A.nuAll_add_single]
        push_cast
        ring
      rw [hp, A.jetT_X_mul hn, map_smul, smul_eq_mul, h2, JetTerm.coef, JetTerm.lab, h1, hs]
      ring
    · refine Eventually.of_forall fun l => ?_
      rw [hp, A.jetT_X_mul hn, JetTerm.coef, ho l]
      ring

/-- **Integration by parts for the values**, from an identity between `P` and its first
derivatives. -/
theorem jetVal_ibp (D : ℤ) (L : List (JetTerm K))
    (hL : (L.map fun t => t.poly D A.F.Lp A.P).sum = 0) {n : Fin K → ℤ} (hn : A.Off n)
    {d : ℂ} (hd : Irr d) :
    (L.map fun t => t.coef D (fun b => (n b : ℂ)) d * A.jetVal (t.lab n) d).sum = 0 := by
  have h := A.jetVal_relation L (fun t l => t.coef D (A.nuAll n l) (lineD A.F.h d l))
    (fun t _ => ?_) (fun t => t.lab n) hd ?_
  · have h0 : A.nuAll n 0 = fun b => (n b : ℂ) := by funext b; simp [nuAll]
    simpa only [h0, lineD, mul_zero, add_zero] using h
  · rcases t with _ | ⟨c, a, _ | b⟩ <;> simp only [JetTerm.coef, nuAll, lineD] <;> fun_prop
  · filter_upwards [(eventually_all_finite L.finite_toSet).2 fun t _ =>
      A.eventually_jetTerm hn d D t] with l hl
    rw [List.map_congr_left fun t ht => hl t ht, list_sum_map_mul_left]
    have hs : (L.map fun t => A.jetT n d l (jetC (t.poly D A.F.Lp A.P) * jetS)).sum =
        A.jetT n d l (jetC (L.map fun t => t.poly D A.F.Lp A.P).sum * jetS) := by
      clear hl hL
      induction L with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.sum_cons, ih, jetC, map_add, add_mul]
    rw [hs, hL]
    simp

end JetFamily

end QED.DimReg.F3cJet
