/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableLabel
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The mass term as a derivative of a list of labels

The words of the mass term have one doubled propagator. Their sum is, up to a sign, the derivative
in the loop mass of the sum over the words without inner photon, for fixed momenta. The latter sum
is a list of labels with powers of the mass, and the derivative of such a list is again a list.

* `WithMass`: polynomials in the mass and the line variables; `atMass`: the value at a mass;
* `massDer`: the derivative in the mass for fixed momenta; the variable of a line of the closed loop
  has the derivative `2 M`;
* `slope`: the derivative of a list of labels, at the mass `1`;
* `insertion`: the combination of values that is the mass insertion on a word;
* `insertion_monoMass`: on the monomial of a label it is the derivative of this label.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Link
open MvPolynomial (C X)

namespace QED.FourLoop.LoopB.Table

/-! ### The derivative in the mass -/

/-- Polynomials in the loop mass and in the fourteen line variables. -/
abbrev WithMass := MvPolynomial (Option (Fin 14)) ℝ

/-- The value at the loop mass `M`. -/
noncomputable def atMass (M : ℝ) : WithMass →ₐ[ℝ] MvPolynomial (Fin 14) ℝ :=
  MvPolynomial.aeval fun o => o.elim (C M) X

@[simp] theorem atMass_none (M : ℝ) : atMass M (X none) = C M := by simp [atMass]

@[simp] theorem atMass_some (M : ℝ) (h : Fin 14) : atMass M (X (some h)) = X h := by simp [atMass]

@[simp] theorem atMass_C (M r : ℝ) : atMass M (C r) = C r := by
  rw [atMass, MvPolynomial.aeval_C]; rfl

/-- Two polynomials are equal if they are equal for each mass. -/
theorem ext_mass {P Q : WithMass} (h : ∀ M, atMass M P = atMass M Q) : P = Q := by
  refine MvPolynomial.funext fun z => ?_
  have h1 (P : WithMass) : MvPolynomial.eval z P =
      MvPolynomial.eval (fun i => z (some i)) (atMass (z none) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      cases i <;> simp
  rw [h1, h1, h]

/-- **The derivative in the mass for fixed momenta.** -/
noncomputable def massDer : Derivation ℝ WithMass WithMass :=
  MvPolynomial.mkDerivation ℝ fun o => o.elim 1 fun h =>
    if 6 ≤ h.val ∧ h.val ≤ 10 then 2 * X none else 0

@[simp] theorem massDer_none : massDer (X none) = 1 := by
  rw [massDer, MvPolynomial.mkDerivation_X]; rfl

theorem massDer_some (h : Fin 14) :
    massDer (X (some h)) = if 6 ≤ h.val ∧ h.val ≤ 10 then 2 * X none else 0 := by
  rw [massDer, MvPolynomial.mkDerivation_X]; rfl

@[simp] theorem massDer_C (r : ℝ) : massDer (C r) = 0 := MvPolynomial.derivation_C _ _

theorem massDer_mul (P Q : WithMass) : massDer (P * Q) = P * massDer Q + Q * massDer P := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem massDer_prod {ι : Type*} (s : Finset ι) (f : ι → WithMass)
    (h : ∀ i ∈ s, massDer (f i) = 0) : massDer (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, massDer_mul, h a (by simp), ih fun i hi => h i (by simp [hi])]
    simp

section Slope

variable (d : ℝ)

theorem app_X (n : Fin 14 → ℤ) (b : Fin 14) (q : MvPolynomial (Fin 14) ℝ) :
    app 0 d n (X b * q) = app 0 d (n - Pi.single b 1) q := by
  simpa using app_X_pow 0 d n b 1 q

/-- The derivative of a product with a power of a line of the closed loop. -/
theorem app_massDer_pow (n : Fin 14 → ℤ) {h : Fin 14} (hh : 6 ≤ h.val ∧ h.val ≤ 10) (a : ℕ)
    (Q : WithMass) : app 0 d n (atMass 1 (massDer (X (some h) ^ a * Q))) =
      2 * a * app 0 d (n - Pi.single h (a : ℤ) + Pi.single h 1) (atMass 1 Q) +
        app 0 d (n - Pi.single h (a : ℤ)) (atMass 1 (massDer Q)) := by
  rw [massDer_mul, Derivation.leibniz_pow, massDer_some, ite_eq_left hh]
  rcases a with - | a
  · simp
  · have h1 : atMass 1 ((X (some h) : WithMass) ^ (a + 1) * massDer Q +
        Q * ((a + 1) • (X (some h) : WithMass) ^ (a + 1 - 1) • (2 * X none : WithMass))) =
        X h ^ (a + 1) * atMass 1 (massDer Q) + C (2 * ((a : ℝ) + 1)) * (X h ^ a * atMass 1 Q) := by
      simp only [map_add, map_mul, map_pow, atMass_some, atMass_none, smul_eq_mul, nsmul_eq_mul,
        map_natCast, map_ofNat, map_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1, map_add, app_C, app_X_pow, app_X_pow, add_comm]
    have h2 : n - Pi.single h ((a + 1 : ℕ) : ℤ) + Pi.single h 1 = n - Pi.single h (a : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, Pi.single_add]; abel
    rw [h2]
    push_cast
    ring

/-- The largest powers of the lines in the mass term without the insertion. -/
def topOne (h : Fin 14) : ℕ :=
  (![1, 1, 1, 0, 1, 1, 3, 2, 0, 3, 3, 0, 0, 0] : Fin 14 → ℕ) h

/-- A combination of values and of the derivative, which is the mass insertion on a word. -/
noncomputable def insertion : WithMass →ₗ[ℝ] ℂ :=
  let N : Fin 14 → ℤ := fun h => (topOne h : ℤ)
  let e : WithMass →ₗ[ℝ] MvPolynomial (Fin 14) ℝ := (atMass 1).toLinearMap
  (6 : ℝ) • (app 0 d (N + Pi.single 6 1) ∘ₗ e + app 0 d (N + Pi.single 9 1) ∘ₗ e +
    app 0 d (N + Pi.single 10 1) ∘ₗ e) - app 0 d N ∘ₗ e ∘ₗ massDer.toLinearMap

/-- The insertion on a product with powers of the lines. -/
theorem insertion_mul (a b c : ℕ) (Q : WithMass) {n : Fin 14 → ℤ}
    (hn : n = (fun h => (topOne h : ℤ)) - Pi.single 6 (a : ℤ) - Pi.single 9 (b : ℤ) -
      Pi.single 10 (c : ℤ)) :
    insertion d (X (some 6) ^ a * (X (some 9) ^ b * (X (some 10) ^ c * Q))) =
      (6 - 2 * a) * app 0 d (n + Pi.single 6 1) (atMass 1 Q) +
      (6 - 2 * b) * app 0 d (n + Pi.single 9 1) (atMass 1 Q) +
      (6 - 2 * c) * app 0 d (n + Pi.single 10 1) (atMass 1 Q) -
        app 0 d n (atMass 1 (massDer Q)) := by
  have h1 (m : Fin 14 → ℤ) : app 0 d m (atMass 1 (X (some 6) ^ a * (X (some 9) ^ b *
      (X (some 10) ^ c * Q)))) = app 0 d (m - Pi.single 6 (a : ℤ) - Pi.single 9 (b : ℤ) -
        Pi.single 10 (c : ℤ)) (atMass 1 Q) := by
    simp only [map_mul, map_pow, atMass_some, app_X_pow]
  have h2 (m : Fin 14 → ℤ) : app 0 d m (atMass 1 (X (some 9) ^ b * (X (some 10) ^ c * Q))) =
      app 0 d (m - Pi.single 9 (b : ℤ) - Pi.single 10 (c : ℤ)) (atMass 1 Q) := by
    simp only [map_mul, map_pow, atMass_some, app_X_pow]
  have h3 (m : Fin 14 → ℤ) : app 0 d m (atMass 1 (X (some 10) ^ c * Q)) =
      app 0 d (m - Pi.single 10 (c : ℤ)) (atMass 1 Q) := by
    simp only [map_mul, map_pow, atMass_some, app_X_pow]
  simp only [insertion, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe]
  rw [app_massDer_pow d _ (by decide), app_massDer_pow d _ (by decide),
    app_massDer_pow d _ (by decide), h1, h1, h1, h2, h3]
  set N : Fin 14 → ℤ := fun h => (topOne h : ℤ)
  have e1 (u : Fin 14 → ℤ) : N + u - Pi.single 6 (a : ℤ) - Pi.single 9 (b : ℤ) -
      Pi.single 10 (c : ℤ) = n + u := by rw [hn]; abel
  have e2 (u : Fin 14 → ℤ) : N - Pi.single 6 (a : ℤ) + u - Pi.single 9 (b : ℤ) -
      Pi.single 10 (c : ℤ) = n + u := by rw [hn]; abel
  have e3 (u : Fin 14 → ℤ) : N - Pi.single 6 (a : ℤ) - Pi.single 9 (b : ℤ) + u -
      Pi.single 10 (c : ℤ) = n + u := by rw [hn]; abel
  rw [e1, e1, e1, e2, e3, ← hn]
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ### The derivative of a list -/

/-- **The derivative of a list** in the mass, with the opposite sign, at the mass `1`. The digit at
`15` is `15 - e` for the power `M ^ e`; `a`, `b`, `c` are the lines of the closed loop. -/
noncomputable def slope (a b c : ℕ) (L : ℕ →₀ Polynomial ℤ) : ℕ →₀ Polynomial ℤ :=
  L.sum fun κ P =>
    let r := κ % 2 ^ 60
    ([a, b, c].map fun i => Finsupp.single (r + 16 ^ i)
      (Polynomial.C (2 * ((r / 16 ^ i % 16 : ℕ) - 6 : ℤ)) * P)).sum +
      Finsupp.single r (Polynomial.C ((κ / 16 ^ 15 % 16 : ℕ) - 15 : ℤ) * P)

theorem slope_single (a b c κ : ℕ) (P : Polynomial ℤ) : slope a b c (.single κ P) =
    ([a, b, c].map fun i => Finsupp.single (κ % 2 ^ 60 + 16 ^ i)
      (Polynomial.C (2 * ((κ % 2 ^ 60 / 16 ^ i % 16 : ℕ) - 6 : ℤ)) * P)).sum +
      Finsupp.single (κ % 2 ^ 60) (Polynomial.C ((κ / 16 ^ 15 % 16 : ℕ) - 15 : ℤ) * P) :=
  Finsupp.sum_single_index (by simp)

theorem slope_add (a b c : ℕ) (L L' : ℕ →₀ Polynomial ℤ) :
    slope a b c (L + L') = slope a b c L + slope a b c L' :=
  Finsupp.sum_add_index' (by simp) fun κ P Q => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_add,
      Finsupp.single_add]
    abel

/-- The labels of the words without inner photon: the lines `7` and `8` have fixed digits, the digit
of the family is `0`, and the powers are at most the largest ones. -/
structure OneLabel (κ : ℕ) : Prop where
  under : Under topOne κ
  seven : dgt κ 7 = 8
  eight : dgt κ 8 = 6
  zero : dgt κ 14 = 0

theorem dgt_mod (κ : ℕ) {j : ℕ} (hj : j < 15) : dgt (κ % 2 ^ 60) j = dgt κ j := by
  have h1 : (2 : ℕ) ^ 60 = 16 ^ j * 16 * 16 ^ (14 - j) := by
    rw [← pow_succ, ← pow_add, show j + 1 + (14 - j) = 15 by omega]; norm_num
  rw [dgt, dgt, h1, mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

theorem lt_of_dgt {r : ℕ} (h : r < 16 ^ 15) (h0 : dgt r 14 = 0) : r < 16 ^ 14 := by
  rw [dgt] at h0
  omega

/-- The monomial of a label with the power of the mass. -/
noncomputable def monoMass (P : Polynomial ℤ) (κ : ℕ) : WithMass :=
  C (P.aeval d) * X none ^ (15 - dgt κ 15) * ∏ h : Fin 14, X (some h) ^ (topOne h + 6 - dgt κ h)

theorem atMass_monoMass (M : ℝ) (P : Polynomial ℤ) (κ : ℕ) : atMass M (monoMass d P κ) =
    C (P.aeval d * M ^ (15 - dgt κ 15)) * mono topOne κ := by
  simp only [monoMass, map_mul, map_pow, map_prod, atMass_some, atMass_none, atMass_C, mono]

/-- The insertion on the monomial of a label is the derivative of this label. -/
theorem insertion_monoMass (P : Polynomial ℤ) {κ : ℕ} (hκ : OneLabel κ) :
    insertion d (monoMass d P κ) = total (labVal d 4) d (slope 6 9 10 (.single κ P)) := by
  set α : Fin 14 → ℕ := fun h => topOne h + 6 - dgt κ h with hα
  set s : Finset (Fin 14) := ((Finset.univ.erase 6).erase 9).erase 10 with hs
  set R : WithMass := ∏ h ∈ s, X (some h) ^ α h with hR
  set r := κ % 2 ^ 60 with hr
  have hdig (j : Fin 14) : dgt r j = dgt κ j := dgt_mod κ (by omega)
  have hu (j : Fin 14) : dgt κ j ≤ topOne j + 6 := hκ.under j
  have hj6 : dgt κ 6 ≤ 9 := hu 6
  have hj9 : dgt κ 9 ≤ 9 := hu 9
  have hj10 : dgt κ 10 ≤ 9 := hu 10
  have t6 : topOne 6 = 3 := rfl
  have t9 : topOne 9 = 3 := rfl
  have t10 : topOne 10 = 3 := rfl
  have hr0 : r < 16 ^ 14 := lt_of_dgt (by rw [hr]; omega)
    (by rw [hr, dgt_mod κ (by omega), hκ.zero])
  have h1 : monoMass d P κ = X (some 6) ^ α 6 * (X (some 9) ^ α 9 * (X (some 10) ^ α 10 *
      (C (P.aeval d) * X none ^ (15 - dgt κ 15) * R))) := by
    rw [monoMass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (6 : Fin 14)),
      ← Finset.mul_prod_erase _ _ (show (9 : Fin 14) ∈ Finset.univ.erase 6 by decide),
      ← Finset.mul_prod_erase _ _ (show (10 : Fin 14) ∈ (Finset.univ.erase 6).erase 9 by decide)]
    ring
  have h2 : massDer R = 0 := massDer_prod _ _ fun h hh => by
    rw [Derivation.leibniz_pow, massDer_some]
    split_ifs with h3
    · have h4 : h = 7 ∨ h = 8 := by
        revert hh h3; revert h; decide
      have h5 : α h = 0 := by
        rcases h4 with rfl | rfl
        · simp [hα, topOne, hκ.seven]
        · simp [hα, topOne, hκ.eight]
      simp [h5]
    · simp
  have h3 : atMass 1 (massDer (C (P.aeval d) * X none ^ (15 - dgt κ 15) * R)) =
      C (P.aeval d * ((15 - dgt κ 15 : ℕ) : ℝ)) * atMass 1 R := by
    rw [massDer_mul, h2, massDer_mul, massDer_C, Derivation.leibniz_pow, massDer_none]
    simp only [map_mul, map_pow, atMass_none, atMass_C, smul_eq_mul,
      nsmul_eq_mul, map_natCast, map_one, one_pow, mul_zero, zero_add, add_zero, mul_one]
    ring
  have h4 : atMass 1 (C (P.aeval d) * X none ^ (15 - dgt κ 15) * R) =
      C (P.aeval d) * atMass 1 R := by
    simp only [map_mul, map_pow, atMass_none, atMass_C, map_one, one_pow, mul_one]
  set n : Fin 14 → ℤ := (fun h => (topOne h : ℤ)) - Pi.single 6 (α 6 : ℤ) -
    Pi.single 9 (α 9 : ℤ) - Pi.single 10 (α 10 : ℤ) with hn
  have h5 (m : Fin 14 → ℤ) (κ' : ℕ) (hκ' : κ' < 16 ^ 14)
      (hm : ∀ j : Fin 14, m j - (if j ∈ s then (α j : ℤ) else 0) = (dgt κ' j : ℤ) - 6) :
      app 0 d m (atMass 1 R) = labVal d 4 κ' := by
    rw [hR]
    simp only [map_prod, map_pow, atMass_some]
    rw [app_eq, ← mul_one (∏ h ∈ s, _), GaussForm.polyVal_prod_X_mul, GaussCert.polyVal_one]
    refine Eq.trans ?_ (labVal_eq 0 d hκ').symm
    congr 1
    funext j
    rw [← hm j, Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single]
  have hrj (j i : Fin 14) (hi : dgt κ i ≤ 14) :
      dgt (r + 16 ^ i.val) j = dgt κ j + if j = i then 1 else 0 := by
    rw [GaussCert.dgt_add (by rw [hdig]; exact hi), hdig]
    simp only [Fin.ext_iff]
  have hlt (i : Fin 14) (hi : dgt κ i ≤ 14) : r + 16 ^ i.val < 16 ^ 14 := by
    refine lt_of_dgt ?_ ?_
    · have : 16 ^ i.val ≤ 16 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [GaussCert.dgt_add (by rw [hdig]; exact hi), hr, dgt_mod κ (by omega), hκ.zero,
        ite_eq_right (by omega)]
  have h14 (i : Fin 14) (_ : topOne i = 3) : dgt κ i ≤ 14 := by have := hu i; omega
  have h6 (i : Fin 14) (hi : i = 6 ∨ i = 9 ∨ i = 10) :
      app 0 d (n + Pi.single i 1) (atMass 1 R) = labVal d 4 (r + 16 ^ i.val) := by
    have hi3 : topOne i = 3 := by rcases hi with rfl | rfl | rfl <;> rfl
    refine h5 _ _ (hlt i (h14 i hi3)) fun j => ?_
    rw [hrj j i (h14 i hi3)]
    have hj := hu j
    simp only [hn, hs, hα, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Finset.mem_erase,
      Finset.mem_univ, and_true]
    by_cases a6 : j = 6
    · subst a6; rcases hi with rfl | rfl | rfl <;> simp [topOne] <;> omega
    by_cases a9 : j = 9
    · subst a9; rcases hi with rfl | rfl | rfl <;> simp [topOne] <;> omega
    by_cases a10 : j = 10
    · subst a10; rcases hi with rfl | rfl | rfl <;> simp [topOne] <;> omega
    rcases hi with rfl | rfl | rfl <;> simp [a6, a9, a10] <;> omega
  have h7 : app 0 d n (atMass 1 R) = labVal d 4 r := by
    refine h5 _ _ hr0 fun j => ?_
    rw [hdig j]
    have hj := hu j
    simp only [hn, hs, hα, Pi.sub_apply, Pi.single_apply, Finset.mem_erase, Finset.mem_univ,
      and_true]
    by_cases a6 : j = 6
    · subst a6; simp [topOne]; omega
    by_cases a9 : j = 9
    · subst a9; simp [topOne]; omega
    by_cases a10 : j = 10
    · subst a10; simp [topOne]; omega
    simp [a6, a9, a10]; omega
  have h8 (i : Fin 14) (hi : topOne i = 3) : (6 - 2 * (α i : ℂ)) =
      ((2 * ((r / 16 ^ i.val % 16 : ℕ) - 6 : ℤ) : ℤ) : ℂ) := by
    have h9 : (r / 16 ^ i.val % 16 : ℕ) = dgt κ i := hdig i
    have h10 : (α i : ℤ) = 9 - dgt κ i := by
      have := hu i
      simp only [hα, hi] at this ⊢
      omega
    rw [h9, show (α i : ℂ) = ((α i : ℤ) : ℂ) by simp, h10]
    push_cast; ring
  have h9 : ((15 - dgt κ 15 : ℕ) : ℂ) = 15 - (dgt κ 15 : ℂ) := by
    have h10 : dgt κ 15 ≤ 15 := by rw [dgt]; omega
    rw [Nat.cast_sub h10]; rfl
  have k6 := h6 6 (by simp)
  have k9 := h6 9 (by simp)
  have k10 := h6 10 (by simp)
  have l6 : _ = ((2 * ((r / 16 ^ 6 % 16 : ℕ) - 6 : ℤ) : ℤ) : ℂ) := h8 6 rfl
  have l9 : _ = ((2 * ((r / 16 ^ 9 % 16 : ℕ) - 6 : ℤ) : ℤ) : ℂ) := h8 9 rfl
  have l10 : _ = ((2 * ((r / 16 ^ 10 % 16 : ℕ) - 6 : ℤ) : ℤ) : ℂ) := h8 10 rfl
  change _ = labVal d 4 (r + 16 ^ 6) at k6
  change _ = labVal d 4 (r + 16 ^ 9) at k9
  change _ = labVal d 4 (r + 16 ^ 10) at k10
  have h0 : κ / 16 ^ 15 % 16 = dgt κ 15 := rfl
  rw [h1, insertion_mul d _ _ _ _ hn, h3, h4, app_C, app_C, app_C, app_C, k6, k9, k10, h7,
    slope_single, l6, l9, l10, ← hr, h0, Complex.ofReal_mul, Complex.ofReal_natCast, h9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total_add, total_single,
    total_zero, map_mul, map_sub, map_ofNat, map_natCast, aeval_ofReal]
  generalize r / 16 ^ 6 % 16 = z6
  generalize r / 16 ^ 9 % 16 = z9
  generalize r / 16 ^ 10 % 16 = z10
  generalize labVal d 4 (r + 16 ^ 6) = v6
  generalize labVal d 4 (r + 16 ^ 9) = v9
  generalize labVal d 4 (r + 16 ^ 10) = v10
  push_cast
  ring

end Slope

end QED.FourLoop.LoopB.Table

end
