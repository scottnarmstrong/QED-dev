/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.HeavyForm
public import QED.FourLoop.LoopA.Labels
public import QED.FourLoop.LoopA.TraceTarget
import QED.DimReg.GaussCert.Mirror
import Mathlib.Tactic.IntervalCases

/-!
# Group IV(a): the values of the products are the target

* `valA F T d i`: the value of the product `i` with the squared mass `T` of one photon in the
  dimension `d`;
* `sum_valA`: the sum over the products is the value of the list of labels, in which the variable
  of the massive photon is moved by `T`;
* `sum_valA_target`: **twice the products with a massive outer photon and those with a massive
  middle photon** are `-16` times the target.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.FormalTrace hiding force force_eq
open MvPolynomial
open QED.Algebra.CompactCert (dgt idx dgt_zero dgt_succ force force_eq)
open QED.Algebra.RowCert (sideVal)
open QED.FourLoop.LoopB.Table (mono listPoly missing Under)
open QED.FourLoop.LoopB.Link (lines)
open QED.FourLoop.TraceModel (poly labels tabs entries)
open QED.FourLoop.LoopC

namespace QED.FourLoop.LoopA

/-! ### Digits -/

/-- The number with the given digits. -/
def ofDigits (l : List ℕ) : ℕ := l.foldr (fun a n => a + 16 * n) 0

theorem dgt_ofDigits : ∀ (l : List ℕ) (h : ℕ), (∀ a ∈ l, a < 16) →
    dgt (ofDigits l) h = l.getD h 0
  | [], h, _ => by simp [ofDigits, dgt]
  | a :: l, 0, hl => by
    have h1 := hl a (by simp)
    have e : ofDigits (a :: l) = a + 16 * ofDigits l := rfl
    rw [dgt_zero, e, List.getD_cons_zero]
    omega
  | a :: l, h + 1, hl => by
    have h1 := hl a (by simp)
    have e : ofDigits (a :: l) = a + 16 * ofDigits l := rfl
    rw [dgt_succ, e, List.getD_cons_succ, show (a + 16 * ofDigits l) / 16 = ofDigits l by omega,
      dgt_ofDigits l h fun b hb => hl b (by simp [hb])]

theorem moveLabel_zero (F κ : ℕ) : moveLabel F κ = ofDigits [dgt κ 0, dgt κ 1, dgt κ 2, dgt κ 6,
    dgt κ 7, dgt κ 8, dgt κ 9, dgt κ 10, 9, 6, 6, dgt κ 11, 6, 6, F] := by
  have e0 : κ % 4096 = dgt κ 0 + 16 * dgt κ 1 + 256 * dgt κ 2 := by simp only [dgt]; omega
  have e1 : κ / 16777216 % 1048576 = dgt κ 6 + 16 * dgt κ 7 + 256 * dgt κ 8 + 4096 * dgt κ 9 +
      65536 * dgt κ 10 := by
    have h (q : ℕ) : q % 1048576 = q % 16 + 16 * (q / 16 % 16) + 256 * (q / 256 % 16) +
        4096 * (q / 4096 % 16) + 65536 * (q / 65536 % 16) := by omega
    have h1 := h (κ / 16777216)
    simp only [Nat.div_div_eq_div_mul] at h1
    exact h1
  have e2 : κ / 17592186044416 % 16 = dgt κ 11 := rfl
  have e : moveLabel F κ = κ % 4096 + (4096 * (κ / 16777216 % 1048576) +
      (17592186044416 * (κ / 17592186044416 % 16) + (28717495665819648 +
        F * 72057594037927936))) := by
    have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
    have hd (a b : ℕ) : Nat.div a b = a / b := rfl
    simp only [moveLabel, Nat.add_eq, Nat.mul_eq, hm, hd]
  rw [e, e0, e1, e2]
  simp only [ofDigits, List.foldr_cons, List.foldr_nil]
  ring

/-- The label in the family `F` by its digits; the power of the massive line is raised by `j`. -/
theorem moveLabel_eq (F : Fin 2) (κ j : ℕ) : moveLabel F κ + j * 16 ^ F.val =
    ofDigits [dgt κ 0 + (![1, 0] : Fin 2 → ℕ) F * j, dgt κ 1 + (![0, 1] : Fin 2 → ℕ) F * j,
      dgt κ 2, dgt κ 6, dgt κ 7, dgt κ 8, dgt κ 9, dgt κ 10, 9, 6, 6, dgt κ 11, 6, 6, F] := by
  rw [moveLabel_zero]
  simp only [ofDigits, List.foldr_cons, List.foldr_nil]
  obtain rfl | rfl : F = 0 ∨ F = 1 := by omega
  · have h1 : (![1, 0] : Fin 2 → ℕ) 0 = 1 := rfl
    have h2 : (![0, 1] : Fin 2 → ℕ) 0 = 0 := rfl
    rw [h1, h2, show (0 : Fin 2).val = 0 from rfl]
    ring
  · have h1 : (![1, 0] : Fin 2 → ℕ) 1 = 0 := rfl
    have h2 : (![0, 1] : Fin 2 → ℕ) 1 = 1 := rfl
    rw [h1, h2, show (1 : Fin 2).val = 1 from rfl]
    ring

/-! ### Values in the two families -/

/-- The largest powers of the lines. -/
def topA : Fin 14 → ℕ := ![1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 0, 0, 0, 0]

/-- The value of the product `i` in the family `F`. -/
noncomputable def valA (F : Fin 2) (T d : ℝ) (i : Fin 8) : ℂ :=
  (formA F T).polyVal lines d (-1) (fun h => (lineP i h : ℤ)) (numA F T d i)

/-- A combination of values, as a linear map on the polynomials in the variables. -/
noncomputable def appA (F : Fin 2) (T d : ℝ) (n : Fin 14 → ℤ) : MvPolynomial (Fin 14) ℝ →ₗ[ℝ] ℂ :=
  (MvPolynomial.basisMonomials (Fin 14) ℝ).constr ℝ
    fun α => (formA F T).val lines d (-1) fun b => n b - α b

theorem appA_eq (F : Fin 2) (T d : ℝ) (n : Fin 14 → ℤ) (q : MvPolynomial (Fin 14) ℝ) :
    appA F T d n q = (formA F T).polyVal lines d (-1) n q := (GaussForm.polyVal_eq n q).symm

theorem lab_eq (F : Fin 2) (d T : ℝ) {κ : ℕ} (hκ : κ / 16 ^ 14 = F) :
    lab d T κ = (formA F T).val lines d (-1) fun h : Fin 14 => (dgt κ h : ℤ) - 6 := by
  have h1 : lab d T κ = prob.val d T F (idx _ κ) := by rw [lab, Prob.packVal, hκ]
  rw [h1]
  have h2 : prob.sq T = -1 := by simp [Prob.sq, prob]
  rw [Prob.val, h2]
  fin_cases F <;> rfl

/-- The powers of the variables without the massive line. -/
def restP (F : Fin 2) (κ : ℕ) : Fin 14 → ℕ :=
  ![(![0, 7 - dgt κ 0] : Fin 2 → ℕ) F, (![7 - dgt κ 1, 0] : Fin 2 → ℕ) F, 7 - dgt κ 2,
    7 - dgt κ 6, 7 - dgt κ 7, 9 - dgt κ 8, 9 - dgt κ 9, 9 - dgt κ 10, 0, 0, 0, 6 - dgt κ 11, 0, 0]

/-- The variable of the massive line. -/
def heavyVar (F : Fin 2) : Fin 14 := ![0, 1] F

/-- The conditions on an entry of the list. -/
structure Fits (e : ℕ × List ℤ) : Prop where
  lt : e.1 < 16 ^ 14
  short : e.2.length < 15
  fixed : dgt e.1 3 = 6 ∧ dgt e.1 4 = 7 ∧ dgt e.1 5 = 6 ∧ dgt e.1 12 = 6 ∧ dgt e.1 13 = 6
  photons : (4 ≤ dgt e.1 0 ∧ dgt e.1 0 ≤ 7) ∧ (4 ≤ dgt e.1 1 ∧ dgt e.1 1 ≤ 7) ∧ dgt e.1 2 ≤ 7
  lines : dgt e.1 6 ≤ 7 ∧ dgt e.1 7 ≤ 7 ∧ dgt e.1 8 ≤ 9 ∧ dgt e.1 9 ≤ 9 ∧ dgt e.1 10 ≤ 9 ∧
    dgt e.1 11 ≤ 6

instance (e : ℕ × List ℤ) : Decidable (Fits e) :=
  decidable_of_iff (e.1 < 16 ^ 14 ∧ e.2.length < 15 ∧
    (dgt e.1 3 = 6 ∧ dgt e.1 4 = 7 ∧ dgt e.1 5 = 6 ∧ dgt e.1 12 = 6 ∧ dgt e.1 13 = 6) ∧
    ((4 ≤ dgt e.1 0 ∧ dgt e.1 0 ≤ 7) ∧ (4 ≤ dgt e.1 1 ∧ dgt e.1 1 ≤ 7) ∧ dgt e.1 2 ≤ 7) ∧
    (dgt e.1 6 ≤ 7 ∧ dgt e.1 7 ≤ 7 ∧ dgt e.1 8 ≤ 9 ∧ dgt e.1 9 ≤ 9 ∧ dgt e.1 10 ≤ 9 ∧
      dgt e.1 11 ≤ 6))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- **All entries fit.** -/
theorem fits_bareList : ∀ e ∈ bareList, Fits e := by decide +kernel

/-- The power of the massive line in a label. -/
def heavyDgt (F : Fin 2) (κ : ℕ) : ℕ := dgt κ F.val

variable {F : Fin 2} {T d : ℝ} {e : ℕ × List ℤ}

/-- **The value of a power of the massive line** with the other variables. -/
theorem appA_pow (he : Fits e) {j a : ℕ} (hj : heavyDgt F e.1 + j + a = 7) :
    appA F T d (fun h => (topA h : ℤ)) (X (heavyVar F) ^ a * ∏ h, X h ^ restP F e.1 h) =
      lab d T (moveLabel F e.1 + j * 16 ^ F.val) := by
  obtain ⟨-, -, -, ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c2⟩, d1, d2, d3, d4, d5, d6⟩ := he
  have hd : ∀ x ∈ [dgt e.1 0 + (![1, 0] : Fin 2 → ℕ) F * j,
      dgt e.1 1 + (![0, 1] : Fin 2 → ℕ) F * j, dgt e.1 2, dgt e.1 6, dgt e.1 7, dgt e.1 8,
        dgt e.1 9, dgt e.1 10, 9, 6, 6, dgt e.1 11, 6, 6, F.val], x < 16 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold heavyDgt at hj
    fin_cases F <;> simp at hx hj <;> omega
  rw [lab_eq F d T (κ := moveLabel F e.1 + j * 16 ^ F.val) ?_, appA_eq,
    GaussForm.polyVal_X_pow_mul, ← mul_one (∏ h, _), GaussForm.polyVal_prod_X_mul, polyVal_one]
  · congr 1
    funext h
    rw [moveLabel_eq, dgt_ofDigits _ _ hd]
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    unfold heavyDgt at hj
    fin_cases F <;> fin_cases h <;> simp [topA, restP, heavyVar] at hj ⊢ <;> omega
  · rw [moveLabel_eq]
    have h1 : ∀ x : ℕ, x / 16 ^ 14 = dgt x 14 + 16 * (x / 16 ^ 15) := fun x => by
      simp only [dgt]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    simp only [ofDigits, List.foldr_cons, List.foldr_nil]
    omega

theorem aeval_mono (he : Fits e) : aeval (varC F T) (mono (placeTop 5) e.1) =
    (X (heavyVar F) - C T) ^ (7 - heavyDgt F e.1) * ∏ h, X h ^ restP F e.1 h := by
  obtain ⟨-, -, ⟨f3, f4, f5, f12, f13⟩, -, -⟩ := he
  rw [mono, map_prod]
  simp only [map_pow, aeval_X]
  fin_cases F <;>
    (simp [Fin.prod_univ_succ, varC, placeTop, restP, heavyVar, heavyDgt, f3, f4, f5, f12, f13,
      Fin.succ]; try ring)

/-! ### The entries of the list -/

/-- The value of a list of coefficients. -/
noncomputable def coefVal (c : List ℤ) (y : ℂ) : ℂ := c.foldr (fun a z => a + y * z) 0

theorem coefVal_cons (a : ℤ) (c : List ℤ) (y : ℂ) : coefVal (a :: c) y = a + y * coefVal c y := rfl

theorem coefVal_upStep (c : List ℤ) (p : ℤ) (y : ℂ) :
    coefVal (upStep c p) y = p + (y + 4) * coefVal c y ∧ (upStep c p).length = c.length + 1 := by
  induction c generalizing p with
  | nil => exact ⟨by simp [upStep, coefVal], rfl⟩
  | cons a c ih =>
    have e : upStep (a :: c) p = forceInt (4 * a + p) fun v => v :: upStep c a := rfl
    rw [e, forceInt_eq, coefVal_cons, coefVal_cons, (ih a).1, List.length_cons, (ih a).2]
    refine ⟨?_, rfl⟩
    push_cast
    ring

theorem coefVal_upFour (c : List ℤ) (y : ℂ) :
    coefVal (upFour c) y = coefVal c (y + 4) ∧ (upFour c).length = c.length := by
  induction c with
  | nil => exact ⟨rfl, rfl⟩
  | cons a c ih =>
    have e : upFour (a :: c) = upStep (upFour c) a := rfl
    obtain ⟨h1, h2⟩ := coefVal_upStep (upFour c) a y
    rw [e, h1, h2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem aeval_poly (c : List ℤ) (z : ℂ) : (poly c).aeval z = coefVal c z := by
  have key (b : ℕ) : ((c.zipIdx b).map fun a => (Polynomial.monomial a.2 a.1).aeval z).sum =
      z ^ b * coefVal c z := by
    induction c generalizing b with
    | nil => simp [coefVal]
    | cons a c ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, coefVal_cons]
      simp [Polynomial.aeval_monomial]
      ring
  rw [poly, map_list_sum, List.map_map]
  exact (key 0).trans (by rw [pow_zero, one_mul])

section Rows

variable (V : ℕ → ℂ) (x y : ℂ)

theorem monoVal_keyRow (m : ℤ) (κ : ℕ) {i : ℕ} (hi : i < 16) (r : Mono) (c : List ℤ) :
    ∀ b, b + c.length < 16 → monoVal V x y (keyRow m c r (κ * 256 + (i * 16 + b))) =
      m * (x ^ i * y ^ b * coefVal c y) * V κ + monoVal V x y r := by
  induction c with
  | nil => intro b _; simp [keyRow, coefVal]
  | cons a c ih =>
    intro b hb
    rw [List.length_cons] at hb
    have e : keyRow m (a :: c) r (κ * 256 + (i * 16 + b)) = forceInt (m * a) fun v =>
      (κ * 256 + (i * 16 + b), v) :: force (κ * 256 + (i * 16 + (b + 1))) (keyRow m c r) := rfl
    rw [e, forceInt_eq, force_eq, monoVal_cons, weight_key V x y κ hi (by omega),
      ih (b + 1) (by omega), coefVal_cons]
    push_cast
    ring

/-- The sum of the rows. -/
noncomputable def rowSum (κ p : ℕ) : ℕ → List ℤ → ℂ
  | _, [] => 0
  | i, a :: s => a * x ^ i * V (κ + i * p) + rowSum κ p (i + 1) s

theorem monoVal_keyRows (m : ℤ) (κ p : ℕ) (r : Mono) {c : List ℤ} (hc : c.length < 16) :
    ∀ (s : List ℤ) (i : ℕ), i + s.length < 16 →
      monoVal V x y (keyRows (256 * p + 16) m c r s ((κ + i * p) * 256 + (i * 16 + 0))) =
        m * coefVal c y * rowSum V x κ p i s + monoVal V x y r
  | [], i, _ => by simp [keyRows, rowSum]
  | a :: s, i, h => by
    rw [List.length_cons] at h
    have e : keyRows (256 * p + 16) m c r (a :: s) ((κ + i * p) * 256 + (i * 16 + 0)) =
        forceInt (m * a) fun v => keyRow v c (force ((κ + i * p) * 256 + (i * 16 + 0) +
          (256 * p + 16)) (keyRows (256 * p + 16) m c r s)) ((κ + i * p) * 256 + (i * 16 + 0)) :=
      rfl
    have e1 : (κ + i * p) * 256 + (i * 16 + 0) + (256 * p + 16) =
        (κ + (i + 1) * p) * 256 + ((i + 1) * 16 + 0) := by ring
    rw [e, forceInt_eq, force_eq, monoVal_keyRow V x y _ _ (by omega) _ _ _ (by omega), e1,
      monoVal_keyRows m κ p r hc s (i + 1) (by omega), rowSum]
    push_cast
    ring

end Rows

theorem appA_C (n : Fin 14 → ℤ) (r : ℝ) (q : MvPolynomial (Fin 14) ℝ) :
    appA F T d n (C r * q) = r * appA F T d n q := by
  rw [appA_eq, appA_eq, GaussCert.polyVal_C_mul]

/-- **One label**: the variable of the massive line minus `T`. -/
theorem appA_mono (he : Fits e) : appA F T d (fun h => (topA h : ℤ))
    (aeval (varC F T) (mono (placeTop 5) e.1)) = rowSum (lab d T) T (moveLabel F e.1)
      (16 ^ F.val) 0 (signs (7 - heavyDgt F e.1)) := by
  rw [aeval_mono he]
  have h1 : 4 ≤ heavyDgt F e.1 ∧ heavyDgt F e.1 ≤ 7 := by
    obtain ⟨-, -, -, ⟨a, b, -⟩, -⟩ := he
    fin_cases F
    exacts [a, b]
  have key (j a : ℕ) (h : heavyDgt F e.1 + j + a = 7) := appA_pow (F := F) (T := T) (d := d) he h
  set R := ∏ h, (X h : MvPolynomial (Fin 14) ℝ) ^ restP F e.1 h
  set Y : MvPolynomial (Fin 14) ℝ := X (heavyVar F)
  obtain h2 | h2 | h2 | h2 : heavyDgt F e.1 = 7 ∨ heavyDgt F e.1 = 6 ∨ heavyDgt F e.1 = 5 ∨
      heavyDgt F e.1 = 4 := by omega
  · have e1 : (Y - C T) ^ (7 - 7) * R = Y ^ 0 * R := by simp
    rw [h2, e1, key 0 0 (by omega)]
    simp [signs, rowSum]
  · have e1 : (Y - C T) ^ (7 - 6) * R = Y ^ 1 * R + C (-T) * (Y ^ 0 * R) := by
      simp only [map_neg]; ring
    rw [h2, e1, map_add, appA_C, key 0 1 (by omega), key 1 0 (by omega)]
    simp [signs, rowSum]
  · have e1 : (Y - C T) ^ (7 - 5) * R =
        Y ^ 2 * R + (C (-(2 * T)) * (Y ^ 1 * R) + C (T ^ 2) * (Y ^ 0 * R)) := by
      simp only [map_neg, map_mul, map_pow, map_ofNat]; ring
    rw [h2, e1, map_add, map_add, appA_C, appA_C, key 0 2 (by omega), key 1 1 (by omega),
      key 2 0 (by omega)]
    simp [signs, rowSum]
  · have e1 : (Y - C T) ^ (7 - 4) * R = Y ^ 3 * R + (C (-(3 * T)) * (Y ^ 2 * R) +
        (C (3 * T ^ 2) * (Y ^ 1 * R) + C (-T ^ 3) * (Y ^ 0 * R))) := by
      simp only [map_neg, map_mul, map_pow, map_ofNat]; ring
    rw [h2, e1, map_add, map_add, map_add, appA_C, appA_C, appA_C, key 0 3 (by omega),
      key 1 2 (by omega), key 2 1 (by omega), key 3 0 (by omega)]
    simp [signs, rowSum]

/-- **The value of one entry.** -/
theorem monoVal_moveEntry (m : ℤ) (he : Fits e) (r : Mono) :
    monoVal (lab d T) T ((d : ℂ) - 4) (moveEntry F m e r) =
      m * (coefVal e.2 d * appA F T d (fun h => (topA h : ℤ))
        (aeval (varC F T) (mono (placeTop 5) e.1))) + monoVal (lab d T) T ((d : ℂ) - 4) r := by
  have e1 : moveEntry F m e r = force (256 * moveLabel F e.1) (keyRows (256 * 16 ^ F.val + 16) m
      (upFour e.2) r (signs (7 - heavyDgt F e.1))) := rfl
  have e2 : 256 * moveLabel F e.1 =
      (moveLabel F e.1 + 0 * 16 ^ F.val) * 256 + (0 * 16 + 0) := by ring
  obtain ⟨u1, u2⟩ := coefVal_upFour e.2 ((d : ℂ) - 4)
  have h1 : (signs (7 - heavyDgt F e.1)).length < 16 := by
    have : ∀ n, (signs n).length < 16 := fun n => by unfold signs; split <;> simp
    exact this _
  rw [e1, force_eq, e2, monoVal_keyRows _ _ _ m _ _ r (by rw [u2]; have := he.short; omega) _ 0
    (by omega), u1, appA_mono he, sub_add_cancel]
  ring

theorem monoVal_moveAll (m : ℤ) (l : List (ℕ × List ℤ)) (hl : ∀ e ∈ l, Fits e) (r : Mono) :
    monoVal (lab d T) T ((d : ℂ) - 4) (moveAll F m l r) =
      m * (l.map fun e => coefVal e.2 d * appA F T d (fun h => (topA h : ℤ))
        (aeval (varC F T) (mono (placeTop 5) e.1))).sum + monoVal (lab d T) T ((d : ℂ) - 4) r := by
  induction l with
  | nil => simp [moveAll]
  | cons a l ih =>
    have e1 : moveAll F m (a :: l) r = moveEntry F m a (moveAll F m l r) := rfl
    rw [e1, monoVal_moveEntry m (hl a (by simp)), ih fun e he => hl e (by simp [he]),
      List.map_cons, List.sum_cons]
    ring

/-! ### The products -/

theorem listPoly_entries (l : List (ℕ × List ℤ)) : listPoly d (placeTop 5)
    ((l.map fun e => Finsupp.single e.1 (poly e.2)).sum) =
      (l.map fun e => C ((poly e.2).aeval d) * mono (placeTop 5) e.1).sum := by
  induction l with
  | nil => exact Finsupp.sum_zero_index
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    refine (Finsupp.sum_add_index' (by simp) fun _ _ _ => by rw [map_add, C_add, add_mul]).trans ?_
    exact congrArg (· + _) (Finsupp.sum_single_index (by simp))

theorem labels_bareList : ((tabs Traces.Place5.lists).map TraceModel.labels).sum =
    (bareList.map fun e => Finsupp.single e.1 (poly e.2)).sum := by
  rw [bareList_eq]
  induction tabs Traces.Place5.lists with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]
    rfl

theorem powersF_topF : ∀ (i : Fin 8) (h : Fin 14), powersF 1 (topF i) h =
    (![1, 1, 1, 0, 1, 0, 1, 1, loopP i 0, loopP i 1, loopP i 2, 0, 0, 0] : Fin 14 → ℕ) h := by
  decide

theorem lineP_le : ∀ (i : Fin 8) (h : Fin 14), lineP i h ≤ topA h := by decide

theorem aeval_missing (i : Fin 8) : aeval (varC F T) (missing (placeTop 5) (powersF 1 (topF i))) =
    missing topA (lineP i) := by
  simp only [missing, map_prod, map_pow, aeval_X, powersF_topF]
  fin_cases F <;> simp [Fin.prod_univ_succ, varC, placeTop, topA, lineP]

theorem valA_eq (i : Fin 8) : valA F T d i = appA F T d (fun h => (topA h : ℤ))
    (missing topA (lineP i) * numA F T d i) := by
  rw [appA_eq, missing, GaussForm.polyVal_prod_X_mul, valA]
  congr 1
  funext b
  have := lineP_le i b
  simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  omega

/-- **The sum of the values of the products** is the value of the list of labels. -/
theorem sum_valA : ∑ i, valA F T d i = (bareList.map fun e => coefVal e.2 d *
    appA F T d (fun h => (topA h : ℤ)) (aeval (varC F T) (mono (placeTop 5) e.1))).sum := by
  have h := Traces.Place5.pass.sum d
  rw [IsPlace, labels_bareList, listPoly_entries] at h
  have h1 : (full lF [placeTerm 5]) = List.ofFn topF := rfl
  have h2 : placeFam 5 = 1 := rfl
  rw [h1, h2, List.map_ofFn, List.sum_ofFn] at h
  have h3 := congrArg (fun p => appA F T d (fun h => (topA h : ℤ)) (aeval (varC F T) p)) h
  simp only [map_sum, Function.comp_apply, map_mul, aeval_missing, map_list_sum,
    List.map_map] at h3
  refine (Finset.sum_congr rfl fun i _ => valA_eq i).trans (h3.trans ?_)
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  have h4 : (aeval (varC F T)) (C ((poly e.2).aeval d) : MvPolynomial (Fin 14) ℝ) =
      C ((poly e.2).aeval d) := by simp
  rw [Function.comp_apply, Function.comp_apply, map_mul, h4, appA_C, ← aeval_poly,
    LoopB.Table.aeval_ofReal]

/-- **Twice the products with a massive outer photon, and those with a massive middle photon**, are
`-16` times the target. -/
theorem sum_valA_target (T d : ℝ) : 2 * ∑ i, valA 0 T d i + ∑ i, valA 1 T d i =
    -16 * sideVal (lab d T) T ((d : ℂ) - 4) target := by
  rw [sideVal_target, rawTarget,
    show moveAll 0 2 bareList (moveAll 1 1 bareList []) = moveAll (0 : Fin 2).val 2 bareList
      (moveAll (1 : Fin 2).val 1 bareList []) from rfl,
    monoVal_moveAll 2 _ fits_bareList, monoVal_moveAll 1 _ fits_bareList, sum_valA, sum_valA]
  push_cast
  simp

end QED.FourLoop.LoopA

end
