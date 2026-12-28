/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkNumer
public import QED.FourLoop.LoopB.TableFamily
public import QED.FourLoop.SetFour.TraceWords

/-!
# The words of the closed loop of the group IV(b) as lists of labels

* `famOf`: the family of an arrangement; `app`: the combination of values of a polynomial;
* `top`: the largest powers of the lines;
* `sum_wordValue`: **the sum over all words with inner photon is the value of a list of labels**, if
  the polynomials agree.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.LoopB.Link
open QED.FourLoop.TraceModel (power)

namespace QED.FourLoop.LoopB.Table

/-! ### Labels -/

/-- The number of the family of the arrangement `E`. -/
def famOf (E : Fin 3) : ℕ := if E = 1 then 3 else 4

/-- The same number as an element of `Fin 8`. -/
def famIx (E : Fin 3) : Fin 8 := if E = 1 then 3 else 4

theorem famIx_val (E : Fin 3) : ((famIx E : Fin 8) : ℕ) = famOf E := by fin_cases E <;> rfl

theorem form_fam (E : Fin 3) : form E 1 = famForm (famIx E) := by
  rw [form, one_pow, famForm]
  fin_cases E <;> rfl

/-- A combination of values, as a linear map on the polynomials in the line variables. -/
noncomputable def app (E : Fin 3) (d : ℝ) (n : Fin 14 → ℤ) : MvPolynomial (Fin 14) ℝ →ₗ[ℝ] ℂ :=
  appK (famIx E) d n

theorem app_eq (E : Fin 3) (d : ℝ) (n : Fin 14 → ℤ) (q : MvPolynomial (Fin 14) ℝ) :
    app E d n q = (form E 1).polyVal lines d (-1) n q := by
  rw [app, appK_eq, form_fam]

theorem app_X_pow (E : Fin 3) (d : ℝ) (n : Fin 14 → ℤ) (b : Fin 14) (k : ℕ)
    (q : MvPolynomial (Fin 14) ℝ) :
    app E d n (MvPolynomial.X b ^ k * q) = app E d (n - Pi.single b (k : ℤ)) q :=
  appK_X_pow _ d n b k q

theorem app_C (E : Fin 3) (d : ℝ) (n : Fin 14 → ℤ) (r : ℝ) (q : MvPolynomial (Fin 14) ℝ) :
    app E d n (MvPolynomial.C r * q) = r * app E d n q := appK_C _ d n r q

/-- **A packed label in the forms of the arrangement.** -/
theorem labVal_eq (E : Fin 3) (d : ℝ) {κ : ℕ} (hκ : κ < 16 ^ 14) :
    labVal d (famOf E) κ = (form E 1).val lines d (-1) fun h : Fin 14 => (dgt κ h : ℤ) - 6 := by
  rw [form_fam, ← labVal_fam _ d hκ, famIx_val]

/-! ### The words with inner photon -/

/-- The largest powers of the lines: `6` for the line that is passed twice, `3` for the other lines
of the closed loop, and `1` for the photons and the electrons. -/
def top (E : Fin 3) (h : Fin 14) : ℕ :=
  if h.val < 6 then 1 else if h.val = lineNo E 0 then 6 else if h.val < 11 then 3 else 0

/-- The number of propagators of a word on each line. -/
theorem count_le : ∀ (E : Fin 3) (w : Fin 27) (p : Place), p ∈ places → ∀ i : Fin 5,
    propCount (fun v => decide (v = line E i)) (bareWord E w p) ≤ if i = 0 then 6 else 3 := by
  decide +kernel

/-- **A list of labels for the words with inner photon**: the sum over the words, multiplied by the
powers of the lines that are missing, is the polynomial of the list. -/
def IsTwo (E : Fin 3) (d : ℝ) (L : ℕ →₀ Polynomial ℤ) : Prop :=
  ∑ w : Fin 27, ∑ p ∈ places, (p.sign : MvPolynomial (Fin 14) ℝ) *
      power E (fun i => MvPolynomial.X (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i - 1)))))
        (bareWord E w p) *
      numer E w (.C d) (.C 1) (gramOf E 1 MvPolynomial.X) (bareWord E w p) =
    listPoly d (top E) L

/-- The powers that are left if the missing powers are taken away from the largest ones. -/
theorem top_sub (c : Fin 5 → ℕ) (h0 : c 0 ≤ 6) (h1 : c 1 ≤ 3) (h2 : c 2 ≤ 3) (h3 : c 3 ≤ 3)
    (h4 : c 4 ≤ 3) (E : Fin 3) (h : Fin 14) :
    (top E h : ℤ) - (∑ i : Fin 5, Pi.single (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i + 1 - 1))))
      (((if i = 0 then 6 else 3) - c i : ℕ) : ℤ) : Fin 14 → ℤ) h =
      ((if h.val < 6 then 1 else ∑ i, if lineNo E i = h then c i else 0 : ℕ) : ℤ) := by
  fin_cases E <;> fin_cases h <;>
    simp [Fin.sum_univ_five, top, lineNo, Pi.single_apply] <;> omega

theorem app_power (E : Fin 3) (d : ℝ) (s : List (Factor Mom)) (q : MvPolynomial (Fin 14) ℝ)
    (hs : ∀ i : Fin 5, propCount (fun v => decide (v = line E i)) s ≤ if i = 0 then 6 else 3) :
    app E d (fun h => (top E h : ℤ))
        (power E (fun i => MvPolynomial.X (Fin.ofNat 14 (lineNo E (Fin.ofNat 5 (i - 1))))) s * q) =
      app E d (fun h => (powers E s h : ℤ)) q := by
  rw [app_eq, app_eq, power, GaussForm.polyVal_prod_X_mul]
  congr 1
  funext h
  exact top_sub (fun i => propCount (fun v => decide (v = line E i)) s) (hs 0) (hs 1) (hs 2) (hs 3)
    (hs 4) E h

/-- **The words with inner photon are the list of labels.** -/
theorem sum_wordValue {E : Fin 3} {d : ℝ} {L : ℕ →₀ Polynomial ℤ} (h : IsTwo E d L)
    (hL : ∀ κ ∈ L.support, κ < 16 ^ 14 ∧ Under (top E) κ) :
    ∑ w : Fin 27, ∑ p ∈ places,
        (p.sign : ℂ) * wordValue E w d 1 (powers E (bareWord E w p)) (bareWord E w p) =
      total (labVal d (famOf E)) d L := by
  rw [← famIx_val, ← appK_listPoly (famIx E) d hL, ← h, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h2 : (p.sign : MvPolynomial (Fin 14) ℝ) = MvPolynomial.C (p.sign : ℝ) := by simp
  have h3 := app_power E d (bareWord E w p)
    (numer E w (.C d) (.C 1) (gramOf E 1 MvPolynomial.X) (bareWord E w p)) (count_le E w p hp)
  rw [app] at h3
  rw [mul_assoc, h2, appK_C, h3, app_eq, wordValue]
  push_cast
  rfl

end QED.FourLoop.LoopB.Table

end
