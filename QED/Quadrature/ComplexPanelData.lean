/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualCheck
public import QED.Quadrature.ListPoly
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data for a linear system on a segment in the complex plane

A linear system with sparse rows is given by lists of integers: each row has a denominator, which is
a product of polynomials, and a list of entries, each with the number of its column. A panel is the
segment `T = (α + η x) / m`, `-1 ≤ x ≤ 1`, with Gaussian integers `α` and `η`. The approximate
functions are polynomials in `x`, given by packed lists of the real and the imaginary parts of the
coefficients; the width of the digits may change along the list.

This file contains the arithmetic with pairs `a + b i`, for integers, for polynomials and for
complex numbers, and the values of all these data at a power of two.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.Residual (Code up dn upS dnS poly value valueS coeff_poly_le coeff_slope_le)

namespace QED.Quadrature.ComplexPanel

/-- The number `re + im i` over a ring. -/
@[ext] structure P2 (R : Type) where
  re : R
  im : R

namespace P2
variable {R S : Type} [CommRing R] [CommRing S]

/-- The sum. -/
def add (x y : P2 R) : P2 R := ⟨x.re + y.re, x.im + y.im⟩
/-- The product. -/
def mul (x y : P2 R) : P2 R := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
/-- A real number. -/
def real (c : R) : P2 R := ⟨c, 0⟩
/-- The image under a homomorphism. -/
def map (f : R →+* S) (x : P2 R) : P2 S := ⟨f x.re, f x.im⟩
/-- The complex number of a pair of real numbers. -/
noncomputable def toC (x : P2 ℝ) : ℂ := x.re + x.im * Complex.I

theorem pmap_add (f : R →+* S) (x y : P2 R) : (x.add y).map f = (x.map f).add (y.map f) := by
  simp [add, map]
theorem pmap_mul (f : R →+* S) (x y : P2 R) : (x.mul y).map f = (x.map f).mul (y.map f) := by
  simp [mul, map]
theorem pmap_real (f : R →+* S) (c : R) : (real c).map f = real (f c) := by simp [real, map]

theorem toC_add (x y : P2 ℝ) : (x.add y).toC = x.toC + y.toC := by
  simp only [toC, add]; push_cast; ring
theorem toC_mul (x y : P2 ℝ) : (x.mul y).toC = x.toC * y.toC := by
  simp only [toC, mul]; push_cast
  linear_combination (- (x.im : ℂ) * y.im) * Complex.I_mul_I
theorem toC_real (c : ℝ) : (real c).toC = c := by simp [toC, real]

theorem norm_toC (x : P2 ℝ) : ‖x.toC‖ ≤ |x.re| + |x.im| := by
  refine (norm_add_le _ _).trans ?_
  simp

/-- The value of a list of integers, times `m ^ d`, at `τ / m`. -/
def hom (τ : P2 R) (m : R) : List ℤ → ℕ → P2 R
  | [], _ => real 0
  | c :: l, d => (real (c * m ^ d)).add (τ.mul (hom τ m l (d - 1)))

theorem pmap_hom (f : R →+* S) (τ : P2 R) (m : R) : ∀ (l : List ℤ) (d : ℕ),
    (hom τ m l d).map f = hom (τ.map f) (f m) l d
  | [], _ => by simp [hom, pmap_real]
  | c :: l, d => by simp [hom, pmap_add, pmap_mul, pmap_real, pmap_hom f τ m l]

/-- The value of a list of integers at a complex number. -/
noncomputable def cev (l : List ℤ) (T : ℂ) : ℂ := l.foldr (fun (c : ℤ) v => (c : ℂ) + T * v) 0

theorem cev_cons (c : ℤ) (l : List ℤ) (T : ℂ) : cev (c :: l) T = c + T * cev l T := rfl

theorem toC_hom {τ : P2 ℝ} {m : ℝ} (hm : m ≠ 0) : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d + 1 →
    (hom τ m l d).toC = (m : ℂ) ^ d * cev l (τ.toC / m)
  | [], _, _ => by simp [hom, toC_real, cev]
  | c :: l, d, h => by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [hom, toC_add, toC_mul, toC_real, cev_cons]
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [hom, toC_real, cev]
    · rw [Nat.add_sub_cancel, toC_hom hm l d (by simpa using h)]
      push_cast
      field_simp
      ring

/-- The product of the values of the factors, each times the power of `m` of its degree. -/
def prod (τ : P2 R) (m : R) : List (List ℤ) → P2 R
  | [] => real 1
  | f :: F => (hom τ m f (f.length - 1)).mul (prod τ m F)

theorem pmap_prod (f : R →+* S) (τ : P2 R) (m : R) : ∀ F : List (List ℤ),
    (prod τ m F).map f = prod (τ.map f) (f m) F
  | [] => by simp [prod, pmap_real]
  | g :: F => by rw [prod, pmap_mul, pmap_hom, pmap_prod f τ m F]; rfl

end P2

open P2

/-- The degree of a product. -/
def deg (F : List (List ℤ)) : ℕ := List.rec 0 (fun f _ ih => Nat.add (Nat.sub f.length 1) ih) F

/-- The value of a product of polynomials. -/
noncomputable def pev (F : List (List ℤ)) (T : ℂ) : ℂ := (F.map fun f => cev f T).prod

theorem deg_cons (f : List ℤ) (F : List (List ℤ)) : deg (f :: F) = (f.length - 1) + deg F := rfl

theorem pev_cons (f : List ℤ) (F : List (List ℤ)) (T : ℂ) :
    pev (f :: F) T = cev f T * pev F T := by simp [pev]

theorem toC_prod {τ : P2 ℝ} {m : ℝ} (hm : m ≠ 0) : ∀ F : List (List ℤ),
    (P2.prod τ m F).toC = (m : ℂ) ^ deg F * pev F (τ.toC / m)
  | [] => by simp [P2.prod, toC_real, deg, pev]
  | f :: F => by
    rw [P2.prod, toC_mul, toC_hom hm f _ (by omega), toC_prod hm F, deg_cons, pev_cons, pow_add]
    ring

/-- **One row of a system**: the factors of the denominator and the entries with their columns. -/
structure RowD where
  den : List (List ℤ)
  ent : List (ℕ × List ℤ)

/-- The right side of the equation of a row. -/
noncomputable def RowD.rhs (r : RowD) (Z : ℕ → ℂ) (T : ℂ) : ℂ :=
  (r.ent.map fun e => cev e.2 T / pev r.den T * Z e.1).sum

/-! ### Packed polynomials with digits of several widths -/

/-- A polynomial in pieces, the lowest coefficients first, each with the width of its digits. -/
abbrev Stair : Type := List (ℕ × Code)

/-- The polynomial. -/
noncomputable def spoly (l : Stair) : ℤ[X] :=
  l.foldr (fun c P => poly c.1 c.2 + X ^ c.2.len * P) 0

/-- The number of the coefficients. -/
def slen (l : Stair) : ℕ := List.rec 0 (fun c _ ih => Nat.add c.2.len ih) l

/-- The widths are at most `a`. -/
def width (a : ℕ) (l : Stair) : Bool := List.rec true (fun c _ ih => and (Nat.ble c.1 a) ih) l

/-- The value at `2 ^ w`. -/
def sval (w : ℕ) (l : Stair) : ℤ := List.rec 0 (fun c _ ih =>
  Int.add (Int.subNatNat (up c.1 w c.2) (dn c.1 w c.2))
    (Int.mul (Int.ofNat (Nat.pow 2 (Nat.mul w c.2.len))) ih)) l

/-- The value of `X p'` at `2 ^ w`. -/
def sslope (w : ℕ) (l : Stair) : ℤ := List.rec 0 (fun c l ih =>
  Int.add (Int.subNatNat (upS c.1 w c.2) (dnS c.1 w c.2))
    (Int.mul (Int.ofNat (Nat.pow 2 (Nat.mul w c.2.len)))
      (Int.add ih (Int.mul (Int.ofNat c.2.len) (sval w l))))) l

theorem spoly_cons (c : ℕ × Code) (l : Stair) :
    spoly (c :: l) = poly c.1 c.2 + X ^ c.2.len * spoly l := rfl

theorem sval_eq {w : ℕ} (hw : 0 < w) : ∀ l : Stair, sval w l = (spoly l).eval (2 ^ w)
  | [] => by simp [sval, spoly]
  | c :: l => by
    have h : sval w (c :: l) = Int.subNatNat (up c.1 w c.2) (dn c.1 w c.2) +
      ((2 ^ (w * c.2.len) : ℕ) : ℤ) * sval w l := rfl
    rw [h, Int.subNatNat_eq_coe, value hw, sval_eq hw l, spoly_cons]
    simp [pow_mul]

theorem sslope_eq {w : ℕ} (hw : 0 < w) :
    ∀ l : Stair, sslope w l = (X * derivative (spoly l)).eval (2 ^ w)
  | [] => by simp [sslope, spoly]
  | c :: l => by
    have h : sslope w (c :: l) = Int.subNatNat (upS c.1 w c.2) (dnS c.1 w c.2) +
      ((2 ^ (w * c.2.len) : ℕ) : ℤ) * (sslope w l + (c.2.len : ℤ) * sval w l) := rfl
    rw [h, Int.subNatNat_eq_coe, valueS, sslope_eq hw l, sval_eq hw l, spoly_cons]
    have e : X * derivative (poly c.1 c.2 + X ^ c.2.len * spoly l) = X * derivative (poly c.1 c.2) +
        X ^ c.2.len * (X * derivative (spoly l) + C (c.2.len : ℤ) * spoly l) := by
      rw [derivative_add, derivative_mul, derivative_X_pow]
      rcases c.2.len with _ | n
      · simp; ring
      · rw [Nat.add_sub_cancel, pow_succ]; push_cast; simp; ring
    rw [e]
    simp [pow_mul]

theorem coeff_spoly_le {a : ℕ} : ∀ {l : Stair}, width a l = true → ∀ k,
    |(spoly l).coeff k| ≤ 2 ^ a ∧ (slen l ≤ k → (spoly l).coeff k = 0)
  | [], _, k => by simp [spoly]
  | c :: l, h, k => by
    have h' : (Nat.ble c.1 a && width a l) = true := h
    rw [Bool.and_eq_true] at h'
    have hl : slen (c :: l) = c.2.len + slen l := rfl
    have h1 := Residual.coeff_poly c.1 c.2 k
    rw [spoly_cons, coeff_add, coeff_X_pow_mul', hl]
    by_cases hk : c.2.len ≤ k
    · rw [ite_eq_left hk, h1, ite_eq_right (by omega), zero_add]
      have := coeff_spoly_le h'.2 (k - c.2.len)
      exact ⟨this.1, fun h => this.2 (by omega)⟩
    · rw [ite_eq_right hk, add_zero]
      refine ⟨(coeff_poly_le c.1 c.2 k).trans ?_, fun h => absurd (by omega) hk⟩
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_ble_eq_true h'.1)

theorem coeff_sslope_le {a : ℕ} {l : Stair} (h : width a l = true) (k : ℕ) :
    |(X * derivative (spoly l)).coeff k| ≤ (slen l : ℤ) * 2 ^ a := by
  rcases k with _ | k
  · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, abs_zero]; positivity
  · rw [coeff_X_mul, coeff_derivative]
    obtain ⟨h1, h2⟩ := coeff_spoly_le h (k + 1)
    by_cases hk : slen l ≤ k + 1
    · rw [h2 hk, zero_mul, abs_zero]; positivity
    · have h3 : |((k : ℤ) + 1)| ≤ slen l := by rw [abs_of_nonneg (by positivity)]; omega
      rw [abs_mul, mul_comm]
      exact mul_le_mul h3 h1 (abs_nonneg _) (by positivity)

/-! ### Bounds of the coefficients of products -/

/-- All coefficients of both parts are at most `q`. -/
def Sup (A : P2 ℤ[X]) (q : ℤ) : Prop := ∀ k, |A.re.coeff k| ≤ q ∧ |A.im.coeff k| ≤ q

/-- Multiplication by `A` increases the coefficients by a factor of at most `c`. -/
def Op (A : P2 ℤ[X]) (c : ℤ) : Prop := ∀ Q q, Sup Q q → Sup (A.mul Q) (c * q)

theorem Sup.nonneg {A : P2 ℤ[X]} {q : ℤ} (h : Sup A q) : 0 ≤ q := (abs_nonneg _).trans (h 0).1

theorem Sup.add {A B : P2 ℤ[X]} {q r : ℤ} (hA : Sup A q) (hB : Sup B r) :
    Sup (A.add B) (q + r) := fun k => by
  simp only [P2.add, coeff_add]
  exact ⟨(abs_add_le _ _).trans (add_le_add (hA k).1 (hB k).1),
    (abs_add_le _ _).trans (add_le_add (hA k).2 (hB k).2)⟩

theorem Sup.mono {A : P2 ℤ[X]} {q r : ℤ} (hA : Sup A q) (h : q ≤ r) : Sup A r :=
  fun k => ⟨(hA k).1.trans h, (hA k).2.trans h⟩

theorem Op.mul {A B : P2 ℤ[X]} {c d : ℤ} (hA : Op A c) (hB : Op B d) : Op (A.mul B) (c * d) :=
  fun Q q h => by
    have e : (A.mul B).mul Q = A.mul (B.mul Q) := by
      simp only [P2.mul]; ext1 <;> ring
    rw [e, mul_assoc]
    exact hA _ _ (hB _ _ h)

theorem Op.add {A B : P2 ℤ[X]} {c d : ℤ} (hA : Op A c) (hB : Op B d) : Op (A.add B) (c + d) :=
  fun Q q h => by
    have e : (A.add B).mul Q = (A.mul Q).add (B.mul Q) := by
      simp only [P2.mul, P2.add]; ext1 <;> ring
    rw [e, add_mul]
    exact (hA _ _ h).add (hB _ _ h)

theorem op_real (c : ℤ) : Op (P2.real (C c)) |c| := fun Q q h k => by
  have e : (P2.real (C c)).mul Q = ⟨C c * Q.re, C c * Q.im⟩ := by simp [P2.mul, P2.real]
  rw [e]
  simp only [coeff_C_mul, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (h k).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (h k).2 (abs_nonneg _)⟩

/-- The variable `α + η x`. -/
noncomputable def lin (α η : P2 ℤ) : P2 ℤ[X] := ⟨C α.re + C η.re * X, C α.im + C η.im * X⟩

/-- The size of the variable. -/
def linSize (α η : P2 ℤ) : ℤ := |α.re| + |η.re| + (|α.im| + |η.im|)

theorem op_lin (α η : P2 ℤ) : Op (lin α η) (linSize α η) := fun Q q h k => by
  have key (a b : ℤ) (P : ℤ[X]) (hP : ∀ k, |P.coeff k| ≤ q) :
      |((C a + C b * X) * P).coeff k| ≤ (|a| + |b|) * q := by
    have e : (C a + C b * X) * P = C a * P + C b * (X * P) := by ring
    rw [e, coeff_add, coeff_C_mul, coeff_C_mul, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP k) (abs_nonneg _)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases k with _ | k
      · simpa using h.nonneg
      · rw [coeff_X_mul]; exact hP k
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2
  have e : linSize α η * q = (|α.re| + |η.re|) * q + (|α.im| + |η.im|) * q := by
    rw [linSize]; ring
  rw [e]
  constructor
  · change |((C α.re + C η.re * X) * Q.re - (C α.im + C η.im * X) * Q.im).coeff k| ≤ _
    rw [coeff_sub]
    refine (abs_sub _ _).trans ?_
    exact add_le_add (key _ _ _ h1) (key _ _ _ h2)
  · change |((C α.re + C η.re * X) * Q.im + (C α.im + C η.im * X) * Q.re).coeff k| ≤ _
    rw [coeff_add]
    refine (abs_add_le _ _).trans ?_
    exact add_le_add (key _ _ _ h2) (key _ _ _ h1)

/-- The bound for `hom`. -/
def homSize (t m : ℕ) (l : List ℤ) (d : ℕ) : ℕ := List.rec (fun _ => 0) (fun c _ ih d =>
  Nat.add (Nat.mul c.natAbs (Nat.pow m d)) (Nat.mul t (ih (Nat.sub d 1)))) l d

theorem op_hom {τ : P2 ℤ[X]} {t : ℕ} (h : Op τ t) (m : ℕ) : ∀ (l : List ℤ) (d : ℕ),
    Op (P2.hom τ (C (m : ℤ)) l d) (homSize t m l d)
  | [], d => by
    have := op_real 0
    simpa [P2.hom, homSize] using this
  | c :: l, d => by
    have e : ((homSize t m (c :: l) d : ℕ) : ℤ) =
        |c * (m : ℤ) ^ d| + t * homSize t m l (d - 1) := by
      have : homSize t m (c :: l) d = c.natAbs * m ^ d + t * homSize t m l (d - 1) := rfl
      rw [this]; push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) ^ d)]
    rw [e, P2.hom]
    refine Op.add ?_ (h.mul (op_hom h m l (d - 1)))
    have := op_real (c * (m : ℤ) ^ d)
    simpa using this

/-- The bound for `prod`. -/
def prodSize (t m : ℕ) (F : List (List ℤ)) : ℕ := List.rec 1 (fun f _ ih =>
  Nat.mul (homSize t m f (Nat.sub f.length 1)) ih) F

theorem op_prod {τ : P2 ℤ[X]} {t : ℕ} (h : Op τ t) (m : ℕ) : ∀ F : List (List ℤ),
    Op (P2.prod τ (C (m : ℤ)) F) (prodSize t m F)
  | [] => by
    have := op_real 1
    simpa [P2.prod, prodSize] using this
  | f :: F => by
    have e : ((prodSize t m (f :: F) : ℕ) : ℤ) =
      homSize t m f (f.length - 1) * prodSize t m F := by
      have : prodSize t m (f :: F) = homSize t m f (f.length - 1) * prodSize t m F := rfl
      rw [this]; push_cast; rfl
    rw [e]
    exact (op_hom h m f _).mul (op_prod h m F)

end QED.Quadrature.ComplexPanel
end
