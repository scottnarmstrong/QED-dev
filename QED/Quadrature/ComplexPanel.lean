/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexPanelData
public import QED.Quadrature.ComplexGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A panel for a linear system on a segment in the complex plane

For the data of `ComplexPanelData` two finite tests, for `decide +kernel`:

* `rowsTest`: the residual of the approximate functions in each equation, multiplied by the
  denominators. All polynomials are replaced by their values at `2 ^ w`, so the test needs only a
  few products of large integers for each entry of the matrix.
* `rateTest`: the weighted sums of the rows of the matrix on `s` equal pieces of the panel, a lower
  bound of the denominators, and the size of the residual relative to the weights.

`panel`: with these tests an error `e` at the start of the panel, relative to the weights, becomes
at most `exp (2 Σ g / Y) (e + 2 dn / dd)` at its end.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.Residual (test test_sound aeval_le)

namespace QED.Quadrature.ComplexPanel
open P2

/-! ### The arithmetic for the kernel -/

/-- The sum of two pairs of integers. -/
def kadd (x y : P2 ℤ) : P2 ℤ := ⟨Int.add x.re y.re, Int.add x.im y.im⟩
/-- The product of two pairs of integers. -/
def kmul (x y : P2 ℤ) : P2 ℤ := ⟨Int.sub (Int.mul x.re y.re) (Int.mul x.im y.im),
  Int.add (Int.mul x.re y.im) (Int.mul x.im y.re)⟩

theorem kadd_eq (x y : P2 ℤ) : kadd x y = x.add y := rfl
theorem kmul_eq (x y : P2 ℤ) : kmul x y = x.mul y := rfl

/-- `hom` for integers. -/
def khom (τ : P2 ℤ) (m : ℕ) (l : List ℤ) (d : ℕ) : P2 ℤ := List.rec (fun _ => ⟨0, 0⟩)
  (fun c _ ih d => kadd ⟨Int.mul c (Int.ofNat (Nat.pow m d)), 0⟩ (kmul τ (ih (Nat.sub d 1)))) l d

theorem khom_eq (τ : P2 ℤ) (m : ℕ) : ∀ (l : List ℤ) (d : ℕ), khom τ m l d = P2.hom τ (m : ℤ) l d
  | [], _ => rfl
  | c :: l, d => by
    have h : khom τ m (c :: l) d =
      (⟨c * ((m ^ d : ℕ) : ℤ), 0⟩ : P2 ℤ).add (τ.mul (khom τ m l (d - 1))) := rfl
    rw [h, khom_eq τ m l, P2.hom, P2.real, Nat.cast_pow, Int.cast_id]

/-- `prod` for integers. -/
def kprod (τ : P2 ℤ) (m : ℕ) (F : List (List ℤ)) : P2 ℤ := List.rec ⟨1, 0⟩
  (fun f _ ih => kmul (khom τ m f (Nat.sub f.length 1)) ih) F

theorem kprod_eq (τ : P2 ℤ) (m : ℕ) : ∀ F : List (List ℤ), kprod τ m F = P2.prod τ (m : ℤ) F
  | [] => rfl
  | f :: F => by
    have h : kprod τ m (f :: F) = (khom τ m f (f.length - 1)).mul (kprod τ m F) := rfl
    rw [h, khom_eq, kprod_eq τ m F]; rfl

/-- The values of an approximate function at `2 ^ w`. -/
def kval (w : ℕ) (s : Stair × Stair) : P2 ℤ := ⟨sval w s.1, sval w s.2⟩
/-- The values of its derivative, times `x`, at `2 ^ w`. -/
def kslope (w : ℕ) (s : Stair × Stair) : P2 ℤ := ⟨sslope w s.1, sslope w s.2⟩

/-- The sum of a row. -/
def ksum (τ : P2 ℤ) (m d : ℕ) (V : List (P2 ℤ)) (l : List (ℕ × List ℤ)) : P2 ℤ :=
  List.rec ⟨0, 0⟩ (fun e _ ih => kadd (kmul (khom τ m e.2 d) (V.getD e.1 ⟨0, 0⟩)) ih) l

/-- The bound for the sum of a row. -/
def sumSize (t m d : ℕ) (l : List (ℕ × List ℤ)) : ℕ :=
  List.rec 0 (fun e _ ih => Nat.add (homSize t m e.2 d) ih) l

/-- The entries of a row have columns below `N` and degrees at most `d`. -/
def entTest (N d : ℕ) (l : List (ℕ × List ℤ)) : Bool := List.rec true (fun e _ ih =>
  and (and (Nat.blt e.1 N) (Nat.ble e.2.length (Nat.add d 1))) ih) l

/-- **A panel**: the segment `(α + η x) / m`, the approximate functions with the scale `2 ^ p` and
digits of at most `a` binary places, and the weights. -/
structure Panel where
  α : P2 ℤ
  η : P2 ℤ
  m : ℕ
  p : ℕ
  a : ℕ
  sol : List (Stair × Stair)
  wt : List ℕ

/-- The number of the coefficients of all approximate functions is at most `n`, and the widths are
at most `a`. -/
def solTest (a n : ℕ) (P : List (Stair × Stair)) : Bool := List.rec true (fun s _ ih =>
  and (and (and (width a s.1) (width a s.2)) (and (Nat.ble (slen s.1) n) (Nat.ble (slen s.2) n)))
    ih) P

/-- The size of a pair of integers. -/
def size2 (x : P2 ℤ) : ℕ := Nat.add x.re.natAbs x.im.natAbs

/-- **The test of the residual of one equation**, with the value `τ` of the variable at `2 ^ w`, the
values `V` of the functions and the value `S` of the derivative. -/
def rowTest (P : Panel) (w n k e : ℕ) (τ : P2 ℤ) (V : List (P2 ℤ)) (S : P2 ℤ) (r : RowD) : Bool :=
  let v := kadd (kmul (kmul ⟨Int.ofNat P.m, 0⟩ (kprod τ P.m r.den)) S)
    (kmul (kmul ⟨Int.ofNat (Nat.pow 2 w), 0⟩ ⟨Int.neg P.η.re, Int.neg P.η.im⟩)
      (ksum τ P.m (deg r.den) V r.ent))
  let t := Nat.add (size2 P.α) (size2 P.η)
  and (entTest P.sol.length (deg r.den) r.ent) (and
    (Nat.ble (Nat.add (Nat.add
        (Nat.mul (Nat.mul P.m (prodSize t P.m r.den)) (Nat.mul n (Nat.pow 2 P.a)))
      (Nat.mul (size2 P.η) (Nat.mul (sumSize t P.m (deg r.den) r.ent) (Nat.pow 2 P.a))))
        (Nat.pow 2 (Nat.add e 1))) (Nat.pow 2 w))
    (and (test w 1 k e v.re.toNat (Int.neg v.re).toNat)
      (test w 1 k e v.im.toNat (Int.neg v.im).toNat)))

/-- The tests of the equations with the numbers `i` with `lo ≤ i < lo + len`. -/
def rowsTest (P : Panel) (S : List RowD) (w n k : ℕ) (E : List ℕ) (lo len : ℕ) : Bool :=
  Nat.rec true (fun j ih => and (rowTest P w n k (E.getD (Nat.add lo j) 0)
    ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
      Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
    (kslope w (P.sol.getD (Nat.add lo j) ([], []))) (S.getD (Nat.add lo j) ⟨[], []⟩)) ih) len

/-! ### The functions -/

/-- The approximate function as a pair of polynomials. -/
noncomputable def solP (s : Stair × Stair) : P2 ℤ[X] := ⟨spoly s.1, spoly s.2⟩
/-- Its derivative. -/
noncomputable def derP (s : Stair × Stair) : P2 ℤ[X] :=
  ⟨derivative (spoly s.1), derivative (spoly s.2)⟩

/-- The value at a real number. -/
noncomputable def atR (x : ℝ) : ℤ[X] →+* ℝ := (aeval x : ℤ[X] →ₐ[ℤ] ℝ).toRingHom

theorem atR_apply (x : ℝ) (P : ℤ[X]) : atR x P = aeval x P := rfl

namespace Panel
variable (P : Panel)

/-- The approximate function with the number `i`. -/
noncomputable def fn (i : ℕ) (x : ℝ) : ℂ :=
  ((solP (P.sol.getD i ([], []))).map (atR x)).toC / 2 ^ P.p

/-- The derivative of the approximate function. -/
noncomputable def der (i : ℕ) (x : ℝ) : ℂ :=
  ((derP (P.sol.getD i ([], []))).map (atR x)).toC / 2 ^ P.p

/-- The point of the segment. -/
noncomputable def pt (x : ℝ) : ℂ :=
  ((P.α.re + P.η.re * x : ℝ) + (P.α.im + P.η.im * x : ℝ) * Complex.I) / P.m

/-- The direction of the segment. -/
noncomputable def dir : ℂ := ((P.η.re : ℂ) + P.η.im * Complex.I) / P.m

theorem hasDerivAt_fn (i : ℕ) (x : ℝ) : HasDerivAt (P.fn i) (P.der i x) x := by
  have h1 := (Polynomial.hasDerivAt_aeval (spoly (P.sol.getD i ([], [])).1) x).ofReal_comp
  have h2 := (Polynomial.hasDerivAt_aeval (spoly (P.sol.getD i ([], [])).2) x).ofReal_comp
  exact HasDerivAt.div_const (HasDerivAt.add h1 (HasDerivAt.mul_const h2 Complex.I)) _

theorem hasDerivAt_pt (x : ℝ) : HasDerivAt P.pt P.dir x := by
  have h (a b : ℝ) : HasDerivAt (fun x : ℝ => ((a + b * x : ℝ) : ℂ)) (b : ℂ) x := by
    have h1 : HasDerivAt (fun x : ℝ => a + b * x) b x := by
      have := HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id x))
      rwa [mul_one] at this
    exact HasDerivAt.ofReal_comp h1
  refine (HasDerivAt.div_const (HasDerivAt.add (h P.α.re P.η.re)
    (HasDerivAt.mul_const (h P.α.im P.η.im) Complex.I)) _).congr_deriv ?_
  rw [dir]; push_cast; rfl

end Panel

/-! ### Soundness of the residual test -/

theorem solTest_get {a n : ℕ} : ∀ {P : List (Stair × Stair)}, solTest a n P = true → ∀ i,
    width a (P.getD i ([], [])).1 = true ∧ width a (P.getD i ([], [])).2 = true ∧
      slen (P.getD i ([], [])).1 ≤ n ∧ slen (P.getD i ([], [])).2 ≤ n
  | [], _, i => by simp [width, slen]
  | s :: P, h, i => by
    have h' : (((width a s.1 && width a s.2) && (Nat.ble (slen s.1) n && Nat.ble (slen s.2) n)) &&
      solTest a n P) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact ⟨h'.1.1.1, h'.1.1.2, Nat.le_of_ble_eq_true h'.1.2.1, Nat.le_of_ble_eq_true h'.1.2.2⟩
    · simpa using solTest_get h'.2 i

/-- The sum of a row as a polynomial. -/
noncomputable def sumP (τ : P2 ℤ[X]) (m d : ℕ) (P : List (Stair × Stair)) :
    List (ℕ × List ℤ) → P2 ℤ[X]
  | [] => P2.real 0
  | e :: l => ((P2.hom τ (C (m : ℤ)) e.2 d).mul (solP (P.getD e.1 ([], [])))).add (sumP τ m d P l)

theorem getD_map_kval (w : ℕ) (P : List (Stair × Stair)) (i : ℕ) :
    (P.map (kval w)).getD i ⟨0, 0⟩ = kval w (P.getD i ([], [])) := by
  rcases lt_or_ge i P.length with h | h
  · simp [h]
  · simp [h, kval, sval]

/-- The value at an integer. -/
noncomputable def atZ (b : ℤ) : ℤ[X] →+* ℤ := evalRingHom b

theorem map_solP {w : ℕ} (hw : 0 < w) (s : Stair × Stair) :
    (solP s).map (atZ (2 ^ w)) = kval w s := by
  simp only [P2.map, solP, kval, sval_eq hw, atZ, coe_evalRingHom]

theorem ksum_eq {w : ℕ} (hw : 0 < w) (τ : P2 ℤ[X]) (m d : ℕ) (P : List (Stair × Stair)) :
    ∀ l, ksum (τ.map (atZ (2 ^ w))) m d (P.map (kval w)) l = (sumP τ m d P l).map (atZ (2 ^ w))
  | [] => by rw [sumP, pmap_real, map_zero]; rfl
  | e :: l => by
    have h : ksum (τ.map (atZ (2 ^ w))) m d (P.map (kval w)) (e :: l) =
      ((khom (τ.map (atZ (2 ^ w))) m e.2 d).mul ((P.map (kval w)).getD e.1 ⟨0, 0⟩)).add
        (ksum (τ.map (atZ (2 ^ w))) m d (P.map (kval w)) l) := rfl
    rw [h, ksum_eq hw τ m d P l, sumP, pmap_add, pmap_mul, pmap_hom, khom_eq, getD_map_kval,
      map_solP hw]
    simp [atZ]

theorem sup_solP {a n : ℕ} {P : List (Stair × Stair)} (h : solTest a n P = true) (i : ℕ) :
    Sup (solP (P.getD i ([], []))) (2 ^ a) := fun k =>
  ⟨(coeff_spoly_le (solTest_get h i).1 k).1, (coeff_spoly_le (solTest_get h i).2.1 k).1⟩

theorem sup_sumP {τ : P2 ℤ[X]} {t : ℕ} (hτ : Op τ t) (m d : ℕ) {a n : ℕ} {P : List (Stair × Stair)}
    (h : solTest a n P = true) : ∀ l, Sup (sumP τ m d P l) ((sumSize t m d l : ℕ) * 2 ^ a)
  | [] => fun k => by simp [sumP, P2.real, sumSize]
  | e :: l => by
    have h1 : ((sumSize t m d (e :: l) : ℕ) : ℤ) * 2 ^ a =
        homSize t m e.2 d * 2 ^ a + (sumSize t m d l : ℕ) * 2 ^ a := by
      have : sumSize t m d (e :: l) = homSize t m e.2 d + sumSize t m d l := rfl
      rw [this]; push_cast; ring
    rw [h1, sumP]
    exact (op_hom hτ m e.2 d _ _ (sup_solP h _)).add (sup_sumP hτ m d h l)

/-- The residual of one equation times the denominators, as a polynomial. -/
noncomputable def resP (P : Panel) (s : Stair × Stair) (r : RowD) : P2 ℤ[X] :=
  (((P2.real (C (P.m : ℤ))).mul (P2.prod (lin P.α P.η) (C (P.m : ℤ)) r.den)).mul (derP s)).add
    ((⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X]).mul
      (sumP (lin P.α P.η) P.m (deg r.den) P.sol r.ent))

theorem test_split {w q n e m : ℕ} {r : ℤ[X]} {v : ℤ} (hw : 0 < w) (hr : v = r.eval (2 ^ w))
    (hm : ∀ k, |r.coeff k| ≤ (m : ℕ)) (hs : m + 2 ^ (e + 1) ≤ 2 ^ w)
    (h : test w q n e v.toNat (Int.neg v).toNat = true) (k : ℕ) :
    |r.coeff k| ≤ 2 ^ e ∧ (k < q ∨ q + n ≤ k → r.coeff k = 0) :=
  test_sound hw (by rw [← hr]; exact Int.toNat_sub_toNat_neg v) hm hs h k

theorem size2_eq (x : P2 ℤ) : ((size2 x : ℕ) : ℤ) = |x.re| + |x.im| := by
  have : size2 x = x.re.natAbs + x.im.natAbs := rfl
  rw [this]; push_cast; rfl

theorem op_lin' (P : Panel) :
    Op (lin P.α P.η) ((Nat.add (size2 P.α) (size2 P.η) : ℕ) : ℤ) := by
  have e : ((Nat.add (size2 P.α) (size2 P.η) : ℕ) : ℤ) = linSize P.α P.η := by
    rw [Nat.add_eq, Nat.cast_add, size2_eq, size2_eq, linSize]; ring
  rw [e]; exact op_lin _ _

/-- The coefficients of the residual are small. -/
theorem rowTest_coeff {P : Panel} {w n k e i : ℕ} {r : RowD} (hs : solTest P.a n P.sol = true)
    (h : rowTest P w n k e
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) r = true) :
    (∀ j, |(resP P (P.sol.getD i ([], [])) r).re.coeff j| ≤ 2 ^ e ∧
      (j < 0 ∨ 0 + k ≤ j → (resP P (P.sol.getD i ([], [])) r).re.coeff j = 0)) ∧
    ∀ j, |(resP P (P.sol.getD i ([], [])) r).im.coeff j| ≤ 2 ^ e ∧
      (j < 0 ∨ 0 + k ≤ j → (resP P (P.sol.getD i ([], [])) r).im.coeff j = 0) := by
  set s := P.sol.getD i ([], []) with hsdef
  set t := Nat.add (size2 P.α) (size2 P.η) with ht
  simp only [rowTest, Bool.and_eq_true] at h
  obtain ⟨-, h1, h2, h3⟩ := h
  set M := P.m * prodSize t P.m r.den * (n * 2 ^ P.a) +
    size2 P.η * (sumSize t P.m (deg r.den) r.ent * 2 ^ P.a) with hM
  replace h1 : M + 2 ^ (e + 1) ≤ 2 ^ w := Nat.le_of_ble_eq_true h1
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
      have : 2 ≤ 2 ^ (e + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := e); omega
      rw [pow_zero] at h1; omega
    · exact h0
  have hτ : (lin P.α P.η).map (atZ (2 ^ w)) =
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ := by
    have e : (Int.ofNat (Nat.pow 2 w)) = (2 : ℤ) ^ w := by
      rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
    rw [e]
    simp [P2.map, lin, atZ]
  set T : P2 ℤ[X] := (P2.real X).mul (resP P s r) with hT
  have hV : T.map (atZ (2 ^ w)) = kadd (kmul (kmul ⟨Int.ofNat P.m, 0⟩
      (kprod ((lin P.α P.η).map (atZ (2 ^ w))) P.m r.den)) (kslope w s))
        (kmul (kmul ⟨Int.ofNat (Nat.pow 2 w), 0⟩ ⟨Int.neg P.η.re, Int.neg P.η.im⟩)
          (ksum ((lin P.α P.η).map (atZ (2 ^ w))) P.m (deg r.den) (P.sol.map (kval w)) r.ent)) := by
    have e1 : T = (((P2.real (C (P.m : ℤ))).mul (P2.prod (lin P.α P.η) (C (P.m : ℤ)) r.den)).mul
        ⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩).add
          (((P2.real X).mul ⟨C (-P.η.re), C (-P.η.im)⟩).mul
            (sumP (lin P.α P.η) P.m (deg r.den) P.sol r.ent)) := by
      rw [hT, resP, derP]
      simp only [P2.mul, P2.add, P2.real]; ext1 <;> ring
    rw [e1, ksum_eq hw, kprod_eq]
    simp only [kadd_eq, kmul_eq, pmap_add, pmap_mul, pmap_real, pmap_prod]
    have e2 : (⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩ : P2 ℤ[X]).map
        (atZ (2 ^ w)) = kslope w s := by
      simp only [P2.map, kslope, sslope_eq hw, atZ, coe_evalRingHom]
    rw [e2]
    have e3 : (⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X]).map (atZ (2 ^ w)) =
        ⟨Int.neg P.η.re, Int.neg P.η.im⟩ := by
      simp [P2.map, atZ]; exact ⟨rfl, rfl⟩
    rw [e3]
    have e4 : P2.real (atZ (2 ^ w) X) = ⟨Int.ofNat (Nat.pow 2 w), 0⟩ := by
      simp [atZ, P2.real]
    have e5 : atZ (2 ^ w) (C (P.m : ℤ)) = P.m := by simp [atZ]
    rw [e4, e5]; rfl
  have hsup : Sup T M := by
    obtain ⟨g1, g2, g3, g4⟩ := solTest_get hs i
    have hd : Sup (⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩ : P2 ℤ[X])
        ((n * 2 ^ P.a : ℕ) : ℤ) := fun k => by
      have hle (x : ℕ) (hx : x ≤ n) : (x : ℤ) * 2 ^ P.a ≤ ((n * 2 ^ P.a : ℕ) : ℤ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)
      exact ⟨(coeff_sslope_le g1 k).trans (hle _ g3), (coeff_sslope_le g2 k).trans (hle _ g4)⟩
    have hm : Op (P2.real (C (P.m : ℤ))) (P.m : ℤ) := by
      have := op_real (P.m : ℤ); rwa [abs_of_nonneg (Nat.cast_nonneg _)] at this
    have hη : Op ((P2.real X).mul ⟨C (-P.η.re), C (-P.η.im)⟩) (size2 P.η : ℤ) := by
      have := op_lin ⟨0, 0⟩ ⟨-P.η.re, -P.η.im⟩
      have e1 : lin ⟨0, 0⟩ ⟨-P.η.re, -P.η.im⟩ =
          (P2.real X).mul ⟨C (-P.η.re), C (-P.η.im)⟩ := by
        simp only [lin, P2.mul, P2.real]; ext1 <;> simp <;> ring
      have e2 : linSize ⟨0, 0⟩ ⟨-P.η.re, -P.η.im⟩ = (size2 P.η : ℤ) := by
        rw [size2_eq, linSize]; simp
      rwa [e1, e2] at this
    have h6 := ((hm.mul (op_prod (op_lin' P) P.m r.den)) _ _ hd).add
      (hη _ _ (sup_sumP (op_lin' P) P.m (deg r.den) hs r.ent))
    have e1 : T = (((P2.real (C (P.m : ℤ))).mul (P2.prod (lin P.α P.η) (C (P.m : ℤ)) r.den)).mul
        ⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩).add
          (((P2.real X).mul ⟨C (-P.η.re), C (-P.η.im)⟩).mul
            (sumP (lin P.α P.η) P.m (deg r.den) P.sol r.ent)) := by
      rw [hT, resP, derP]
      simp only [P2.mul, P2.add, P2.real]; ext1 <;> ring
    rw [e1]
    refine h6.mono (le_of_eq ?_)
    rw [hM]; push_cast; ring
  rw [← hτ] at h2 h3
  rw [← hV] at h2 h3
  have k1 := test_split hw (r := T.re) (m := M) rfl (fun k => (hsup k).1) h1 h2
  have k2 := test_split hw (r := T.im) (m := M) rfl (fun k => (hsup k).2) h1 h3
  have t1 : T.re = X * (resP P s r).re := by simp [hT, P2.mul, P2.real]
  have t2 : T.im = X * (resP P s r).im := by simp [hT, P2.mul, P2.real]
  rw [t1] at k1
  rw [t2] at k2
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := k1 (j + 1)
    rw [coeff_X_mul] at this
    exact ⟨this.1, fun hj => this.2 (by omega)⟩
  · have := k2 (j + 1)
    rw [coeff_X_mul] at this
    exact ⟨this.1, fun hj => this.2 (by omega)⟩

theorem toC_lin (P : Panel) (x : ℝ) (hm : P.m ≠ 0) :
    ((lin P.α P.η).map (atR x)).toC / ((P.m : ℝ) : ℂ) = P.pt x := by
  simp [P2.map, lin, P2.toC, Panel.pt, atR]

theorem entTest_get {N d : ℕ} : ∀ {l : List (ℕ × List ℤ)}, entTest N d l = true →
    ∀ e ∈ l, e.1 < N ∧ e.2.length ≤ d + 1
  | [], _, _, h => absurd h (by simp)
  | e :: l, h, e', he => by
    have h' : ((Nat.blt e.1 N && Nat.ble e.2.length (d + 1)) && entTest N d l) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · exact entTest_get h'.2 e' he

theorem toC_sumP {P : Panel} (hm : P.m ≠ 0) (x : ℝ) (d : ℕ) : ∀ l : List (ℕ × List ℤ),
    (∀ e ∈ l, e.2.length ≤ d + 1) → ((sumP (lin P.α P.η) P.m d P.sol l).map (atR x)).toC =
      (P.m : ℂ) ^ d * 2 ^ P.p * (l.map fun e => cev e.2 (P.pt x) * P.fn e.1 x).sum
  | [], _ => by simp [sumP, pmap_real, toC_real]
  | e :: l, h => by
    have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm
    have e1 : atR x (C (P.m : ℤ)) = (P.m : ℝ) := by simp [atR]
    rw [sumP, pmap_add, pmap_mul, toC_add, toC_mul, pmap_hom, e1,
      toC_hom hm' _ _ (h e (by simp)), toC_lin P x hm,
      toC_sumP hm x d l fun e' he => h e' (by simp [he]), List.map_cons, List.sum_cons, Panel.fn]
    have h2 : (2 : ℂ) ^ P.p ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    field_simp

/-- **The residual of one equation.** -/
theorem residual_le {P : Panel} {w n k e i : ℕ} {r : RowD} (hs : solTest P.a n P.sol = true)
    (hm : P.m ≠ 0) (h : rowTest P w n k e
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) r = true) {x : ℝ} (hx : |x| ≤ 1)
    (h0 : pev r.den (P.pt x) ≠ 0) :
    ‖P.der i x - P.dir * r.rhs (fun j => P.fn j x) (P.pt x)‖ *
      (P.m * (P.m ^ deg r.den * ‖pev r.den (P.pt x)‖) * 2 ^ P.p) ≤ 2 * (k * 2 ^ e) := by
  obtain ⟨h1, h2⟩ := rowTest_coeff hs h
  have hent : ∀ e ∈ r.ent, e.2.length ≤ deg r.den + 1 := by
    simp only [rowTest, Bool.and_eq_true] at h
    exact fun e he => (entTest_get h.1 e he).2
  have g1 := aeval_le h1 hx
  have g2 := aeval_le h2 hx
  rw [pow_zero, mul_one] at g1 g2
  have g3 := (norm_toC ((resP P (P.sol.getD i ([], [])) r).map (atR x))).trans (add_le_add g1 g2)
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hmC : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2p : (2 : ℂ) ^ P.p ≠ 0 := pow_ne_zero _ two_ne_zero
  have e1 : atR x (C (P.m : ℤ)) = (P.m : ℝ) := by simp [atR]
  have e2 : (((⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X])).map (atR x)).toC = -(P.dir * P.m) := by
    rw [Panel.dir, div_mul_cancel₀ _ hmC]
    simp [P2.map, P2.toC, atR]; ring
  have e3 : ((derP (P.sol.getD i ([], []))).map (atR x)).toC = P.der i x * 2 ^ P.p := by
    rw [Panel.der, div_mul_cancel₀ _ h2p]
  have e4 : (r.ent.map fun e => cev e.2 (P.pt x) * P.fn e.1 x).sum =
      pev r.den (P.pt x) * r.rhs (fun j => P.fn j x) (P.pt x) := by
    rw [RowD.rhs, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    field_simp
  have key : ((resP P (P.sol.getD i ([], [])) r).map (atR x)).toC =
      (P.der i x - P.dir * r.rhs (fun j => P.fn j x) (P.pt x)) *
        (P.m * (P.m ^ deg r.den * pev r.den (P.pt x)) * 2 ^ P.p) := by
    rw [resP, pmap_add, pmap_mul, pmap_mul, pmap_mul, toC_add, toC_mul, toC_mul, toC_mul, pmap_real,
      pmap_prod, e1, toC_real, toC_prod hm', toC_lin P x hm, e2, e3, toC_sumP hm x _ _ hent, e4]
    push_cast
    ring
  rw [key, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat] at g3
  linarith

/-! ### The growth over a piece of a panel -/

/-- The coefficients of `hom` in the variable `x`. -/
def coefs (α η : P2 ℤ) (m : ℕ) (l : List ℤ) (d : ℕ) : List (P2 ℤ) :=
  List.rec (fun _ => []) (fun c _ ih d =>
    List.rec (fun u : P2 ℤ => [u]) (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b))
      (ih (Nat.sub d 1)) ⟨Int.mul c (Int.ofNat (Nat.pow m d)), 0⟩) l d

/-- The value of a polynomial with coefficients in the Gaussian integers. -/
noncomputable def gev (x : ℝ) (L : List (P2 ℤ)) : ℂ :=
  L.foldr (fun c v => (c.map (Int.castRingHom ℝ)).toC + x * v) 0

theorem gev_shift (x : ℝ) (α η : P2 ℤ) : ∀ (L : List (P2 ℤ)) (u : P2 ℤ),
    gev x (List.rec (fun u : P2 ℤ => [u])
      (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L u) =
      (u.map (Int.castRingHom ℝ)).toC + ((α.map (Int.castRingHom ℝ)).toC +
        (η.map (Int.castRingHom ℝ)).toC * x) * gev x L
  | [], u => by simp [gev]
  | b :: L, u => by
    have h := gev_shift x α η L (kmul η b)
    change (((kadd u (kmul α b)).map (Int.castRingHom ℝ)).toC + x * gev x (List.rec
      (fun u : P2 ℤ => [u]) (fun b _ ih u => kadd u (kmul α b) :: ih (kmul η b)) L (kmul η b))) =
        _ + _ * ((b.map (Int.castRingHom ℝ)).toC + x * gev x L)
    rw [h, kadd_eq, kmul_eq, kmul_eq, pmap_add, pmap_mul, pmap_mul, toC_add, toC_mul, toC_mul]
    ring

/-- The point `(α + η x) / m`. -/
noncomputable def point (α η : P2 ℤ) (m : ℕ) (x : ℝ) : ℂ :=
  ((α.map (Int.castRingHom ℝ)).toC + (η.map (Int.castRingHom ℝ)).toC * x) / m

theorem gev_coefs {m : ℕ} (hm : m ≠ 0) (x : ℝ) (α η : P2 ℤ) : ∀ (l : List ℤ) (d : ℕ),
    l.length ≤ d + 1 → gev x (coefs α η m l d) = (m : ℂ) ^ d * cev l (point α η m x)
  | [], d, _ => by simp [coefs, gev, cev]
  | c :: l, d, h => by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have h1 := gev_shift x α η (coefs α η m l (d - 1)) ⟨c * ((m ^ d : ℕ) : ℤ), 0⟩
    refine Eq.trans h1 ?_
    rw [cev_cons]
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [coefs, gev, cev, P2.map, P2.toC]
    · rw [Nat.add_sub_cancel, gev_coefs hm x α η l d (by simpa using h), point]
      simp only [P2.map, P2.toC, eq_intCast]
      push_cast
      field_simp
      ring

/-- Twice an upper bound of the absolute value. -/
def upper (x : P2 ℤ) : ℕ := Nat.add (Nat.add x.re.natAbs x.im.natAbs)
  (cond (Nat.ble x.re.natAbs x.im.natAbs) x.im.natAbs x.re.natAbs)

/-- Ten times a lower bound of the absolute value. -/
def lower (x : P2 ℤ) : ℕ :=
  let a := x.re.natAbs
  let b := x.im.natAbs
  let c := Nat.mul 7 (Nat.add a b)
  let d := Nat.mul 10 (cond (Nat.ble a b) b a)
  cond (Nat.ble c d) d c

theorem toC_sq (a b : ℝ) : ‖(⟨a, b⟩ : P2 ℝ).toC‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, P2.toC, Complex.normSq_add_mul_I]

theorem upper_le (x : P2 ℤ) : 2 * ‖(x.map (Int.castRingHom ℝ)).toC‖ ≤ upper x := by
  have h1 := toC_sq (x.re : ℝ) (x.im : ℝ)
  have ha : (x.re.natAbs : ℝ) = |(x.re : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb : (x.im.natAbs : ℝ) = |(x.im : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have a0 := abs_nonneg (x.re : ℝ)
  have b0 := abs_nonneg (x.im : ℝ)
  have h2 : (upper x : ℝ) = |(x.re : ℝ)| + |(x.im : ℝ)| + max |(x.re : ℝ)| |(x.im : ℝ)| := by
    have : upper x = x.re.natAbs + x.im.natAbs +
      cond (Nat.ble x.re.natAbs x.im.natAbs) x.im.natAbs x.re.natAbs := rfl
    rw [this]; push_cast [ha, hb]
    congr 1
    rcases le_total x.re.natAbs x.im.natAbs with h | h
    · rw [Nat.ble_eq_true_of_le h, cond_true, hb, max_eq_right]
      rw [← ha, ← hb]; exact_mod_cast h
    · rcases h.eq_or_lt with h' | h'
      · rw [h', Nat.ble_eq_true_of_le le_rfl, cond_true, ← ha, ← hb, h', max_self]
      · rw [show Nat.ble x.re.natAbs x.im.natAbs = false from by
          rw [Bool.eq_false_iff]; intro h3; exact absurd (Nat.le_of_ble_eq_true h3) (by omega),
          cond_false, ha, max_eq_left]
        rw [← ha, ← hb]; exact_mod_cast h
  rw [h2]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  change (2 * ‖(⟨(x.re : ℝ), (x.im : ℝ)⟩ : P2 ℝ).toC‖) ^ 2 ≤ _
  rw [mul_pow, h1, ← sq_abs (x.re : ℝ), ← sq_abs (x.im : ℝ)]
  rcases le_total |(x.re : ℝ)| |(x.im : ℝ)| with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem le_lower (x : P2 ℤ) : (lower x : ℝ) ≤ 10 * ‖(x.map (Int.castRingHom ℝ)).toC‖ := by
  have h1 := toC_sq (x.re : ℝ) (x.im : ℝ)
  have ha : (x.re.natAbs : ℝ) = |(x.re : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb : (x.im.natAbs : ℝ) = |(x.im : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have key : ∀ c : ℝ, 0 ≤ c → c ^ 2 ≤ 10 ^ 2 * (|(x.re : ℝ)| ^ 2 + |(x.im : ℝ)| ^ 2) →
      c ≤ 10 * ‖(x.map (Int.castRingHom ℝ)).toC‖ := fun c hc h => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    change _ ≤ (10 * ‖(⟨(x.re : ℝ), (x.im : ℝ)⟩ : P2 ℝ).toC‖) ^ 2
    rwa [mul_pow 10, h1, ← sq_abs (x.re : ℝ), ← sq_abs (x.im : ℝ)]
  have a0 := abs_nonneg (x.re : ℝ)
  have b0 := abs_nonneg (x.im : ℝ)
  have k1 := key (7 * (|(x.re : ℝ)| + |(x.im : ℝ)|)) (by positivity) (by
    nlinarith [sq_nonneg (|(x.re : ℝ)| - |(x.im : ℝ)|), sq_nonneg |(x.re : ℝ)|,
      sq_nonneg |(x.im : ℝ)|])
  have k2 := key (10 * |(x.re : ℝ)|) (by positivity) (by nlinarith [sq_nonneg |(x.im : ℝ)|])
  have k3 := key (10 * |(x.im : ℝ)|) (by positivity) (by nlinarith [sq_nonneg |(x.re : ℝ)|])
  rw [← ha, ← hb] at k1
  rw [← ha] at k2
  rw [← hb] at k3
  have : lower x = 7 * (x.re.natAbs + x.im.natAbs) ∨ lower x = 10 * x.re.natAbs ∨
      lower x = 10 * x.im.natAbs := by
    unfold lower
    simp only [Nat.mul_eq, Nat.add_eq]
    cases Nat.ble x.re.natAbs x.im.natAbs <;> simp only [cond_true, cond_false] <;>
      cases Nat.ble (7 * (x.re.natAbs + x.im.natAbs)) _ <;> simp
  rcases this with h | h | h <;> rw [h] <;> push_cast <;> assumption

/-- The sum of the upper bounds of the coefficients. -/
def upSum (L : List (P2 ℤ)) : ℕ := List.rec 0 (fun c _ ih => Nat.add (upper c) ih) L

theorem gev_le {x : ℝ} (hx : |x| ≤ 1) : ∀ L : List (P2 ℤ), 2 * ‖gev x L‖ ≤ upSum L
  | [] => by simp [gev, upSum]
  | c :: L => by
    have h : (upSum (c :: L) : ℝ) = upper c + upSum L := by
      have : upSum (c :: L) = upper c + upSum L := rfl
      rw [this]; push_cast; rfl
    have h1 := gev_le hx L
    have h2 := norm_add_le (c.map (Int.castRingHom ℝ)).toC (x * gev x L)
    have h3 : ‖(x : ℂ) * gev x L‖ ≤ ‖gev x L‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    have h4 := upper_le c
    rw [h]
    change 2 * ‖(c.map (Int.castRingHom ℝ)).toC + x * gev x L‖ ≤ _
    linarith

/-- Ten times a lower bound of the values of a polynomial. -/
def lowSum (L : List (P2 ℤ)) : ℕ :=
  List.rec 0 (fun c L _ => Nat.sub (lower c) (Nat.mul 5 (upSum L))) L

theorem le_gev {x : ℝ} (hx : |x| ≤ 1) : ∀ L : List (P2 ℤ), (lowSum L : ℝ) ≤ 10 * ‖gev x L‖
  | [] => by simp [gev, lowSum]
  | c :: L => by
    have h : lowSum (c :: L) = lower c - 5 * upSum L := rfl
    have h1 := gev_le hx L
    have h3 : ‖(x : ℂ) * gev x L‖ ≤ ‖gev x L‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    have h4 := le_lower c
    have h2 : ‖(c.map (Int.castRingHom ℝ)).toC‖ ≤ ‖gev x (c :: L)‖ + ‖(x : ℂ) * gev x L‖ := by
      have e : (c.map (Int.castRingHom ℝ)).toC = gev x (c :: L) - x * gev x L := by
        change _ = ((c.map (Int.castRingHom ℝ)).toC + x * gev x L) - x * gev x L
        ring
      rw [e]; exact norm_sub_le _ _
    rw [h]
    rcases le_total (5 * upSum L) (lower c) with h5 | h5
    · rw [Nat.cast_sub h5]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h5, Nat.cast_zero]; positivity

/-- Lower bounds of the factors of a denominator, multiplied. -/
def lowProd (α η : P2 ℤ) (m : ℕ) (F : List (List ℤ)) : ℕ := List.rec 1 (fun f _ ih =>
  Nat.mul (lowSum (coefs α η m f (Nat.sub f.length 1))) ih) F

theorem le_pev {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1) (α η : P2 ℤ) :
    ∀ F : List (List ℤ), (lowProd α η m F : ℝ) ≤
      10 ^ F.length * (m ^ deg F * ‖pev F (point α η m x)‖)
  | [] => by simp [lowProd, deg, pev]
  | f :: F => by
    have h : (lowProd α η m (f :: F) : ℝ) =
        lowSum (coefs α η m f (f.length - 1)) * lowProd α η m F := by
      have : lowProd α η m (f :: F) =
        lowSum (coefs α η m f (f.length - 1)) * lowProd α η m F := rfl
      rw [this]; push_cast; rfl
    have h1 := le_gev hx (coefs α η m f (f.length - 1))
    rw [gev_coefs hm x α η f _ (by omega), norm_mul, norm_pow, Complex.norm_natCast] at h1
    rw [h, List.length_cons, deg_cons, pev_cons, norm_mul]
    refine (mul_le_mul h1 (le_pev hm hx α η F) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ, pow_add]; ring

/-- Twice the weighted sum of the entries of a row. -/
def rowSum (α η : P2 ℤ) (m d : ℕ) (w : List ℕ) (l : List (ℕ × List ℤ)) : ℕ := List.rec 0
  (fun e _ ih => Nat.add (Nat.mul (upSum (coefs α η m e.2 d)) (w.getD e.1 0)) ih) l

theorem le_rowSum {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1) (α η : P2 ℤ) (d : ℕ) (w : List ℕ)
    {Z : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) : ∀ l : List (ℕ × List ℤ), (∀ e ∈ l, e.2.length ≤ d + 1) →
      (∀ e ∈ l, ‖Z e.1‖ ≤ (w.getD e.1 0 : ℝ) * M) →
      2 * ‖(l.map fun e => (m : ℂ) ^ d * cev e.2 (point α η m x) * Z e.1).sum‖ ≤
        rowSum α η m d w l * M
  | [], _, _ => by simp [rowSum]
  | e :: l, h, hZ => by
    have h0 : (rowSum α η m d w (e :: l) : ℝ) =
        upSum (coefs α η m e.2 d) * w.getD e.1 0 + rowSum α η m d w l := by
      have : rowSum α η m d w (e :: l) =
        upSum (coefs α η m e.2 d) * w.getD e.1 0 + rowSum α η m d w l := rfl
      rw [this]; push_cast; rfl
    have h1 := le_rowSum hm hx α η d w hM l (fun e' he => h e' (by simp [he]))
      fun e' he => hZ e' (by simp [he])
    have h2 := gev_le hx (coefs α η m e.2 d)
    rw [gev_coefs hm x α η _ _ (h e (by simp))] at h2
    have h3 := mul_le_mul h2 (hZ e (by simp)) (norm_nonneg _) (Nat.cast_nonneg _)
    rw [List.map_cons, List.sum_cons, h0]
    have h4 := norm_add_le ((m : ℂ) ^ d * cev e.2 (point α η m x) * Z e.1)
      (l.map fun e => (m : ℂ) ^ d * cev e.2 (point α η m x) * Z e.1).sum
    rw [norm_mul _ (Z e.1)] at h4
    linarith

/-- The centre of the piece with the number `t` of `s` pieces, for the unit `1 / (s m)`. -/
def piece (P : Panel) (s t : ℕ) : P2 ℤ :=
  ⟨Int.add (Int.mul s P.α.re) (Int.mul (Int.subNatNat (Nat.add (Nat.mul 2 t) 1) s) P.η.re),
    Int.add (Int.mul s P.α.im) (Int.mul (Int.subNatNat (Nat.add (Nat.mul 2 t) 1) s) P.η.im)⟩

/-- **The test of one row on one piece**: the growth is at most `g / Y`, and the residual is at most
`dn / dd` times the weight. -/
def rateRow (P : Panel) (s Y k dn dd : ℕ) (β : P2 ℤ) (g : ℕ) (r : RowD) (u e : ℕ) : Bool :=
  let δ := lowProd β P.η (Nat.mul s P.m) r.den
  let A := Nat.pow 10 r.den.length
  and (and (Nat.ble 1 δ) (Nat.ble 1 u)) (and
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul (upper P.η)
      (rowSum β P.η (Nat.mul s P.m) (deg r.den) P.wt r.ent)) A) Y)
        (Nat.mul (Nat.mul 4 g) (Nat.mul u (Nat.mul (Nat.mul s P.m) δ))))
    (Nat.ble (Nat.mul (Nat.mul 2 (Nat.mul k (Nat.pow 2 e)))
      (Nat.mul (Nat.mul A (Nat.pow s (deg r.den))) dd))
        (Nat.mul (Nat.mul dn u) (Nat.mul (Nat.mul P.m δ) (Nat.pow 2 P.p)))))

/-- All rows on one piece. -/
def rateRows (P : Panel) (s Y k dn dd : ℕ) (β : P2 ℤ) (g : ℕ) (S : List RowD) (E : List ℕ) : Bool :=
  Nat.rec true (fun i ih => and (rateRow P s Y k dn dd β g (S.getD i ⟨[], []⟩) (P.wt.getD i 0)
    (E.getD i 0)) ih) P.sol.length

/-- **The test of the growth**, with the bounds `G` for the pieces. -/
def rateTest (P : Panel) (S : List RowD) (s Y k dn dd : ℕ) (E G : List ℕ) : Bool :=
  Nat.rec true (fun t ih => and (rateRows P s Y k dn dd (piece P s t) (G.getD t 0) S E) ih) s

theorem rhs_sub (r : RowD) (V W : ℕ → ℂ) (T : ℂ) :
    r.rhs (fun j => V j - W j) T = r.rhs V T - r.rhs W T := by
  obtain ⟨F, l⟩ := r
  simp only [RowD.rhs]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

theorem all_get {f : ℕ → Bool} : ∀ {n : ℕ},
    (Nat.rec true (fun i ih => and (f i) ih) n : Bool) = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h, i, hi => by
    have h' : (f n && (Nat.rec true (fun i ih => and (f i) ih) n : Bool)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact all_get h'.2 i h1
    · exact h'.1

/-- **The test of one row at one point**: the denominator is bounded from below, and the right side
of the equation grows at most like the weights. -/
theorem rate_point {P : Panel} {N s t Y g u : ℕ} {r : RowD} (hm : 0 < P.m) (hs0 : 0 < s)
    (hY : 0 < Y)
    {y : ℝ} (hy : |y| ≤ 1) (hent : ∀ e ∈ r.ent, e.1 < N ∧ e.2.length ≤ deg r.den + 1)
    (h4 : Nat.ble 1 (lowProd (piece P s t) P.η (Nat.mul s P.m) r.den) = true)
    (h6 : Nat.ble (Nat.mul (Nat.mul (Nat.mul (upper P.η)
      (rowSum (piece P s t) P.η (Nat.mul s P.m) (deg r.den) P.wt r.ent))
        (Nat.pow 10 r.den.length)) Y)
        (Nat.mul (Nat.mul 4 g) (Nat.mul u (Nat.mul (Nat.mul s P.m)
          (lowProd (piece P s t) P.η (Nat.mul s P.m) r.den)))) = true) {T : ℂ}
    (hT : T = point (piece P s t) P.η (Nat.mul s P.m) y) :
    pev r.den T ≠ 0 ∧ (lowProd (piece P s t) P.η (Nat.mul s P.m) r.den : ℝ) ≤
        10 ^ r.den.length * ((s : ℝ) ^ deg r.den * (P.m : ℝ) ^ deg r.den * ‖pev r.den T‖) ∧
      ∀ V : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ j < N, ‖V j‖ ≤ (P.wt.getD j 0 : ℝ) * M) →
        ‖P.dir * r.rhs V T‖ ≤ (u : ℝ) * (s * g / Y * M) := by
  have hmR : (0 : ℝ) < P.m := by exact_mod_cast hm
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hsm : Nat.mul s P.m ≠ 0 := Nat.mul_ne_zero hs0.ne' hm.ne'
  set δ := lowProd (piece P s t) P.η (Nat.mul s P.m) r.den with hδ
  have h4' : (0 : ℝ) < δ := by exact_mod_cast Nat.le_of_ble_eq_true h4
  have h8 := le_pev hsm hy (piece P s t) P.η r.den
  rw [← hT, ← hδ] at h8
  set Q := ‖pev r.den T‖ with hQ
  set d := deg r.den with hd
  have hsmR : ((Nat.mul s P.m : ℕ) : ℝ) = s * P.m := by rw [Nat.mul_eq]; push_cast; rfl
  have hQ0 : 0 < Q := by
    rcases (norm_nonneg (pev r.den T)).eq_or_lt with h | h
    · rw [hQ, ← h, mul_zero, mul_zero] at h8; linarith
    · exact h
  have hne : pev r.den T ≠ 0 := norm_pos_iff.1 hQ0
  rw [hsmR, mul_pow] at h8
  refine ⟨hne, h8, fun V M hM hV => ?_⟩
  · have h9 := le_rowSum hsm hy (piece P s t) P.η d P.wt hM r.ent (fun e he => (hent e he).2)
      fun e he => hV _ (hent e he).1
    rw [← hT] at h9
    set W := rowSum (piece P s t) P.η (Nat.mul s P.m) d P.wt r.ent with hW
    have e1 : (r.ent.map fun e => ((Nat.mul s P.m : ℕ) : ℂ) ^ d * cev e.2 T * V e.1).sum =
        ((Nat.mul s P.m : ℕ) : ℂ) ^ d * pev r.den T * r.rhs V T := by
      rw [RowD.rhs, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      field_simp
    rw [e1, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, hsmR, mul_pow, ← hQ] at h9
    have h10 := upper_le P.η
    have h11 : ‖P.dir‖ = ‖(P.η.map (Int.castRingHom ℝ)).toC‖ / P.m := by
      rw [Panel.dir, norm_div, Complex.norm_natCast]
      simp [P2.map, P2.toC]
    have h6' : (upper P.η : ℝ) * W * 10 ^ r.den.length * Y ≤
        4 * g * (u * (s * P.m * δ)) := by
      have := Nat.le_of_ble_eq_true h6
      simp only [Nat.mul_eq, Nat.pow_eq] at this
      exact_mod_cast this
    set R := ‖r.rhs V T‖ with hR
    set H := ‖(P.η.map (Int.castRingHom ℝ)).toC‖ with hH
    set q : ℝ := (s : ℝ) ^ d * (P.m : ℝ) ^ d * Q with hq
    have hq0 : 0 < q := by positivity
    have hA : (0 : ℝ) < 10 ^ r.den.length := by positivity
    rw [norm_mul, h11]
    -- `4 H q R ≤ upper η * W * M`
    have h12 : (2 * H) * (2 * (q * R)) ≤ upper P.η * (W * M) :=
      mul_le_mul h10 h9 (by positivity) (Nat.cast_nonneg _)
    have h13 : (upper P.η : ℝ) * W * 10 ^ r.den.length * Y ≤
        4 * g * (u * (s * P.m * (10 ^ r.den.length * q))) := by
      refine h6'.trans ?_
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      gcongr
    have h14 : (upper P.η : ℝ) * W * Y ≤ 4 * g * (u * (s * P.m * q)) := by
      refine le_of_mul_le_mul_right ?_ hA
      linarith
    have h15 : H * R * Y ≤ g * (u * (s * P.m)) * M := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * q)
      have h16 := mul_le_mul_of_nonneg_right h12 hYR.le
      have h17 := mul_le_mul_of_nonneg_right h14 hM
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    have h18 : u * (s * g / Y * M) * P.m = g * (u * (s * P.m)) * M / Y := by ring
    rw [h18, le_div_iff₀ hYR]
    exact h15

/-- **The step over one piece of a panel.** -/
theorem piece_step {P : Panel} {S : List RowD} {w n k s Y dn dd t : ℕ} {E G : List ℕ}
    (hs : solTest P.a n P.sol = true) (hm : 0 < P.m) (hs0 : 0 < s) (hY : 0 < Y) (hdd : 0 < dd)
    (h1 : ∀ i < P.sol.length, rowTest P w n k (E.getD i 0)
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true)
    (h2 : rateRows P s Y k dn dd (piece P s t) (G.getD t 0) S E = true) (ht : t < s)
    {Z : ℕ → ℂ → ℂ} (hZ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 
      (∀ i < P.sol.length, pev (S.getD i ⟨[], []⟩).den (P.pt x) ≠ 0) → ∀ i < P.sol.length,
        HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x)) (P.pt x))
    {e : ℝ} (he : 0 ≤ e) (h0 : ∀ i < P.sol.length, ‖Z i (P.pt (-1 + 2 * t / s)) -
      P.fn i (-1 + 2 * t / s)‖ ≤ (P.wt.getD i 0 : ℝ) * e) :
    ∀ i < P.sol.length,
      ‖Z i (P.pt (-1 + 2 * (t + 1 : ℕ) / s)) - P.fn i (-1 + 2 * (t + 1 : ℕ) / s)‖ ≤
      (P.wt.getD i 0 : ℝ) * (Real.exp (2 * G.getD t 0 / Y) * (e + dn / dd * (2 / s))) := by
  have hmR : (0 : ℝ) < P.m := by exact_mod_cast hm
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hdR : (0 : ℝ) < dd := by exact_mod_cast hdd
  have htR : (t : ℝ) + 1 ≤ s := by exact_mod_cast ht
  have hsm : Nat.mul s P.m ≠ 0 := Nat.mul_ne_zero hs0.ne' hm.ne'
  set N := P.sol.length
  set a : ℝ := -1 + 2 * t / s with ha
  set b : ℝ := -1 + 2 * (t + 1 : ℕ) / s with hb
  have hab : b - a = 2 / s := by rw [ha, hb]; push_cast; field_simp; ring
  have h2s : 0 < 2 / (s : ℝ) := by positivity
  have ha1 : -1 ≤ a := by rw [ha]; have : 0 ≤ 2 * (t : ℝ) / s := by positivity
                          linarith
  have hb1 : b ≤ 1 := by
    rw [hb]; push_cast
    have : 2 * ((t : ℝ) + 1) / s ≤ 2 := by rw [div_le_iff₀ hsR]; linarith
    linarith
  -- the variable of the piece
  have hpt : ∀ x : ℝ, P.pt x = point (piece P s t) P.η (Nat.mul s P.m) (s * (x - a) - 1) := by
    intro x
    have hmC : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have e1 : (piece P s t).re = s * P.α.re + (2 * t + 1 - s) * P.η.re := by
      change (s : ℤ) * P.α.re + Int.subNatNat (2 * t + 1) s * P.η.re = _
      rw [Int.subNatNat_eq_coe]; push_cast; rfl
    have e2 : (piece P s t).im = s * P.α.im + (2 * t + 1 - s) * P.η.im := by
      change (s : ℤ) * P.α.im + Int.subNatNat (2 * t + 1) s * P.η.im = _
      rw [Int.subNatNat_eq_coe]; push_cast; rfl
    rw [Panel.pt, point]
    simp only [P2.map, P2.toC, eq_intCast, e1, e2, ha, Nat.mul_eq]
    push_cast
    field_simp
    ring
  have hrow := fun i (hi : i < N) => all_get (f := fun i => rateRow P s Y k dn dd (piece P s t)
    (G.getD t 0) (S.getD i ⟨[], []⟩) (P.wt.getD i 0) (E.getD i 0)) h2 i hi
  set g : ℝ := (G.getD t 0 : ℝ) with hg
  -- the bounds from the tests at one point
  have hpoint : ∀ x ∈ Set.Icc a b, ∀ i < N, 0 < P.wt.getD i 0 ∧
      pev (S.getD i ⟨[], []⟩).den (P.pt x) ≠ 0 ∧
      (∀ V : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ j < N, ‖V j‖ ≤ (P.wt.getD j 0 : ℝ) * M) →
        ‖P.dir * (S.getD i ⟨[], []⟩).rhs V (P.pt x)‖ ≤ (P.wt.getD i 0 : ℝ) * (s * g / Y * M)) ∧
      ‖P.der i x - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => P.fn j x) (P.pt x)‖ ≤
        (P.wt.getD i 0 : ℝ) * (dn / dd) := by
    intro x hx i hi
    set r := S.getD i ⟨[], []⟩ with hr
    have hx' : |(s : ℝ) * (x - a) - 1| ≤ 1 := by
      have h3 : x - a ≤ 2 / s := by linarith [hx.2]
      have h4 : (s : ℝ) * (x - a) ≤ 2 := by
        calc (s : ℝ) * (x - a) ≤ s * (2 / s) := mul_le_mul_of_nonneg_left h3 hsR.le
          _ = 2 := by field_simp
      have h5 : 0 ≤ (s : ℝ) * (x - a) := mul_nonneg hsR.le (by linarith [hx.1])
      rw [abs_le]; constructor <;> linarith
    have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h3 := hrow i hi
    simp only [rateRow, Bool.and_eq_true] at h3
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h3
    have hent : ∀ e ∈ r.ent, e.1 < N ∧ e.2.length ≤ deg r.den + 1 := by
      have := h1 i hi
      simp only [rowTest, Bool.and_eq_true] at this
      exact entTest_get this.1
    obtain ⟨hne, h8, hgr⟩ := rate_point hm hs0 hY hx' hent h4 h6 (hpt x)
    set δ := lowProd (piece P s t) P.η (Nat.mul s P.m) r.den with hδ
    set Q := ‖pev r.den (P.pt x)‖ with hQ
    set d := deg r.den with hd
    have h4' : (0 : ℝ) < δ := by exact_mod_cast Nat.le_of_ble_eq_true h4
    have h5' : 0 < P.wt.getD i 0 := Nat.le_of_ble_eq_true h5
    have hQ0 : 0 < Q := norm_pos_iff.2 hne
    refine ⟨h5', hne, hgr, ?_⟩
    · have h9 := residual_le hs hm.ne' (h1 i hi) hx1 hne
      rw [← hr, ← hd, ← hQ] at h9
      set R := ‖P.der i x - P.dir * r.rhs (fun j => P.fn j x) (P.pt x)‖ with hR
      have h7' : 2 * ((k : ℝ) * 2 ^ E.getD i 0) * (10 ^ r.den.length * s ^ d * dd) ≤
          dn * P.wt.getD i 0 * (P.m * δ * 2 ^ P.p) := by
        have := Nat.le_of_ble_eq_true h7
        simp only [Nat.mul_eq, Nat.pow_eq] at this
        exact_mod_cast this
      set u : ℝ := (P.wt.getD i 0 : ℝ)
      set B := 2 * ((k : ℝ) * 2 ^ E.getD i 0)
      have hA : (0 : ℝ) < 10 ^ r.den.length * s ^ d := by positivity
      have h2p : (0 : ℝ) < 2 ^ P.p := by positivity
      have h10 : R * (P.m * (P.m ^ d * Q) * 2 ^ P.p) * (10 ^ r.den.length * s ^ d * dd) ≤
          dn * u * (P.m * δ * 2 ^ P.p) :=
        (mul_le_mul_of_nonneg_right h9 (by positivity)).trans h7'
      have h11 : dn * u * (P.m * δ * 2 ^ P.p) ≤
          dn * u * (P.m * (10 ^ r.den.length * (s ^ d * P.m ^ d * Q)) * 2 ^ P.p) := by
        have : (0 : ℝ) ≤ dn * u := by positivity
        gcongr
      rw [← mul_div_assoc, le_div_iff₀ hdR]
      refine le_of_mul_le_mul_right ?_
        (by positivity : 0 < P.m * (10 ^ r.den.length * (s ^ d * P.m ^ d * Q)) * (2 : ℝ) ^ P.p)
      linarith
  have key := growth (n := N) (D := fun x i => Z i (P.pt x) - P.fn i x)
    (D' := fun x i => (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x) * P.dir - P.der i x)
    (w := fun i => (P.wt.getD i 0 : ℝ)) (a := a) (b := b) (κ := s * g / Y) (δ := dn / dd) (e := e)
    (by linarith) (fun i => by
      exact_mod_cast (hpoint a ⟨le_rfl, by linarith⟩ i i.2).1) (by positivity) (by positivity) he
    (fun x hx => hasDerivAt_pi.2 fun i =>
      ((hZ x ⟨ha1.trans hx.1, hx.2.trans hb1⟩ (fun i hi => (hpoint x hx i hi).2.1) i
        i.2).comp_of_eq x
        (P.hasDerivAt_pt x) rfl).sub (P.hasDerivAt_fn i x))
    (fun x hx M hM hD i => by
      obtain ⟨-, -, h3, h4⟩ := hpoint x hx i i.2
      have h5 := h3 (fun j => Z j (P.pt x) - P.fn j x) M hM fun j hj => hD ⟨j, hj⟩
      have e1 : (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x) - P.fn j x) (P.pt x) =
          (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x) -
            (S.getD i ⟨[], []⟩).rhs (fun j => P.fn j x) (P.pt x) := by
        exact rhs_sub _ _ _ _
      rw [e1] at h5
      have e2 : (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x) * P.dir - P.der i x =
          P.dir * ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x) -
            (S.getD i ⟨[], []⟩).rhs (fun j => P.fn j x) (P.pt x)) -
          (P.der i x - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => P.fn j x) (P.pt x)) := by ring
      rw [e2, mul_add]
      exact (norm_sub_le _ _).trans (add_le_add h5 h4))
    (fun i => h0 i i.2)
  intro i hi
  have := key ⟨i, hi⟩
  rw [hab] at this
  have e3 : (s : ℝ) * g / Y * (2 / s) = 2 * g / Y := by field_simp
  rw [e3] at this
  exact this

/-- The error `E'` at the end from the error `E` at the start, both in units of `2 ^ (-p)`. -/
def stepTest (p s Y dn dd E E' c : ℕ) (G : List ℕ) : Bool :=
  and (Nat.ble (Nat.mul 2 G.sum) (Nat.mul c Y))
    (Nat.ble (Nat.mul (Nat.pow 2719 c)
        (Nat.add (Nat.mul E dd) (Nat.mul (Nat.mul 2 dn) (Nat.pow 2 p))))
      (Nat.mul (Nat.pow 1000 c) (Nat.mul E' dd)))

/-- **The step over a panel.** `Z` solves the system at the points of the segment where the
denominators are not zero; that they are not zero follows from the tests. -/
theorem panel {P : Panel} {S : List RowD} {w n k s Y dn dd : ℕ} {E G : List ℕ}
    (h0 : and (and (Nat.ble 1 P.m) (Nat.ble 1 s)) (and (Nat.ble 1 Y) (and (Nat.ble 1 dd)
      (Nat.beq G.length s))) = true) (hs : solTest P.a n P.sol = true)
    (h1 : ∀ i < P.sol.length, rowTest P w n k (E.getD i 0)
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true)
    (h2 : rateTest P S s Y k dn dd E G = true) {Z : ℕ → ℂ → ℂ}
    (hZ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 
      (∀ i < P.sol.length, pev (S.getD i ⟨[], []⟩).den (P.pt x) ≠ 0) → ∀ i < P.sol.length,
      HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x)) (P.pt x))
    {e : ℝ} (he : 0 ≤ e)
    (h3 : ∀ i < P.sol.length, ‖Z i (P.pt (-1)) - P.fn i (-1)‖ ≤ (P.wt.getD i 0 : ℝ) * e) :
    ∀ i < P.sol.length, ‖Z i (P.pt 1) - P.fn i 1‖ ≤
      (P.wt.getD i 0 : ℝ) * (Real.exp (2 * (G.sum : ℕ) / Y) * (e + 2 * (dn / dd))) := by
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨hm, hs0⟩, hY, hdd, hG⟩ := h0
  replace hm : 0 < P.m := Nat.le_of_ble_eq_true hm
  replace hs0 : 0 < s := Nat.le_of_ble_eq_true hs0
  replace hY : 0 < Y := Nat.le_of_ble_eq_true hY
  replace hdd : 0 < dd := Nat.le_of_ble_eq_true hdd
  replace hG : G.length = s := Nat.eq_of_beq_eq_true hG
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hdR : (0 : ℝ) < dd := by exact_mod_cast hdd
  have h2' := all_get (f := fun t => rateRows P s Y k dn dd (piece P s t) (G.getD t 0) S E) h2
  have key : ∀ t ≤ s, ∀ i < P.sol.length,
      ‖Z i (P.pt (-1 + 2 * t / s)) - P.fn i (-1 + 2 * t / s)‖ ≤ (P.wt.getD i 0 : ℝ) *
        (Real.exp (2 * ((G.take t).sum : ℕ) / Y) * (e + dn / dd * (2 * t / s))) := by
    intro t
    induction t with
    | zero => intro _ i hi; simpa using h3 i hi
    | succ t ih =>
      intro ht i hi
      refine (piece_step hs hm hs0 hY hdd h1 (h2' t ht) ht hZ (by positivity)
        (ih (Nat.le_of_succ_le ht)) i hi).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have e1 : (G.take (t + 1)).sum = (G.take t).sum + G.getD t 0 := by
        rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
        rcases h : G[t]? with _ | v <;> simp
      have e2 : Real.exp (2 * ((G.take (t + 1)).sum : ℕ) / Y) =
          Real.exp (2 * G.getD t 0 / Y) * Real.exp (2 * ((G.take t).sum : ℕ) / Y) := by
        rw [← Real.exp_add, e1]; congr 1; push_cast; ring
      have e3 : (1 : ℝ) ≤ Real.exp (2 * ((G.take t).sum : ℕ) / Y) :=
        Real.one_le_exp (by positivity)
      rw [e2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have e4 : (dn : ℝ) / dd * (2 * ((t + 1 : ℕ) : ℝ) / s) =
          dn / dd * (2 * t / s) + dn / dd * (2 / s) := by push_cast; ring
      rw [e4, ← add_assoc, mul_add _ _ ((dn : ℝ) / dd * (2 / s))]
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) e3)
  intro i hi
  have h4 := key s le_rfl i hi
  have e1 : (-1 : ℝ) + 2 * s / s = 1 := by field_simp; norm_num
  rw [e1, List.take_of_length_le hG.le, mul_div_cancel_right₀ _ hsR.ne',
    mul_comm _ (2 : ℝ)] at h4
  exact h4

/-- **The step over a panel**, with errors in units of `2 ^ (-p)`. -/
theorem panel_step {P : Panel} {S : List RowD} {w n k s Y dn dd e₀ e₁ c : ℕ} {E G : List ℕ}
    (h0 : and (and (Nat.ble 1 P.m) (Nat.ble 1 s)) (and (Nat.ble 1 Y) (and (Nat.ble 1 dd)
      (Nat.beq G.length s))) = true) (hs : solTest P.a n P.sol = true)
    (h1 : ∀ i < P.sol.length, rowTest P w n k (E.getD i 0)
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true)
    (h2 : rateTest P S s Y k dn dd E G = true) (ht : stepTest P.p s Y dn dd e₀ e₁ c G = true)
    {Z : ℕ → ℂ → ℂ}
    (hZ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 
      (∀ i < P.sol.length, pev (S.getD i ⟨[], []⟩).den (P.pt x) ≠ 0) → ∀ i < P.sol.length,
      HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x)) (P.pt x))
    (h3 : ∀ i < P.sol.length, ‖Z i (P.pt (-1)) - P.fn i (-1)‖ ≤
      (P.wt.getD i 0 : ℝ) * (e₀ / 2 ^ P.p)) :
    ∀ i < P.sol.length, ‖Z i (P.pt 1) - P.fn i 1‖ ≤ (P.wt.getD i 0 : ℝ) * (e₁ / 2 ^ P.p) := by
  intro i hi
  refine (panel h0 hs h1 h2 hZ (by positivity) h3 i hi).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [Bool.and_eq_true] at h0
  have hY : (0 : ℝ) < Y := by exact_mod_cast Nat.le_of_ble_eq_true h0.2.1
  have hdd : (0 : ℝ) < dd := by exact_mod_cast Nat.le_of_ble_eq_true h0.2.2.1
  rw [stepTest, Bool.and_eq_true] at ht
  have t1 : (2 : ℝ) * (G.sum : ℕ) ≤ c * Y := by exact_mod_cast Nat.le_of_ble_eq_true ht.1
  have t2 : (2719 : ℝ) ^ c * (e₀ * dd + 2 * dn * 2 ^ P.p) ≤ 1000 ^ c * (e₁ * dd) := by
    exact_mod_cast Nat.le_of_ble_eq_true ht.2
  have h4 : Real.exp (2 * (G.sum : ℕ) / Y) ≤ (2719 / 1000 : ℝ) ^ c := by
    calc Real.exp (2 * (G.sum : ℕ) / Y) ≤ Real.exp (c * 1) :=
          Real.exp_le_exp.2 (by rw [mul_one, div_le_iff₀ hY]; exact t1)
      _ = Real.exp 1 ^ c := Real.exp_nat_mul 1 c
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) c
  have h2p : (0 : ℝ) < 2 ^ P.p := by positivity
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  have e1 : (e₀ : ℝ) / 2 ^ P.p + 2 * (dn / dd) =
      (e₀ * dd + 2 * dn * 2 ^ P.p) / (2 ^ P.p * dd) := by field_simp
  rw [e1, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) h2p]
  calc (2719 : ℝ) ^ c * (e₀ * dd + 2 * dn * 2 ^ P.p) * 2 ^ P.p ≤
      1000 ^ c * (e₁ * dd) * 2 ^ P.p := mul_le_mul_of_nonneg_right t2 h2p.le
    _ = _ := by ring

/-- The tests of the rows in several parts give the test of each row. -/
theorem rowsTest_get {P : Panel} {S : List RowD} {w n k lo len : ℕ} {E : List ℕ}
    (h : rowsTest P S w n k E lo len = true) (i : ℕ) (h1 : lo ≤ i) (h2 : i < lo + len) :
    rowTest P w n k (E.getD i 0)
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true := by
  have := all_get (f := fun j => rowTest P w n k (E.getD (Nat.add lo j) 0)
    ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
      Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
    (kslope w (P.sol.getD (Nat.add lo j) ([], []))) (S.getD (Nat.add lo j) ⟨[], []⟩)) h (i - lo)
      (by omega)
  have e : Nat.add lo (i - lo) = i := by change lo + (i - lo) = i; omega
  rwa [e] at this

end QED.Quadrature.ComplexPanel
end
