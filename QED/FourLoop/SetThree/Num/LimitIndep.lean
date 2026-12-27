/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.LimitSys
public import QED.Quadrature.ObservableRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The independence of the rows, from lists of coefficients

`SysData.RowChecks` are the finite checks for the matrix `A` of `SysData` at one integer point `r`:
the entries of `A`, times a common denominator, agree with a table of polynomials in `x = T - r`
modulo a small number `p`; the rows of the derivatives of the component `i₀` follow from the table;
and the matrix of their values at `r` has an inverse modulo `p`.

* `RowChecks.observable`: the system is observable at `r`.
* `RowChecks.independent`: the proposition `Independent`. One check at `r` is enough for all
  intervals between the points of `sing`: the determinant of the rows is a polynomial in `T`, so it
  is not zero at some point of each interval.
-/

@[expose] public section

open Filter Set Topology Polynomial
open QED.Quadrature.LimitSystem (Observable)
open QED.Quadrature.ObservableMod
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil mon_sub leE subE)
open QED.FourLoop.QuenchedLoop.Num.Red.Indep (cp cp_succ cp_zero)

namespace QED.FourLoop.SetThree.Num

/-! ### Lists of coefficients modulo `p` -/

/-- The coefficients of `c + (X + r) l`, modulo `p`. -/
def horL (p r : ℕ) (c : ℕ) (l : List ℕ) : List ℕ := List.rec (fun c => [Nat.mod c p])
  (fun a _ ih c => Nat.mod (Nat.add c (Nat.mul r a)) p :: ih a) l c

/-- An integer modulo `p`, as a natural number. -/
def resL (p : ℕ) (z : ℤ) : ℕ := Int.toNat (Int.emod z p)

/-- The coefficients of the polynomial `l` in the variable `X + r`, modulo `p`. -/
def shiftL (p r : ℕ) (l : List ℤ) : List ℕ := l.foldr (fun c a => horL p r (resL p c) a) []

/-- The coefficients of `c l + a`, modulo `p`. -/
def axpyL (p c : ℕ) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun a => a) (fun x _ ih a => List.rec (Nat.mod (Nat.mul c x) p :: ih [])
    (fun y a _ => Nat.mod (Nat.add (Nat.mul c x) y) p :: ih a) a) l

/-- The product of two polynomials, modulo `p`. -/
def mulL (p : ℕ) (f l : List ℕ) : List ℕ := f.foldr (fun c a => axpyL p c l (0 :: a)) []

/-- The product with powers of the factors at `t = 0`, in the variable `X + r`. -/
def facL (p r : ℕ) : List (List (List ℤ)) → List ℕ → List ℕ → List ℕ
  | f :: F, k :: e, l => Nat.rec (facL p r F e l) (fun _ a => mulL p (shiftL p r (f.headD [])) a) k
  | _, _, l => l

/-- The list of coefficients is stored in the bytes of `c`. -/
def bytesEq (l : List ℕ) (c : ℕ) : Bool := List.rec (fun c => Nat.beq c 0)
  (fun a _ ih c => and (Nat.beq a (Nat.mod c 256)) (ih (Nat.div c 256))) l c

/-- The polynomial with the coefficients of a list, modulo `p`. -/
noncomputable def lz (p : ℕ) (l : List ℕ) : (ZMod p)[X] :=
  l.foldr (fun a P => C (a : ZMod p) + X * P) 0

/-- The polynomial `l` in the variable `X + r`. -/
noncomputable def toP (r : ℕ) (l : List ℤ) : ℤ[X] :=
  l.foldr (fun c P => C c + (X + C (r : ℤ)) * P) 0

/-- The product of powers of the factors at `t = 0`, in the variable `X + r`. -/
noncomputable def facP (r : ℕ) : List (List (List ℤ)) → List ℕ → ℤ[X]
  | f :: F, k :: e => toP r (f.headD []) ^ k * facP r F e
  | _, _ => 1

section Lists

variable {p r : ℕ}

theorem lz_cons (a : ℕ) (l : List ℕ) : lz p (a :: l) = C (a : ZMod p) + X * lz p l := rfl

theorem lz_hor (c : ℕ) (l : List ℕ) :
    lz p (horL p r c l) = C (c : ZMod p) + (X + C (r : ZMod p)) * lz p l := by
  induction l generalizing c with
  | nil =>
    change C ((c % p : ℕ) : ZMod p) + X * 0 = C (c : ZMod p) + _ * 0
    rw [ZMod.natCast_mod, mul_zero, mul_zero]
  | cons a l ih =>
    have h : horL p r c (a :: l) = (c + r * a) % p :: horL p r a l := rfl
    rw [h, lz_cons, lz_cons, ih, ZMod.natCast_mod]
    push_cast
    simp only [C_add, C_mul]
    ring

theorem resL_cast (hp : p ≠ 0) (z : ℤ) : (resL p z : ZMod p) = z := by
  have h : ((resL p z : ℕ) : ℤ) = z % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp))
  rw [← Int.cast_natCast, h]
  exact ZMod.intCast_mod z p

theorem lz_shift (hp : p ≠ 0) (l : List ℤ) : lz p (shiftL p r l) = redZ p (toP r l) := by
  induction l with
  | nil => simp [shiftL, toP, lz]
  | cons c l ih =>
    change lz p (horL p r (resL p c) (shiftL p r l)) = redZ p (C c + (X + C (r : ℤ)) * toP r l)
    rw [lz_hor, ih, resL_cast hp]
    simp [redZ]

theorem lz_axpy (c : ℕ) (l a : List ℕ) :
    lz p (axpyL p c l a) = C (c : ZMod p) * lz p l + lz p a := by
  induction l generalizing a with
  | nil => change lz p a = C _ * 0 + _; ring
  | cons x l ih =>
    rcases a with _ | ⟨y, a⟩
    · have h : axpyL p c (x :: l) [] = c * x % p :: axpyL p c l [] := rfl
      rw [h, lz_cons, lz_cons, ih, ZMod.natCast_mod]
      push_cast
      simp only [C_mul]
      change _ + X * (_ + 0) = _ + 0
      ring
    · have h : axpyL p c (x :: l) (y :: a) = (c * x + y) % p :: axpyL p c l a := rfl
      rw [h, lz_cons, lz_cons, lz_cons, ih, ZMod.natCast_mod]
      push_cast
      simp only [C_mul, C_add]
      ring

theorem lz_mul (f l : List ℕ) : lz p (mulL p f l) = lz p f * lz p l := by
  induction f with
  | nil => simp [mulL, lz]
  | cons c f ih =>
    change lz p (axpyL p c l (0 :: mulL p f l)) = _
    rw [lz_axpy, lz_cons, lz_cons, ih]
    simp only [Nat.cast_zero, C_0]
    ring

theorem lz_fac (hp : p ≠ 0) : ∀ (F : List (List (List ℤ))) (e : List ℕ) (l : List ℕ),
    lz p (facL p r F e l) = redZ p (facP r F e) * lz p l
  | [], e, l => by simp [facL, facP]
  | f :: F, [], l => by simp [facL, facP]
  | f :: F, k :: e, l => by
    induction k with
    | zero =>
      change lz p (facL p r F e l) = redZ p (toP r (f.headD []) ^ 0 * facP r F e) * _
      rw [lz_fac hp F e l, pow_zero, one_mul]
    | succ k ih =>
      change lz p (mulL p (shiftL p r (f.headD [])) (facL p r (f :: F) (k :: e) l)) = _
      rw [lz_mul, lz_shift hp, ih, facP, facP, pow_succ, map_mul, map_mul, map_mul]
      ring

theorem lz_bytes {n : ℕ} : ∀ {l : List ℕ} {c : ℕ}, l.length ≤ n → bytesEq l c = true →
    red p (cp n c) = lz p l := by
  induction n with
  | zero =>
    intro l c h _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    simp [cp, lz]
  | succ n ih =>
    intro l c h h'
    rcases l with _ | ⟨a, l⟩
    · obtain rfl : c = 0 := Nat.eq_of_beq_eq_true h'
      rw [cp_zero]; simp [lz]
    · have h₁ : (Nat.beq a (c % 256) && bytesEq l (c / 256)) = true := h'
      rw [Bool.and_eq_true] at h₁
      rw [cp_succ, lz_cons, ← ih (Nat.le_of_succ_le_succ h) h₁.2, Nat.eq_of_beq_eq_true h₁.1]
      simp [red]

theorem valAt_toP (l : List ℤ) (s : ℝ) : valAt r s (toP r l) = ev l s := by
  induction l with
  | nil => simp [toP, ev_nil]
  | cons c l ih =>
    change valAt r s (C c + (X + C (r : ℤ)) * toP r l) = _
    rw [map_add, map_mul, map_add, valAt_C, valAt_C, valAt_X, ih, ev_cons]
    push_cast
    ring

theorem pv_zero (f : List (List ℤ)) (s : ℝ) : pv f 0 s = ev (f.headD []) s := by
  cases f <;> simp [pv_cons, ev_nil]

theorem valAt_facP (s : ℝ) : ∀ (F : List (List (List ℤ))) (e : List ℕ),
    valAt r s (facP r F e) = mon F e 0 s
  | [], e => by cases e <;> simp [facP, mon]
  | f :: F, [] => by simp [facP, mon]
  | f :: F, k :: e => by
    rw [facP, map_mul, map_pow, valAt_toP, valAt_facP s F e, ← pv_zero]; rfl

end Lists

/-! ### The checks -/

/-- The test of one entry of a table: `k l` times the factors, in the variable `T - r`. An empty
list gives the number zero. -/
def entryTest (p r q : ℕ) (F : List (List (List ℤ))) (k : ℕ) (e : List ℕ) (l : List ℤ) (c : ℕ) :
    Bool :=
  let m := facL p r F e (mulL p [Nat.mod k p] (shiftL p r l))
  or (and l.isEmpty (Nat.beq c 0)) (and (Nat.ble m.length (Nat.succ q)) (bytesEq m c))

theorem entryTest_ok {p r q : ℕ} (hp : p ≠ 0) {F : List (List (List ℤ))} {k : ℕ} {e : List ℕ}
    {l : List ℤ} {c : ℕ} (h : entryTest p r q F k e l c = true) :
    redZ p (C (k : ℤ) * facP r F e * toP r l) = red p (cp (q + 1) c) := by
  simp only [entryTest, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [List.isEmpty_iff.mp h₁, Nat.eq_of_beq_eq_true h₂, cp_zero, map_zero]
    simp [toP]
  · rw [lz_bytes (Nat.le_of_ble_eq_true h₁) h₂, lz_fac hp, lz_mul, lz_shift hp, map_mul, map_mul]
    have h3 : lz p [Nat.mod k p] = redZ p (C (k : ℤ)) := by
      change C ((k % p : ℕ) : ZMod p) + X * 0 = _
      rw [ZMod.natCast_mod]; simp [redZ]
    rw [h3]
    ring

namespace SysData

variable (S : SysData)

/-- The common denominator of `A`, in the variable `T - r`. -/
noncomputable def denP (r k : ℕ) (e : List ℕ) : ℤ[X] := C (k : ℤ) * facP r S.F e

/-- The matrix `A` times the common denominator. -/
noncomputable def matP (r k : ℕ) (e : List ℕ) (i j : Fin S.n) : ℤ[X] :=
  C ((k / S.ak.getD i 0 : ℕ) : ℤ) * facP r S.F (subE e (S.ae.getD i [])) *
    toP r ((S.am.getD i []).getD j [])

/-- **The finite checks for the rows of the derivatives** at the integer point `r`, modulo `p`. The
common denominator of `A` has the integer `k` and the exponents `e`. The tables `eN`, `tab`,
`rows`, `inv` and the numbers `B`, `q` are those of `ObservableMod.Rows`. -/
structure RowChecks (p r k : ℕ) (e : List ℕ) (B q eN : ℕ) (tab rows inv : List (List ℕ)) :
    Prop where
  one_lt : 1 < p
  pos : 0 < r
  regular : (r : ℝ) ∉ S.sing
  /-- The common denominator has no zeros outside `sing`. -/
  den_ne : ∀ T, 0 < T → T ∉ S.sing → S.den k e 4 T ≠ 0
  /-- The denominators of the rows of `A` divide the common one. -/
  common : ∀ i < S.n, S.ak.getD i 0 * (k / S.ak.getD i 0) = k ∧ leE e (S.ae.getD i []) = true
  table_den : entryTest p r q S.F k e [1] eN = true
  table : ∀ i < S.n, ∀ j < S.n, entryTest p r q S.F (k / S.ak.getD i 0)
    (subE e (S.ae.getD i [])) ((S.am.getD i []).getD j []) ((tab.getD j []).getD i 0) = true
  first : ∀ j < S.n, (rows.getD 0 []).getD j 0 = if j = S.i₀ then 1 else 0
  step : ∀ k < S.n - 1,
    stepTest S.n p B q (S.n - 1 - k) k eN tab (rows.getD k []) (rows.getD (k + 1) []) = true
  inverse : ∀ k < S.n, ∀ l < S.n, (∑ j ∈ Finset.range S.n, (rows.getD k []).getD j 0 % 256 *
    (inv.getD l []).getD j 0) % p = if k = l then 1 else 0

variable {S} {p r k : ℕ} {e : List ℕ} {B q eN : ℕ} {tab rows inv : List (List ℕ)}

namespace RowChecks

theorem toRows (H : S.RowChecks p r k e B q eN tab rows inv) :
    Rows S.n p (S.denP r k e) (S.matP r k e) S.i₀ B q eN tab rows inv where
  one_lt := H.one_lt
  den := by
    have h := entryTest_ok (by have := H.one_lt; omega) H.table_den
    rwa [show toP r [1] = 1 by simp [toP], mul_one] at h
  mat i j := entryTest_ok (by have := H.one_lt; omega) (H.table i i.2 j j.2)
  first j := by rw [H.first j j.2]; simp only [Fin.ext_iff]
  step k hk := H.step k (by omega)
  inverse k l := by
    have h := H.inverse k k.2 l l.2
    rw [Finset.sum_range] at h
    rw [h]; simp only [Fin.ext_iff]

theorem valAt_den (s : ℝ) : valAt r s (S.denP r k e) = S.den k e 4 s := by
  rw [denP, map_mul, valAt_C, valAt_facP, den, sub_self]; simp

/-- The matrix `A` is the quotient of the polynomials. -/
theorem quotient (H : S.RowChecks p r k e B q eN tab rows inv) {s : ℝ} (hs : 0 < s)
    (h : s ∉ S.sing) (i j : Fin S.n) :
    valAt r s (S.denP r k e) * S.reduction.A s i j = valAt r s (S.matP r k e i j) := by
  obtain ⟨h1, h2⟩ := H.common i i.2
  have h3 := mon_sub 0 s S.F e _ h2
  have h4 := H.den_ne s hs h
  have h5 : (S.ak.getD i 0 : ℝ) * ((k / S.ak.getD i 0 : ℕ) : ℝ) = k := by exact_mod_cast h1
  rw [valAt_den]
  rw [den, sub_self, ← h3, ← h5] at h4
  have h6 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
  have h7 := left_ne_zero_of_mul (right_ne_zero_of_mul h4)
  change S.den k e 4 s * (ev ((S.am.getD i []).getD j []) s /
    S.den (S.ak.getD i 0) (S.ae.getD i []) 4 s) = _
  rw [matP, map_mul, map_mul, valAt_C, valAt_facP, valAt_toP, den, den, sub_self, ← h3, ← h5,
    Int.cast_natCast]
  field_simp

private theorem open_regular : IsOpen (Ioi (0 : ℝ) \ S.sing) :=
  isOpen_Ioi.sdiff S.sing.finite_toSet.isClosed

theorem observable_of (H : S.RowChecks p r k e B q eN tab rows inv) {s₀ : ℝ} (hs : 0 < s₀)
    (h : s₀ ∉ S.sing) (hdet : valAt r s₀ (rowMat (S.denP r k e) (S.matP r k e) S.i₀).det ≠ 0) :
    Observable S.reduction.A S.reduction.i₀ s₀ := by
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_rows (r := r) (A := S.reduction.A)
    (by rw [valAt_den]; exact H.den_ne s₀ hs h) hdet
    (Filter.mem_of_superset (open_regular.mem_nhds ⟨hs, h⟩) fun s hs i j =>
      H.quotient hs.1 hs.2 i j)
  exact ⟨c, .of_forall h1, fun k _ => h2 k, fun k _ => h3 k, h4⟩

/-- **The system is observable at the point of the checks.** -/
theorem observable (H : S.RowChecks p r k e B q eN tab rows inv) :
    Observable S.reduction.A S.reduction.i₀ r :=
  H.observable_of (by exact_mod_cast H.pos) H.regular (by exact_mod_cast H.toRows.det_valAt r)

/-- **The rows are independent** in each interval between the points of `sing`. -/
theorem independent (H : S.RowChecks p r k e B q eN tab rows inv) (hs : S.sing ⊆ S.bad) :
    S.reduction.Independent := by
  refine ⟨hs, fun T hT => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 open_regular T hT
  have hne : S.denP r k e ≠ 0 := fun h => by
    have h3 := H.den_ne r (by exact_mod_cast H.pos) H.regular
    rw [← valAt_den (r := r), h, map_zero] at h3
    exact h3 rfl
  obtain ⟨s, h1, -, h3, -⟩ := H.toRows.exists_mem r hne (A := S.reduction.A) Metric.isOpen_ball
    ⟨T, Metric.mem_ball_self hδ⟩ fun s h i j => H.quotient (hb h).1 (hb h).2 i j
  refine ⟨s, ?_, H.observable_of (hb h1).1 (hb h1).2 h3⟩
  refine subset_trans ?_ hb
  rw [Real.ball_eq_Ioo] at h1 ⊢
  exact ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ h1

end RowChecks

end SysData

end QED.FourLoop.SetThree.Num
end
