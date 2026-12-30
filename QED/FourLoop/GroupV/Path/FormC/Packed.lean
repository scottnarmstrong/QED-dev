/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Denominator
public import QED.Algebra.RatCert.Bounded
public import QED.Algebra.RatCert.CutDigits
public import QED.Algebra.RatCert.StoredFast
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Abel

/-!
# Packed polynomial arithmetic

A grid fixes the bit width, the number of variable places and the depth of the
dimension expansion. A successful read represents a bounded polynomial modulo
the power of the dimension shift specified by the grid.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Polynomial
open QED.Algebra.RowCert (Pol2 ev py)
open QED.Algebra.RatCert (Bd)
open QED.Algebra.RatCert.Replay

noncomputable section

/-- Digit width, number of places per strip and number of retained dimension strips. -/
structure Grid where
  w : ℕ
  n : ℕ
  q : ℕ
  deriving Inhabited

def Grid.cls (g : Grid) : DigitClass := ⟨g.w, g.n⟩

def Grid.size (g : Grid) : ℕ := g.w * g.n * g.q

def Grid.modulus (g : Grid) : ℕ := Nat.shiftLeft 1 g.size

def Grid.low (g : Grid) (v : ℕ) : ℕ := Nat.land v (g.modulus - 1)

def Grid.eval (g : Grid) (p : Pol2) : ℤ :=
  ev ((2 : ℤ) ^ g.w) ((2 : ℤ) ^ (g.w * g.n)) p

/-- A residue, coefficient bound, strict degree bound in the path variable and validity bit. -/
structure Code where
  x : ℕ
  B : ℕ
  z : ℕ
  ok : Bool

/-- At positive depth a valid code represents a bounded polynomial up to that depth. -/
def Reads (g : Grid) (v : Code) (p : Pol2) : Prop :=
  0 < g.q → v.ok = true →
  ∃ t : Pol2, py ^ g.q ∣ p - t ∧ Bd t v.B v.z g.q ∧
    (g.modulus : ℤ) ∣ g.eval t - (v.x : ℤ)

def Code.add (g : Grid) (a b : Code) : Code :=
  ⟨g.low (a.x + b.x), a.B + b.B, max a.z b.z, a.ok && b.ok⟩

def Code.mul (g : Grid) (a b : Code) : Code :=
  ⟨g.low (a.x * b.x), g.q * min a.z b.z * a.B * b.B, a.z + b.z - 1, a.ok && b.ok⟩

def total (g : Grid) (L : List Code) : Code :=
  L.foldr (Code.add g) ⟨0, 0, 0, true⟩

/-- Compare valid residues when both degree bounds fit and the sum cannot carry. -/
def Grid.equal (g : Grid) (a b : Code) : Bool :=
  0 < g.w && 0 < g.n && 0 < g.q && a.ok && b.ok && max a.z b.z ≤ g.n &&
    a.B + b.B < Nat.shiftLeft 1 g.w && g.low a.x == g.low b.x

/-- A constant, a raw slot in a backing record, or a window in a digit block. -/
inductive Num where
  | one
  | slot (v : StoredValue) (i : ℕ)
  | box (b : DigitBlock) (o a : ℕ)
  deriving Inhabited

def Num.pol : Num → Pol2
  | .one => 1
  | .slot v i => v.num i
  | .box b o a => b.pol o a

/-- Read and unbias the first retained strips of a digit block window. -/
def readBlock (g : Grid) (b : DigitBlock) (o a : ℕ) : Code :=
  let t := min a g.q
  let x := cutDigits g.cls b o t
  let bias := blockDigitsBias g.cls b t
  ⟨g.low (g.modulus + x - g.low bias), 2 ^ (b.b - 1), b.z,
    checkBlock b && b.b ≤ g.w && 0 < b.z && b.z ≤ g.n &&
      o < 65536 && a < 65536 && o + a ≤ 2 ^ b.l2⟩

/-- Read a numerator at the grid depth from the backing fields or digit block.
For a slot, use `record` or establish `i < v.n` to claim membership in `v`. -/
def Num.read (g : Grid) : Num → Code
  | .one => ⟨1, 1, 1, true⟩
  | .slot v i => withBlock v.B (shortField v.x i 448)
      (fun b => readBlock g b (shortField v.x i 464) (shortField v.x i 480))
      ⟨0, 0, 0, false⟩
  | .box b o a => readBlock g b o a

def step (g : Grid) (f : Factor) (v : Code) : Code :=
  let p := g.low (shortPolyValue g.cls f.p)
  let n := g.low (shortPolyValue g.cls f.n)
  ⟨g.low ((g.modulus + p - n) * v.x), (shortPolySum f.p + shortPolySum f.n) * v.B,
    f.dz + v.z, degreesLe f.p f.dz f.de && degreesLe f.n f.dz f.de && v.ok⟩

def scale (g : Grid) (A : Bank) (D : Den) (v : Code) : Code :=
  D.ids.foldr (fun i => step g (A.f i)) ⟨g.low (D.k * v.x), D.k * v.B, v.z, v.ok⟩

/-- Encode a residue as a biased block at the grid dimensions. -/
def repack (g : Grid) (v : Code) : Num :=
  let l := Nat.log2 g.q + 1
  let x := g.low (v.x + blockBias g.cls g.w g.n g.q)
  .box ⟨g.w, g.n, Nat.log2 g.n + 1 + l, l, x⟩ 0 g.q

/-- Soundness of the packed read, multiplication, scaling and equality operations. -/
structure Arithmetic : Prop where
  num_reads (g : Grid) (v : Num) : Reads g (v.read g) v.pol
  mul_reads {g : Grid} {a b : Code} {x y : Pol2} (ha : Reads g a x)
    (hb : Reads g b y) : Reads g (Code.mul g a b) (x * y)
  scale_reads (A : Bank) (D : Den) {g : Grid} {a : Code} {x : Pol2}
    (ha : Reads g a x) : Reads g (scale g A D a) (D.pol A * x)
  equal_sound {g : Grid} {a b : Code} {x y : Pol2} (ha : Reads g a x)
    (hb : Reads g b y) (e : g.equal a b = true) : py ^ g.q ∣ x - y

theorem Grid.low_eq (g : Grid) (x : ℕ) : g.low x = x % g.modulus := by
  rw [Grid.low, Grid.modulus,
    show Nat.shiftLeft 1 g.size = 2 ^ g.size from Nat.one_shiftLeft _]
  exact Nat.and_two_pow_sub_one_eq_mod x g.size

theorem Grid.low_dvd (g : Grid) (x : ℕ) : (g.modulus : ℤ) ∣ (x : ℤ) - (g.low x : ℤ) := by
  rw [g.low_eq]
  refine ⟨(x / g.modulus : ℕ), ?_⟩
  have he : ((x % g.modulus : ℕ) : ℤ) + g.modulus * ((x / g.modulus : ℕ) : ℤ) = x := by
    exact_mod_cast Nat.mod_add_div x g.modulus
  omega

def clip (q : ℕ) (p : Pol2) : Pol2 :=
  ∑ j ∈ Finset.range q, Polynomial.monomial j (p.coeff j)

theorem clip_coeff (q : ℕ) (p : Pol2) (j : ℕ) :
    (clip q p).coeff j = if j < q then p.coeff j else 0 := by
  rw [clip, finsetSum_coeff]
  split
  · rename_i hj
    rw [Finset.sum_eq_single j, coeff_monomial_same]
    · exact fun i _ hi => coeff_monomial_of_ne _ hi.symm
    · exact fun h => absurd (Finset.mem_range.mpr hj) h
  · rename_i hj
    refine Finset.sum_eq_zero fun i hi => coeff_monomial_of_ne _ ?_
    exact ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_of_not_gt hj))

theorem clip_dvd (q : ℕ) (p : Pol2) : py ^ q ∣ p - clip q p := by
  exact X_pow_dvd_iff.mpr (fun i hi => by simp [clip_coeff, hi])

theorem Grid.eval_dvd (g : Grid) {p t : Pol2} (h : py ^ g.q ∣ p - t) :
    (g.modulus : ℤ) ∣ g.eval p - g.eval t := by
  obtain ⟨v, hv⟩ := h
  unfold Grid.eval
  rw [← map_sub, hv, map_mul, map_pow, Algebra.RowCert.ev_py, ← pow_mul, Grid.modulus,
    show Nat.shiftLeft 1 g.size = 2 ^ g.size from Nat.one_shiftLeft _]
  push_cast
  exact dvd_mul_right _ _

/-- Common truncation argument. Only the coefficients below q need bounds. -/
theorem low_reads {g : Grid} {v : Code} {x t : Pol2}
    (hx : py ^ g.q ∣ x - t)
    (he : (g.modulus : ℤ) ∣ g.eval t - (v.x : ℤ))
    (hb : ∀ i j, j < g.q → |QED.Algebra.RowCert.co t i j| ≤ v.B)
    (hz : ∀ i j, j < g.q → v.z ≤ i → QED.Algebra.RowCert.co t i j = 0) :
    Reads g v x := by
  intro _ _
  have hc := clip_dvd g.q t
  refine ⟨clip g.q t, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [sub_add_sub_cancel] using dvd_add hx hc
  · intro i j
    by_cases h : j < g.q
    · simpa [QED.Algebra.RowCert.co, clip_coeff, h] using hb i j h
    · simp [QED.Algebra.RowCert.co, clip_coeff, h]
  · intro i j hi
    by_cases h : j < g.q
    · simpa [QED.Algebra.RowCert.co, clip_coeff, h] using hz i j h hi
    · simp [QED.Algebra.RowCert.co, clip_coeff, h]
  · intro i j hj
    simp [QED.Algebra.RowCert.co, clip_coeff, not_lt.mpr hj]
  · simpa only [sub_sub_sub_cancel_left] using dvd_sub he (g.eval_dvd hc)

theorem add_reads {g : Grid} {a b : Code} {x y : Pol2} (ha : Reads g a x)
    (hb : Reads g b y) : Reads g (Code.add g a b) (x + y) := by
  intro hq h
  obtain ⟨u, hu, bu, eu⟩ := ha hq (Bool.and_eq_true_iff.mp h).1
  obtain ⟨v, hv, bv, ev'⟩ := hb hq (Bool.and_eq_true_iff.mp h).2
  refine ⟨u + v, ?_, (bu.mono le_rfl (le_max_left _ _) le_rfl).add
    (bv.mono le_rfl (le_max_right _ _) le_rfl), ?_⟩
  · rw [add_sub_add_comm]
    exact dvd_add hu hv
  · have he := dvd_add (dvd_add eu ev') (g.low_dvd (a.x + b.x))
    simp only [Grid.eval, Code.add, map_add, Nat.cast_add] at *
    convert he using 1
    abel

/-- One bound for a whole tile. -/
theorem total_reads {α : Type} {g : Grid} (ts : List α) (f : α → Code) (P : α → Pol2)
    (h : ∀ t ∈ ts, Reads g (f t) (P t)) :
    Reads g (total g (ts.map f)) (ts.map P).sum := by
  induction ts with
  | nil =>
    intro _ _
    refine ⟨0, by simp, Bd.zero _ _ _, ?_⟩
    simp [total, Grid.eval]
  | cons t ts ih =>
    exact add_reads (h t List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end

end QED.FourLoop.GroupV.Path.FormC

end
