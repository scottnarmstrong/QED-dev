/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastRead
public import QED.Build478.FastSystem

/-! # Checked products and simultaneous system equations for a block of columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Polynomial
open QED.Algebra.RowCert (Side Pol2 py)
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

variable {n N : Nat} {hn : n ≤ N} {A : Bank} {F : Fin N → Side}
  {den : Fin n → Nat} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
  {d : Sheet N}

/-- A row can omit any labels absent from the whole group of change columns. -/
theorem omit_zero {α : Type} (l : List α) (keep : α → Bool) (p v : α → Pol2)
    (h : ∀ t ∈ l, keep t = false → v t = 0) :
    (l.map fun t => p t * v t).sum = ((l.filter keep).map fun t => p t * v t).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have he := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases ht : keep t
    · simp only [List.filter_cons, ht, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, h t List.mem_cons_self ht, mul_zero, zero_add, he]
    · simp only [List.filter_cons, ht, ↓reduceIte, List.map_cons, List.sum_cons, he]

/-- One signed dot including the multiplier between its denominator and the limit row. -/
structure Cell (A : Bank) (d : Sheet N) (i : Nat) (k : Fin N) where
  gap : Den
  fits : (d.D i).fits gap ((d.H i).times (d.E k)) = true
  g : Grid
  depth : g.q = 1 + ((d.H i).times (d.E k)).pole
  keep : Jet → Bool
  absent : ∀ j ∈ d.row i, keep j = false → d.V k j.key = 0
  test : Checked g ((d.row i).filter keep) (fun j => (j.num (d.H i) (d.last i)).pol)
    (fun j => d.V k j.key) (gap.pol A * C (d.Y i k))

/-- Inputs needed for both the value rows and the slope rows. -/
structure Tests (A : Bank) (n : Nat) (d : Sheet N) where
  inj : Function.Injective d.keys
  support : ∀ i < N+n, Supported d.keys (d.terms i)
  left : ∀ i < N+n, (d.H i).good A = true
  right : ∀ k, (d.E k).good A = true
  regular : ∀ i < N+n, (d.D i).good A = true ∧ (d.D i).pole = 0
  depth : ∀ i < N+n, 4 ≤ d.last i ∧ ∀ k, (d.E k).pole ≤ d.last i
  cells : ∀ i < N+n, ∀ k, Cell A d i k

theorem Tests.products (t : Tests A n d) : Products A n d := by
  refine ⟨t.inj, t.support, t.left, t.right, t.regular, t.depth, ?_⟩
  intro i hi k
  let c := t.cells i hi k
  refine ⟨c.gap, c.fits, ?_⟩
  rw [← c.depth, Sheet.numerator, omit_zero _ c.keep
    (fun j => (j.num (d.H i) (d.last i)).pol) (fun j => d.V k j.key) c.absent]
  exact c.test.sound

private theorem coeff_dot {α : Type} (l : List α) (a : α → ℤ[X])
    (v : α → Pol2) (r : Nat) :
    ((l.map fun j => C (a j) * v j).sum).coeff r =
      (l.map fun j => a j * (v j).coeff r).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_C_mul, ih]

/-- When the left operands have no h, the h places test separate columns. -/
theorem block_sound {α : Type} {l : List α} {a : α → ℤ[X]} {v : α → Pol2} {g : Grid}
    (t : Checked g l (fun j => C (a j)) v 0) {r : Nat} (hr : r < g.q) :
    (l.map fun j => a j * (v j).coeff r).sum = 0 := by
  have h := t.sound
  rw [sub_zero, py, X_pow_dvd_iff] at h
  rw [← coeff_dot]
  exact h r hr

/-- The extra key is the slope. All other keys index physical functions. -/
def weight (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X]) (i : Fin n) :
    Option (Fin n) → ℤ[X]
  | none => (e i).comp (1-X)
  | some j => factor m i j

def value (hn : n ≤ N) (h : Normalization A d den) (i : Fin n) (k : Fin N) :
    Option (Fin n) → ℤ[X]
  | none => h.b i * d.Y (N+i) k
  | some j => h.a j * d.Y (Fin.castLE hn j) k

/-- A sparse signed dot packs the normalized values and slopes in successive h places. -/
structure Block (hn : n ≤ N) (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (h : Normalization A d den) (i : Fin n) where
  g : Grid
  col : Fin g.q → Fin N
  keys : List (Option (Fin n))
  once : keys.Nodup
  missing : ∀ j, j ∉ keys → weight e m i j = 0
  packed : Option (Fin n) → Pol2
  link : ∀ j ∈ keys, ∀ r, (packed j).coeff r.val = value hn h i (col r) j
  test : Checked g keys (fun j => C (weight e m i j)) packed 0

variable {h : Normalization A d den}

/-- Coverage allows padding and reordering. Each column must occur in a checked block. -/
def Blocks (hn : n ≤ N) (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (h : Normalization A d den) : Prop :=
  ∀ i k, ∃ b : Block hn e m h i, ∃ r, b.col r = k

theorem Blocks.system (hb : Blocks hn e m h) : System hn e m h := by
  intro i k
  obtain ⟨b,r,rfl⟩ := hb i k
  let f (j) := weight e m i j * value hn h i (b.col r) j
  have ht : (∑ j, f j) = 0 := by
    rw [← Finset.sum_subset b.keys.toFinset.subset_univ
      (f := f) (fun j _ hj => by
        simp only [f, b.missing j (mt List.mem_toFinset.mpr hj), zero_mul]),
      List.sum_toFinset f b.once]
    have he := block_sound b.test r.isLt
    refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) he
    intro j hj
    exact congrArg (weight e m i j * ·) (b.link j hj r).symm
  rw [Fintype.sum_option] at ht
  exact ht

/-- Cut insertion certificates, signed products and packed system blocks suffice for repair. -/
def checkedTables {a : Fin N} (ha : Anchor (F a)) (t : Tests A n d)
    (rows : Rows A hn F d)
    (hd : (Matrix.of fun i k : Fin N => d.Y i k).det ≠ 0)
    (he : ∀ i, (e i).comp (1-X) ≠ 0) (hb : Blocks hn e m h) :
    PathTables toFour hn F den e m :=
  cutTables ha t.products rows hd he hb.system

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
