/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixLink

/-! # Check and assemble consecutive products over shared input readings -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Polynomial
open QED.Algebra.RowCert (py)
open QED.Algebra.RatCert.Replay (LimitRow)

noncomputable section

/-- A property for every index in a consecutive half-open interval. -/
def Interval (p : Nat → Prop) (lo count : Nat) : Prop :=
  ∀ k, lo ≤ k → k < lo+count → p k

theorem Interval.join {p : Nat → Prop} {lo n m : Nat}
    (h : Interval p lo n) (g : Interval p (lo+n) m) :
    Interval p lo (n+m) := by
  intro k hlo hhi
  by_cases hk : k < lo+n
  · exact h k hlo hk
  · exact g k (by omega) (by omega)

theorem Interval.one {p : Nat → Prop} {i : Nat} (h : p i) : Interval p i 1 := by
  intro k hl hh
  have hk : k = i := by omega
  exact hk ▸ h

theorem natLtOfCheck (a b : Nat) (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h

/-- One common change denominator for each output column. -/
def changeDen (s : Nat) : Den := ⟨1, List.replicate s 20⟩

theorem changeDen_pole (s : Nat) : (changeDen s).pole = s := by
  simp [changeDen, Den.pole]

/-- The columns on one grid use the canonical change polynomials. -/
structure ProductRef (w n : Nat) (V : Nat → NumTree) where
  k : Nat
  reach : Nat
  bound : Bound
  right : Tree
  read : (V k).Matches ⟨w,n,reach⟩ bound right
  target : Nat

variable {w n : Nat} {V : Nat → NumTree}

/-- Reuse a column's checked reading with a new result residue. -/
def ProductRef.withTarget (r : ProductRef w n V) (target : Nat) : ProductRef w n V :=
  {r with target := target}

theorem convertRun (t : Tree) (original wanted : List Column) (e : original = wanted)
    (h : ChopLT.Good t original) : ChopLT.Good t wanted :=
  e ▸ h

/-- Add the change's pole to the cofactor of the reduced row denominator. -/
def productGap (base : Den) (s : Nat) : Den := base.times (changeDen s)

def ProductRef.column (s : Nat → Nat) (base : Den) (r : ProductRef w n V) : Column :=
  let m := (productGap base (s r.k)).pole
  ⟨(Grid.mk w n (1+m)).size, r.right, r.target <<< (w*n*m)⟩

/-- Check that the product target, output bounds and cleared denominator agree. -/
def ProductRef.ok (A : Bank) (left : RowTarget) (reach : Nat)
    (b c : Bound) (D base : Den) (s : Nat → Nat) (Y : LimitRow) (r : ProductRef w n V) : Bool :=
  let gap := productGap base (s r.k)
  let g : Grid := ⟨w,n,1+gap.pole⟩
  D.fits gap (left.den.times (changeDen (s r.k))) &&
    Nat.beq gap.pole ((left.den.times (changeDen (s r.k))).pole) &&
    Nat.ble g.q reach && Nat.ble g.q r.reach &&
    room g b r.bound c left.jets.length &&
    targetCheck w n A gap Y r.k c r.target

def ProductRef.result (A : Bank) (left : RowTarget) (index : Nat → Nat)
    (D : Den) (s : Nat → Nat) (Y : LimitRow) (V : Nat → NumTree) (k : Nat) : Prop :=
  ∃ gap : Den, D.fits gap (left.den.times (changeDen (s k))) = true ∧
    py ^ (1 + (left.den.times (changeDen (s k))).pole) ∣
    (left.jets.map fun j => (j.num left.den 4).pol * (V k).pol (index j.key)).sum -
      gap.pol A * C (Y.numerator k)

theorem productRef_sound {A : Bank} {left : RowTarget} {index : Nat → Nat} {reach N : Nat}
    {b c : Bound} {D base : Den} {s : Nat → Nat} {Y : LimitRow} {t : Tree}
    {rs : List (ProductRef w n V)}
    (hl : left.Aligned index t) (hr : left.Accepted index t ⟨w,n,reach⟩ b)
    (hy : Y.n < 2^10) (hY : checkRowColumns N Y = true)
    (checks : rs.all (ProductRef.ok A left reach b c D base s Y) = true)
    (run : ChopLT.Good t (rs.map (ProductRef.column s base)))
    {r : ProductRef w n V} (mem : r ∈ rs) :
    ProductRef.result A left index D s Y V r.k := by
  have ho := List.all_eq_true.mp checks r mem
  simp only [ProductRef.ok, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ho
  obtain ⟨⟨⟨⟨⟨hfit,hpole⟩,hleft⟩,hright⟩,hroom⟩,hgoal⟩ := ho
  refine ⟨productGap base (s r.k),hfit,?_⟩
  rw [← hpole]
  have ht := read_target_fast hy hY hgoal
  exact (checkedReuse hl hr r.read hleft hright ht hroom run
    (List.mem_map.mpr ⟨r,mem,rfl⟩)).sound

/-- A successful consecutive run covers every output index in the interval. -/
theorem productInterval {A : Bank} {left : RowTarget} {index : Nat → Nat} {reach N lo k : Nat}
    {b c : Bound} {D base : Den} {s : Nat → Nat} {Y : LimitRow} {t : Tree}
    {rs : List (ProductRef w n V)}
    (hl : left.Aligned index t) (hr : left.Accepted index t ⟨w,n,reach⟩ b)
    (hy : Y.n < 2^10) (hY : checkRowColumns N Y = true)
    (checks : rs.all (ProductRef.ok A left reach b c D base s Y) = true)
    (run : ChopLT.Good t (rs.map (ProductRef.column s base)))
    (coverage : rs.map ProductRef.k = List.range' lo k) :
    Interval (ProductRef.result A left index D s Y V) lo k := by
  intro j hlo hhi
  have mem : j ∈ rs.map ProductRef.k := by
    rw [coverage]
    exact List.mem_range'_1.mpr ⟨hlo,hhi⟩
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp mem
  exact productRef_sound hl hr hy hY checks run hr'

theorem productGap_regularPart (base : Den) (s : Nat) :
    Den.regularPart (productGap base s) = Den.regularPart base := by
  simp [Den.regularPart, productGap, changeDen, Den.times]

def ProductRef.okShared (_A : Bank) (left : RowTarget) (reach : Nat)
    (b c : Bound) (D base : Den) (s : Nat → Nat) (a : Code) (Y : LimitRow)
    (r : ProductRef w n V) : Bool :=
  let gap := productGap base (s r.k)
  let g : Grid := ⟨w,n,1+gap.pole⟩
  D.fits gap (left.den.times (changeDen (s r.k))) &&
    Nat.beq gap.pole ((left.den.times (changeDen (s r.k))).pole) &&
    Nat.ble g.q reach && Nat.ble g.q r.reach &&
    room g b r.bound c left.jets.length && targetFromGap w n a Y r.k c r.target

theorem productRef_shared {A : Bank} {left : RowTarget} {index : Nat → Nat} {reach N : Nat}
    {b c : Bound} {D base : Den} {s : Nat → Nat} {Y : LimitRow} {t : Tree}
    {rs : List (ProductRef w n V)} {a : Code}
    (hl : left.Aligned index t) (hr : left.Accepted index t ⟨w,n,reach⟩ b)
    (ha : Reads ⟨w,n,1⟩ a ((Den.regularPart base).pol A))
    (hy : Y.n < 2^10) (hY : checkRowColumns N Y = true)
    (checks : rs.all (ProductRef.okShared A left reach b c D base s a Y) = true)
    (run : ChopLT.Good t (rs.map (ProductRef.column s base)))
    {r : ProductRef w n V} (mem : r ∈ rs) :
    ProductRef.result A left index D s Y V r.k := by
  have ho := List.all_eq_true.mp checks r mem
  simp only [ProductRef.okShared, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ho
  obtain ⟨⟨⟨⟨⟨hfit,hpole⟩,hleft⟩,hright⟩,hroom⟩,hgoal⟩ := ho
  refine ⟨productGap base (s r.k),hfit,?_⟩
  rw [← hpole]
  have he := split_regular A (productGap base (s r.k))
  rw [productGap_regularPart] at he
  have ht := targetFromGap_sound he ha hy hY hgoal
  exact (checkedReuse hl hr r.read hleft hright ht hroom run
    (List.mem_map.mpr ⟨r,mem,rfl⟩)).sound

/-- Every linked output in the interval uses the same proved regular cofactor. -/
theorem productIntervalShared {A : Bank} {left : RowTarget} {index : Nat → Nat}
    {reach N lo k : Nat} {b c : Bound} {D base : Den} {s : Nat → Nat} {Y : LimitRow}
    {t : Tree} {rs : List (ProductRef w n V)} {a : Code}
    (hl : left.Aligned index t) (hr : left.Accepted index t ⟨w,n,reach⟩ b)
    (ha : Reads ⟨w,n,1⟩ a ((Den.regularPart base).pol A))
    (hy : Y.n < 2^10) (hY : checkRowColumns N Y = true)
    (checks : rs.all (ProductRef.okShared A left reach b c D base s a Y) = true)
    (run : ChopLT.Good t (rs.map (ProductRef.column s base)))
    (coverage : rs.map ProductRef.k = List.range' lo k) :
    Interval (ProductRef.result A left index D s Y V) lo k := by
  intro j hlo hhi
  have mem : j ∈ rs.map ProductRef.k := by
    rw [coverage]
    exact List.mem_range'_1.mpr ⟨hlo,hhi⟩
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp mem
  exact productRef_shared hl hr ha hy hY checks run hr'

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
