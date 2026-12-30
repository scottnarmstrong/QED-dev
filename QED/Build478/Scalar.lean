/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Arithmetic
public import QED.Build478.Fetch

/-!
# Residues that can be reused at several depths

Only the modulus changes on shortening a column. A bound valid for all the stored
strips still bounds every strip in the shorter window.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open QED.Algebra.RowCert (Pol2 py)
open QED.Algebra.RatCert (Bd)
open Polynomial

noncomputable section

def short (g : Grid) (q : Nat) : Grid := ⟨g.w, g.n, q⟩

def Fits (g : Grid) (x b z : Nat) (p : Pol2) : Prop :=
  Reads g ⟨x, b, z, true⟩ p

theorem reduceDepth {g : Grid} {x b z : Nat} {p : Pol2} (h : Fits g x b z p)
    {q : ℕ} (hq : q ≤ g.q) : Fits (short g q) x b z p := by
  intro hq0 hv
  obtain ⟨t, ht, hb, he⟩ := h (lt_of_lt_of_le hq0 hq) rfl
  have hd : (↑(short g q).modulus : ℤ) ∣ ↑g.modulus := by
    have e (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := Nat.one_shiftLeft _
    simp only [Grid.modulus, e, Grid.size, short, Nat.cast_pow]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ hq)
  exact low_reads (g := short g q) (v := ⟨x, b, z, true⟩)
    ((pow_dvd_pow py hq).trans ht) (hd.trans he)
    (fun i j _ => hb.abs i j) (fun i j _ => hb.degx i j) hq0 hv

def inside (g : Grid) (b z : Nat) (x : Num) : Bool :=
  let v := x.read g
  v.ok && Nat.ble v.B b && Nat.ble v.z z

theorem inside_fits {g : Grid} {b z : Nat} {x : Num} (h : inside g b z x = true) :
    Fits g (residue g x) b z x.pol := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq] at h
  intro hq _
  obtain ⟨t, ht, hb, he⟩ := library.num_reads g x hq h.1.1
  exact ⟨t, ht, hb.mono h.1.2 h.2 le_rfl, he⟩

theorem fits_change {g : Grid} {a : Code} {x : ℕ} {p : Pol2}
    (ha : Reads g a p) (ho : a.ok = true) (he : a.x = g.low x) :
    Fits g x a.B a.z p := by
  intro hq _
  obtain ⟨t, ht, hb, hw⟩ := ha hq ho
  rw [he] at hw
  exact ⟨t, ht, hb, by simpa using dvd_sub hw (g.low_dvd x)⟩

theorem fits_mul {g : Grid} {a b z x y u : Nat} {p r : Pol2}
    (ha : Fits g a b z p) (hx : Fits g x y u r) :
    Fits g (Nat.mul a x) (g.q * min z u * b * y) (z + u - 1) (p * r) :=
  fits_change (library.mul_reads ha hx) rfl rfl

theorem fits_add {g : Grid} {a b z x y : Nat} {p r : Pol2}
    (ha : Fits g a b z p) (hx : Fits g x y z r) :
    Fits g (Nat.add a x) (b + y) z (p + r) := by
  have e := fits_change (add_reads ha hx) rfl (x := a + x) rfl
  simpa only [Code.add, max_self, Nat.add_eq] using e

theorem fits_zero (g : Grid) (z : Nat) : Fits g 0 0 z 0 := by
  intro _ _
  exact ⟨0, by simp, Bd.zero _ _ _, by simp [Grid.eval]⟩

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
