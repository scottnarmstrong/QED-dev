/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.SignedProof

/-! # Reading a signed integer once for use at multiple depths -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RowCert (Pol2 py)

noncomputable section

/-- The precomputed residue and the indicated bounds must agree with the source reading. -/
def compare (g : Grid) (b : Bound) (x : Nat) (a : Code) : Bool :=
  a.ok && Nat.ble a.B b.B && Nat.ble a.z b.z && Nat.beq (g.low a.x) (g.low x)

theorem compare_sound {g : Grid} {b : Bound} {x : Nat} {a : Code} {p : Pol2}
    (h : Reads g a p) (e : compare g b x a = true) : Reads g (b.code x) p := by
  simp only [compare, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at e
  obtain ⟨⟨⟨ha,hb⟩,hz⟩,he⟩ := e
  rw [g.low_eq, g.low_eq] at he
  apply read_mod (x := a.x) _ he
  intro hq _
  obtain ⟨u,hu,bu,eu⟩ := h hq ha
  exact ⟨u,hu,bu.mono hb hz le_rfl,eu⟩

/-- A precomputed signed integer may have extra high bits. -/
def checkNum (g : Grid) (b : Bound) (p : Nat × Nat) (u : Num) : Bool :=
  compare g b (residue g p) (u.read g)

theorem checkNum_sound {g : Grid} {b : Bound} {p : Nat × Nat} {u : Num}
    (e : checkNum g b p u = true) : Reads g (b.code (residue g p)) u.pol :=
  compare_sound (library.num_reads g u) e

/-- Decreasing the h depth preserves the modular reading and its two bounds. -/
theorem lower {w n r q : Nat} {c : Code} {p : Pol2}
    (le : q ≤ r) (h : Reads ⟨w,n,r⟩ c p) : Reads ⟨w,n,q⟩ c p := by
  intro hq hc
  obtain ⟨t,ht,bt,et⟩ := h (lt_of_lt_of_le hq le) hc
  have d : ((Grid.mk w n q).modulus : ℤ) ∣ (Grid.mk w n r).modulus := by
    have he (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft _
    simp only [Grid.modulus, Grid.size, he, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ le)
  exact low_reads (g := ⟨w,n,q⟩) (v := c) ((pow_dvd_pow py le).trans ht)
    (d.trans et) (fun i j _ => bt.abs i j) (fun i j _ hi => bt.degx i j hi) hq hc

/-- The same signed tip may be reused at a smaller depth, without decoding it again. -/
theorem reuse {w n r q : Nat} {b : Bound} {t : Nat × Nat} {p : Pol2}
    (le : q ≤ r) (h : Reads ⟨w,n,r⟩ (b.code (residue ⟨w,n,r⟩ t)) p) :
    Reads ⟨w,n,q⟩ (b.code (residue ⟨w,n,q⟩ t)) p := by
  apply read_mod (lower le h)
  apply Int.natCast_modEq_iff.mp
  refine Int.ModEq.trans ?_ (Signed.residue_value _ t.1 t.2).symm
  have d : ((Grid.mk w n q).modulus : ℤ) ∣ (Grid.mk w n r).modulus := by
    have he (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft _
    simp only [Grid.modulus, Grid.size, he, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ le)
  exact Int.modEq_iff_dvd.mpr (d.trans (Int.modEq_iff_dvd.mp
    (Signed.residue_value ⟨w,n,r⟩ t.1 t.2)))

/-- A signed dot with the asserted input readings and bounds satisfies the polynomial test. -/
structure Checked {α : Type} (g : Grid) (l : List α) (p v : α → Pol2) (u : Pol2) where
  a : Bound
  b : Bound
  c : Bound
  key : α → Nat
  x : α → Nat
  y : Nat
  left : Tree
  right : Tree
  layout : entries (Signed.unsigned g left) = l.map fun t => (key t, x t)
  left_ok : ∀ t ∈ l, Reads g (a.code (x t)) (p t)
  right_ok : ∀ t ∈ l, Reads g (b.code (residue g (get right (key t)))) (v t)
  result : Reads g (c.code y) u
  sizes : room g a b c l.length = true
  arithmetic : Signed.check left ⟨g.size, right, y⟩ = true

theorem Checked.sound {α : Type} {g : Grid} {l : List α} {p v : α → Pol2} {u : Pol2}
    (h : Checked g l p v u) : py ^ g.q ∣ (l.map fun t => p t * v t).sum - u :=
  dot_sound h.layout h.left_ok h.right_ok h.result h.sizes (Signed.of_check h.arithmetic)

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
