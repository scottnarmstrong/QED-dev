/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Combine

/-! # Reusing the multiplier of a list of factors on different inputs -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.FastC

open Three
open QED.Algebra.RatCert.Replay

noncomputable section

def factorCode (g : Grid) (ids : List Nat) :=
  directScale g ⟨1,ids⟩ ⟨1,1,0,true⟩

def scaled (g : Grid) (k : Nat) (f x : Code) : Code :=
  ⟨g.low (Nat.mul f.x (Nat.mul k x.x)), Nat.mul f.B (Nat.mul k x.B),
    Nat.add f.z x.z, f.ok && x.ok⟩

theorem mod_right (g : Grid) (a b : Nat) : g.low (a * g.low b) = g.low (a * b) := by
  simp only [Grid.low_eq, Nat.mul_mod_mod]

theorem mod_left (g : Grid) (a b : Nat) : g.low (g.low a * b) = g.low (a * b) := by
  simp only [Grid.low_eq, Nat.mod_mul_mod]

theorem distribute (g : Grid) (k : Nat) (i : Nat) (f x : Code) :
    scaled g k (step g (bank.f i) f) x = step g (bank.f i) (scaled g k f x) := by
  simp only [scaled, step, Nat.mul_eq, Nat.add_eq, mod_left, mod_right, Nat.mul_assoc,
    Nat.add_assoc, Bool.and_assoc]

theorem scaled_eq (g : Grid) (k : Nat) (ids : List Nat) (x : Code) :
    scaled g k (factorCode g ids) x = directScale g ⟨k,ids⟩ x := by
  induction ids with
  | nil =>
    change scaled g k ⟨g.low (1*1), 1*1, 0, true⟩ x =
      ⟨g.low (k*x.x), k*x.B, x.z, x.ok⟩
    simp only [scaled, Nat.mul_eq, Nat.add_eq, mod_left, one_mul, zero_add, Bool.true_and]
  | cons i ids ih =>
    change scaled g k (step g (bank.f i) (factorCode g ids)) x =
      step g (bank.f i) (directScale g ⟨k,ids⟩ x)
    rw [distribute, ih]

def fastUp (k : Nat) (v : StoredValue) (i : Nat) (E K e : Den) (g : Grid) (x : Num) :=
  safe k && E.good bank && fastFit K e E && Nat.ble (5 + E.pole) g.q &&
    g.equal ((Num.slot v i).read g) (scaled g e.k (factorCode g e.ids) (x.read g))

theorem linked (k : Nat) (v : StoredValue) (i : Nat) (E K e : Den) (g : Grid) (x : Num)
    (h : fastUp k v i E K e g x = true) :
    Link.up bank K ⟨numbered k v i E, x, e, g⟩ = true := by
  apply link
  simp only [fastUp, normLink, Bool.and_eq_true, scaled_eq, directScale_eq] at *
  obtain ⟨⟨⟨⟨hk, he⟩, hf⟩, hq⟩, hx⟩ := h
  have hp := fastFit_sound he hf
  exact ⟨⟨⟨⟨⟨hk, he⟩, hp.1⟩, hp.2⟩, hq⟩, hx⟩

end

end QED.FourLoop.GroupV.Path.FormC.Trace.FastC

end
