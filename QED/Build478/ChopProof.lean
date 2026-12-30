/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastChop
public import QED.Build478.FastReuse

/-! # Clipping the left operand at the remaining precision preserves the signed test -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.ChopLT

noncomputable section

theorem mask_eq (n k : Nat) : ((2^n-1 : Nat) >>> k) = 2^(n-k)-1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp [show k+j < n ↔ j < n-k by omega]

theorem trimmed (g : Grid) (x y k : Nat) :
    ((x &&& ((g.modulus-1) >>> k)) * y) <<< k ≡ (x*y) <<< k [MOD g.modulus] := by
  have hm : g.modulus = 2^g.size := Nat.one_shiftLeft _
  rw [hm, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  apply Nat.ModEq.of_dvd _ (((Nat.mod_modEq x (2^(g.size-k))).mul_right y).mul_right' (2^k))
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem times_mod (g : Grid) (s x t y : Nat) :
    times g.modulus (g.modulus-1) s x t y ≡
    Signed.times g.modulus (g.modulus-1) s x t y [MOD g.modulus] := by
  have h := trimmed g x y ((s >>> 1) + (t >>> 1))
  dsimp only [times, Signed.times]
  cases Nat.beq (Nat.land s 1) (Nat.land t 1)
  · exact (congrArg (Nat.sub g.modulus) (low_eq g h)) ▸ Nat.ModEq.refl _
  · exact h

theorem sum_mod (g : Grid) (a b : Tree) :
    sum g.modulus (g.modulus-1) a b ≡
    Signed.sum g.modulus (g.modulus-1) a b [MOD g.modulus] := by
  induction a generalizing b with
  | empty => exact .refl _
  | tip s x =>
    cases b with
    | empty | fork => exact .refl _
    | tip t y => exact times_mod g s x t y
  | fork a c ha hc =>
    cases b with
    | empty | tip => exact .refl _
    | fork l r => exact (ha l).add (hc r)

theorem check_eq (a : Tree) (c : Column) : check a c = Signed.check a c := by
  rcases c with ⟨bits,b,z⟩
  let g : Grid := ⟨bits,1,1⟩
  have he : g.size = bits := by simp [g, Grid.size]
  rw [← he]
  exact congrArg (fun t => Nat.beq t z) (low_eq g (sum_mod g a b))

/-- Every clipped run can be used as the signed run on the original input readings. -/
theorem run_eq (t : Tree) (cs : List Column) : run t cs = Signed.run t cs := by
  induction cs with
  | nil => rfl
  | cons a l ih =>
    change (check t a && run t l) = (Signed.check t a && Signed.run t l)
    rw [check_eq, ih]

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.ChopLT

end
