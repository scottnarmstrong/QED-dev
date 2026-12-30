/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastRead

/-! # Bulk reading of signed residues from stored numerators -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

noncomputable section

/-- A stored numerator and the sign, shift and magnitude proposed for its reading. -/
structure Input where
  u : Num
  signShift : Nat
  magnitude : Nat

def Input.read (g : Grid) (b : Bound) (i : Input) : Bool :=
  Input.rec (fun u t x => checkNum g b (t,x) u) i

def checkInputs (g : Grid) (b : Bound) (l : List Input) : Bool :=
  List.rec true (fun i _ v => Input.read g b i && v) l

def Accepted (g : Grid) (b : Bound) (l : List Input) : Prop := checkInputs g b l = true

def Rejected (g : Grid) (b : Bound) (l : List Input) : Prop := checkInputs g b l = false

theorem Accepted.reads {w n r q : Nat} {b : Bound} {l : List Input}
    (h : Accepted ⟨w,n,r⟩ b l) (he : q ≤ r) {i : Input} (hi : i ∈ l) :
    Reads ⟨w,n,q⟩ (b.code (residue ⟨w,n,q⟩ (i.signShift,i.magnitude))) i.u.pol := by
  apply reuse he
  apply checkNum_sound
  change Input.read ⟨w,n,r⟩ b i = true
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    change (Input.read ⟨w,n,r⟩ b a && checkInputs ⟨w,n,r⟩ b l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hi with rfl | hl
    · exact ha
    · exact ih hb hl

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
