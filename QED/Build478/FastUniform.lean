/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastWide
public import QED.Build478.ChopProof

/-! # A single signed tree for each cut row and each change column -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

open QED.Algebra.RowCert (Pol2)

noncomputable section

theorem tip_get (a : Tree) :
    ∀ p ∈ tips a, 0 < p.1 ∧ get a p.1 = p.2 := by
  induction a with
  | empty => simp [tips]
  | tip => simp [tips, get]
  | fork a b ha hb =>
    simp only [tips, List.mem_append, List.mem_map]
    rintro p (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · obtain ⟨hp,he⟩ := ha t ht
      constructor
      · exact Nat.mul_pos (by decide) hp
      · change get (.fork a b) (2*t.1) = t.2
        rw [get, ite_eq_right (by omega), ite_eq_left (by omega),
          show (2*t.1)/2 = t.1 by omega, he]
    · obtain ⟨hp,he⟩ := hb t ht
      constructor
      · exact Nat.succ_pos _
      · change get (.fork a b) (2*t.1+1) = t.2
        rw [get, ite_eq_right (by omega), ite_eq_right (by omega),
          show (2*t.1+1)/2 = t.1 by omega, he]

/-- Decode the arithmetic tree into row coefficients named by the original integral labels. -/
def row (g : Grid) (label : Nat → Nat) (a : Tree) : List Jet :=
  (tips a).map fun p => toJet g (label p.1) p.2

/-- The two mask tests at maximal depth suffice for each checked cell of a row. -/
def checked {w n d e q h z k u : Nat} {a b : Tree} {D : Den} {r : Nat}
    {label index : Nat → Nat} {v : Pol2} {c : Bound} {x : Nat}
    (ha : Good ⟨w,n,d⟩ h z a) (hb : Good ⟨w,n,e⟩ k u b)
    (hw : h+2 ≤ w) (hn : 0 < n) (hd : d ≤ D.pole+r+1) (hl : q ≤ d) (hr : q ≤ e)
    (hi : ∀ p ∈ tips a, index (label p.1) = p.1)
    (hv : Reads ⟨w,n,q⟩ (c.code x) v)
    (size : room ⟨w,n,q⟩ ⟨2^h,z⟩ ⟨2^k,u⟩ c (tips a).length = true)
    {cs : List Column} (run : ChopLT.run a cs = true)
    (mem : Column.mk (Grid.mk w n q).size b x ∈ cs) :
    Checked ⟨w,n,q⟩ (row ⟨w,n,d⟩ label a) (fun j => (j.num D r).pol)
      (fun j => decode ⟨w,n,e⟩ k u (get b (index j.key))) v where
  a := ⟨2^h,z⟩
  b := ⟨2^k,u⟩
  c := c
  key j := index j.key
  x j := residue ⟨w,n,q⟩ (get a (index j.key))
  y := x
  left := a
  right := b
  layout := by
    rw [entries_unsigned, row, List.map_map]
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_def, toJet, hi p hp, (tip_get a p hp).2]
  left_ok := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have he := jet_read ha hw hn D r (label p.1) p.1 hd
    rw [(tip_get a p hp).2] at he
    simp only [toJet, hi p hp, (tip_get a p hp).2]
    exact reuse hl he
  right_ok j _ := reuse hr (sound hb _)
  result := hv
  sizes := by simpa only [row, List.length_map] using size
  arithmetic := Signed.check_of_run ((ChopLT.run_eq a cs) ▸ run) _ mem

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

end
