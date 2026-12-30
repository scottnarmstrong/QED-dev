/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastNative

/-! # A cut row can use the signed product integers themselves as its digit blocks -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

open Finset
open QED.Algebra.RowCert (Pol2)
open QED.Algebra.RatCert (Bd ev_ofDigits)
open QED.Algebra.RatCert.Replay

noncomputable section

def offset (g : Grid) := copies (2 ^ (g.w-1)) g.w (g.n * g.q)

/-- A wide block has one digit for every position of the multiplication grid. -/
def wide (g : Grid) (x : Nat) : DigitBlock :=
  let l := g.q.log2+1
  ⟨g.w,g.n,g.n.log2+1+l,l,g.low (x+offset g)⟩

private theorem rectangular (f : Nat → ℤ) (n q : Nat) :
    (∑ k ∈ range (n*q), f k) = ∑ j ∈ range q, ∑ i ∈ range n, f (n*j+i) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem width_bound {g : Grid} (hw : 0 < g.w) : 2^(g.w-1) < (2 : Nat)^g.w :=
  Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private theorem wide_eval (g : Grid) (x : Nat) (hw : 0 < g.w) :
    g.eval ((wide g x).pol 0 g.q) = ((wide g x).x : ℤ) - offset g := by
  have hx : (wide g x).x < 2 ^ (g.w * (g.n*g.q)) := by
    change g.low _ < _
    rw [g.low_eq, ← Nat.mul_assoc]
    have hm : g.modulus = 2 ^ (g.w * g.n * g.q) := Nat.one_shiftLeft _
    rw [hm]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hs := sum_packedLane g.w _ hx
  have hb := repEq _ _ (g.n*g.q) (width_bound hw)
  rw [offset, Grid.eval, DigitBlock.pol, ev_ofDigits, hb, ← hs]
  push_cast
  rw [← sum_sub_distrib, rectangular]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [DigitBlock.dig, wide, packedLane, Nat.zero_add, ← pow_mul,
    mul_add, pow_add, ← sub_mul]
  ring

theorem wide_reads (g : Grid) (x : Nat) (hw : 0 < g.w) :
    Reads g (Bound.code ⟨2^(g.w-1),g.n⟩ x) ((wide g x).pol 0 g.q) := by
  intro _ _
  refine ⟨_,by rw [sub_self]; exact dvd_zero _,?_,?_⟩
  · apply Bd.ofDigits
    intro i _ j _
    have hu : ((wide g x).x / 2 ^ (g.w * (g.n * (0+j) + i))) % 2^g.w < 2^(g.w-1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hw]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [DigitBlock.dig, wide, Bound.code] at hu ⊢
    rw [abs_le, show (2 : ℤ) ^ (g.w-1) = ((2 ^ (g.w-1) : ℕ) : ℤ) by norm_cast]
    omega
  · rw [wide_eval _ _ hw]
    change (g.modulus : ℤ) ∣ (g.low (x+offset g) : ℤ) - offset g - (x : ℤ)
    have hm := dvd_neg.mpr (g.low_dvd (x+offset g))
    push_cast at hm
    convert hm using 1
    ring

/-- The tight coefficient bound is inherited by the biased block on the same grid. -/
theorem wide_precise {g : Grid} {x h z : Nat} {p : Pol2}
    (hw : h+2 ≤ g.w) (hz : z ≤ g.n) (hn : 0 < g.n)
    (ht : Reads g (Bound.code ⟨2^h,z⟩ x) p) :
    Reads g (Bound.code ⟨2^h,z⟩ x) ((wide g x).pol 0 g.q) := by
  have hp : 0 < g.w := by omega
  intro hq ho
  have he := library.equal_sound ht (wide_reads g x hp) (by
    have hu : (2:Nat)^h < 2^(g.w-1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hv : (2:Nat)^h + 2^(g.w-1) < 2^g.w := by
      calc
        _ < 2^(g.w-1) * 2 := by omega
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp]
    simp [Grid.equal, Bound.code, hp, hn, hq, hz, Nat.one_shiftLeft, hv])
  obtain ⟨a,ha,ba,ea⟩ := ht hq ho
  refine ⟨a,?_,ba,ea⟩
  simpa only [sub_sub_sub_cancel_left] using dvd_sub ha he

/-- The cut coefficient used in a row can be defined from the same signed tip. -/
def toJet (g : Grid) (key : Nat) (t : Nat × Nat) : Jet :=
  ⟨key,wide g (residue g t),0,g.q⟩

theorem jet_read {g : Grid} {h z : Nat} {a : Tree} (ok : Good g h z a)
    (hw : h+2 ≤ g.w) (hn : 0 < g.n) (D : Den) (r key j : Nat) (hq : g.q ≤ D.pole+r+1) :
    Reads g (Bound.code ⟨2^h,z⟩ (residue g (get a j)))
      (((toJet g key (get a j)).num D r).pol) := by
  have hz := ok
  simp only [Good, valid, Bool.and_eq_true, Nat.ble_eq] at hz
  simp only [Jet.num, toJet, min_eq_left hq, Num.pol]
  exact wide_precise hw hz.1.2 hn (sound ok _)

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix.Direct

end
