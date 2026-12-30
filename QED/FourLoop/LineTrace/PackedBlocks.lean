/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedFactors

/-! # From the lanes of the jobs to the sum of a block

The instructions give the array of a block as a list `J` of pairs: a sign and a number `T` that is
added to the keys. For every function of key and value, the sum over the array is the sum over the
pairs. From this one statement follow the exact sum, the size of the digits, and the keys. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-- The array `z` has the lanes of the pairs `J`; `x` are the two arrays of the block, for the two
signs. -/
def Lanes (x : Bool → ℕ) (J : List (Bool × ℕ)) (z : ℕ) : Prop :=
  ∀ {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M), (∀ k, G k 0 = 0) →
      laneSum (fun l => G (key l) (value l)) z =
    (J.map fun j => laneSum (fun l => G (key l + j.2) (value l)) (x j.1)).sum

variable {x : Bool → ℕ} {J : List (Bool × ℕ)} {z : ℕ}

/-- **The sum of the array.** -/
theorem Lanes.arr (h : Lanes x J z) : arr 0 z = (J.map fun j => PackedSound.arr j.2 (x j.1)).sum :=
  h (fun k v => (Finsupp.single k (dec PackedTest.bd 7 v) : ℕ →₀ ℤ[X])) fun k => by
    rw [dec_zero bd_pos, Finsupp.single_zero]

/-- A property of key and value that holds for the lanes of all pairs. -/
theorem Lanes.all (h : Lanes x J z) {Q : ℕ → ℕ → Prop} (hQ : ∀ j ∈ J, ∀ i, value (lane (x j.1) i) ≠
    0 →
    Q (key (lane (x j.1) i) + j.2) (value (lane (x j.1) i))) (i : ℕ) (hi : value (lane z i) ≠ 0) :
    Q (key (lane z i)) (value (lane z i)) := by
  classical
  let G (k v : ℕ) : ℕ := if v ≠ 0 ∧ ¬ Q k v then 1 else 0
  have h1 := h G fun k => ite_eq_right fun h => h.1 rfl
  have h2 : (J.map fun j => laneSum (fun l => G (key l + j.2) (value l)) (x j.1)).sum = 0 := by
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
    refine sum_eq_zero fun i _ => ite_eq_right fun h => ?_
    exact h.2 (hQ j hj i h.1)
  rw [h2, laneSum, sum_eq_zero_iff] at h1
  by_cases hz : i < z
  · by_contra hc
    have h3 := h1 i (mem_range.mpr hz)
    rw [show G _ _ = 1 from ite_eq_left ⟨hi, hc⟩] at h3
    exact one_ne_zero h3
  · rw [lane, (lt_iff_lanes w_pos).mp (lt_self z) i (by omega)] at hi
    exact absurd value_zero hi

/-- **The size of the digits.** -/
theorem Lanes.dig {B d : ℕ} (h : Lanes x J z) (hx : ∀ b, Dig B d (x b)) : Dig B d z := by
  intro i
  by_cases hi : value (lane z i) = 0
  · rw [pv, hi, dec_zero bd_pos]; exact bdd_zero _ _
  · exact h.all (Q := fun _ v => Bdd B d (dec PackedTest.bd 7 v)) (fun j _ i _ => hx j.1 i) i hi

/-- **The keys.** -/
theorem Lanes.keys {P : ℕ → Prop} (h : Lanes x J z) (hx : ∀ j ∈ J, Keys P j.2 (x j.1)) (i : ℕ) :
    KeyOk P (lane z i) :=
  fun hi => h.all (Q := fun k _ => P k) (fun j hj i hi => hx j hj i hi) i hi

/-- The sign of a job as a factor. -/
noncomputable def sgn (b : Bool) : ℤ[X] := if b then 1 else -1
/-- Adding a number to all keys. -/
noncomputable def up (T : ℕ) (f : ℕ →₀ ℤ[X]) : ℕ →₀ ℤ[X] := f.mapDomain (· + T)
theorem arr_up (T x : ℕ) : arr T x = up T (arr 0 x) := by
  rw [PackedSound.arr, PackedSound.arr, laneSum, laneSum, up,
      ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain.addMonoidHom_apply, rec1, rec1, Finsupp.mapDomain_single, add_zero]
theorem up_up (S T : ℕ) (f : ℕ →₀ ℤ[X]) : up S (up T f) = up (T + S) f := by
  rw [up, up, up, ← Finsupp.mapDomain_comp]
  congr 1
  funext k
  exact Nat.add_assoc _ _ _

/-- **A block with a factor.** `x0` are the lanes of the block, `y b` the lanes with the factor `F`
or `-F`: the sum of the array is `F` times the signed sum of the block at the keys of the jobs. -/
theorem Lanes.block {y : Bool → ℕ} (h : Lanes y J z) {F : ℤ[X]} {x0 : ℕ} (hy : ∀ b a,
    PackedSound.arr a (y b) =
    (sgn b * F) • PackedSound.arr a x0) : PackedSound.arr 0 z =
        F • (J.map fun j => sgn j.1 • up j.2 (PackedSound.arr 0 x0)).sum := by
  rw [h.arr, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [hy, arr_up, Function.comp, smul_smul, mul_comm]

/-- The two arrays of an instruction with the test of its term. -/
theorem two_arrays {N n b R p r b0 D0 x0 : ℕ} (hp : p < 2 ^ 66) (hr : r < 2 ^ 66) (hn : n ≤ N)
    (hx : x0 < 2 ^ (PackedTest.w * n))
    (hb : b < 30) (hd : Dig (2 ^ b0) D0 x0) (h : PackedTest.room b R p r b0 D0 1 = true) :
    let y (s : Bool) := if s then PackedTest.scale N p r n x0 else PackedTest.scale N r p n x0
    (∀ s, Dig (cap b R) 6 (y s)) ∧ ∀ s a, arr a (y s) = (sgn s * dif p r) • arr a x0 := by
  have h' : PackedTest.room b R r p b0 D0 1 = true := by
    rw [← h, PackedTest.room, PackedTest.room, show Nat.add (PackedTest.norm r) (PackedTest.norm p)
        = Nat.add (PackedTest.norm p) (PackedTest.norm r) from Nat.add_comm _ _,
      show Nat.lor r p = Nat.lor p r from Nat.lor_comm _ _]
  have h1 := (scale_spec hp hr hn hx).room hx hb hd h
  have h2 := (scale_spec hr hp hn hx).room hx hb hd h'
  refine ⟨fun s => ?_, fun s a => ?_⟩
  · cases s
    · exact h2.1
    · exact h1.1
  · cases s
    · change arr a (PackedTest.scale N r p n x0) = _
      rw [h2.2, dif_neg, sgn, ite_eq_right Bool.false_ne_true, neg_one_mul]
    · change arr a (PackedTest.scale N p r n x0) = _
      rw [h1.2, sgn, ite_eq_left rfl, one_mul]

end QED.FourLoop.LineTrace.PackedSound
