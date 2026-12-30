/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Records
public import QED.FourLoop.GroupV.Path.ValueTree
import QED.FourLoop.GroupV.Path.FactorTables
import QED.Algebra.RatCert.NumberLanes

/-!
# Transport of identical stored values between factor tables

Each masked place has zero exponent in every selected column. Outside the mask the
two factor charts give the same polynomial. A selection returns the entire key and
stored value, so agreement with the input list checks the numerators as well.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastEdges

open Filter FormC
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq)

noncomputable section

/-- The mask fits one word and covers each place where the charts differ. -/
def covers (m : ℕ) (c d : ℕ → ℕ) : Bool :=
  decide (m < 2 ^ 512) && (List.range 64).all fun j =>
    (factorPower m j == 31 || c j == d j)

/-- No power field in the value meets the mask repeated every 512 bits. -/
def avoids (m : ℕ) (v : StoredValue) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight v.x (nat_lit 64))
    (copies m (nat_lit 512) v.n)) (nat_lit 0)

private theorem copy_lane {m n i s : ℕ} (hm : m < 2 ^ s) (hi : i < n) :
    packedLane s (copies m s n) i = m := by
  have h : copies m s n < 2 ^ (s * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine lanes_eq (s := s) (f := packedLane s (copies m s n)) (g := fun _ => m)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ _ => hm) ?_ i hi
  rw [sum_packedLane s n h, repEq m s n hm]

private theorem clear_word {m : ℕ} {v : StoredValue} (hm : m < 2 ^ 512)
    (hv : avoids m v = true) {i : ℕ} (hi : i < v.n) :
    (columnAndPowers v.x i / 2 ^ 64) &&& m = 0 := by
  have hx : (v.x >>> 64) &&& copies m 512 v.n = 0 := Nat.eq_of_beq_eq_true hv
  refine Nat.eq_of_testBit_eq fun j => ?_
  have hmod (a n : ℕ) : Nat.mod a (twoPow n) = a % 2 ^ n := rfl
  have hent (a k : ℕ) : functionEntry a k = a >>> (512 * k) := rfl
  rw [columnAndPowers, hmod, hent]
  rw [Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j + 64 < 384
  · have hj' : j < 512 := by omega
    have hcopy := congrArg (fun t : ℕ => t.testBit j) (copy_lane hm hi)
    simp only [packedLane, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, hj', decide_true, Bool.true_and] at hcopy
    have hz := congrArg (fun t : ℕ => t.testBit (512 * i + j)) hx
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, hcopy] at hz
    rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight,
      show 512 * i + (j + 64) = 64 + (512 * i + j) by omega]
    exact hz
  · simp [hj]

private theorem same_denominator {A : Bank} {F G : ℕ → Factor} {c d : ℕ → ℕ}
    {m : ℕ} {v : StoredValue} (hc : Chart A F c) (hd : Chart A G d)
    (h : covers m c d = true) (hv : avoids m v = true) {i : ℕ} (hi : i < v.n)
    (x y : ℂ) (k : ℕ) :
    denominator F x y k (columnAndPowers v.x i / 2 ^ 64) =
      denominator G x y k (columnAndPowers v.x i / 2 ^ 64) := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  unfold denominator
  refine congrArg (fun z : ℂ => (k : ℂ) * z) (Finset.prod_congr rfl fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rcases h.2 j (List.mem_range.mpr hj') with hm | he
  · have hz := factorPower_eq_zero_of_land (clear_word h.1 hv hi) hm
    rw [factorPower] at hz
    rw [hz, pow_zero, pow_zero]
  · rw [← hc j hj', ← hd j hj', he]

/-- A stored value has the same meaning in charts differing only at unused places. -/
theorem transport {A : Bank} {F G : ℕ → Factor} {c d : ℕ → ℕ} {m k : ℕ}
    {l : Filter ℝ} {v : StoredValue} (hc : Chart A F c) (hd : Chart A G d)
    (h : covers m c d = true) (hv : avoids m v = true) (hp : HasValue l F k v) :
    HasValue l G k v := by
  refine hp.mono fun a b hab => hab.trans ?_
  unfold storedValueAt StoredValue.val
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [same_denominator hc hd h hv (Finset.mem_range.mp hi)]

/-- A selection can fail or return a label and its entire stored representation. -/
abbrev Lookup := ℕ → Option (ℕ × StoredValue)

/-- Each successful selection has its stated value in the receiving sector. -/
def Sound (l : Filter ℝ) (F : ℕ → Factor) (f : Lookup) : Prop :=
  ∀ i x, f i = some x → HasValue l F x.1 x.2

/-- Select a leaf if no exponent in it meets the mask. -/
def select (m : ℕ) (t : ValueTree) : Lookup := fun i =>
  let x := t.get i
  Bool.rec none (some x) (avoids m x.2)

/-- Even paths select on the left and odd paths on the right, dropping the first bit. -/
def branch (f g : Lookup) : Lookup := fun i =>
  Bool.rec (force (Nat.div i 2) g) (force (Nat.div i 2) f) (Nat.beq (Nat.mod i 2) 0)

/-- The checked exports of one predecessor supply every successful selection. -/
theorem select_sound {A : Bank} {F G : ℕ → Factor} {c d : ℕ → ℕ} {m : ℕ}
    {l : Filter ℝ} {t : ValueTree} {xs : List (ℕ × StoredValue)}
    (hc : Chart A F c) (hd : Chart A G d) (h : covers m c d = true)
    (ht : t.entries [] = xs) (hp : ∀ x ∈ xs, HasValue l F x.1 x.2) :
    Sound l G (select m t) := by
  intro i x hx
  have hi : t.get i ∈ xs := ht ▸ t.get_mem i
  simp only [select] at hx
  cases hv : avoids m (t.get i).2 with
  | false => rw [hv] at hx; cases hx
  | true =>
    rw [hv] at hx
    have he : t.get i = x := Option.some.inj hx
    subst x
    exact transport hc hd h hv (hp _ hi)

/-- A binary choice of two sound selections is sound. -/
theorem branch_sound {l : Filter ℝ} {F : ℕ → Factor} {f g : Lookup}
    (hf : Sound l F f) (hg : Sound l F g) : Sound l F (branch f g) := by
  intro i x hx
  rw [branch, force_eq, force_eq] at hx
  cases h : Nat.beq (Nat.mod i 2) 0 with
  | false => rw [h] at hx; exact hg _ _ hx
  | true => rw [h] at hx; exact hf _ _ hx

/-- Concatenating two lists of paths preserves their checked selections in order. -/
theorem combine {f : Lookup} {p q : List ℕ} {I J : List (ℕ × StoredValue)}
    (a : I.map some = p.map f) (b : J.map some = q.map f) :
    (I ++ J).map some = (p ++ q).map f := by
  rw [List.map_append, List.map_append, a, b]

/-- Equality of the selected pairs with the input list supplies every required input. -/
theorem inputs {l : Filter ℝ} {F : ℕ → Factor} {f : Lookup} {p : List ℕ}
    {I : List (ℕ × StoredValue)} (hf : Sound l F f) (hp : I.map some = p.map f) :
    ∀ x ∈ I, HasValue l F x.1 x.2 := by
  intro x hx
  have hm := List.mem_map_of_mem (f := some) hx
  rw [hp] at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  exact hf i x hi

/-- A sector whose inputs are exactly the successful selections has its stated outputs. -/
theorem linked {l : Filter ℝ} {F : ℕ → Factor} {t : ℕ → Template}
    {m : ℕ → MomentumChange} {q : ℕ → ZeroSector} {O I : List (ℕ × StoredValue)}
    {f : Lookup} {p : List ℕ} (hr : SectorResult F t m q O I)
    (ha : PathAssumptions l F t m q) (hf : Sound l F f) (hp : I.map some = p.map f) :
    ∀ x ∈ O, HasValue l F x.1 x.2 :=
  hr l ha (inputs hf hp)

end

end QED.FourLoop.GroupV.Path.FastEdges

end
