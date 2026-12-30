/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Rows
public import QED.FourLoop.GroupV.Path.UpperTests
public import QED.FourLoop.GroupV.Path.RowsFromRecords
public import QED.FourLoop.GroupV.Path.SectorSound
import QED.Algebra.RatCert.StoredSound

/-!
# Rows and solved labels from stored records

Charts identify the polynomials in a stored factor table with those in the
denominator bank. Exact value proofs and upper-row proofs certify the inputs
of an insertion. The position test checks a proposed permutation.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Pol2 ev py)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

theorem flat_prod {α β : Type} [Monoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).prod = (xs.map fun t => (f t).prod).prod := by
  induction xs <;> simp [*]

theorem flat_sum {α β : Type} [AddMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun t => (f t).sum).sum := by
  induction xs <;> simp [*]

theorem word_eval {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} (hc : Chart A F c)
    (k w : ℕ) (d z : ℝ) :
    atDZ ((fromWord c k w).pol A) d z = denominator F (z : ℂ) (shift d) k w := by
  simp only [atDZ, Den.pol, fromWord, map_mul, map_natCast, map_list_prod,
    List.map_flatMap, List.map_replicate, flat_prod, List.prod_replicate,
    denominator, List.map_map, Function.comp_def, map_pow]
  congr 1
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hc i (Finset.mem_range.mp hi)]

theorem value_record {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} (hc : Chart A F c)
    (D : Den) (v : StoredValue) (d z : ℝ) :
    value A (record c D v) d z = storedValueAt F v d z / atDZ (D.pol A) d z := by
  rw [storedValueAt, StoredValue.val, Finset.sum_div, value, sumFn, record, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Term.val, Pi.mul_apply, Term.coeff, Num.pol, ratio, times_pol]
  rw [show ∀ p q, atDZ (p * q) d z = atDZ p d z * atDZ q d z by
    intros; simp only [atDZ, map_mul], word_eval hc]
  simp only [atDZ, integral, shift, div_eq_mul_inv, mul_inv]
  ac_rfl

theorem known_of_value {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} {v : StoredValue} {k : ℕ}
    (hc : Chart A F c) (hv : HasValue toFour F k v) :
    Known A k (record c unit v) := by
  refine hv.mono fun d z h => ?_
  rw [value_record hc]
  simpa [integral, unit, Den.pol, atDZ] using h

theorem known_unit (A : Bank) (k : ℕ) : Known A k [⟨k, .one, unit⟩] := by
  apply gen_true
  intro d z
  simp [value, sumFn, Term.val, Term.coeff, ratio, Num.pol, Den.pol, atDZ, unit]

/-- Recover the source side from an exact multiplied identity, agreement of the packed sides,
and a permutation of all stored terms. Any changes of integral representatives require
a separate equality of side values. -/
theorem origin_of_general {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} (hc : Chart A F c)
    {S : Side} {U : UpperRow} {P : PackParams} {D : Den} {J : ℕ} {v : ℕ → StoredValue}
    (hs : sidesAgree P S U.side = true)
    (hD : ∀ d z, Path.pv U.factor d z = atDZ (D.pol A) d z)
    (hd : D.good A = true)
    (hu : Gen toFour fun d z => Path.pv U.factor d z * sideVal U.side d z =
      ∑ j ∈ Finset.range J, storedValueAt F (v j) d z)
    {ts : List Term}
    (hp : ((List.range J).flatMap fun j =>
      record c D (v j)).Perm ts) :
    Origin A S ts := by
  have hsum (d z : ℝ) : value A ts d z =
      (∑ j ∈ Finset.range J, storedValueAt F (v j) d z) / atDZ (D.pol A) d z := by
    unfold value sumFn
    rw [← (hp.map _).sum_eq, List.map_flatMap, flat_sum, Finset.sum_div,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl fun j _ => value_record hc D (v j) d z
  refine (hu.and (den_ne hd)).mono fun d z h => ?_
  rw [hsum, ← h.1, sideVal_eq_of_sidesAgree hs]
  rw [hD, mul_div_cancel_left₀ _ h.2]

/-- An exact polynomial identity identifies the upper multiplier on evaluation. -/
theorem expanded_factor {A : Bank} {D : Den} {U : UpperRow}
    (he : QED.Algebra.RatCert.polOf U.factor = D.pol A) (d z : ℝ) :
    Path.pv U.factor d z = atDZ (D.pol A) d z := by
  rw [atDZ, ← he, QED.Algebra.RatCert.ev_polOf]
  rfl

/-- Recover the side when the packed product form of the upper multiplier passes. -/
theorem origin_of_upper {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} (hc : Chart A F c)
    {S : Side} {U : UpperRow} {P : PackParams} {f : Cofactor} {J : ℕ} {v : ℕ → StoredValue}
    (hs : sidesAgree P S U.side = true) (hf : checkProductForm F P f U.factor = true)
    (hd : (fromWord c (cofactorInteger f) (cofactorPowers f)).good A = true)
    (hu : Gen toFour fun d z => Path.pv U.factor d z * sideVal U.side d z =
      ∑ j ∈ Finset.range J, storedValueAt F (v j) d z)
    {ts : List Term}
    (hp : ((List.range J).flatMap fun j =>
      record c (fromWord c (cofactorInteger f) (cofactorPowers f)) (v j)).Perm ts) :
    Origin A S ts := by
  refine origin_of_general hc hs (fun d z => ?_) hd hu hp
  exact (pv_eq_of_checkProductForm hf d z).trans (word_eval hc _ _ d z).symm

/-- An accepted position list with the stated lookups gives a permutation. -/
theorem order_sound {α : Type} {xs ys : List α} {p : List ℕ}
    (test : positions xs.length p = true) (link : p.map (fun i => xs[i]?) = ys.map some) :
    xs.Perm ys := by
  simp only [positions, Bool.and_eq_true, beq_iff_eq] at test
  have ht : (p.map fun i => 2 ^ i).sum + 1 = 2 ^ xs.length := by
    have he (i : ℕ) : Nat.shiftLeft 1 i = 2 ^ i := Nat.one_shiftLeft _
    simpa only [he, Nat.sub_add_cancel (Nat.two_pow_pos xs.length)] using
      congrArg (fun k : ℕ => k + 1) test.2
  obtain ⟨hn, hq⟩ := storedFunctions_range test.1 ht
  have hp : (List.range xs.length).Perm p := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range hn).mpr fun i => ?_
    rw [← List.mem_toFinset (l := p), hq, Finset.mem_range, List.mem_range]
  have hg : (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      exact List.getElem?_eq_getElem _
  have he := hp.map (fun i => xs[i]?)
  rw [hg, link] at he
  simpa using he.filterMap id

end

end QED.FourLoop.GroupV.Path.FormC

end
