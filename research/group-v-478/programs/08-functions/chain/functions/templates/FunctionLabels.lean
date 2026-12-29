/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndFunctions
public import @@NS@@.EndExt
public import QED.FourLoop.GroupV.Path.Base
public import QED.FourLoop.GroupV.Relations.TargetLimit
public import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# The numbered functions as combinations of the integrals of the hosts

@@if squares@@
Each of the @@NF@@ functions is an integral of a host, or a sum of such integrals with powers of `z`,
times the factor `half`.
@@else@@
Each of the @@NF@@ functions is an integral of a host, or half a sum of such integrals with powers of
`z`.
@@fi@@
-/

open Finset Filter Topology QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert (Side Poly)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.@@PART@@

/-- The label of the function `j` belongs to a host. -/
def isHostFunction (j : ℕ) : Bool := Nat.blt (fnKey j / 16 ^ 14) 17

/-- The row of `endRows` for a function with a numerator. -/
def numeratorRow (j : ℕ) : ℕ × ℕ × List (ℕ × ℕ × ℤ) :=
  (endRows.find? fun r => Nat.beq r.2.1 (fnKey j)).getD (0, 0, [])

/-- The function `j` times `dnOf j` as labels of the hosts: label, power of `z`, coefficient. -/
def hostTerms (j : ℕ) : List (ℕ × ℕ × ℤ) :=
    bif isHostFunction j then [(fnKey j, 0, 1)] else (numeratorRow j).2.2

@@if squares@@
/-- The denominator of the function `j` in terms of the integrals of the hosts: `1`, or `2` with a
numerator, or `4` with a squared numerator. -/
def hostDenominator (j : ℕ) : ℕ :=
  bif isHostFunction j then 1 else bif noSquare j then 2 else 4

@@else@@
/-- The denominator of the function `j` in terms of the integrals of the hosts: `1` or `2`. -/
def hostDenominator (j : ℕ) : ℕ := bif isHostFunction j then 1 else 2

@@fi@@
@@if squares@@
/-- The denominator is positive. -/
theorem hostDenominator_pos (j : ℕ) : 0 < hostDenominator j := by
  unfold hostDenominator; cases isHostFunction j <;> cases noSquare j <;> decide

@@else@@
/-- The denominator is positive. -/
theorem hostDenominator_pos (j : ℕ) : 0 < hostDenominator j :=
    by unfold hostDenominator; cases isHostFunction j <;> decide

@@fi@@
@@if manyfunctions@@
/-- One pass over the table of the functions: the functions without a numerator are the entries of the
list `functions`, the others have the rows of `endRows`, both in the order of the table. -/
def sourcesOk : List (ℕ × Bool × ℤ) → List (ℕ × ℕ × List (ℕ × ℕ)) →
    List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) → Bool
  | [], _, _ => true
  | f :: F, P, R => bif Nat.blt (f.1 / 16 ^ 14) 17 then
      (match P with
        | [] => false
        | p :: P => Nat.beq p.1 f.1 && sourcesOk F P R)
    else
      (match R with
        | [] => false
        | r :: R => Nat.beq r.2.1 f.1 && sourcesOk F P R)

/-- After the pass each entry of the table has its place in one of the two lists. -/
theorem source_of_ok : ∀ {F : List (ℕ × Bool × ℤ)} {P : List (ℕ × ℕ × List (ℕ × ℕ))}
    {R : List (ℕ × ℕ × List (ℕ × ℕ × ℤ))}, sourcesOk F P R = true → ∀ f ∈ F,
    Nat.blt (f.1 / 16 ^ 14) 17 = true ∧ (∃ p ∈ P, p.1 = f.1) ∨
      Nat.blt (f.1 / 16 ^ 14) 17 = false ∧ ∃ r ∈ R, r.2.1 = f.1
  | [], _, _, _, f, hf => (List.not_mem_nil hf).elim
  | g :: F, P, R, h, f, hf => by
    cases hg : Nat.blt (g.1 / 16 ^ 14) 17 with
    | true =>
      match P, h with
      | [], h => simp only [sourcesOk, hg, Bool.cond_true, Bool.false_eq_true] at h
      | p :: P, h =>
        simp only [sourcesOk, hg, Bool.cond_true, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .inl ⟨hg, p, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1⟩
        · exact (source_of_ok h.2 f hf).imp_left fun h => ⟨h.1, h.2.imp fun _ h =>
            ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩
    | false =>
      match R, h with
      | [], h => simp only [sourcesOk, hg, Bool.cond_false, Bool.false_eq_true] at h
      | r :: R, h =>
        simp only [sourcesOk, hg, Bool.cond_false, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .inr ⟨hg, r, List.mem_cons_self, Nat.eq_of_beq_eq_true h.1⟩
        · exact (source_of_ok h.2 f hf).imp_right fun h => ⟨h.1, h.2.imp fun _ h =>
            ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩

/-- The table, the list `functions` and the rows `endRows` pass the comparison. -/
theorem sources_ok : sourcesOk fnTab functions endRows = true := by decide +kernel

/-- Each function is in the list `functions` or has a row in `endRows`. -/
theorem exists_source {j : ℕ} (hj : j < @@NF@@) :
    isHostFunction j = true ∧ (∃ p ∈ functions, p.1 = fnKey j) ∨
      isHostFunction j = false ∧ ∃ r ∈ endRows, r.2.1 = fnKey j :=
  source_of_ok sources_ok _ (mem_fnTab hj)

/-- Each function is an integral of a host or has a row in `endRows`. -/
theorem numeratorRow_mem (j : ℕ) (hj : j < @@NF@@) : isHostFunction j = true ∨
    numeratorRow j ∈ endRows ∧ (numeratorRow j).2.1 = fnKey j := by
  refine (exists_source hj).imp And.left fun h => ?_
  obtain ⟨r, hr, h1⟩ := h.2
  have h2 : (endRows.find? fun r => Nat.beq r.2.1 (fnKey j)).isSome :=
    List.find?_isSome.2 ⟨r, hr, by rw [h1, Nat.beq_refl]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
  rw [numeratorRow, hx, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some hx, Nat.eq_of_beq_eq_true
    (List.find?_some (p := fun r : ℕ × ℕ × List (ℕ × ℕ × ℤ) => Nat.beq r.2.1 (fnKey j)) hx)⟩

@@else@@
/-- Each function is an integral of a host or has a row in `endRows`. -/
theorem numeratorRow_mem : ∀ j < @@NF@@, isHostFunction j = true ∨ numeratorRow j ∈ endRows ∧
    (numeratorRow j).2.1 = fnKey j := by
  decide +kernel

@@fi@@
/-- The function `j` is the sum over `hostTerms j`, divided by the denominator. -/
theorem sum_hostTerms {j : ℕ} (hj : j < @@NF@@) {d z : ℝ} (hd : Irr d) (h0 : 0 < d) (hz : z ≤ 1) :
    ((hostTerms j).map fun u => (u.2.2 : ℂ) * (z :
        ℂ) ^ u.2.1 * prob.packVal 14 d z u.1).sum / hostDenominator j =
      (half j : ℂ) * probAll.packVal 14 d z (fnKey j) := by
  cases h : isHostFunction j with
  | true =>
    have h1 : fnKey j / 16 ^ 14 < 17 := Nat.blt_eq.mp h
@@if squares@@
    have h2 : half j = 1 := by
      change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1
      rw [h]; rfl
@@else@@
    have h2 : half j = 1 := by
      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1
      rw [h]; rfl
@@fi@@
    rw [hostTerms, hostDenominator, h, h2, val_host ⟨_, h1⟩ d z (fnKey j) rfl]
    simp
  | false =>
    obtain ⟨h1, h2⟩ := (numeratorRow_mem j hj).resolve_left (by rw [h]; exact Bool.false_ne_true)
@@if squares@@
    cases hs : noSquare j with
    | true =>
      have h3 : half j = 1 / 2 := by
        change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1 / 2
        rw [h, hs]; rfl
      rw [hostTerms, hostDenominator, h, hs, h3, ← h2, endRows_eq h1 hd h0 hz]
      simp only [Bool.cond_false, Bool.cond_true]
      push_cast; ring
    | false =>
      have h3 : half j = 1 / 4 := by
        change (bif isHostFunction j then (1 : ℝ) else bif noSquare j then 1 / 2 else 1 / 4) = 1 / 4
        rw [h, hs]; rfl
      rw [hostTerms, hostDenominator, h, hs, h3, ← h2, endRows_eq h1 hd h0 hz]
      simp only [Bool.cond_false]
      push_cast; ring

@@else@@
    have h3 : half j = 1 / 2 := by
      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1 / 2
      rw [h]; rfl
    rw [hostTerms, hostDenominator, h, h3, ← h2, endRows_eq h1 hd h0 hz]
    simp only [Bool.cond_false]
    push_cast; ring

@@fi@@
/-! ### On the mass shell -/

/-- The coefficient of the label `y` in the function `j` on the mass shell. -/
def shellCoefficient (j y : ℕ) : ℚ :=
  ((hostTerms j).map fun u => if u.1 = y then (u.2.2 : ℚ) else 0).sum / hostDenominator j

/-- On the mass shell the function `j` is the sum over the labels with the coefficients
`shellCoefficient j`. -/
theorem sum_shellCoefficient {j : ℕ} (hj : j < @@NF@@) {K : Finset ℕ}
    (hK : ∀ u ∈ hostTerms j, u.1 ∈ K) {d : ℝ}
    (hd : Irr d) (h0 : 0 < d) : ∑ y ∈ K, (shellCoefficient j y : ℂ) * Relations.val d y =
      (half j : ℂ) * probAll.packVal 14 d 1 (fnKey j) := by
  rw [← sum_hostTerms hj hd h0 le_rfl]
  simp only [shellCoefficient, Rat.cast_div, div_mul_eq_mul_div, ← sum_div, Rat.cast_natCast]
  congr 1
  generalize hostTerms j = l at hK
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, sum_add_distrib]
    rw [ih fun v hv => hK v (List.mem_cons_of_mem _ hv)]
    congr 1
    rw [sum_eq_single_of_mem u.1 (hK u List.mem_cons_self) fun y _ h => by
      rw [ite_eq_right (Ne.symm h)]; simp]
    simp [Relations.val]

/-! ### Below the mass shell -/

/-- The function `j` times `hostDenominator j`, as the path uses it. -/
def hostCombination (j : ℕ) : Side := (hostTerms j).map fun u => (u.1, [(u.2.1, 0, u.2.2)])

/-- The combination `hostCombination j` has the value of the function `j`. -/
theorem sideVal_hostCombination {j : ℕ} (hj : j < @@NF@@) {d z : ℝ} (hd : Irr d) (h0 : 0 < d)
    (hz : z ≤ 1) :
    Path.sideVal (hostCombination j) d z / hostDenominator j =
        (half j : ℂ) * probAll.packVal 14 d z (fnKey j) := by
  rw [← sum_hostTerms hj hd h0 hz, Path.sideVal, hostCombination, List.map_map]
  congr 2
  refine List.map_congr_left fun u _ => ?_
  simp [Path.pv, Poly.eval]

/-- The real part of the combination near dimension four. -/
theorem re_sideVal_hostCombination {j : ℕ} (hj : j < @@NF@@) {t : ℝ} (ht : 0 < t) : ∀ᶠ d in toFour,
    (Path.sideVal (hostCombination j) d (1 - t)).re / hostDenominator j =
      half j * (probAll.packVal 14 d (1 - t) (fnKey j)).re := by
  filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
  have h := congrArg Complex.re (sideVal_hostCombination hj h1 h2 (show 1 - t ≤ 1 by linarith))
  rwa [Complex.re_ofReal_mul, Complex.div_natCast_re] at h

/-- The test that a label belongs to a host and that its powers are in the range of a seed. -/
def isSeedLabel (κ : ℕ) : Bool := Nat.blt (κ / 16 ^ 14) 17 && (List.range 14).all fun a =>
  Nat.ble 1 (dgt κ a) && Nat.ble (dgt κ a) 14 && (Nat.blt a 11 || Nat.ble (dgt κ a) 6)

@@if manyfunctions@@
/-- The labels of the hosts in the table pass the test `isSeedLabel`. -/
theorem isSeedLabel_table : (fnTab.all fun f => !Nat.blt (f.1 / 16 ^ 14) 17 || isSeedLabel f.1) =
    true := by decide +kernel

/-- The labels on the right side of the rows pass the test `isSeedLabel`. -/
theorem isSeedLabel_rows : (endRows.all fun r => r.2.2.all fun u => isSeedLabel u.1) = true := by
  decide +kernel

/-- All labels in the combinations pass the test `isSeedLabel`. -/
theorem isSeedLabel_hostCombination (j : ℕ) (hj : j < @@NF@@) :
    (hostCombination j).all (fun u => isSeedLabel u.1) = true := by
  rw [hostCombination, List.all_map, hostTerms]
  cases h : isHostFunction j with
  | true =>
    have h1 := List.all_eq_true.1 isSeedLabel_table _ (mem_fnTab hj)
    rw [show Nat.blt (fnKey j / 16 ^ 14) 17 = true from h] at h1
    rw [Bool.not_true, Bool.false_or] at h1
    rw [Bool.cond_true, List.all_cons, List.all_nil, Bool.and_true]
    exact h1
  | false =>
    have h1 := (numeratorRow_mem j hj).resolve_left (by rw [h]; exact Bool.false_ne_true)
    exact List.all_eq_true.1 isSeedLabel_rows _ h1.1

@@else@@
/-- All labels in the combinations pass the test `isSeedLabel`. -/
theorem isSeedLabel_hostCombination : ∀ j < @@NF@@,
    (hostCombination j).all (fun u => isSeedLabel u.1) = true := by decide +kernel

@@fi@@
/-- All labels in the combinations are seeds of a host. -/
theorem seed_of_mem_hostCombination {j : ℕ} (hj : j < @@NF@@) : ∀ u ∈ hostCombination j, ∃ k : Fin 17,
    prob.Seed 14 k u.1 := by
  intro u hu
  have h := List.all_eq_true.1 (isSeedLabel_hostCombination j hj) u hu
  simp only [isSeedLabel, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.blt_eq, Nat.ble_eq] at h
  refine ⟨⟨_, h.1⟩, rfl, fun a ha => (h.2 a ha).1, fun a ha h1 => ?_⟩
  rw [sec_N ⟨_, h.1⟩] at h1
  exact (h.2 a ha).2.resolve_left (not_lt.2 h1)

/-- The place of the function `j` in the tables, for the test `extTest`. -/
def extensionWitness (j : ℕ) : ExtRef := bif isHostFunction j then
    .plain [functions.findIdx fun u => Nat.beq u.1 (fnKey j)]
  else .num (endRows.findIdx fun r => Nat.beq r.2.1 (fnKey j))

@@if manyfunctions@@
/-- The combinations pass the test `extTest`, each with its witness. -/
theorem extTest_hostCombination (j : ℕ) (hj : j < @@NF@@) :
    extTest (hostCombination j) (extensionWitness j) = true := by
  rcases exists_source hj with ⟨h, p, hp, h1⟩ | ⟨h, r, hr, h1⟩
  · have h2 : functions.findIdx (fun u => Nat.beq u.1 (fnKey j)) < functions.length :=
      List.findIdx_lt_length_of_exists ⟨p, hp, by rw [h1, Nat.beq_refl]⟩
    have h3 := Nat.eq_of_beq_eq_true
      (List.findIdx_getElem (p := fun u : ℕ × ℕ × List (ℕ × ℕ) => Nat.beq u.1 (fnKey j)) (w := h2))
    rw [length_functions] at h2
    simp [extTest, hostCombination, hostTerms, extensionWitness, h, List.getD_eq_getElem?_getD, h2,
      length_functions, h3]
  · have h2 : endRows.findIdx (fun r => Nat.beq r.2.1 (fnKey j)) < endRows.length :=
      List.findIdx_lt_length_of_exists ⟨r, hr, by rw [h1, Nat.beq_refl]⟩
    have h3 : endRows.getD (endRows.findIdx fun r => Nat.beq r.2.1 (fnKey j)) (0, 0, []) =
        numeratorRow j := by
      rw [numeratorRow, List.getD_eq_getElem?_getD, List.find?_eq_getElem?_findIdx]
    rw [show endRows.length = @@NROWS@@ by decide +kernel] at h2
    rw [extensionWitness, h, Bool.cond_false, extTest, h3, Nat.blt_eq.mpr h2, Bool.true_and,
      List.isPerm_iff]
    refine List.Perm.of_eq ?_
    rw [hostCombination, hostTerms, h, Bool.cond_false]
    generalize (numeratorRow j).2.2 = l
    induction l with
    | nil => rfl
    | cons u l ih => rw [List.map_cons, List.map_cons, ← ih]; rfl

@@else@@
/-- The combinations pass the test `extTest`, each with its witness. -/
theorem extTest_hostCombination : ∀ j < @@NF@@, extTest (hostCombination j) (extensionWitness j) =
    true := by decide +kernel

@@fi@@
end QED.FourLoop.GroupV.@@PART@@
