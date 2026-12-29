/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Units

/-!
# The photons and the lines as monomials

A run gives its polynomial up to a monomial in the labels.

* `monomial`: the monomial with given exponents; `baseExponents`: those of a run;
* `photonMonomial_eq`, `inv_prod_eq`: the photons and the lines as monomials;
* `listAt_one`: the value of the list with the single term `1`.
-/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

noncomputable section

/-- The number of the labels: four photons, seven electron lines and three further ones. -/
abbrev labelCount : ℕ := 4 + 7 + 3

/-- The variables of the runs: each is the inverse of twice a label. -/
abbrev runUnits : ℕ → (LabelSum labelCount)ˣ := runVar (two labelCount) (zVar labelCount)

/-- The monomial in the labels with the exponents `b`. -/
def monomial (b : ℕ → ℕ) :
    (LabelSum labelCount)ˣ := ((List.range 14).map fun i => zVar labelCount i ^ b i).prod

/-- The exponents of the photons `ph` and of the lines `base`. -/
def baseExponents (ph base : List ℕ) (i : ℕ) : ℕ := (if i ∈ ph then 1 else 0) + base.count i

/-- The monomial of a sum of exponents is the product. -/
theorem monomial_add (b c : ℕ → ℕ) : monomial (fun i => b i + c i) = monomial b * monomial c := by
  simp only [monomial, pow_add, List.prod_map_mul]

private theorem monomial_single {j : ℕ} (hj : j < 14) :
    monomial (fun i => if j = i then 1 else 0) = zVar labelCount j := by
  have : monomial (fun i => if j = i then 1 else 0) = ∏ i ∈ range 14, zVar labelCount i ^ (if j =
    i then 1 else 0) := rfl
  rw [this, prod_eq_single_of_mem j (mem_range.2 hj) fun i _ hi => by rw [ite_eq_right (Ne.symm hi),
    pow_zero], ite_eq_left rfl, pow_one]

/-- The product of the inverse lines `base` of a run as a monomial. -/
theorem inv_prod_eq (δ : LabelSum labelCount) (G : Gram) {base : List ℕ}
    (h : ∀ j ∈ base, j < 14) :
    (base.map (dataAt δ runUnits G).inv).prod = 2 ^ base.length * (monomial fun i =>
      base.count i : (LabelSum labelCount)ˣ) := by
  induction base with
  | nil => simp [monomial]
  | cons j l ih =>
    rw [List.forall_mem_cons] at h
    have h1 : (dataAt δ runUnits G).inv j = 2 * (zVar labelCount j : LabelSum labelCount) := by
      change (((runVar (two labelCount) (zVar labelCount) (j + 1))⁻¹ : (LabelSum labelCount)ˣ) :
        LabelSum labelCount) = _
      rw [runVar, mul_inv, inv_inv, inv_inv, Nat.add_sub_cancel, Units.val_mul, two_val]
    have h2 : (monomial fun i => (j :: l).count i) = (monomial fun i => l.count i) *
        zVar labelCount j := by
      rw [← monomial_single h.1, ← monomial_add]
      exact congrArg monomial (funext fun i => by simp [List.count_cons])
    rw [List.map_cons, List.prod_cons, ih h.2, h1, h2, List.length_cons, pow_succ, Units.val_mul]
    ring

/-- The label of the photons `ph` of a word as a monomial. -/
theorem photonMonomial_eq (v : List (Word.Point 4)) (ph : List ℕ)
    (h : ∀ i : Fin 4, Word.Point.photon i ∈ v ↔ i.val ∈ ph) (h4 : ∀ i ∈ ph, i < 4) :
    photonMonomial (q := 7) 3 v = (monomial fun i =>
      if i ∈ ph then 1 else 0 : (LabelSum labelCount)ˣ) := by
  have h1 (b : ℕ → ℕ) (n : ℕ) (hn : n ≤ 14) : ((((List.range n).map fun i =>
    zVar labelCount i ^ b i).prod : (LabelSum labelCount)ˣ) : LabelSum labelCount) =
      labelMonomial fun a : Fin labelCount => if a.val < n then (b a : ℤ) else 0 := by
    induction n with
    | zero => simp [labelMonomial, AddMonoidAlgebra.one_def]; rfl
    | succ n ih =>
      have h2 (m : ℕ) : ((zVar labelCount n ^ m : (LabelSum labelCount)ˣ) : LabelSum labelCount) =
          labelMonomial fun a : Fin labelCount => if a.val = n then (m : ℤ) else 0 := by
        rw [Units.val_pow_eq_pow_val]
        change (AddMonoidAlgebra.single _ _) ^ m = _
        rw [AddMonoidAlgebra.single_pow, one_pow, labelMonomial]
        congr 1
        funext a
        simp
      rw [List.range_succ, List.map_append, List.prod_append, Units.val_mul, ih (by omega),
        List.map_singleton, List.prod_singleton, h2, labelMonomial, labelMonomial, labelMonomial,
        AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext a
      simp only [Pi.add_apply]
      rcases lt_trichotomy a.val n with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.ne, ite_eq_left (by omega), add_zero]
      · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega), zero_add, h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [monomial, h1 _ 14 le_rfl, photonMonomial]
  congr 1
  funext a
  rw [ite_eq_left a.2]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp [h a]
    · have : (4 + a.val) ∉ ph := fun h => absurd (h4 _ h) (by omega)
      simp [this]
  · have : (4 + 7 + a.val) ∉ ph := fun h => absurd (h4 _ h) (by omega)
    simp [this]

private theorem lab_eq_one : lab (zVar labelCount) 28823037615171174 = 1 := by
  have h : ∀ i ∈ List.range 14, ((digitAt 28823037615171174 i : ℤ) - 6) = 0 := by decide +kernel
  rw [lab, List.prod_eq_one]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rw [h i hi, zpow_zero]

/-- The list with the single term `1` has the value `1`. In its key all exponents are zero. -/
theorem listAt_one (e : LabelSum labelCount) :
    listAt (zVar labelCount) e [(28823037615171174, [1])] = 1 := by
  simp [listAt, lab_eq_one, polyAt]

end

end QED.FourLoop.GroupV.TraceLabels

end
