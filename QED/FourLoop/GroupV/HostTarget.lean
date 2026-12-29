/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetTerms
public import QED.FourLoop.GroupV.Hosts
public import QED.FourLoop.GroupV.Relations.TargetLimit

/-!
# A stored target on the 17 hosts, and the table of the traces

The terms of a set on the hosts add up to a combination of labels (`IsStoredSum`). A stored target
has a coefficient for each packed label, sixteen times the coefficient in this sum. If the stored
target passes the test `IsStoredSum`, the set has a table of integrals whose sum is the sum of the
stored target (`exists_table_of_target`).
-/

open Finset QED.DimReg.GaussCert
open QED.Algebra.CompactCert (dgt)

@[expose] public section

namespace QED.FourLoop.GroupV

open Word

/-! ### Labels -/

/-- **All labels of the hosts** with exponents of at most zero for the last three variables. -/
noncomputable def hostLabels : Finset ℕ := by
  classical exact (range (17 * 16 ^ 14)).filter Relations.LabOk

/-- The members of `hostLabels` are the labels that satisfy `Relations.LabOk`. -/
theorem mem_hostLabels {y : ℕ} : y ∈ hostLabels ↔ Relations.LabOk y := by
  classical
  rw [hostLabels, mem_filter, mem_range]
  refine and_iff_right_of_imp fun h => ?_
  have := h.1
  omega

/-- The powers of a packed label. -/
def labelPowers (y : ℕ) : Fin (4 + 7 + 3) → ℤ := fun i => (dgt y i : ℤ) - 6

/-- A polynomial in `d - 4` with real values, given by its list of coefficients. -/
def realPolynomial (P : List ℤ) (e : ℝ) : ℝ := P.foldr (fun x y => x + e * y) 0

/-- The polynomial `realPolynomial` as a complex number. -/
theorem ofReal_realPolynomial (P : List ℤ) (e : ℝ) :
    ((realPolynomial P e : ℝ) : ℂ) = Relations.ev P (e : ℂ) := by
  induction P with
  | nil => simp [realPolynomial, Relations.ev]
  | cons x P ih =>
    change ((x + e * realPolynomial P e : ℝ) : ℂ) = x + e * Relations.ev P (e : ℂ)
    rw [← ih]; push_cast; ring

/-! ### The hosts -/

/-- Equality of stored lines is decidable. -/
private instance : DecidableEq Var := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b ∧ x.u = y.u ∧ x.v = y.v) (by cases x; cases y; simp)

/-- The stored hosts pass the finite test of a host. -/
theorem isWordSector_hosts (k : Fin 17) :
    IsWordSector 7 3 (prob.sec k) (hostPhotons k) (hostLineOrder k) := by
  obtain ⟨h1, h2, h3, h4⟩ := hostPhotons_spec k
  have a : ∀ k : Fin 17, ∀ i : Fin 4, (prob.sec k).var i.val =
      ⟨0, 0, (List.range 5).map fun a => if a = i.val then 1 else 0,
        (List.range 5).map fun a => if a = i.val then 1 else 0⟩ := by decide +kernel
  have b : ∀ k : Fin 17, ∀ j : Fin 7,
      let u := (List.ofFn fun i : Fin 4 => if i ∈ hostPhotons k j then (1 : ℤ) else 0) ++ [1]
      (prob.sec k).var (4 + j.val) = ⟨1, 0, u, u⟩ := by decide +kernel
  exact ⟨sec_K k, h1, h2, h3, h4, a k, b k⟩

/-- The scalar products of the momenta on the stored hosts. -/
noncomputable def hostDots (k : Fin 17) := sectorDots 7 3 (prob.sec k) (scal k) 1

/-- **The value of a packed label is the value of the label with its powers.** -/
theorem labelValue_labelPowers {y : ℕ} {k : Fin 17} (h : y / 16 ^ 14 = (k : ℕ)) (d : ℝ) :
    labelValue (sectorForm 7 3 (prob.sec k) 1) d (labelMonomial (labelPowers y)) =
      Relations.val d y := by
  have h1 := labelValue_eq_val (q := 7) (M := 3) 0 (-1) hosts k d 1 (labelPowers y) (sec_N k)
    (by have h2 := sec_K k; have h3 := sec_N k; change (prob.sec k).N + (prob.sec k).M = 14 at h2
        change (prob.sec k).M = 3; omega) (sq_prob 1 |>.trans (by norm_num))
  refine h1.trans ?_
  rw [Relations.val, Prob.packVal_eq (P := prob) (k := (k : ℕ)) (sec_K k) h]
  rfl

/-! ### The target -/

/-- **The part of a stored target on the host `k`**, divided by `16`. The coefficient of the label
`y ∈ K` is `num y / den y`, both polynomials in `d - 4`. -/
noncomputable def targetOnHost (K : Finset ℕ) (num den : ℕ → List ℤ) (k : Fin 17) (d : ℝ) :
    LabelSum (4 + 7 + 3) :=
  ∑ y ∈ K with y / 16 ^ 14 = (k : ℕ),
    (realPolynomial (num y) (d - 4) / realPolynomial (den y) (d - 4) / 16) •
      labelMonomial (labelPowers y)

/-- **The table of a set from its terms and a stored target.** If the terms `C` on the hosts stand
for the set `s`, and the stored target passes the test `IsStoredSum`, then a table of integrals
agrees with the words of the set, and sixteen times its sum is the stored target, up to the factor
in front of the terms. -/
theorem exists_table_of_target {s : SetIndex} {C : List (Fin 17 × ReadingTerm)}
    (hC : RepresentsSet s C) {K : Finset ℕ} {num den : ℕ → List ℤ}
    (hK : ∀ y ∈ K, y / 16 ^ 14 < 17)
    (hS : IsStoredSum hostPhotons hostDots C (targetOnHost K num den)) :
    ∃ (P : ValueTable) (X : ℝ → ℂ), P.Agrees wickWords s ∧
      (∀ d, P.sum d = ((24 * normFactor d * (8 * (d - 1) * (d - 2))⁻¹ : ℝ) : ℂ) * X d) ∧
      ∀ d : ℝ, 16 * X d = ∑ y ∈ K, Relations.ev (num y) ((d : ℂ) - 4) / Relations.ev (den y)
          ((d : ℂ) - 4) *
        Relations.val d y := by
  obtain ⟨P, h3, h4⟩ := hC.exists_table (fun k => prob.sec k) 1 hostDots isWordSector_hosts
    fun k => isDotTable_sectorDots 7 3 prob k (scal k) rfl (sec_K k) (scalOk k) 1
  refine ⟨P, _, h3, h4 _ hS, fun d => ?_⟩
  have h0 (E : QED.DimReg.GaussForm 4 (4 + 7 + 3)) : labelValue E d 0 = 0 := by
    simpa using (labelValue_add_smul E d 0 0 0).2
  have hsum (E : QED.DimReg.GaussForm 4 (4 + 7 + 3)) (T : Finset ℕ)
      (f : ℕ → LabelSum (4 + 7 + 3)) :
      labelValue E d (∑ y ∈ T, f y) = ∑ y ∈ T, labelValue E d (f y) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [h0]
    | insert a T ha ih =>
      rw [sum_insert ha, sum_insert ha, (labelValue_add_smul E d _ _ 0).1, ih]
  have h5 (k : Fin 17) :
      labelValue (sectorForm 7 3 (prob.sec k) 1) d (targetOnHost K num den k d) =
        ∑ y ∈ K with y / 16 ^ 14 = (k : ℕ),
          Relations.ev (num y) ((d : ℂ) - 4) / Relations.ev (den y)
              ((d : ℂ) - 4) / 16 * Relations.val d y := by
    rw [targetOnHost, hsum]
    refine sum_congr rfl fun y hy => ?_
    rw [(labelValue_add_smul _ d (labelMonomial (labelPowers y)) 0 _).2,
      labelValue_labelPowers (mem_filter.1 hy).2]
    push_cast [ofReal_realPolynomial]
    rfl
  simp only [h5]
  rw [mul_sum, ← sum_fiberwise_of_maps_to (s := K) (t := range 17) (g := fun y => y / 16 ^ 14)
    fun y hy => mem_range.2 (hK y hy),
    sum_range fun k => ∑ y ∈ K with y / 16 ^ 14 = (k : ℕ), _]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

end QED.FourLoop.GroupV
