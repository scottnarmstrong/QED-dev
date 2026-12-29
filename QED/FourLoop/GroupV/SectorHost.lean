/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordLines
public import QED.DimReg.GaussCert.Relation
import Mathlib.Data.List.GetD

/-!
# Stored sectors as hosts

The lines and the scalar products of a sector are stored as whole numbers. `IsWordSector` is the
finite test that its electron lines are lines of words; then the sector is a host
(`hasLines_sectorForm`), and its stored scalar products are those of its momenta
(`isDotTable_sectorDots`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set
open QED.DimReg.GaussCert (Sec Scal Prob Var)
open scoped Classical
open QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A stored sector with 4 photons, `q` electron lines and `M` numerators, at the point `t`. -/
def sectorForm (q M : ℕ) (S : Sec) (t : ℝ) : GaussForm 4 (4 + q + M) where
  B h := Matrix.of fun i j => ((S.var h).mat i j : ℝ) / 2
  m h := (S.var h).a + (S.var h).b * t

/-- The scalar products from the stored table of a sector. -/
def sectorDots (q M : ℕ) (S : Sec) (T : Scal) (t : ℝ) (i j : Fin 5) : MvPolynomial (Fin (4 + q +
    M)) ℝ :=
  MvPolynomial.C (-(T.at i j S.K / T.D) - ∑ b : Fin (4 + q + M), (T.at i j b / T.D : ℝ) *
      ((S.var b).a + (S.var b).b * t)) +
    ∑ b : Fin (4 + q + M), MvPolynomial.C (T.at i j b / T.D : ℝ) * MvPolynomial.X b

/-- The finite test for a stored host. -/
def IsWordSector (q M : ℕ) (S : Sec) (mask : Fin q → Finset Photon) (order : Fin q → ℕ) : Prop :=
  S.K = 4 + q + M ∧ Function.Injective mask ∧ (∀ j, (mask j).Nonempty) ∧ Function.Injective order ∧
  (∀ i j k, order i ≤ order j → order j ≤ order k → mask i ∩ mask k ⊆ mask j) ∧
  (∀ i : Fin 4, S.var i.val = ⟨0, 0, (List.range 5).map fun a => if a = i.val then 1 else 0,
      (List.range 5).map fun a => if a = i.val then 1 else 0⟩) ∧
  ∀ j : Fin q, let u := (List.ofFn fun i : Fin 4 => if i ∈ mask j then (1 : ℤ) else 0) ++ [1]
    S.var (4 + j.val) = ⟨1, 0, u, u⟩

/-- When both stored rows coincide, the form is their outer product. -/
private theorem secForm_equal_rows {q M : ℕ} (S : Sec) (t : ℝ) (b : Fin (4 + q + M))
    (a c : ℤ) (u : List ℤ) (w : Fin 5 → ℝ) (hb : S.var b = ⟨a, c, u, u⟩)
    (hu : ∀ i : Fin 5, (u.getD i 0 : ℝ) = w i) :
    (sectorForm q M S t).B b = Matrix.vecMulVec w w ∧ (sectorForm q M S t).m b = a + c * t := by
  constructor
  · apply Matrix.ext
    intro i j
    change ((S.var b).mat i j : ℝ) / 2 = w i * w j
    rw [hb]
    simp only [Var.mat, Int.cast_add, Int.cast_mul, hu]
    ring
  · simp [sectorForm, hb]

/-- The stored photon row is the coordinate vector of that photon. -/
private theorem stored_photon_row (i : Fin 4) (a : Fin 5) :
    (((List.range 5).map fun j => if j = i.val then (1 : ℤ) else 0).getD a.val 0 : ℝ) =
      (Pi.single i.castSucc 1 : Fin 5 → ℝ) a := by
  let u := (List.range 5).map fun j => if j = i.val then (1 : ℤ) else 0
  change (u.getD a.val 0 : ℝ) = _
  have ha : a.val < u.length := by simp [u]
  rw [List.getD_eq_getElem u 0 ha]
  dsimp only [u]
  simp only [List.getElem_map, List.getElem_range, Pi.single_apply]
  have he : a = i.castSucc ↔ a.val = i.val := Fin.ext_iff
  simp only [he]
  split_ifs <;> norm_num

/-- The stored electron row lists its mask and then the external coordinate. -/
private theorem stored_electron_row (T : Finset Photon) (a : Fin 5) :
    ((((List.ofFn fun i : Fin 4 => if i ∈ T then (1 : ℤ) else 0) ++ [1]).getD a.val 0 : ℤ) : ℝ) =
      momentumOf T a := by
  let u := List.ofFn fun i : Fin 4 => if i ∈ T then (1 : ℤ) else 0
  change ((u ++ [1]).getD a.val 0 : ℝ) = momentumOf T a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [lineOf_last]
    change ((u ++ [1]).getD 4 0 : ℝ) = 1
    rw [List.getD_eq_getElem (u ++ [1]) 0 (by simp [u]), List.getElem_append_right (by simp [u])]
    simp [u]
  · rw [lineOf_castSucc]
    change ((u ++ [1]).getD i.val 0 : ℝ) = _
    have hi : i.val < u.length := by simp [u]
    rw [List.getD_eq_getElem (u ++ [1]) 0 (by simp [u]; omega), List.getElem_append_left hi]
    simp only [u, List.getElem_ofFn]
    split_ifs <;> norm_num

/-- **A stored sector that passes the test has the lines of words.** -/
theorem hasLines_sectorForm (q M : ℕ) (S : Sec) (mask : Fin q → Finset Photon) (order : Fin q → ℕ)
    (h : IsWordSector q M S mask order) (t : ℝ) : HasLines (sectorForm q M S t) mask := by
  obtain ⟨_, hinj, hnonempty, horder, hshape, hph, hel⟩ := h
  refine ⟨?_, ?_, ?_, hinj, hnonempty, ⟨⟨order, horder⟩, hshape⟩⟩
  · intro b
    apply Matrix.ext
    intro i j
    change ((S.var b).mat j i : ℝ) / 2 = ((S.var b).mat i j : ℝ) / 2
    rw [Var.mat_comm]
  · intro i
    simpa using secForm_equal_rows S t (Fin.castAdd M (Fin.castAdd q i)) 0 0 _ _
      (hph i) (stored_photon_row i)
  · intro j
    simpa using secForm_equal_rows S t (Fin.castAdd M (Fin.natAdd 4 j)) 1 0 _ _
      (hel j) (stored_electron_row (mask j))

/-- Two coordinate vectors pick out a single matrix entry. -/
private theorem coordinate_product (i j a b : Fin 5) :
    (Pi.single i 1 : Fin 5 → ℝ) a * (Pi.single j 1 : Fin 5 → ℝ) b =
      if a.val = i.val ∧ b.val = j.val then 1 else 0 := by
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all

/-- The scalar check is the entrywise matrix identity before division by the common denominator. -/
private theorem stored_scalar_entry {q M : ℕ} {P : Prob} {k : ℕ} {T : Scal}
    (hL : P.L = 4) (hK : (P.sec k).K = 4 + q + M) (h : P.scalOk k T = true)
    (i j a b : Fin 5) :
    (∑ v : Fin (4 + q + M), (T.at i j v : ℝ) * ((P.sec k).var v).mat a b) +
      (if a.val = 4 ∧ b.val = 4 then 2 * (T.at i j (P.sec k).K : ℝ) else 0) =
      (T.D : ℝ) * ((if a.val = i.val ∧ b.val = j.val then 1 else 0) +
        if a.val = j.val ∧ b.val = i.val then 1 else 0) := by
  simp only [Prob.scalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      hL] at h
  have he := h.2 i i.isLt j j.isLt a a.isLt b b.isLt
  simp only [sumR_eq] at he
  rw [hK] at he ⊢
  simpa only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_zero,
    Int.cast_one, Int.cast_ofNat] using congrArg (fun x : ℤ => (x : ℝ)) he

/-- **The stored table of the scalar products of a sector is right** if it passes its test. -/
theorem isDotTable_sectorDots (q M : ℕ) (P : Prob) (k : ℕ) (T : Scal) (hL : P.L = 4)
    (hK : (P.sec k).K = 4 + q + M) (h : P.scalOk k T = true) (t : ℝ) :
    IsDotTable (sectorForm q M (P.sec k) t) (sectorDots q M (P.sec k) T t) := by
  intro i j
  have hD : (T.D : ℝ) ≠ 0 := by
    simp only [Prob.scalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1
  refine ⟨fun v => (T.at i j v : ℝ) / T.D, (T.at i j (P.sec k).K : ℝ) / T.D, ?_, rfl⟩
  apply Matrix.ext
  intro a b
  have hsum :
      (∑ v : Fin (4 + q + M), (T.at i j v : ℝ) / T.D * (((P.sec k).var v).mat a b / 2 : ℝ)) =
        (∑ v : Fin (4 + q + M), (T.at i j v : ℝ) * ((P.sec k).var v).mat a b) / ((T.D : ℝ) * 2) :=
            by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [div_mul_div_comm]
  have hext : (T.at i j (P.sec k).K : ℝ) / T.D * extSq 4 a b =
      (if a.val = 4 ∧ b.val = 4 then 2 * (T.at i j (P.sec k).K : ℝ) else 0) / ((T.D : ℝ) * 2) := by
    simp only [extSq, Matrix.single_apply, Fin.ext_iff, Fin.val_last, eq_comm (a := (4 : ℕ))]
    split_ifs
    · field_simp
    · simp
  simp only [symProd, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, sectorForm]
  rw [coordinate_product, coordinate_product, hsum, hext, ← add_div,
    stored_scalar_entry hL hK h i j a b]
  field_simp

end

end QED.FourLoop.GroupV.Word

end
