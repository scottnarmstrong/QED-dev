/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracExchange
public import QED.FourLoop.LoopB.LinkLoop

/-!
# Group IV(b): two changes of the momenta in the values

* `massWordVal_exchange`: the exchange of `k₀` and `k₁` takes the arrangement `2` to loops of the
  arrangement `0`;
* `tad_shift`: the shift `k₂ → k₂ - k₃` takes the tadpole on the line `k₂` to the line `k₂ - k₃`;
* `tad_sum`: the mass terms and the mass counterterm together are the tadpole of power `3`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector Matrix
open QED.DimReg.LineCone

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ lineV Free Off reg)

/-! ### The exchange -/

/-- The exchange of `k₀` and `k₁`. -/
def swp : Equiv.Perm (Fin (4 + 1)) := Equiv.swap 0 1

/-- The exchange in a momentum. -/
def exch (v : Mom) : Mom := v ∘ swp.symm

/-- The lines of the loops without `k₂`, with the lines of the inner photon. -/
def rowF : Fin 10 ↪ Fin 13 := ⟨![0, 1, 2, 3, 4, 5, 6, 7, 9, 12], by decide⟩

/-- The same lines after the exchange. -/
def rowF' : Fin 10 ↪ Fin 13 := ⟨![2, 1, 0, 3, 5, 4, 6, 9, 7, 12], by decide⟩

theorem swp_last : swp (Fin.last 4) = Fin.last 4 := by decide

theorem perm_sq : Frac.permM swp * Frac.permM swp = 1 := by
  ext i j
  have h : ∀ i j : Fin 5, (j = swp (swp i)) = (i = j) := by decide
  rw [Matrix.mul_apply, Finset.sum_eq_single (swp i) (fun k _ hk => by simp [Frac.permM, hk])
    (by simp), Matrix.one_apply]
  simp only [Frac.permM, of_apply, ite_true, one_mul, h]

/-- A determinant with integer entries. -/
theorem det_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, A i j = (B i j : ℝ)) (hB : B.det = 1 ∨ B.det = -1) : |A.det| = 1 := by
  have h1 : A = (Int.castRingHom ℝ).mapMatrix B := by ext i j; exact h i j
  rw [h1, ← RingHom.map_det]
  rcases hB with h2 | h2 <;> simp [h2]

theorem perm_det : |(loopBlock (Frac.permM swp)).det| = 1 :=
  det_cast _ (of fun i j => if j.castSucc = swp i.castSucc then 1 else 0) (fun i j => by
    simp only [loopBlock, Frac.permM, submatrix_apply, of_apply]
    split_ifs <;> simp) (.inr (by decide +kernel))

theorem row_exchange (i : Fin 10) :
    vecMulVec (vecU (rowF i) ᵥ* Frac.permM swp) (vecU (rowF i) ᵥ* Frac.permM swp) =
      vecMulVec (vecU (rowF' i)) (vecU (rowF' i)) := by
  have h : ∀ (i : Fin 10) (a b : Fin 5), (secU.var (rowF i)).u.getD (swp.symm a) 0 *
      (secU.var (rowF i)).u.getD (swp.symm b) 0 =
        (secU.var (rowF' i)).u.getD a 0 * (secU.var (rowF' i)).u.getD b 0 := by decide
  ext a b
  rw [Frac.vecMul_perm, vecMulVec_apply, vecMulVec_apply]
  change ((_ : ℤ) : ℝ) * ((_ : ℤ) : ℝ) = ((_ : ℤ) : ℝ) * ((_ : ℤ) : ℝ)
  exact_mod_cast h i a b

theorem mass_exchange (M : ℝ) (i : Fin 10) : massU M (rowF i) = massU M (rowF' i) := by
  have h : ∀ i : Fin 10, (secU.var (rowF i)).a = (secU.var (rowF' i)).a ∧
      (secU.var (rowF i)).b = (secU.var (rowF' i)).b := by decide
  rw [massU, massU, (h i).1, (h i).2]

theorem base_row : IsBase (loopPart (vecU ∘ rowF)) ![0, 2, 3, 6] := by
  rw [IsBase, det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, vecU, Var.vec, Sec.var, secU, rowF,
    outerVars, Fin.succAbove]

theorem base_row' : IsBase (loopPart (vecU ∘ rowF')) ![0, 2, 3, 6] := by
  rw [IsBase, det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, vecU, Var.vec, Sec.var, secU, rowF',
    outerVars, Fin.succAbove]

theorem wordCoef_mem (S : Subalgebra ℝ (Frac.Fld 4)) (E : Fin 3) (w : Fin 27)
    (h : ∀ v u : Mom, dotOf (Frac.dot (L := 4)) v u ∈ S) :
    wordCoef E w (Frac.dot (L := 4)) ∈ S := by
  refine list_sum_mem fun t ht => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
  exact mul_mem (intCast_mem _ _) (mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (h _ _) _)
    (pow_mem (h _ _) _)) (pow_mem (h _ _) _)) (pow_mem (h _ _) _)) (pow_mem (h _ _) _))

section Exchange

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (w : Fin 27)

include hM

theorem front_reg {S : Set (Fin 13)} (hS : ∀ i ∈ ([0, 1, 2, 4, 5] : List (Fin 13)), i ∈ S)
    (E : Fin 3) : front E w M ∈ reg vecU (massU M) S := by
  have hi (i : Fin 13) (h : i ∈ ([0, 1, 2, 4, 5] : List (Fin 13))) :
      (lineU M i)⁻¹ ∈ reg vecU (massU M) S := Frac.line_inv_mem (shell_lines hM).on (hS i h)
  rw [front]
  simp only [mul_inv]
  exact mul_mem (wordCoef_mem _ E w fun v u => Frac.dotV_reg S v u) (mul_mem (mul_mem (mul_mem
    (mul_mem (hi 0 (by simp)) (hi 1 (by simp))) (hi 2 (by simp))) (hi 4 (by simp)))
      (hi 5 (by simp)))

theorem cM_reg {S : Set (Fin 13)} (h3 : 3 ∈ S) (h12 : 12 ∈ S) :
    cM d M ∈ reg vecU (massU M) S := by
  have h1 : (lineU M 3)⁻¹ ∈ reg vecU (massU M) S := Frac.line_inv_mem (shell_lines hM).on h3
  have h2 : (lineU M 12)⁻¹ ∈ reg vecU (massU M) S := Frac.line_inv_mem (shell_lines hM).on h12
  have h3 (r : ℝ) : algebraMap ℝ (Frac.Fld 4) r ∈ reg vecU (massU M) S :=
    Subalgebra.algebraMap_mem _ r
  exact add_mem (mul_mem (h3 _) (mul_mem h1 h2)) (mul_mem (h3 _) (add_mem (mul_mem (h3 _)
    (mul_mem h1 (pow_mem h2 2))) (mul_mem (h3 _) (pow_mem h2 2))))

include hd hd0

/-- **The arrangement `2`** after the exchange of `k₀` and `k₁`. -/
theorem massWordVal_exchange {t : List (Factor Mom)}
    (ht : ∀ v, .prop v ∈ t → v = line 2 0 ∨ v = line 2 3 ∨ v = line 2 4) :
    massWordVal 2 w d M t = massWordVal 0 w d M (t.map (Factor.on exch)) := by
  have hR := Frac.fixExt_perm swp_last
  have hi : Function.Injective (Frac.substP (Frac.permM swp)) :=
    Frac.substP_injective hR hR perm_sq
  have hr (i : Fin 10) : rowF i ∈ Set.range rowF := ⟨i, rfl⟩
  have hx : front 2 w M * cM d M * wordQ d M t ∈ reg vecU (massU M) (Set.range rowF) := by
    refine mul_mem (mul_mem (front_reg hM w (fun i hi => ?_) 2) (cM_reg hM (hr 3) (hr 9)))
      (Frac.wordQ_reg fun v hv => ?_)
    · have h : ∀ i ∈ ([0, 1, 2, 4, 5] : List (Fin 13)), ∃ k, rowF k = i := by decide
      exact h i hi
    · rcases ht v hv with rfl | rfl | rfl <;> rw [lineV_loop] <;>
        refine Frac.line_inv_mem (shell_lines hM).on ?_
      exacts [hr 7, hr 6, hr 8]
  have h1 := Frac.value_subst (hi := hi) (shell_lines hM) hd hd0 hR hR perm_sq perm_det
    row_exchange (mass_exchange M) ⟨_, base_row⟩ ⟨_, base_row'⟩ hx
  have hl (i : Fin 10) : Frac.subst (Frac.permM swp) hi (lineU M (rowF i)) = lineU M (rowF' i) :=
    Frac.subst_line hR (row_exchange i) (mass_exchange M i)
  have l0 : Frac.subst (Frac.permM swp) hi (lineU M 0) = lineU M 2 := hl 0
  have l1 : Frac.subst (Frac.permM swp) hi (lineU M 1) = lineU M 1 := hl 1
  have l2 : Frac.subst (Frac.permM swp) hi (lineU M 2) = lineU M 0 := hl 2
  have l3 : Frac.subst (Frac.permM swp) hi (lineU M 3) = lineU M 3 := hl 3
  have l4 : Frac.subst (Frac.permM swp) hi (lineU M 4) = lineU M 5 := hl 4
  have l5 : Frac.subst (Frac.permM swp) hi (lineU M 5) = lineU M 4 := hl 5
  have l12 : Frac.subst (Frac.permM swp) hi (lineU M 12) = lineU M 12 := hl 9
  have hdot (v u : Mom) : Frac.subst (Frac.permM swp) hi (dotOf (Frac.dot (L := 4)) v u) =
      dotOf (Frac.dot (L := 4)) (exch v) (exch u) := Frac.subst_dotV swp_last v u
  have hc : Frac.subst (Frac.permM swp) hi (wordCoef 2 w (Frac.dot (L := 4))) =
      wordCoef 0 w (Frac.dot (L := 4)) := by
    have p1 : exch (photonMom 2).1 = (photonMom 0).1 := by decide
    have p2 : exch (photonMom 2).2 = (photonMom 0).2 := by decide
    have p3 : exch ext = ext := by decide
    rw [wordCoef, wordCoef, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, map_mul, map_pow, map_intCast, hdot, p1, p2, p3]
  have hf : Frac.subst (Frac.permM swp) hi (front 2 w M) = front 0 w M := by
    rw [front, front, map_mul, map_inv₀, hc]
    simp only [map_mul, l0, l1, l2, l4, l5]
    congr 2
    ring
  have hcM : Frac.subst (Frac.permM swp) hi (cM d M) = cM d M := by
    simp only [cM, cB, Frac.coefS, Frac.coefB, map_add, map_mul, map_pow, map_inv₀,
      AlgHom.commutes, l3, l12]
  rw [massWordVal, massWordVal, ← h1, map_mul (Frac.subst (Frac.permM swp) hi),
    map_mul (Frac.subst (Frac.permM swp) hi), hf, hcM, Frac.subst_wordQ swp_last]
  rfl

end Exchange

/-! ### The tadpoles -/

/-- The matrix of `k₂ → k₂ + r k₃`. -/
def shiftR (r : ℝ) : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
  of fun i j => if j = i then 1 else if i = 2 ∧ j = 3 then r else 0

/-- The lines of the loops without `k₂`, and the tadpole. -/
def rowT : Fin 9 ↪ Fin 13 := ⟨![0, 1, 2, 4, 5, 6, 7, 9, 12], by decide⟩

/-- The same lines after the shift. -/
def rowT' : Fin 9 ↪ Fin 13 := ⟨![0, 1, 2, 4, 5, 6, 7, 9, 11], by decide⟩

theorem fixExt_shift (r : ℝ) : Frac.FixExt (shiftR r) := by
  refine ⟨fun j => ?_, by simp [shiftR]⟩
  have h : ∀ j : Fin 4, j.castSucc ≠ (4 : Fin 5) ∧ (4 : Fin 5) ≠ 2 := by decide
  simp [shiftR, (h j).1, (h j).2]

theorem shift_mul : shiftR (-1) * shiftR 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftR, Matrix.mul_apply, Fin.sum_univ_five]

theorem shift_det : |(loopBlock (shiftR 1)).det| = 1 :=
  det_cast _ (of fun i j => if j.castSucc = i.castSucc then 1 else
      if i.castSucc = (2 : Fin 5) ∧ j.castSucc = (3 : Fin 5) then 1 else 0) (fun i j => by
    simp only [loopBlock, shiftR, submatrix_apply, of_apply]
    split_ifs <;> simp) (.inl (by decide +kernel))

theorem row_shift (i : Fin 9) : vecU (rowT i) ᵥ* shiftR (-1) = vecU (rowT' i) := by
  funext b
  fin_cases i <;> fin_cases b <;>
    simp [vecMul, dotProduct, Fin.sum_univ_five, shiftR, vecU, Var.vec, Sec.var, secU, outerVars,
      rowT, rowT']

theorem mass_shiftT (M : ℝ) (i : Fin 9) : massU M (rowT i) = massU M (rowT' i) := by
  have h : ∀ i : Fin 9, (secU.var (rowT i)).a = (secU.var (rowT' i)).a ∧
      (secU.var (rowT i)).b = (secU.var (rowT' i)).b := by decide
  rw [massU, massU, (h i).1, (h i).2]

theorem base_rowT : IsBase (loopPart (vecU ∘ rowT)) ![0, 2, 8, 5] := by
  rw [IsBase, det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, vecU, Var.vec, Sec.var, secU, rowT,
    outerVars, Fin.succAbove]

theorem base_rowT' : IsBase (loopPart (vecU ∘ rowT')) ![0, 2, 8, 5] := by
  rw [IsBase, det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, vecU, Var.vec, Sec.var, secU, rowT',
    outerVars, Fin.succAbove]

section Tad

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) {x : Frac.Fld 4}
  (hx : x ∈ Free vecU (massU M) 2)

include hM hd hx

/-- **The tadpole on the line `k₂ - k₃`** has the value of the one on the line `k₂`. -/
theorem tad_shift (hd0 : 0 < d) (hx' : x ∈ reg vecU (massU M) (Set.range rowT)) :
    valueU d M (x * (lineU M 11)⁻¹ ^ 2) = valueU d M (x * (lineU M 12)⁻¹ ^ 2) := by
  have hR := fixExt_shift (-1)
  have hi : Function.Injective (Frac.substP (shiftR (-1))) :=
    Frac.substP_injective hR (fixExt_shift 1) shift_mul
  have hf (i : Fin 9) : vecMulVec (vecU (rowT i) ᵥ* shiftR (-1)) (vecU (rowT i) ᵥ* shiftR (-1)) =
      vecMulVec (vecU (rowT' i)) (vecU (rowT' i)) := by rw [row_shift]
  have h1 := Frac.value_subst (hi := hi) (shell_lines hM) hd hd0 hR (fixExt_shift 1) shift_mul
    shift_det hf (mass_shiftT M) ⟨_, base_rowT⟩ ⟨_, base_rowT'⟩
    (mul_mem hx' (pow_mem (Frac.line_inv_mem (shell_lines hM).on
      (show (12 : Fin 13) ∈ Set.range rowT from ⟨8, rfl⟩)) 2))
  have hl : Frac.subst (shiftR (-1)) hi (lineU M 12) = lineU M 11 :=
    Frac.subst_line hR (hf 8) (mass_shiftT M 8)
  have h2 : Frac.subst (shiftR (-1)) hi x = x := Frac.subst_free hR (fun a ha b => by
    have ha' : a ≠ 2 := ha
    simp [shiftR, ha']) hx
  rw [map_mul (Frac.subst (shiftR (-1)) hi), h2, map_pow, map_inv₀, hl] at h1
  exact h1

/-- **The mass terms and the mass counterterm** are the tadpole of power `3`. -/
theorem tad_sum (hd4 : 4 < d) : valueU d M (x * cM d M) +
    ((d - 1) / (d - 3) * M : ℝ) * valueU d M (x * (lineU M 12)⁻¹ ^ 2) =
      massCoef d M * valueU d M (x * (lineU M 12)⁻¹ ^ 3) := by
  have h3 : lineU M 3 ≠ 0 := Frac.line_ne_zero (shell_lines hM).on 3
  have h12 : lineU M 12 ≠ 0 := Frac.line_ne_zero (shell_lines hM).on 12
  have hs0 := (tad M).mass
  rw [← (tad M).sq, massU_twelve] at hs0
  have hs : lineU M 12 = lineU M 3 + algebraMap ℝ (Frac.Fld 4) (M ^ 2) := hs0
  have e1 : cM d M = algebraMap ℝ _ (-2 * M) * ((lineU M 3)⁻¹ * (lineU M 12)⁻¹) +
      algebraMap ℝ _ (M * ((d - 2) ^ 2 / d - (d - 2))) * (lineU M 12)⁻¹ ^ 2 := by
    have h4 : algebraMap ℝ (Frac.Fld 4) (M ^ 2) * ((lineU M 3)⁻¹ * (lineU M 12)⁻¹ ^ 2) =
        (lineU M 3)⁻¹ * (lineU M 12)⁻¹ - (lineU M 12)⁻¹ ^ 2 := by
      field_simp
      linear_combination -hs
    rw [cM, cB, Frac.coefS, Frac.coefB, map_mul _ (d - 2) (M ^ 2), mul_assoc _ _ (_ * _), h4]
    simp only [map_mul, map_sub, map_neg, map_ofNat]
    ring
  have hsm (r : ℝ) (y : Frac.Fld 4) : valueU d M (x * (algebraMap ℝ _ r * y)) =
      (r : ℂ) * valueU d M (x * y) := by
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, Complex.real_smul]
  have p1 := Frac.value_photon (shell_lines hM) hd hx (tad M)
  have p2 := Frac.value_two (shell_lines hM) hd hx (tad M)
  rw [massU_twelve, hsm, hsm] at p2
  have h2 : (2 : Frac.Fld 4) = algebraMap ℝ _ 2 := (map_ofNat _ 2).symm
  rw [h2, hsm, hsm] at p1
  rw [e1, mul_add, map_add, hsm, hsm, massCoef]
  generalize valueU d M (x * ((lineU M 3)⁻¹ * (lineU M 12)⁻¹)) = P at *
  generalize valueU d M (x * (lineU M 12)⁻¹ ^ 2) = Q at *
  generalize valueU d M (x * (lineU M 12)⁻¹ ^ 3) = R at *
  have hc : ∀ r : ℝ, r ≠ 0 → (r : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hr
  have d0 := hc d (by linarith)
  have d2 := hc (d - 2) (by linarith)
  have d3 := hc (d - 3) (by linarith)
  push_cast at *
  have hP : P = 2 * Q / (d - 2) := by rw [eq_div_iff d2]; linear_combination p1
  rw [hP, ← sub_eq_zero]
  trans -(M * (d ^ 2 - 3 * d + 6) / (d * (d - 2) * (d - 3))) * ((d - 4) * Q + 4 * M ^ 2 * R)
  · field_simp
    ring
  · rw [p2]
    ring

end Tad

end QED.FourLoop.LoopB.Link

end
