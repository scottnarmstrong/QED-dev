/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8Coordinates
public import QED.ThreeLoopD.SetDCertFullFace8Jet

/-!
# Relabelling the active polynomial-power jet

The certificate compares the underlying polynomial and its first
derivative. These give the required zero-order and first-order jets of
the complex power at the zero-extended point.
-/

@[expose] public section

open Complex Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD.SetDCertFull

private theorem eq_permList8 (σ : Equiv.Perm (Fin 9)) (s : List ℕ)
    (hs : s.length = 9) (he : ∀ i : Fin 9, (σ i).val = s.getD i 0) :
    s = (List.finRange 9).map fun i => (σ i).val := by
  apply List.ext_getElem
  · simpa only [List.length_map, List.length_finRange] using hs
  · intro j h1 h2
    have hh : j < 9 := by rwa [hs] at h1
    have hw := he ⟨j, hh⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hw
    rw [List.getElem_map, List.getElem_finRange]
    exact hw.symm

private theorem facePoint_eq_mellinZeroExtend (n : List ℤ) {M : ℕ} (g : Fin M ↪ Fin 9)
    (hg : ∀ j, j ∈ Set.range g ↔ 0 < n.getD j 0) (x : Fin M → ℝ) :
    facePointForLabel8 n (mellinZeroExtend g x) = mellinZeroExtend g x := by
  funext j
  unfold facePointForLabel8
  by_cases hj : 0 < n.getD j 0
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, mellinZeroExtend_off g x (mt (hg j).1 hj)]

private theorem update_comp_perm8 (σ : Equiv.Perm (Fin 9)) (y : Fin 9 → ℝ)
    (i : Fin 9) (t : ℝ) :
    Function.update y i t ∘ σ.symm = Function.update (y ∘ σ.symm) (σ i) t := by
  funext j
  by_cases hj : j = σ i
  · subst j
    simp
  · have hi : σ.symm j ≠ i := fun e => hj (by simpa using congrArg σ e)
    simp only [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hi]

private theorem diff_permute8 (σ : Equiv.Perm (Fin 9)) (y : Fin 9 → ℝ) (i : Fin 9) :
    ZPoly.eval (ZPoly.diff i (ZPoly.ofN (lpPolyLit.permute σ))) y =
      ZPoly.eval (ZPoly.diff (σ i) (ZPoly.ofN lpPolyLit)) (y ∘ σ.symm) := by
  have H := ZPoly.hasDerivAt_eval_update (ZPoly.ofN (lpPolyLit.permute σ)) y i
  have G := ZPoly.hasDerivAt_eval_update (ZPoly.ofN lpPolyLit) (y ∘ σ.symm) (σ i)
  have he (z : Fin 9 → ℝ) : (lpPolyLit.permute σ).eval z = lpPolyLit.eval (z ∘ σ.symm) := by
    exact (NPoly.eval_comp_perm σ.symm lpPolyLit z).symm
  simp only [ZPoly.eval_ofN, he, update_comp_perm8] at H
  exact H.unique (by simpa only [ZPoly.eval_ofN, Function.comp_apply, Equiv.symm_apply_apply]
    using G)

theorem sdSyms_face8_eval_mellin {e : List ℕ × List ℤ × List ℤ} (he : e ∈ sdSyms)
    (σ : Equiv.Perm (Fin 9)) (hσ : ∀ i : Fin 9, (σ i).val = e.1.getD i 0)
    {M : ℕ} (g : Fin M ↪ Fin 9)
    (hg : ∀ j, j ∈ Set.range g ↔ 0 < (permLabel e.1 e.2.1).getD j 0)
    (x : Fin M → ℝ) :
    lpPolyLit.eval (mellinZeroExtend g x ∘ σ.symm) = lpPolyLit.eval (mellinZeroExtend g x) := by
  have h := sdSyms_face8_boundary_eval he (mellinZeroExtend g x)
  dsimp only at h
  rw [facePoint_eq_mellinZeroExtend _ g hg x] at h
  rw [NPoly.eval_comp_perm, Equiv.symm_symm, NPoly.permute]
  simpa only [eq_permList8 σ e.1 (sdSyms_permLength8 he) hσ, List.map_map,
    Function.comp_def, permExp] using h

theorem sdSyms_face8_diff_mellin {e : List ℕ × List ℤ × List ℤ} (he : e ∈ sdSyms)
    (σ : Equiv.Perm (Fin 9)) (hσ : ∀ i : Fin 9, (σ i).val = e.1.getD i 0)
    {M : ℕ} (g : Fin M ↪ Fin 9)
    (hg : ∀ j, j ∈ Set.range g ↔ 0 < (permLabel e.1 e.2.1).getD j 0)
    (x : Fin M → ℝ) (i : Fin 9) (hi : (permLabel e.1 e.2.1).getD i 0 = -1) :
    ZPoly.eval (ZPoly.diff (σ i) (ZPoly.ofN lpPolyLit)) (mellinZeroExtend g x ∘ σ.symm) =
      ZPoly.eval (ZPoly.diff i (ZPoly.ofN lpPolyLit)) (mellinZeroExtend g x) := by
  have h := sdSyms_face8_boundary_diff he (mellinZeroExtend g x) i hi
  dsimp only at h
  rw [facePoint_eq_mellinZeroExtend _ g hg x] at h
  rw [← diff_permute8, NPoly.permute]
  simpa only [eq_permList8 σ e.1 (sdSyms_permLength8 he) hσ, List.map_map,
    Function.comp_def, permExp] using h

theorem powFamily_singleton_lpPoly8 (z : ℂ) (i : Fin 9) (y : Fin 9 → ℝ) :
    powFamily lpPoly.toMv id [i] z y =
      -z * (ZPoly.eval (ZPoly.diff i (ZPoly.ofN lpPolyLit)) y : ℂ) *
        (lpPolyLit.eval y : ℂ) ^ (-(z + 1)) := by
  rw [lpPoly_eq_lit]
  have he : MvPolynomial.eval y (MvPolynomial.pderiv i lpPolyLit.toMv) =
      ZPoly.eval (ZPoly.diff i (ZPoly.ofN lpPolyLit)) y := by
    have h := hasDerivAt_eval_update (lpPolyLit.toMv (N := 9)) y i (y i)
    simp only [NPoly.eval_toMv, Function.update_eq_self] at h
    have h2 := ZPoly.hasDerivAt_eval_update (ZPoly.ofN lpPolyLit) y i
    simp only [ZPoly.eval_ofN] at h2
    exact h.unique h2
  have hw : [i] = [] ++ [i] := rfl
  unfold powFamily
  rw [hw, powTerms_append]
  simp only [powTerms, List.foldl_nil, List.flatMap_cons, PowTerm.deriv, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PowTerm.eval,
    MvPolynomial.pderiv_one, map_zero, ofReal_zero, mul_zero, zero_mul, zero_add, add_zero,
    one_mul, he, NPoly.eval_toMv, Nat.cast_zero, Nat.cast_one, id]

end QED.ThreeLoopD.SetDCertFull
