/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialFraction
public import QED.ThreeLoopE.SetEMastersI1ScaleArguments

/-!
# Rationality of the radial photon residues

The photon residue coefficients are rational in the total electron
scale. Differences of photon roots are expressed through the certified
crossing table so their reciprocal introduces only letters already in
the radial alphabet.
-/

public section

open Set Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

/-- An affine-table intercept and its reciprocal use the certified radial denominator. -/
theorem i1ScaleIntercept_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (i : Fin 14) (D : Set ℝ) :
    let S := i1ScaleRootSet w u v
    let a (s : ℝ) := (i1LastAffine (i1ScaleUnitPoint s w u v) i).1
    i1RadialRationalOn S D a ∧ i1RadialRationalOn S D (fun s => (a s)⁻¹) := by
  obtain ⟨ha,hb⟩ := i1ScaleAtomProduct_rationalOn hd w (i1ScaleInterceptAtoms i) D
  exact ⟨ha.congr (fun s _ => (i1ScaleIntercept_atoms (i1ScaleUnitPoint s _ _ _) i).symm),
    hb.congr (fun s _ => congrArg Inv.inv
      (i1ScaleIntercept_atoms (i1ScaleUnitPoint s _ _ _) i).symm)⟩

/-- An affine-table slope and its reciprocal use the certified radial denominator. -/
theorem i1ScaleSlope_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (i : Fin 14) (D : Set ℝ) :
    let S := i1ScaleRootSet w u v
    let a (s : ℝ) := (i1LastAffine (i1ScaleUnitPoint s w u v) i).2
    i1RadialRationalOn S D a ∧ i1RadialRationalOn S D (fun s => (a s)⁻¹) := by
  obtain ⟨ha,hb⟩ := i1ScaleAtomProduct_rationalOn hd w (i1ScaleSlopeAtoms i) D
  exact ⟨ha.congr (fun s _ => (i1ScaleSlope_atoms (i1ScaleUnitPoint s _ _ _) i).symm),
    hb.congr (fun s _ => congrArg Inv.inv
      (i1ScaleSlope_atoms (i1ScaleUnitPoint s _ _ _) i).symm)⟩

/-- The projective scale dependence of a photon root from the affine table. -/
@[expose] noncomputable def i1ScalePhotonRoot (w u v : ℝ) (i : Fin 14) (s : ℝ) : ℝ :=
  let p := i1LastAffine (i1ScaleUnitPoint s w u v) i
  (-p.1) / p.2

/-- Every last-photon root is rational in the scale with poles drawn from the alphabet. -/
theorem i1ScalePhotonRoot_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (i : Fin 14) (D : Set ℝ) :
    i1RadialRationalOn (i1ScaleRootSet w u v) D (i1ScalePhotonRoot w u v i) := by
  have H := (i1ScaleIntercept_rationalOn hd w i D).1.neg.mul
    (i1ScaleSlope_rationalOn hd w i D).2
  exact H.congr (fun s _ => by simp only [i1ScalePhotonRoot, div_eq_mul_inv])

/-- The reciprocal of any certified crossing is rational in the same alphabet. -/
theorem i1ScaleCrossInv_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (row : I1ScaleCrossRow) (D : Set ℝ) :
    let (i,j) := i1ScaleCrossIndices row
    i1RadialRationalOn (i1ScaleRootSet w u v) D
      (fun s => (i1ScaleAffineCross (i1ScaleUnitPoint s w u v) i j)⁻¹) := by
  let i := (i1ScaleCrossIndices row).1
  let j := (i1ScaleCrossIndices row).2
  let A := (i1ScaleDilogAtoms row).1
  have H := (i1ScaleAtomProduct_rationalOn hd w A D).2
  refine H.congr fun s _ => ?_
  have h := (i1ScaleDilogProducts_eval hd s w row).1
  change (i1ScaleAtomProduct (i1ScaleUnitPoint s w u v) A)⁻¹ =
    (i1ScaleAffineCross (i1ScaleUnitPoint s w u v) i j)⁻¹
  rw [← i1ScaleSourceRow_eval hd s w A]
  exact congrArg Inv.inv h

/-- An inverse photon-root difference is rational if the crossing row is known. -/
theorem i1ScalePhotonGapInv_rationalOn {u v : ℝ} (hd : u^2-v^2 ≠ 0) (w : ℝ)
    (row : I1ScaleCrossRow) (D : Set ℝ)
    (h : ∀ s ∈ D, ((i1LastAffine (i1ScaleUnitPoint s w u v) (i1ScaleCrossIndices row).1).2 ≠ 0) ∧
                  ((i1LastAffine (i1ScaleUnitPoint s w u v) (i1ScaleCrossIndices row).2).2 ≠ 0)) :
    let (i,j) := i1ScaleCrossIndices row
    i1RadialRationalOn (i1ScaleRootSet w u v) D
      (fun s => (i1ScalePhotonRoot w u v i s-i1ScalePhotonRoot w u v j s)⁻¹) := by
  let i := (i1ScaleCrossIndices row).1
  let j := (i1ScaleCrossIndices row).2
  let y (s : ℝ) := i1ScaleUnitPoint s w u v
  have H := ((i1ScaleSlope_rationalOn hd w i D).1.mul
    (i1ScaleSlope_rationalOn hd w j D).1).neg.mul (i1ScaleCrossInv_rationalOn hd w row D)
  refine H.congr fun s hs => ?_
  have hA := (h s hs).1
  have hB := (h s hs).2
  have hx : i1ScalePhotonRoot w u v i s-i1ScalePhotonRoot w u v j s =
      -(i1ScaleAffineCross (y s) i j) /
        ((i1LastAffine (y s) i).2*(i1LastAffine (y s) j).2) := by
    unfold i1ScalePhotonRoot i1ScaleAffineCross
    change (i1LastAffine (y s) i).2 ≠ 0 at hA
    change (i1LastAffine (y s) j).2 ≠ 0 at hB
    change -(i1LastAffine (y s) i).1 / (i1LastAffine (y s) i).2 -
      (-(i1LastAffine (y s) j).1 / (i1LastAffine (y s) j).2) = _
    field_simp [hA,hB]
    ring
  change -((i1LastAffine (y s) i).2*(i1LastAffine (y s) j).2) *
      (i1ScaleAffineCross (y s) i j)⁻¹ =
    (i1ScalePhotonRoot w u v i s-i1ScalePhotonRoot w u v j s)⁻¹
  rw [hx, inv_div, div_neg, div_eq_mul_inv]
  ring


/-- Evaluate a subring of real-valued functions at a scale point. -/
@[expose] def i1ScaleRingEval (R : Subring (ℝ → ℝ)) (s : ℝ) : R →+* ℝ :=
  (Pi.evalRingHom (fun _ : ℝ => ℝ) s).comp R.subtype

/-- Rationality of the two pole coefficients follows from the polynomial and its inverse gaps. -/
theorem i1ScaleResidues_of_polynomials {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ℝ} {D : Set ℝ} (hD : ∀ s ∈ D, s ∉ S)
    (r : ι → i1RadialRationalRing S D hD) (i : ι)
    (P : (i1RadialRationalRing S D hD)[X])
    (hgap : ∀ j, j ≠ i → i1RadialRationalOn S D (fun s => ((r i).val s-(r j).val s)⁻¹)) :
    let E := i1ScaleRingEval (i1RadialRationalRing S D hD)
    let roots (s : ℝ) (j : ι) := (r j).val s
    i1RadialRationalOn S D (fun s => i1SimplePole (roots s) (P.map (E s)) i) ∧
      i1RadialRationalOn S D (fun s => i1DoublePole (roots s) (P.map (E s)) i) := by
  let R := i1RadialRationalRing S D hD
  let E := i1ScaleRingEval R
  let roots (s : ℝ) (j : ι) := (r j).val s
  let W : R[X] := ∏ j ∈ Finset.univ.erase i, (X-C (r j))^2
  have hW (s : ℝ) : W.map (E s) = i1PoleComplement (roots s) i := by
    simp only [W, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      i1PoleComplement]
    rfl
  have coeff (Q : R[X]) :
      i1RadialRationalOn S D (fun s => (Q.map (E s)).eval (roots s i)) := by
    have H : i1RadialRationalOn S D (Q.eval (r i)).val := (Q.eval (r i)).property
    apply H.congr
    intro s _
    have HH := Polynomial.eval_map_apply (f := E s) (p := Q) (r i)
    exact HH.symm
  have hP' : i1RadialRationalOn S D (fun s => (P.map (E s)).derivative.eval (roots s i)) := by
    simp_rw [derivative_map]
    exact coeff _
  have hW' : i1RadialRationalOn S D
      (fun s => (i1PoleComplement (roots s) i).derivative.eval (roots s i)) := by
    simp_rw [← hW, derivative_map]
    exact coeff _
  have hWi : i1RadialRationalOn S D
      (fun s => ((i1PoleComplement (roots s) i).eval (roots s i))⁻¹) := by
    apply (i1RadialRationalOn.product (Finset.univ.erase i)
      (fun j s => (roots s i-roots s j)⁻¹ * (roots s i-roots s j)⁻¹)
      (fun j hj => (hgap j (Finset.mem_erase.mp hj).1).mul
        (hgap j (Finset.mem_erase.mp hj).1))).congr
    intro s _
    dsimp only
    rw [i1PoleComplement, eval_prod, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [eval_pow, eval_sub, eval_X, eval_C, ← inv_pow, pow_two]
  have hDbl : i1RadialRationalOn S D (fun s => i1DoublePole (roots s) (P.map (E s)) i) := by
    exact ((coeff P).mul hWi).congr (fun s _ => by simp only [i1DoublePole, div_eq_mul_inv])
  have hSimple : i1RadialRationalOn S D (fun s => i1SimplePole (roots s) (P.map (E s)) i) := by
    exact ((hP'.add hD (hDbl.mul hW').neg).mul hWi).congr (fun s _ => by
      simp only [i1SimplePole, div_eq_mul_inv, sub_eq_add_neg])
  exact ⟨hSimple,hDbl⟩

end QED.ThreeLoopE
