/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestModel
public import QED.ChainProof.SetDWardDeriv

/-! # The Ward decomposition with exterior and flavour weights -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel

/-- Apply the loop expression in both cyclic orientations of the three internal photons. -/
@[expose] noncomputable def sdOrientations (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4)
    (f : SetDSpinMatrix → SetDSpinMatrix → SetDSpinMatrix →
      (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ) : ℂ :=
  f (Dirac.gamma (u 0)) (Dirac.gamma (u 1)) (Dirac.gamma (u 2)) (ℓ 2) (ℓ 0) (ℓ 1) +
    f (Dirac.gamma (u 1)) (Dirac.gamma (u 0)) (Dirac.gamma (u 2)) (ℓ 2) (ℓ 1) (ℓ 0)

/-- The current insertion of the two cyclic orientations. -/
@[expose] noncomputable def sdWardBoxes (M ε : ℝ) (q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) : ℂ :=
  sdOrientations ℓ u fun A B C L a b => sdAnchoredBoxes M ε A B C G L a b q

/-- The box derivative with the external current matrix held fixed. -/
@[expose] noncomputable def sdWardBoxesDeriv (M ε : ℝ) (q v : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) : ℂ :=
  sdOrientations ℓ u fun A B C L a b =>
    deriv (fun t : ℝ => sdAnchoredBoxes M ε A B C G L a b (q + t • v)) 0

/-- The total loop derivative from the endpoint triangle in the telescoping sum. -/
@[expose] noncomputable def sdWardTriangleDeriv (M ε : ℝ) (q v : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) : ℂ :=
  sdOrientations ℓ u fun A B C L a b =>
    deriv (fun t : ℝ => sdAnchoredTriangle M ε A B C (q + t • v + L) a b) 0

/-- The two triangle words before the total loop derivative. -/
@[expose] noncomputable def sdWardTriangle (M ε : ℝ) (q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) : ℂ :=
  sdOrientations ℓ u fun A B C L a b => sdAnchoredTriangle M ε A B C (q + L) a b

/-- The derivative of the explicit regulator remainder, with the factor `iε` extracted. -/
@[expose] noncomputable def sdWardRemainderDeriv (M ε : ℝ) (q v : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) : ℂ :=
  sdOrientations ℓ u fun A B C L a b =>
    deriv (fun t : ℝ => sdAnchoredRemainder M ε A B C L a b (q + t • v)) 0

/-- The six boxes are the sum of the two three-gap expressions. -/
theorem sd_six_boxes_eq (M ε : ℝ) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) :
    (∑ i : Fin 6, sdAnchoredDiagram M ε i q ℓ u G) = sdWardBoxes M ε q ℓ u G :=
  sd_sum_anchoredDiagram M ε q ℓ u G

/-- The Ward derivative decomposition preserving all momentum constraints. -/
theorem sd_wardKernels (M ε : ℝ) (hε : 0 < ε) (q v : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) :
    sdWardBoxes M ε q ℓ u (Dirac.slash v) =
      -sdWardBoxesDeriv M ε q v ℓ u (Dirac.slash q) - sdWardTriangleDeriv M ε q v ℓ u +
        ((ε : ℂ) * I) * sdWardRemainderDeriv M ε q v ℓ u := by
  simp only [sdWardBoxes, sdWardBoxesDeriv, sdWardTriangleDeriv, sdWardRemainderDeriv,
    sdOrientations]
  rw [sd_anchoredWard_deriv M ε hε (Dirac.gamma (u 0)) (Dirac.gamma (u 1))
      (Dirac.gamma (u 2)) (ℓ 2) (ℓ 0) (ℓ 1) q v,
    sd_anchoredWard_deriv M ε hε (Dirac.gamma (u 1)) (Dirac.gamma (u 0))
      (Dirac.gamma (u 2)) (ℓ 2) (ℓ 1) (ℓ 0) q v]
  ring

theorem sd_modelPack_add (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (A B : ℝ → (Fin 3 → Fin 4) → ℂ) :
    sdModelPack P Φ p q ℓ α β (fun M u => A M u + B M u) =
      sdModelPack P Φ p q ℓ α β A + sdModelPack P Φ p q ℓ α β B := by
  simp only [sdModelPack, mul_add, Finset.sum_add_distrib]

theorem sd_modelPack_mul (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (c : ℂ) (A : ℝ → (Fin 3 → Fin 4) → ℂ) :
    sdModelPack P Φ p q ℓ α β (fun M u => c * A M u) =
      c * sdModelPack P Φ p q ℓ α β A := by
  simp only [sdModelPack, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The Ward derivative decomposition after contracting with the exterior and flavour weights. -/
theorem sd_wardModelKernels (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4) :
    sdModelPack P Φ p q ℓ α β (fun M u => sdWardBoxes M P.ε q ℓ u (Dirac.slash v)) =
      -sdModelPack P Φ p q ℓ α β
        (fun M u => sdWardBoxesDeriv M P.ε q v ℓ u (Dirac.slash q)) -
        sdModelPack P Φ p q ℓ α β (fun M u => sdWardTriangleDeriv M P.ε q v ℓ u) +
        ((P.ε : ℂ) * I) *
          sdModelPack P Φ p q ℓ α β (fun M u => sdWardRemainderDeriv M P.ε q v ℓ u) := by
  simp_rw [sd_wardKernels _ _ hε, sub_eq_add_neg,
    ← neg_one_mul (a := sdWardBoxesDeriv _ _ _ _ _ _ _),
    ← neg_one_mul (a := sdWardTriangleDeriv _ _ _ _ _ _)]
  rw [sd_modelPack_add, sd_modelPack_add, sd_modelPack_mul, sd_modelPack_mul, sd_modelPack_mul]
  ring

end QED.ChainProof.SetDNest

end
