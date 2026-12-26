/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripAmplitude
public import QED.TwoLoop.ClassLimitVP
public import QED.TwoLoop.NestedVP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charge erasure commutes with the energy-first integral
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


open TwoLoop TwoLoop.Routing TwoLoop.ClassLimit

variable [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    {pOut pIn : Fin nf → Fin 4 → ℝ} {kIn : Fin na → Fin 4 → ℝ}
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

def density (C : Contraction nf na κ) (g : Grading κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) {L : ℕ} (ℓ : Fin L → Fin 4 → ℝ) :=
  (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    Graded.regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ

def Regular (C : Contraction nf na κ) (g : Grading κ)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :=
  jointEnergyFirstIntegrable (loopCount C) (density P Φ D C g pOut pIn kIn αOut βIn μ)

theorem reduction (hc : IsOnePI C) (h : Constant Φ D C g)
    (hm : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j) :
    (Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      multiplier P.e D g Φ.openLine *
        Graded.contractionValue P Φ D (toGK C) (erase g) pOut pIn kIn αOut βIn μ) ∧
    (Regular P Φ D (toGK C) (erase g) pOut pIn kIn αOut βIn μ →
      Regular P Φ D C g pOut pIn kIn αOut βIn μ) := by
  have h' := (irreducible C).mpr hc
  have hs : ∑ v, externalMomentum (toGK C) pOut pIn kIn v = 0 := by
    rw [sum_externalMomentum h'.1,hm,sub_self]
  have hl := loops hc.2.1
  obtain ⟨M,hM,a,hr⟩ := (corrGK C).symm.exists_routing_change h'.2.1 hc.2.1
    (fun v => (externalMomentum_toGK C pOut pIn kIn v).symm) hs rfl hl.symm
  let L := loopCount (toGK C)
  let Y := density P Φ D (toGK C) (erase g) pOut pIn kIn αOut βIn μ (L:=L)
  let w := multiplier P.e D g Φ.openLine
  have he : density P Φ D C g pOut pIn kIn αOut βIn μ (L:=L) =
      fun ℓ => w * Y (matAct M ℓ + a) := by
    funext ℓ
    unfold Y w density
    have hk (k : Line C → Fin 4 → ℝ) :
        (corrGK C).pull ((corrGK C).symm.pull k) = k := by
      funext x
      simp [LineCorr.pull,LineCorr.symm,corrGK]
    rw [← hr]
    conv_lhs => rw [← hk (lineMomentum₂ C pOut pIn kIn ℓ),regulated P Φ D C g h]
    ring
  have hval (l : ℕ) (hl : loopCount C = l) :
      Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      jointEnergyFirstIntegral l (density P Φ D C g pOut pIn kIn αOut βIn μ) := by
    subst l
    rfl
  rw [hval L hl.symm,he,jointEnergyFirstIntegral_const_mul]
  refine ⟨congrArg (w * ·)
    (JointIntegralInvariance.jointEnergyFirstIntegral_comp_matrix_add L Y M hM a),fun hY => ?_⟩
  unfold Regular
  rw [← hl,he]
  exact jointEnergyFirstIntegrable_const_mul w
    (NestedVP.jointEnergyFirstIntegrable_comp_matrix_add L Y M hM a hY)

end
end QED.OrderNine.VertexReduction
end
