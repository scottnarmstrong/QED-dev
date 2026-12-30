/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement
public import QED.GradedProof.VP2Relabel
public import QED.TwoLoop.JointIntegralInvariance

/-!
# Relabelling graded diagrams
-/

@[expose] public section

open Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.TwoLoop.Routing QED.TwoLoop.Relabel QED.TwoLoop.JointIntegralInvariance
open QED.GradedProof.VP2 QED.LeptonFamilies QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ κ' : Fin N → Wick.VertexKind} {F : Type}
variable [Fintype F] [DecidableEq F]

/-- Moving the vertex labels and their grades together preserves the charge order. -/
theorem gradedOrder_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (g : Grading κ) : gradedOrder κ' (gradMap π hκ g) = gradedOrder κ g := by
  unfold gradedOrder
  congr 1
  · exact (Fintype.sum_equiv π _ _ (fun t => by rw [hκ])).symm
  · exact (Fintype.sum_equiv (ctMap π hκ) _ _ fun t => by
      simp only [gradMap, Equiv.symm_apply_apply]).symm

/-- The regulated contraction value is unchanged by relabelling its vertices
and their counterterm grades. The frozen loop routing changes by an integer
unimodular affine transformation. -/
theorem contractionValue_relabel (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf na κ) (g : Grading κ) (hc : IsOnePI C)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) :
    contractionValue P Φ D (relabelK π hκ C) (gradMap π hκ g) po pi q a b μ =
      contractionValue P Φ D C g po pi q a b μ := by
  have hsum : ∑ v, externalMomentum C po pi q v = 0 := by
    rw [sum_externalMomentum hc.1, hm, sub_self]
  have hV' := (verticesConnected_relabelK_iff π hκ C).mpr hc.2.1
  have hL := loopCount_relabelK π hκ C hc.2.1
  obtain ⟨M, hM, c, hroute⟩ := (relabelCorrK π hκ C).exists_routing_change hc.2.1 hV'
    (externalMomentum_relabelK π hκ C po pi q) hsum rfl hL
  unfold Graded.contractionValue
  rw [hL]
  let A (x : Loops (n C)) :=
    (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      regulatedAmplitude P Φ D C g pi q (lineMomentum₂ C po pi q x) a b μ
  have hfun : (fun x : Loops (n C) =>
      (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      regulatedAmplitude P Φ D (relabelK π hκ C) (gradMap π hκ g) pi q
        (lineMomentum₂ (relabelK π hκ C) po pi q x) a b μ) =
      fun x => A (matAct M x + c) := by
    funext x
    rw [regulatedAmplitude_relabelK, hroute]
  rw [hfun]
  exact jointEnergyFirstIntegral_comp_matrix_add (n C) A M hM c

/-- The imaginary-energy limit is invariant under relabelling when the two
graphs have pole-clearing contours and the shared counterterms. -/
theorem limitValue_relabel (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction nf na κ) (g : Grading κ) (hc : IsOnePI C)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) (hn : 0 < nf + na)
    {rep : F → F} (hB : Blocks Φ rep) (hD : BlockedBelow D rep (gradedOrder κ g / 2))
    (hclear : ∃ θ, LineClear P Φ po pi q C θ)
    (hclear' : ∃ θ, LineClear P Φ po pi q (relabelK π hκ C) θ) :
    limitValue P Φ D (relabelK π hκ C) (gradMap π hκ g) po pi q a b μ =
      limitValue P Φ D C g po pi q a b μ := by
  have hc' := (isOnePI_relabelK_iff π hκ C).mpr hc
  have ho := gradedOrder_relabel π hκ g
  have h₁ := limitValue_tendsto a b μ hB (hD.blocked (g := g) (C := C) (by omega))
    (External.of_one hc hn) hclear
  have h₂ := limitValue_tendsto a b μ hB
    (hD.blocked (g := gradMap π hκ g) (C := relabelK π hκ C) (by omega))
    (External.of_one hc' hn) hclear'
  have he (ε : ℝ) := contractionValue_relabel {P with ε} Φ D π hκ C g hc po pi q a b μ hm
  simp only [he] at h₂
  exact tendsto_nhds_unique h₂ h₁

end

end QED.Textbook.Insertion

end
