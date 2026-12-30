/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenRoute
public import QED.TwoLoop.NestedVP

/-! # Absolute integrability of the marked insertion densities -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop.NestedVP
open QED.ChainProof.RepsIntBB QED.GradedProof.X0
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (MarkedDensityCorrespondence Mark markedDensity originalDensity
  markedAmplitude contactEntry lineInsertions contactInsertions onPath imaginaryMomenta)

variable {P : Params} {D : Ct} {N j : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction 1 0 κ} {g : Grading κ} {p : Vec}

/-- An individual marked density is absolutely integrable when the insertion correspondence
identifies it with the density of a 1PI vertex graph in integer-affine loop coordinates. -/
theorem open_mark_integrable (hp : Regulated P) (hb : BlockedBelow D leptonRep j)
    (hc : IsOnePI C) (hg : gradedOrder κ g = 2*j)
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0)
    (hmark : MarkedDensityCorrespondence (nf := 1) (na := 0) (κ := κ) (F := Fields))
    (a b : Fin 4) (m : Mark C)
    (hkind : ∀ t, m = .inr t → κ t.1 = .fermionCt) :
    Integrable (markedDensity P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 m) := by
  have hshare (f : Fields) (k : ℕ) (hk : 2*(k+1) ≤ gradedOrder κ g) :
      D.d₂ f k = D.d₂ (electronFlavors P).openLine k := by
    have h := (hb f k (by omega)).2.1
    rwa [rep_eq] at h
  obtain ⟨N', κ', B, hL, g', M, c, hB, hM, hclear, hgrade, he⟩ :=
    hmark P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 m hc
      (by decide) (by simp) ht hshare hkind
  have horder : gradedOrder κ' g' < 2*(j+1) := by
    rw [hgrade]
    cases m <;> simp only <;> omega
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hblk : Blocked (electronFlavors P) D g' leptonRep B := hb.blocked horder
  let θ : Shift (n B) := fun _ s => c (Fin.cast hL s) 0
  let H := originalDensity P (electronFlavors P) D B g' ![p] ![p] (Fin.snoc ![] 0)
    ![a] ![b] (Fin.snoc ![] 0) θ
  have hH : Integrable H := by
    have h := (wick_contraction P ![p] ![p] (Fin.snoc ![] 0) ![a] ![b] (Fin.snoc ![] 0)
      hA.toBlocks hblk (External.of_one hB (by decide)) hclear).2.1
    exact h.const_mul _
  let aShift : Loops (n C) := fun s => Fin.cons 0 (Fin.tail (c s))
  obtain ⟨hmp, hme⟩ := measurePreserving_linear_add volume (matrixAct Vec M)
    (by rw [det_matrixAct_pi, abs_pow, abs_intCast_det_eq_one hM, one_pow]) aShift
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n B) => Vec) (finCongr hL.symm)
  have hmpe : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ _
  have hcomp := hmpe.comp hmp
  have hH' := (hcomp.integrable_comp_emb (e.measurableEmbedding.comp hme)).2 hH
  have hh := hH'.const_mul (match m with
    | .inl _ => (1 : ℂ)
    | .inr t => ((P.e ^ (2 * (level g t.1 + 1)) * D.d₂ (electronFlavors P).openLine
        (level g t.1) : ℝ) : ℂ))
  apply hh.congr
  apply Eventually.of_forall
  intro x
  cases m <;> exact (he x).symm

private theorem contact_nonkinetic (t : Wick.FermionVertex κ) (h : κ t.1 ≠ .fermionCt)
    (w : Line C → CVec) (a b : Fin 4) :
    markedAmplitude P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![] w 0 (some (.inr t)) = 0 := by
  unfold markedAmplitude
  apply Finset.sum_eq_zero
  intro φ _
  rw [mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  apply Finset.sum_eq_zero
  intro lor _
  apply mul_eq_zero.mpr
  right
  apply mul_eq_zero.mpr
  left
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [contactEntry, h]

/-- The line and contact insertion sums for any one closed cycle or for the open path
are absolutely integrable, given the graphwise density correspondence. -/
theorem open_mark_sums_integrable (hp : Regulated P) (hb : BlockedBelow D leptonRep j)
    (hc : IsOnePI C) (hg : gradedOrder κ g = 2*j)
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0)
    (hmark : MarkedDensityCorrespondence (nf := 1) (na := 0) (κ := κ) (F := Fields))
    (a b : Fin 4) (z : Option (ClosedLoop C)) :
    Integrable (fun x => lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 z) ∧
    Integrable (fun x => contactInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 z) := by
  let c : ℂ := (((2 * Real.pi) ^ (4*n C) : ℝ) : ℂ)⁻¹
  have hc' : c ≠ 0 := by
    unfold c
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  constructor
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc') _).1
    simp only [lineInsertions, Finset.mul_sum]
    exact integrable_finsetSum _ fun f _ =>
      open_mark_integrable hp hb hc hg ht hmark a b (.inl f) (by simp)
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc') _).1
    simp only [contactInsertions, Finset.mul_sum]
    apply integrable_finsetSum
    intro t _
    by_cases h : κ t.1 = .fermionCt
    · exact open_mark_integrable hp hb hc hg ht hmark a b (.inr t) (by simp_all)
    · have hz (x : Loops (n C)) :
          c * markedAmplitude P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
            (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some (.inr t)) = 0 := by
        rw [contact_nonkinetic t h, mul_zero]
      exact (integrable_zero (Loops (n C)) ℂ volume).congr
        (Eventually.of_forall fun x => (hz x).symm)

end

end QED.GradedProof.Bridge

end
