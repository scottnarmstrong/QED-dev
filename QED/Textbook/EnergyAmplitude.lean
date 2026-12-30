/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyTurn
public import QED.GradedProof.LeptonFamilies.Disk
import Mathlib.Tactic.Positivity

/-!
# The Wick rotation of a graded contraction
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Bridge
open QED.PowerCounting
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)} {rep : F → F}

/-- The routed line momenta with real spatial parts and loop energies displaced by the shift
and turned to the imaginary axis. -/
def imaginaryLines (C : Contraction nf na κ) (θ : Shift (n C))
    (x : Loops (n C)) (i : Line C) : CVec :=
  lc (coefficients C i) (extPart C po pi q i) (move θ I (times x) (spaces x))

private theorem imaginary_ne {P : Params} {Φ : Lepton.Flavors F}
    (ht : LineClear P Φ po pi q C θ) (x : Loops (n C)) {i : Line C} {M : ℝ}
    (hM : Carried P Φ i M) : denC M 0 (imaginaryLines po pi q C θ x i) ≠ 0 := by
  obtain ⟨m, δ, hg, hm⟩ := ht.allowance i
  exact hg.energy_ne (hm M hM) energySlope_I (times x) (spaces x)

private theorem imaginary_valid {P : Params} {Φ : Lepton.Flavors F}
    (ht : LineClear P Φ po pi q C θ) (x : Loops (n C)) :
    LoopResolvent Φ.mass
      (kernels Φ 0 (fun f : FermionLine C => imaginaryLines po pi q C θ x (.inl f))) :=
  loop_kernels fun _ y hf => imaginary_ne po pi q ht x ⟨y, fun hn => absurd hn hf, rfl⟩

private theorem turn_piece {A : Labels (FermionLine C) F} (hc : External C)
    (ha : Permitted α β C) (ht : LineClear P Φ po pi q C θ) (h : paid (massCount α β) A)
    (hA : Settled Φ A) (c : ℂ) :
    EnergyTurn
      (fun x => c * (reduced P Φ D g α β lor (along po pi q C θ x) 0 *
        listed A (kernels Φ 0 (fun f => along po pi q C θ x (.inl f)))))
      (fun x => c * (reduced P Φ D g α β lor (imaginaryLines po pi q C θ x) 0 *
        listed A (kernels Φ 0 (fun f => imaginaryLines po pi q C θ x (.inl f))))) := by
  obtain ⟨h₁, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i) ^ 2 ≤ M ^ 2 :=
    hm i M (carried_of_settled hA hM)
  have hh := energy_product (N := lifted (C := C) P Φ D g α β lor) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₁ h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c
  exact hh.congr (fun x => by rw [reduced_piece]; rfl) (fun x => by rw [reduced_piece]; rfl)

variable [Fintype F]

private theorem turn_sector (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ}
    (hc : External C) (hv : ∀ z, PV Φ.mass (c z)) (ht : LineClear P Φ po pi q C θ) :
    EnergyTurn
      (fun x => sectorTerm P Φ α β lor E h c (along po pi q C θ x) 0)
      (fun x => sectorTerm P Φ α β lor E h c (imaginaryLines po pi q C θ x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := EnergyTurn.sum (L := n C) Finset.univ _ _ fun j _ =>
      turn_piece P Φ E h α β lor po pi q hc ha ht (W.pass j) (W.settled j) (W.weight j)
    apply hh.congr
    · intro x
      rw [sectorTerm, ite_eq_left ha, W.value _ (ht.valid x le_rfl), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · intro x
      rw [sectorTerm, ite_eq_left ha, W.value _ (imaginary_valid po pi q ht x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [sectorTerm, ite_eq_right ha]
    exact EnergyTurn.zero

variable [DecidableEq F] {Φ D g}

/-- The full amplitude, with the prescription removed, is absolutely integrable on both the
tilted and the displaced imaginary contours. Their integrals agree with the contour Jacobians. -/
theorem amplitude_turn (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C θ) :
    EnergyTurn
      (fun x => amplitude P Φ D g pi q a b μ (along po pi q C θ x) 0)
      (fun x => amplitude P Φ D g pi q a b μ (imaginaryLines po pi q C θ x) 0) := by
  have hh := EnergyTurn.sum (L := n C) Finset.univ _ _ fun σ _ =>
    EnergyTurn.sum Finset.univ _ _ fun s _ => EnergyTurn.sum Finset.univ _ _ fun t _ =>
      EnergyTurn.sum Finset.univ _ _ fun l _ =>
        EnergyTurn.scale (boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ)
          s t l pi q a b μ C)
          (turn_sector P Φ s t l po pi q (carry P Φ D g (coloring Φ σ)) (spot κ) hc
            (blockWeight_family hB σ) ht)
  exact hh.congr (fun x => amplitude_blocks P pi q a b μ hb _ 0)
    (fun x => amplitude_blocks P pi q a b μ hb _ 0)

variable (Φ D g)

/-- The value of the imaginary-energy integral, including the loop normalization and
the Jacobian of the rotation. -/
def imaginaryValue (C : Contraction nf na κ) (θ : Shift (n C)) : ℂ :=
  I ^ (n C) * (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    ∫ x, amplitude P Φ D g pi q a b μ (imaginaryLines po pi q C θ x) 0

variable {Φ D g}

/-- With positive prescription the energy-first integral converges. When the prescription tends
to zero the same graph is given by the absolutely convergent displaced imaginary-energy
integral, with the Wick Jacobian and the loop normalization. -/
theorem wick_contraction (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C θ) :
    (∀ ε > 0, jointEnergyFirstIntegrable (n C)
      (OrderNine.VertexReduction.density {P with ε} Φ D C g po pi q a b μ)) ∧
    Integrable (fun x => amplitude P Φ D g pi q a b μ (imaginaryLines po pi q C θ x) 0) ∧
    Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
      (𝓝[>] 0) (𝓝 (imaginaryValue P Φ D g po pi q a b μ C θ)) := by
  have h := full_passage P po pi q a b μ hB hb hc ht
  have hw := amplitude_turn P po pi q a b μ hB hb hc ht
  refine ⟨fun ε hε => (h.real ε hε).1, hw.imaginary, ?_⟩
  have he : integralAtZero (deformed P Φ D g po pi q a b μ C θ) =
      imaginaryValue P Φ D g po pi q a b μ C θ := by
    simp only [imaginaryValue, integralAtZero, deformed, integral_const_mul]
    rw [mul_left_comm (zeta ^ n C), hw.equal]
    ring
  rw [← he]
  exact h.limit

/-- Every pole-clearing energy shift gives the same value of the imaginary-energy integral. -/
theorem limitValue_imaginary (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C)
    (hc : External C) (ht : LineClear P Φ po pi q C θ) :
    limitValue P Φ D C g po pi q a b μ = imaginaryValue P Φ D g po pi q a b μ C θ :=
  tendsto_nhds_unique (limitValue_tendsto a b μ hB hb hc ⟨θ, ht⟩)
    (wick_contraction P po pi q a b μ hB hb hc ht).2.2

end

end QED.LeptonFamilies

end
