/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenDisk

/-! # Analyticity and differentiation of imaginary-energy graph integrals -/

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
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)} {rep : F → F}

private theorem imaginary_disk_piece {A : Labels (FermionLine C) F} (hc : External C)
    (ha : Permitted α β C) (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (h : paid (massCount α β) A) (hA : Settled Φ A) (c : ℂ)
    {r : ℝ → Line C → Vec} (hbase : r 0 = extPart C (po 0) (pi 0) (q 0))
    (hr : ∀ i, Curve (fun t => r t i)) :
    UniformDisk (fun t x => c *
      (reduced P Φ D g α β lor
        (fun i => lc (coefficients C i) (r t i) (move θ I (times x) (spaces x))) 0 *
       listed A (kernels Φ 0 (fun f =>
         lc (coefficients C (.inl f)) (r t (.inl f)) (move θ I (times x) (spaces x)))))) := by
  obtain ⟨_, h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i)^2 ≤ M^2 :=
    hm i M (carried_of_settled hA hM)
  have hg' (i : Line C) : Gap (coefficients C i) (r 0 i) θ (m i) (δ i) := by
    rw [hbase]
    exact hg i
  have hh := imaginary_disk_product (N := lifted (C := C) P Φ D g α β lor)
    (path := r) ht.cont hl hg'
    (proper P α β ha (paid_map Φ h)) h₄
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c hr
  exact hh.congr fun t x => by rw [reduced_piece]; rfl

variable [Fintype F]

private theorem imaginary_sector_disk (E : Counterterms F) (h : Grading κ)
    {c : ClosedLoop C → F → ℝ} (hc : External C) (hv : ∀ z, PV Φ.mass (c z))
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    {r : ℝ → Line C → Vec} (hbase : r 0 = extPart C (po 0) (pi 0) (q 0))
    (hr : ∀ i, Curve (fun t => r t i)) :
    UniformDisk (fun t x => sectorTerm P Φ α β lor E h c
      (fun i => lc (coefficients C i) (r t i) (move θ I (times x) (spaces x))) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := UniformDisk.sum (L := n C) Finset.univ _ fun i _ =>
      imaginary_disk_piece P Φ E h α β lor hc ha ht (W.pass i) (W.settled i) (W.weight i)
        hbase hr
    choose m δ hg hm using ht.allowance
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
        ‖cv (r t i) - cv (extPart C (po 0) (pi 0) (q 0) i)‖ ≤
          room (δ i) (m i) (extPart C (po 0) (pi 0) (q 0) i) :=
      eventually_all.mpr fun i => close_vec (EntireLift.continuous (hr i))
        (by change cv (r 0 i) = _; rw [hbase]) (hg i).positive
    apply hh.near
    filter_upwards [hnear] with t ht'
    intro x
    have hv' : LoopResolvent Φ.mass (kernels Φ 0 (fun f =>
        lc (coefficients C (.inl f)) (r t (.inl f)) (move θ I (times x) (spaces x)))) := by
      apply loop_kernels
      intro f y hy
      exact ((hg (.inl f)).stable (ht' (.inl f))).energy_ne
        (hm (.inl f) (Φ.mass y) ⟨y, fun hn => absurd hn hy, rfl⟩)
        energySlope_I (times x) (spaces x)
    rw [sectorTerm, ite_eq_left ha, W.value _ hv', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · exact UniformDisk.zero.congr fun t x => by rw [sectorTerm, ite_eq_right ha]

variable [DecidableEq F] {Φ D g}

/-- The flavour-summed density on a fixed imaginary-energy contour admits a uniformly
dominated complex extension when each line's real momentum displacement varies along
an entire-lift path from a pole-clearing point. -/
theorem imaginary_line_disk (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q)
    {r : ℝ → Line C → Vec} (hbase : r 0 = extPart C (po 0) (pi 0) (q 0))
    (hr : ∀ i, Curve (fun t => r t i)) :
    UniformDisk (fun t x =>
      (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      amplitude P Φ D g (pi t) (q t) a b μ
        (fun i => lc (coefficients C i) (r t i) (move θ I (times x) (spaces x))) 0) := by
  have hh := UniformDisk.sum (L := n C) Finset.univ _ fun σ _ =>
    UniformDisk.sum Finset.univ _ fun s _ => UniformDisk.sum Finset.univ _ fun u _ =>
      UniformDisk.sum Finset.univ _ fun l _ => UniformDisk.mul
        (boundary_lift P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) s u l a b μ C hu)
        (imaginary_sector_disk P Φ s u l (carry P Φ D g (coloring Φ σ)) (spot κ) hc
          (blockWeight_family hB σ) ht hbase hr)
  refine UniformDisk.scale _ (hh.congr fun t x => ?_)
  exact amplitude_blocks P (pi t) (q t) a b μ hb _ 0

/-- The flavour-summed, regulated density on a fixed imaginary-energy contour has a
uniformly dominated complex extension along any entire-lift external momentum path
whose initial point clears all of its poles. -/
theorem imaginary_disk (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q) :
    UniformDisk (fun t x =>
      (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      amplitude P Φ D g (pi t) (q t) a b μ (imaginaryLines (po t) (pi t) (q t) C θ x) 0) :=
  imaginary_line_disk P a b μ hB hb hc ht hu rfl (fun i => hu.line i)

/-- At a pole-clearing point the derivative of the graph limit along an external momentum
path is the absolutely convergent integral of its pointwise derivative on the imaginary-energy
contour, including the Wick Jacobian. The displacement is held fixed during differentiation. -/
theorem limitValue_imaginary_derivative (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C)
    (hc : External C) (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalCurve po pi q) :
    let density := fun t x =>
      (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
      amplitude P Φ D g (pi t) (q t) a b μ (imaginaryLines (po t) (pi t) (q t) C θ x) 0
    Integrable (tangent density) ∧ HasDerivAt
      (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ)
      (I ^ n C * ∫ x, tangent density x) 0 := by
  dsimp only
  obtain ⟨_, hi, hd⟩ := (imaginary_disk P a b μ hB hb hc ht hu).analytic
  refine ⟨hi, (hd.const_mul (I ^ n C)).congr_of_eventuallyEq ?_⟩
  filter_upwards [ht.open_path hu] with t ht'
  rw [limitValue_imaginary P (po t) (pi t) (q t) a b μ hB hb hc ht']
  simp only [imaginaryValue, integral_const_mul, mul_assoc]

end

end QED.LeptonFamilies

end
