/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.FlowRotation
public import QED.GradedProof.LeptonFamilies.OpenLine
public import QED.GradedProof.Lande.DysonRecursion

/-!
# The Dyson recursions of the connected three-point function, for any family of leptons

At `ε > 0` every connected attached graph is integrable (`regularity`), if the regulator fermions
of each lepton cancel its divergences and the counterterms are constant on the blocks. With this
input the graphs of the connected three-point function are resummed by their external insertions:

* `peelIn_rec`: `G_K = H_K + ∑_{i+j=K} G_i X_j`, `X = S̃ Σ` the in-leg insertion;
* `peelOut_rec`: `H_K = J_K + ∑_{i+j=K} Y_j H_i`, `Y = Σ S̃` the out-leg insertion;
* `peelP_rec`: `J_K = V_K + ∑_{i+j=K} Q_j J_i`, `Q = Δ̃ Π` the photon-leg insertion.

`G` is the connected function, `V` the 1PI vertex.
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
variable {F : Type} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {rep : F → F} {s : ℝ}

section Regular

variable [Fintype F] (pOut pIn : Fin nf → Vec) (kIn : Fin na → Vec)

theorem sector_rotates (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ} (hc : External C)
    (hv : ∀ z, PV Φ.mass (c z)) (hε : 0 < P.ε) (hs : 0 < s)
    (ht : s < width P.ε (extPart C pOut pIn kIn)) :
    Rotates (L := n C) s fun ℓ =>
      sectorTerm P Φ α β lor E h c (fun i => cv (lineMomentum₂ C pOut pIn kIn ℓ i)) P.ε := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := Rotates.sum (L := n C) Finset.univ _ fun j _ =>
      rotate_piece P Φ E h α β lor pIn kIn pOut hc ha (paid_map Φ (W.pass j)) hε hs ht (W.weight j)
    refine hh.congr fun ℓ => ?_
    rw [sectorTerm, ite_eq_left ha, reduced_real, W.value _ (loop_resolvent (at_real Φ hε _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [listed_real, mul_left_comm]
  · refine (Rotates.zero s).congr fun ℓ => ?_
    rw [sectorTerm, ite_eq_right ha]

variable [DecidableEq F]

/-- **Integrability of every attached connected graph** at `ε > 0`. -/
theorem regularity (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) (hB : Blocks Φ rep)
    (hb : Blocked Φ D g rep C) (hc : External C) (hε : 0 < P.ε) :
    jointEnergyFirstIntegrable (n C) fun ℓ => Graded.regulatedAmplitude P Φ D C g pIn kIn
      (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  have hw := width_pos hε (extPart C pOut pIn kIn)
  have h := Rotates.sum (L := n C) Finset.univ _ fun σ _ => Rotates.sum Finset.univ _ fun a _ =>
    Rotates.sum Finset.univ _ fun b _ => Rotates.sum Finset.univ _ fun l _ =>
      Rotates.scale
        (boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) a b l pIn kIn αOut βIn μ C)
        (sector_rotates pOut pIn kIn a b l (carry P Φ D g (coloring Φ σ)) (spot κ) hc
          (blockWeight_family hB σ) hε (half_pos hw) (half_lt_self hw))
  exact (h.congr fun ℓ => (regulatedAmplitude_eq P Φ D g pIn kIn αOut βIn μ
    (lineMomentum₂ C pOut pIn kIn ℓ) hε.ne').trans
      (amplitude_blocks P pIn kIn αOut βIn μ hb _ _)).regular

end Regular

/-! ### The recursions -/

open QED.GradedProof.X1C QED.GradedProof.Lande

variable [Fintype F] [DecidableEq F] {b K : ℕ}

theorem integrable_below (hB : Blocks Φ rep) (hD : BlockedBelow D rep b) (hε : 0 < P.ε)
    (hc : External C) (g : Grading κ) (hg : gradedOrder κ g ≤ 2 * b + 1)
    (pOut pIn : Fin nf → Vec) (kIn : Fin na → Vec) (αOut βIn : Fin nf → Fin 4)
    (μ : Fin na → Fin 4) :
    jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      twoPiInv (loopCount C) * regulatedAmplitude P Φ D C g pIn kIn
        (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ :=
  QED.TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _
    (LeptonFamilies.regularity pOut pIn kIn αOut βIn μ hB (hD.blocked (by omega)) hc hε)

variable (hB : Blocks Φ rep) (hD : BlockedBelow D rep b) (hε : 0 < P.ε) (r' r : Vec)
  (hK : K ≤ 2 * b + 1) (μ : Fin 4)

include hB hD hε hK

/-- **The in-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelIn_rec :
    countDysonSel P Φ D peelSelG r' r K μ = countDysonSel P Φ D selH r' r K μ +
      ∑ p ∈ Finset.antidiagonal K, countDysonSel P Φ D peelSelG r' r p.1 μ *
        countDysonX P Φ D r p.2 :=
  countDyson_matIn P Φ D peelSelG selH r' r K
    (fun αOut βIn μ => selectedPart_peelIn P Φ D peelSelG peelRedIn peel_hG K
      (fun _ g _ => peel_hmemIn g)
      (fun _ g _ => countGlueIn_injOn peelSelG g peelIn (peel_hpeelIn g))
      (fun _ g _ C hS hR => peel_hsurjIn g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_below hB hD hε ⟨h.2.1, h.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_below hB hD hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ

/-- **The out-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelOut_rec :
    countDysonSel P Φ D selH r' r K μ = countDysonSel P Φ D selJ r' r K μ +
      ∑ p ∈ Finset.antidiagonal K, countDysonY P Φ D r' p.2 *
        countDysonSel P Φ D selH r' r p.1 μ :=
  countDyson_matOut P Φ D selH selJ r' r K
    (fun αOut βIn μ => selectedPart_peelOut P Φ D selH peelRedOut
      (fun C g h => peel_hG C g h.1) K (fun _ g _ => peelOut_hmem g)
      (fun _ g _ => countGlueOut_injOn peelOutSelH g peelOut (peelOut_hpeel g))
      (fun _ g _ C hS hR => peelOut_hsurj g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_below hB hD hε ⟨h.1.2.1, h.1.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_below hB hD hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ

/-- **The photon-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelP_rec :
    countDysonSel P Φ D selJ r' r K μ = countDysonSel P Φ D (fun C _ => IsOnePI C) r' r K μ +
      ∑ p ∈ Finset.antidiagonal K, ∑ ν, countDysonQ P Φ D (r' - r) p.2 ν μ •
        countDysonSel P Φ D selJ r' r p.1 ν := by
  have hV : countDysonSel P Φ D (fun C g => selJ C g ∧ ¬ peelRedP C g) r' r K μ =
      countDysonSel P Φ D (fun C _ => IsOnePI C) r' r K μ := by
    ext α β
    exact countDyson_selectedPart_congr P Φ D (fun C g => selJ C g ∧ ¬ peelRedP C g)
      (fun C _ => IsOnePI C) K (fun C g _ => peelV_iff_isOnePI C g) _ _ _ _ _ _
  rw [← hV]
  refine countDyson_matP P Φ D selJ (fun C g => selJ C g ∧ ¬ peelRedP C g) r' r K
    (fun αOut βIn μ => selectedPart_peelP P Φ D selJ peelRedP
      (fun C g h => peel_hG C g h.1.1) K ?_
      (fun _ g _ => countGlueP_injOn peelPSelJ g peelPSide (peelP_hpeel g))
      (fun _ g _ C hS hR => peelP_surj g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_below hB hD hε ⟨h.1.1.2.1, h.1.1.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_below hB hD hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ
  rintro N κ g - ⟨p, e', C₁, C₂⟩ hx
  obtain ⟨-, he', h₁, hC₂⟩ := mem_countIdxSet.1 hx
  exact peelP_glue_mem C₁ C₂ he' g h₁ hC₂

end

end QED.LeptonFamilies

end
