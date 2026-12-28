/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.NearCone
public import QED.FourLoop.PowerCounting.PlaneLorentz

/-!
# The limits `ε → 0⁺` are analytic in the external momenta, for any family of leptons

`limitValue` is the limit of the regulated value of one graph. It does not depend on the shift of
the energies that is used to compute it (`limitValue_eq`), and it is analytic along every line of
external momenta that can be routed without meeting a threshold (`limitValue_analytic`).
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
variable {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
  (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)} {rep : F → F}

theorem sector_disk (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ}
    (hc : External C) (hv : ∀ z, PV Φ.mass (c z)) (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ)
    (hu : ExternalCurve po pi q) :
    UniformDisk (fun t x =>
      sectorTerm P Φ α β lor E h c (along (po t) (pi t) (q t) C θ x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := UniformDisk.sum (L := n C) Finset.univ _ fun j _ =>
      line_disk_piece P Φ E h α β lor hc ha ht (W.pass j) (W.settled j) (W.weight j) hu
    apply hh.near
    filter_upwards [ht.open_path hu] with t hx
    intro x
    rw [sectorTerm, ite_eq_left ha, W.value _ (hx.valid x le_rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · exact UniformDisk.zero.congr fun t x => by rw [sectorTerm, ite_eq_right ha]

variable [DecidableEq F] {Φ D g}

theorem disk (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q) :
    UniformDisk (fun t x => deformed P Φ D g (po t) (pi t) (q t) a b μ C θ 0 x) := by
  have hh := UniformDisk.sum (L := n C) Finset.univ _ fun σ _ =>
    UniformDisk.sum Finset.univ _ fun s _ => UniformDisk.sum Finset.univ _ fun r _ =>
      UniformDisk.sum Finset.univ _ fun l _ => UniformDisk.mul
        (boundary_lift P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) s r l a b μ C hu)
        (sector_disk P Φ s r l (carry P Φ D g (coloring Φ σ)) (spot κ) hc
          (blockWeight_family hB σ) ht hu)
  unfold deformed
  refine UniformDisk.scale _ (hh.congr fun t x => ?_)
  exact amplitude_blocks P (pi t) (q t) a b μ hb _ 0

variable (Φ D g)

/-- The limit `ε → 0⁺` of the regulated value of a graph. -/
def limitValue (C : Contraction nf na κ) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) : ℂ :=
  response P Φ D g po pi q a b μ C (if h : ∃ θ, LineClear P Φ po pi q C θ then h.choose else 0)

variable {P Φ D g} {po' pi' : Fin nf → Vec} {q' : Fin na → Vec}

theorem limitValue_tendsto (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : ∃ θ, LineClear P Φ po' pi' q' C θ) :
    Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po' pi' q' a b μ)
      (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po' pi' q' a b μ)) := by
  unfold limitValue
  rw [dite_eq_left ht]
  exact (prescription P po' pi' q' a b μ hB hb hc ht.choose_spec).2

/-- The limit does not depend on the shift. -/
theorem limitValue_eq (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po' pi' q' C θ) :
    limitValue P Φ D C g po' pi' q' a b μ = response P Φ D g po' pi' q' a b μ C θ :=
  tendsto_nhds_unique (limitValue_tendsto a b μ hB hb hc ⟨θ, ht⟩)
    (prescription P po' pi' q' a b μ hB hb hc ht).2

/-- **Analyticity in the external momenta.** -/
theorem limitValue_analytic (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : ∃ θ, LineClear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q) :
    AnalyticAt ℝ (fun t => limitValue P Φ D C g (po t) (pi t) (q t) a b μ) 0 := by
  obtain ⟨θ, hθ⟩ := ht
  have h := (disk P a b μ hB hb hc hθ hu).analytic.1
  refine (analyticAt_const (v := zeta ^ (n C)).mul h).congr ?_
  filter_upwards [hθ.open_path hu] with t hx
  exact (limitValue_eq a b μ hB hb hc hx).symm

end

end QED.LeptonFamilies

end
