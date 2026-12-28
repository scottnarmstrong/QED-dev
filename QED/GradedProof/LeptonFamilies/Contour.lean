/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Sectors
public import QED.FourLoop.PowerCounting.SharpWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the prescription and rotating the contour, for any family of leptons

The analytic statements of the power-counting engine, for the amplitude of a theory with several
leptons: on an admissible contour the limit `ε → 0⁺` exists and is an absolutely convergent integral
(`full_passage`); without a shift it equals the integral over imaginary energies (`response_eq`);
and the integrand is the continuation of the frozen regulated amplitude (`axis_amplitude`). The
hypotheses are the Pauli–Villars conditions on each block (`Blocks`) and counterterms that are
constant on the blocks (`Blocked`).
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
variable [Fintype F]

/-! ### The limit `ε → 0⁺` -/

theorem sector_passage (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ}
    (hc : External C) (hv : ∀ z, PV Φ.mass (c z)) (ht : LineClear P Φ po pi q C θ) :
    Passage (L := n C)
      (fun ε x => sectorTerm P Φ α β lor E h c (fun i => cv (lineMomentum₂ C po pi q x i)) ε)
      (fun ε x => sectorTerm P Φ α β lor E h c (along po pi q C θ x) ε) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := Passage.sum (L := n C) Finset.univ _ _ fun j _ =>
      line_piece P Φ E h α β lor po pi q hc ha ht (W.pass j) (W.settled j) (W.weight j)
    refine hh.congr ?_ ?_
    · intro ε hε x
      rw [sectorTerm, ite_eq_left ha, reduced_real,
        W.value _ (loop_resolvent (at_real Φ hε _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [listed_real, mul_left_comm]
    · intro ε hε x
      rw [sectorTerm, ite_eq_left ha, W.value _ (ht.valid x hε), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [sectorTerm, ite_eq_right ha]
    exact Passage.zero

variable [DecidableEq F]

/-- The integrand on the contour with energy shift `θ`. -/
def deformed (C : Contraction nf na κ) (θ : Shift (n C)) : Family (n C) := fun ε x =>
  (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    amplitude P Φ D g pi q a b μ (along po pi q C θ x) ε

variable {Φ D g}

theorem full_passage (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C θ) :
    Passage (L := n C)
      (fun ε => OrderNine.VertexReduction.density {P with ε} Φ D C g po pi q a b μ)
      (deformed P Φ D g po pi q a b μ C θ) := by
  have hh := Passage.sum (L := n C) Finset.univ _ _ fun σ _ =>
    Passage.sum Finset.univ _ _ fun s _ => Passage.sum Finset.univ _ _ fun t _ =>
      Passage.sum Finset.univ _ _ fun l _ =>
        Passage.scale (boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) s t l pi q a b μ C)
          (sector_passage P Φ s t l po pi q (carry P Φ D g (coloring Φ σ)) (spot κ) hc
            (blockWeight_family hB σ) ht)
  apply Passage.scale
  refine hh.congr (fun ε hε x => ?_) (fun ε _ x => amplitude_blocks P pi q a b μ hb _ ε)
  exact (regulatedAmplitude_eq P Φ D g pi q a b μ _ hε.ne').trans
    (amplitude_blocks P pi q a b μ hb _ ε)

variable (Φ D g)

def response (C : Contraction nf na κ) (θ : Shift (n C)) : ℂ :=
  integralAtZero (deformed P Φ D g po pi q a b μ C θ)

variable {Φ D g}

theorem prescription (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C θ) :
    Integrable (deformed P Φ D g po pi q a b μ C θ 0) ∧
    Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
      (𝓝[>] 0) (𝓝 (response P Φ D g po pi q a b μ C θ)) := by
  have h := full_passage P po pi q a b μ hB hb hc ht
  exact ⟨h.integrable le_rfl, h.limit⟩

/-! ### Tilted planes -/

open QED.PowerCounting.Plane QED.PowerCounting.Frame

variable (Φ D g) (Q : Line C → Vec)

/-- The amplitude without prescription, on the plane `U` with external momenta `Q`. -/
def evalOn (e : Pins nf na) (U : Mat) (x : Loops (n C)) : ℂ :=
  amplitude P Φ D g pi q e.1 e.2.1 e.2.2 (lines Q U x) 0

/-- The integral of the amplitude over the plane `U`. -/
def planeValue (e : Pins nf na) (U : Mat) : ℂ := ∫ x, evalOn P Φ D g pi q Q e U x

omit [DecidableEq F] in
theorem plane_change (e : Pins nf na) : Reparam (n C) (planeValue P Φ D g pi q Q e) := by
  intro U M hM
  unfold planeValue
  rw [← simultaneous hM]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [evalOn, lines_act])

variable {Φ D g P Q} {U : Mat} {A : ℂ → Mat}

omit [DecidableEq F] in
theorem sector_control (E : Counterterms F) (h : Grading κ) {c : ClosedLoop C → F → ℝ}
    (hc : External C) (hv : ∀ z, PV Φ.mass (c z)) (hA : Entire A) (ht : LineGood P Φ Q (A 0)) :
    Controlled (fun z x => sectorTerm P Φ α β lor E h c (lines Q (A z) x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed_family Φ c hv (massCount (C := C) α β) (parity α β)
    have hh := sum_control (L := n C) Finset.univ _ fun j _ =>
      line_plane_piece P Φ E h α β lor hc ha hA ht (W.pass j) (W.settled j) (W.weight j)
    apply congr_control hh
    filter_upwards [(hA.cont.tendsto 0).eventually ht.near] with z hz
    funext x
    rw [sectorTerm, ite_eq_left ha, W.value _ (hz.valid x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [sectorTerm, ite_eq_right ha]
    exact zero_control

theorem evalOn_control (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (hA : Entire A) (ht : LineGood P Φ Q (A 0)) (e : Pins nf na) :
    Controlled (fun z => evalOn P Φ D g pi q Q e (A z)) := by
  have hh := sum_control (L := n C) Finset.univ _ fun σ _ => sum_control Finset.univ _ fun s _ =>
    sum_control Finset.univ _ fun t _ => sum_control Finset.univ _ fun l _ =>
      scale_control (boundary P Φ (carry P Φ D g (coloring Φ σ)) (spot κ) s t l pi q
        e.1 e.2.1 e.2.2 C)
        (sector_control s t l (carry P Φ D g (coloring Φ σ)) (spot κ) hc
          (blockWeight_family hB σ) hA ht)
  exact congr_control hh (Eventually.of_forall fun z => funext fun x =>
    (amplitude_blocks P pi q e.1 e.2.1 e.2.2 hb _ 0).symm)

theorem evalOn_integrable (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineGood P Φ Q U) (e : Pins nf na) : Integrable (evalOn P Φ D g pi q Q e U) :=
  control_integrable (evalOn_control pi q hB hb hc (A := fun _ => U)
    (fun _ _ => differentiable_const _) ht e)

theorem planeValue_change (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineGood P Φ Q U) (e : Pins nf na) :
    ∀ᶠ W in 𝓝 (1 : Mat), W.det ^ n C * planeValue P Φ D g pi q Q e (U * W) =
      planeValue P Φ D g pi q Q e U := by
  apply (plane_change P Φ D g pi q Q e).change
  refine ht.near.mono fun V hV B hB' z hz => ?_
  have he : LineGood P Φ Q (B (0 + z)) := by rwa [zero_add, hz]
  apply analytic_from_zero
  exact (evalOn_control pi q hB hb hc (hB'.translate z) he e).analytic.1

/-! ### From the prescribed value to the integral over imaginary energies -/

/-- The energy contour can be shifted to imaginary energies without crossing a pole. -/
theorem response_eq (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (hg : ∀ s, LineGood P Φ (extPart C po pi q) (RealForm.plane s)) (e : Pins nf na) :
    response P Φ D g po pi q e.1 e.2.1 e.2.2 C 0 =
      RealForm.wick (n C) * planeValue P Φ D g pi q (extPart C po pi q) e (RealForm.plane 0) := by
  have hs : response P Φ D g po pi q e.1 e.2.1 e.2.2 C 0 =
      Plane.scale (n C) * planeValue P Φ D g pi q (extPart C po pi q) e diag := by
    simp only [response, integralAtZero, deformed, Plane.scale, planeValue, evalOn, base_lines,
      integral_const_mul, mul_assoc]
  have h := RealForm.invariant RealForm.path RealForm.invertible
    (J := planeValue P Φ D g pi q (extPart C po pi q) e)
    (fun s => planeValue_change pi q hB hb hc (hg s) e) 1 0
  rw [RealForm.at_one, det_diag, RealForm.det] at h
  rw [hs, Plane.scale, RealForm.wick, mul_right_comm, h, mul_right_comm]

/-! ### Continuation from real momenta -/

variable (P Φ D g) (w : Line C → CVec)

/-- The amplitude at a regular complex point is the continuation of the regulated amplitude along
the time axis. No condition on the counterterms is needed. -/
theorem axis_amplitude {d : ℝ} (hd : d ≠ 0) (hw : LineSafe P Φ w) (e : Pins nf na) :
    Continues (fun t => Frame.weighted {P with ε := d * prescriptionAt t} Φ D g pi q (sliced w t) e)
      (amplitude P Φ D g pi q e.1 e.2.1 e.2.2 w 0) := by
  have he (t : ℝ) : Frame.weighted {P with ε := d * prescriptionAt t} Φ D g pi q (sliced w t) e =
      amplitude P Φ D g pi q e.1 e.2.1 e.2.2 (fun i => cv (sliced w t i))
        (d * prescriptionAt t) :=
    regulatedAmplitude_eq P Φ D g pi q e.1 e.2.1 e.2.2 (sliced w t)
      (mul_ne_zero hd (prescription_pos t).ne')
  simp_rw [he]
  unfold amplitude
  refine Continues.sum _ fun x _ => (Continues.const _).mul ?_
  refine Continues.sum _ fun a _ => Continues.sum _ fun b _ => Continues.sum _ fun l _ => ?_
  refine (Continues.const _).mul ?_
  simp only [colorTerm_real]
  by_cases h : Permitted a b C
  · rw [colorTerm, ite_eq_left h]
    refine (line_skeleton P Φ _ _ a b l hd hw).mul ?_
    refine Continues.prod _ fun f _ => ?_
    have hm (t : ℝ) : massFactor Φ (d * prescriptionAt t) (massCount a b f) (coloring Φ x f.1)
        (sliced w t (.inl f)) = (Φ.mass (coloring Φ x f.1) : ℂ) ^ massCount a b f *
          (denC (Φ.mass (coloring Φ x f.1)) (d * prescriptionAt t)
            (cv (Frame.axis (w (.inl f)) t)))⁻¹ := by
      simp only [massFactor, dProd, denC_cv, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      rfl
    simp only [hm]
    exact (Continues.const _).mul (axis_inv hd _ (hw (.inl f) _ (carried_coloring x f)))
  · rw [colorTerm, ite_eq_right h]
    have hz (t : ℝ) : skeleton {P with ε := d * prescriptionAt t} Φ
        (carry P Φ D g (coloring Φ x)) (spot κ) a b l (sliced w t) *
          ∏ f, massFactor Φ (d * prescriptionAt t) (massCount a b f) (coloring Φ x f.1)
            (sliced w t (.inl f)) = 0 := by
      rw [skeleton, forbidden {P with ε := d * prescriptionAt t} Φ _ _ a b l h
        (fun f => sliced w t (.inl f)), zero_mul, zero_mul]
    simp only [hz]
    exact Continues.const _

end

end QED.LeptonFamilies

end
