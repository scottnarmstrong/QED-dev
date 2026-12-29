/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.EntryValue
public import QED.FourLoop.GroupV.Link.EntryPointwise

/-!
# The magnetic moment of a graph at fixed regulators
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetCLink (RepC)
open QED.OpenCatalogue.Routing
open MeasureTheory

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The shift of the contour is admissible for at most four loops. -/
private theorem safe_shift (hA : ContourShiftBounds) (P : Params) (hP : Physical P) {l : ℕ}
    (hl : l ≤ 4) : Safe (Index.physical P (flavors P)) (fun _ :
        Fin l => -(P.m * contourShift P)) := by
  obtain ⟨hb, _, hγ, hΛ, hfour⟩ := hA P hP
  refine ⟨hP.hm, fun _ => neg_lt_zero.mpr (mul_pos hP.hm hb), ?_, ?_, ?_⟩
  · intro j
    change -(-(P.m * contourShift P)) < P.mγ
    simpa only [neg_neg, mul_comm P.m (contourShift P)] using hγ
  · intro j
    change -(-(P.m * contourShift P)) < P.Λ
    simpa only [neg_neg, mul_comm P.m (contourShift P)] using hΛ
  · change -P.m < ∑ _j : Fin l, -(P.m * contourShift P)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hl' : (l : ℝ) ≤ 4 := by exact_mod_cast hl
    have hb' : (l : ℝ) * contourShift P < 1 :=
      (mul_le_mul_of_nonneg_right hl' hb.le).trans_lt hfour
    calc
      -P.m = -(P.m * 1) := by rw [mul_one]
      _ < -(P.m * ((l : ℝ) * contourShift P)) := neg_lt_neg (mul_lt_mul_of_pos_left hb' hP.hm)
      _ = (l : ℝ) * -(P.m * contourShift P) := by ring

/-- Every vertex sample comes from a catalogue entry with at least one vertex. -/
theorem vertex_rep {n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue n) :
    ∃ (m : ℕ) (R : RepC (m + 1)), R ∈ OpenCatalogue.entries (2 * n + 1) (m + 1) ∧
      (⟨m + 1, R.kinds, R.rep, R.grad⟩ : CatalogueEntry 1) = e := by
  unfold vertexCatalogue at he
  obtain ⟨N, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp he
  cases N with
  | zero => simp [OpenCatalogue.entries, OpenCatalogue.codes] at hR
  | succ m => exact ⟨m, R, hR, rfl⟩

/-- Integrate a pointwise identity after reflecting and relabeling the loop variables. -/
theorem reflected_integral (hvol : MeasurePreservingNegReindex) (u : PlacedWord) (π :
    ↥u.photons ≃ Fin u.photonCount)
    (c : ℂ) (g : (Fin u.photonCount → Momentum) → ℂ) {f : Reference.PhotonMomenta u.w → ℂ} (hf :
        Integrable f)
    (hpoint : ∀ y : Reference.PhotonMomenta u.w, c * g (fun j => -y (π.symm j)) = f y) :
    c * (∫ x, g x) = ∫ y, f y := by
  let e : Reference.PhotonMomenta u.w ≃ᵐ (Fin u.photonCount → Momentum) :=
    MeasurableEquiv.arrowCongr' π (MeasurableEquiv.neg Momentum)
  have he : MeasurePreserving e volume volume := hvol u π
  have hpoint' (x : Fin u.photonCount → Momentum) : c * g x = f (e.symm x) := by
    have h := hpoint (e.symm x)
    change c * g (e (e.symm x)) = _ at h
    simpa only [e.apply_symm_apply] using h
  have hmap : Measure.map e.symm volume = volume := (MeasurePreserving.symm e he).map_eq
  have hmeas : AEStronglyMeasurable f (Measure.map e.symm volume) := by
    rw [hmap]
    exact hf.aestronglyMeasurable
  calc
    c * (∫ x, g x) = ∫ x, c * g x := (integral_const_mul c g).symm
    _ = ∫ x, f (e.symm x) := integral_congr_ae (Filter.Eventually.of_forall hpoint')
    _ = ∫ y, f y := by
      rw [← integral_map e.symm.measurable.aemeasurable hmeas, hmap]

/-- The vertex convention multiplies the catalogue amplitude by the outer factor of 1/i. -/
theorem vertexEntry_eq (P : Params) (D : Ct) {m : ℕ} (R : RepC (m + 1)) :
    entryVertex P D ⟨m + 1, R.kinds, R.rep, R.grad⟩ =
      fun ε => (1 / Complex.I) • onEntry P (flavors P) D R.rep R.grad ε := by
  funext ε p' p μ
  ext i j
  rfl

/-- The magnetic moment of a graph with its counterterms: the vertex of an entry has the limit `ε →
0⁺` near zero momentum transfer, this limit is differentiable there, and its projection on the
Pauli form factor is `physicalValue`; from the statements it depends on. -/
private theorem soft_entryVertex_of : ContourShiftBounds → PhysicalValueEq →
    IntegrandEqPhysicalIntegrand → MeasurePreservingNegReindex → SoftEntryVertex := by
  intro hA hF hpoint hvol P D hP n hn u r hur e he hcode
  obtain ⟨m, R, hR, rfl⟩ := vertex_rep he
  have h : Standard R.rep := standard_of_entry (Nat.zero_lt_succ (2 * n)) R hR
  obtain ⟨π, d, tag, ht, hg⟩ := hpoint P D hP n hn u r hur m R hR hcode h
  have horder : u.photonCount ≤ 4 := hur.2.1.trans hn.2
  have hb := safe_shift hA P hP horder
  have hlo : 0 < u.photonCount := hur.1
  have hsoft := (h.soft P (flavors P) D d (h.layout d ht) R.grad hlo rfl hb).2
  have hnear : IsNearShell P .pauli 1 := by
    refine ⟨?_, fun _ => rfl⟩
    rw [sub_self, abs_zero]
    exact half_pos (hA P hP).1
  have hp := (hF P D hP .pauli n hn 1 hnear u r hur).1
  have hvalue := reflected_integral hvol u π ((1 / Complex.I) * Complex.I ^ u.photonCount)
    (h.integrand P (flavors P) D d (h.layout d ht) R.grad (fun _ => -(P.m * contourShift P))) hp hg
  rw [vertexEntry_eq, physicalValue, ← hvalue, mul_assoc]
  exact Soft.smul _ hsoft

/-- **The magnetic moment of a graph with its counterterms**: the vertex of an entry has the limit
`ε → 0⁺` near zero momentum transfer, this limit is differentiable there, and its projection on the
Pauli form factor is `physicalValue`. -/
theorem soft_entryVertex : SoftEntryVertex :=
  soft_entryVertex_of contourShift_bounds physicalValue_eq integrand_eq_physicalIntegrand
    measurePreserving_neg_reindex

end

end QED.FourLoop.GroupV.Link
