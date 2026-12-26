/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtProjValue, retaining integrability and the integral value.
-/
module


public import QED.FourLoop.OpenLine.OpenParametric

/-!
# Both the 16-dimensional and Feynman-parameter representations of each bare coefficient
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)
open QED.Integration.LoopParam (pvL)
theorem actual_integral {β : Fin L → ℝ} {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue β R v)
    (hβ : ∀ s, β s ≠ 0) {m : ℕ} {S : ProjLines L (Fin (m + 1))}
    {P : MvPolynomial (Fin L × Fin 4) ℂ} (hb : S.Gap β)
    (hdeg : P.totalDegree + 4 * L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, (S.row i s : ℝ) * y s = 0) → y = 0)
    (hP : ∀ k : Fin L → Fin 4 → ℝ, (∀ s, dotV (cx (k s)) (cx (k s)) ≠ 0) →
      (∀ i, S.den 0 0 0 (fun s => cx (k s)) i ≠ 0) → S.polyF P (fun s => cx (k s)) = R k) :
    Integrable (fun ℓ => S.polyF P (shiftPt I β ℓ)) ∧
    v = I ^ L * (∫ ℓ, S.polyF P (shiftPt I β ℓ)) ∧
    v = pvL S.α S.q S.M P := by
  obtain ⟨F, hF, hR, hint, rfl⟩ := h
  have hae : ∀ᵐ ℓ : Fin L → Fin 4 → ℝ, F (shiftPt I β ℓ) = S.polyF P (shiftPt I β ℓ) := by
    filter_upwards [ae_energy_ne_zero] with ℓ hℓ
    obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb ℓ
    refine continuation_unique (hF ℓ) ⟨δ, hδ, fun a ha =>
      ProjLines.analyticAt_polyF (hD a ha)⟩ ?_
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [hR ℓ hℓ, eventually_dotV_ne_zero hβ hℓ, hev] with a h1 h2 h3
    have h4 := hD a (by simpa using h3)
    rw [h1]
    rw [shiftPt_ofReal] at h4 ⊢
    exact (hP _ h2 h4).symm
  rw [integral_congr_ae hae]
  refine ⟨hint.congr hae, rfl, ?_⟩
  exact ProjLines.integral_eq_pvL hb hdeg hspan (hint.congr hae)

theorem single_parametric (ha : a ∈ Index.catalogue)
    (Q : Params) (he : Q.e ≠ 0) {β : Fin 4 → ℝ} (hb : Safe Q (fun j => Q.m * β j)) :
    let f := a.shiftedIntegrand (Q.mγ/Q.m) (Q.Λ/Q.m) β
    let v := unit4 * normalized Q.e (linkProj Q.m (a.after Q))
    Integrable f ∧ v = (∫ ℓ, f ℓ) ∧ v = a.integral (Q.mγ/Q.m) (Q.Λ/Q.m) := by
  obtain ⟨_,m⟩ := parent_match ha
  have hz (i : Fin 4) : β i ≠ 0 := ((rescale_safe hb).down i).ne
  have hh := actual_integral (normalize_contour ha Q he hb) hz (m.sys_gap hb)
    (a.full_degree _ _) (a.span _ _) (fun k _ => a.raw_eq _ _ k)
  rw [show I^4=1 from by rw [show 4=2*2 from rfl,pow_mul,I_sq];norm_num,one_mul] at hh
  exact hh

def allParametric (g u : ℝ) := ∑ s : Slot, (pick s).integral g u
def allShifted (g u : ℝ) (β : Fin 4 → ℝ) (ℓ : Fin 4 → Vec) :=
  ∑ s : Slot, (pick s).shiftedIntegrand g u β ℓ

theorem bare_parametric (Q : Params) (he : Q.e ≠ 0) (hm : 0 < Q.m) (hg : 0 < Q.mγ)
    (hu : 0 < Q.Λ) :
    let f := allShifted (Q.mγ/Q.m) (Q.Λ/Q.m) (bend Q)
    let v := unit4 * normalized Q.e (linkProj Q.m (allAfter Q))
    (∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      EntryLim (allInputs Q) x.1 x.2 (allAfter Q x.1 x.2)) ∧
    Motion.Differentiated Q.m (allAfter Q) ∧
    Integrable f ∧ v = (∫ ℓ, f ℓ) ∧ v = allParametric (Q.mγ/Q.m) (Q.Λ/Q.m) := by
  have hb := bend_safe Q hm hg hu
  have hz := shifted_bare Q he hb
  have hi (s : Slot) := single_parametric (picked s) Q he hb
  have hd (s : Slot) : Motion.Differentiated Q.m ((pick s).after Q) := by
    obtain ⟨_,m⟩ := parent_match (picked s)
    exact (m.along Q hb).2.1
  dsimp only
  refine ⟨hz.1,hz.2.1,integrable_finsetSum _ (fun s _ => (hi s).1),?_⟩
  rw [allAfter,Motion.project_sum hd,allParametric]
  simp only [allShifted,normalized,Finset.mul_sum,Finset.sum_div]
  rw [integral_finsetSum _ (fun s _ => (hi s).1)]
  exact ⟨Finset.sum_congr rfl (fun s _ => (hi s).2.1),Finset.sum_congr rfl (fun s _ => (hi s).2.2)⟩

end
end QED.OpenCatalogue.Routing
end
