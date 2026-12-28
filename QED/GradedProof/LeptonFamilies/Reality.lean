/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Covariance
public import QED.FourLoop.PowerCounting.SharpTwo

/-!
# Reality of the limits `ε → 0⁺` below the thresholds, for any family of leptons

`limitValue_conj`: below the thresholds the limit value of a graph is skew under the Dirac conjugate
of its external spin indices. At imaginary energies this is a symmetry of the integrand; along a ray
of external momenta it follows by analyticity.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.TwoLoop.LimitCovariance
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Network
open QED.PowerCounting.RealForm
open scoped Classical Matrix ComplexConjugate

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
  {D : Counterterms F} {g : Grading κ} {rep : F → F}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

theorem amplitude_conj (hc : External C) {w : Line C → CVec} (hw : LineSafe P Φ w)
    (e : Pins nf na) :
    (-1 : ℂ) ^ (n C + 1) * LeptonFamilies.amplitude P Φ D g pi q e.1 e.2.1 e.2.2 w 0 =
      ∑ b, mirror e b *
        conj (LeptonFamilies.amplitude P Φ D g pi q b.1 b.2.1 b.2.2 (bar w) 0) := by
  refine ((Continues.const _).mul
    (LeptonFamilies.axis_amplitude P Φ D g pi q w (d := -1) (by norm_num) hw e)).unique
      (Continues.sum _ fun b _ => (Continues.const _).mul (reflected
        (LeptonFamilies.axis_amplitude P Φ D g pi q (bar w) one_ne_zero hw.bar b))) ?_
  intro t
  simp only [bar_slice, prescriptionAt, neg_sq, one_mul, neg_one_mul]
  exact RealForm.real {P with ε := 1 + t ^ 2} Φ D g pi q (sliced w t) hc e

theorem planeValue_conj (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    {Q : Line C → Vec} (ht : LineGood P Φ Q (RealForm.plane 0)) (pi : Fin nf → Vec)
    (q : Fin na → Vec) (e : Pins nf na) :
    (-1 : ℂ) ^ (n C + 1) * planeValue P Φ D g pi q Q e (RealForm.plane 0) =
      transform (fun b => planeValue P Φ D g pi q Q b (RealForm.plane 0)) e := by
  have he (b) : planeValue P Φ D g pi q Q b reflectedPlane =
      planeValue P Φ D g pi q Q b (RealForm.plane 0) :=
    real_invariant (plane_change P Φ D g pi q Q b) _ unimodular
  unfold transform
  conv_rhs => simp only [← he]
  unfold planeValue
  simp only [← integral_conj, ← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [LeptonFamilies.evalOn, reflected_lines]
    exact amplitude_conj hc (ht.safe x) _
  · intro b _
    exact (conjCLE.toContinuousLinearMap.integrable_comp
      (evalOn_integrable pi q hB hb hc (line_good_reflected ht) b)).const_mul _

/-- The limit values of a graph as a function of the external indices. -/
def entries (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (C : Contraction nf na κ)
    (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec) (e : Pins nf na) : ℂ :=
  limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2

theorem entries_conj (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C 0)
    (hg : ∀ s, LineGood P Φ (extPart C po pi q) (RealForm.plane s)) (e : Pins nf na) :
    transform (entries P Φ D C g po pi q) e = -entries P Φ D C g po pi q e := by
  have he : entries P Φ D C g po pi q = fun e => RealForm.wick (n C) *
      planeValue P Φ D g pi q (extPart C po pi q) e (RealForm.plane 0) := by
    funext e
    exact (limitValue_eq _ _ _ hB hb hc ht).trans (response_eq po pi q hB hb hc hg e)
  rw [he, transform_mul, ← planeValue_conj hB hb hc (hg 0), ← mul_assoc, phases, neg_mul]

/-- **Reality of the limit value of a graph** below the thresholds. -/
theorem limitValue_conj (hA : Admissible P Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (hr : RayClear P Φ C po pi q) : Skew (entries P Φ D C g po pi q) := by
  intro e
  have hu (t : ℝ) (b : Pins nf na) : entries P Φ D C g (t • po) (t • pi) (t • q) b =
      limitValue P Φ D C g (t • po) (t • pi) (t • q) b.1 b.2.1 b.2.2 := rfl
  have ha : AnalyticOnNhd ℝ (fun t : ℝ =>
      transform (entries P Φ D C g (t • po) (t • pi) (t • q)) e) (Set.Icc 0 1) := fun x hx =>
    analytic_sum _ _ fun b => analyticAt_const.mul
      (analytic_conj (ray_analytic hA.toBlocks hb hc hr b x hx))
  have hv : AnalyticOnNhd ℝ (fun t : ℝ =>
      -entries P Φ D C g (t • po) (t • pi) (t • q) e) (Set.Icc 0 1) := fun x hx =>
    (ray_analytic hA.toBlocks hb hc hr e x hx).neg
  have hg (s) : LineGood P Φ
      (extPart C ((0 : ℝ) • po) ((0 : ℝ) • pi) ((0 : ℝ) • q)) (RealForm.plane s) := by
    rw [zero_smul, zero_smul, zero_smul, zero_parts]
    exact hA.good_plane C s
  have he := ha.eqOn_of_preconnected_of_eventuallyEq hv isPreconnected_Icc (z₀ := 0) (by simp)
    (by
      filter_upwards [line_good_compact RealForm.path (cont_parts C po pi q).continuousAt hg,
        hA.clear_near C po pi q] with t ht hr
      exact entries_conj hA.toBlocks hb hc hr ht e)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  simpa only [one_smul] using he

end

end QED.LeptonFamilies

end
