/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Disk

/-!
# Lorentz covariance of the limits `ε → 0⁺`, for any family of leptons

`limitValue_covariant`: let `M` be a Lorentz transformation with a spin lift. If the external
momenta, scaled by every `t` in `[0, 1]`, can be routed without meeting a threshold, both before and
after `M`, then the limit value of a graph transforms with `M` and its spin lift. Near zero momentum
this is a rotation of the plane of integration; along the ray it follows by analyticity.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.Graded QED.TwoLoop.Routing QED.TwoLoop.Relabel
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Plane QED.PowerCounting.Network
open scoped Classical

namespace QED.LeptonFamilies

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
  {D : Counterterms F} {g : Grading κ} {rep : F → F}
variable {M : RealMat} {S T : Mat}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

/-- Covariance of the integrand at a regular complex point. -/
theorem amplitude_law (hc : ExternalsAttached C) {w : Line C → CVec} (hw : LineSafe P Φ w)
    (h : IsSpinLift M S T) (e : Pins nf na) :
    LeptonFamilies.amplitude P Φ D g (act M pi) (act M q) e.1 e.2.1 e.2.2
        (fun i => cm M *ᵥ w i) 0 =
      ∑ p, outer M S T e p * LeptonFamilies.amplitude P Φ D g pi q p.1 p.2.1 p.2.2 w 0 := by
  refine (LeptonFamilies.axis_amplitude P Φ D g _ _ _ one_ne_zero (hw.mul (spin_orth h)) e).unique
    (Continues.sum Finset.univ (fun p _ => (Continues.const (outer M S T e p)).mul
      (LeptonFamilies.axis_amplitude P Φ D g _ _ _ one_ne_zero hw p))) ?_
  intro t
  have ha : sliced (fun i => cm M *ᵥ w i) t = act M (sliced w t) :=
    funext fun i => axis_mul M (w i) t
  rw [ha]
  exact real_law _ Φ D g pi q _ hc h e

/-- The transformed momenta on the transformed plane. -/
theorem planeValue_moved (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C 0) (h : IsSpinLift M S T) (e : Pins nf na) :
    planeValue P Φ D g (act M pi) (act M q) (extPart C (act M po) (act M pi) (act M q)) e
        (cm M * Plane.diag) =
      ∑ b, outer M S T e b * planeValue P Φ D g pi q (extPart C po pi q) b Plane.diag := by
  unfold planeValue
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [LeptonFamilies.evalOn, base_move, base_lines]
    exact amplitude_law hc.attached (ht.safe x) h e
  · intro b _
    exact (evalOn_integrable pi q hB hb hc (line_good_base ht) b).const_mul _

theorem Admissible.good_frame (hA : Admissible P Φ rep) (C : Contraction nf na κ) (h : Orth M) :
    LineGood P Φ (0 : Line C → Vec) (cm M * Plane.diag) := by
  have h0 : LineGood P Φ (0 : Line C → Vec) Plane.diag := by
    rw [← zero_parts C]
    exact line_good_base (hA.straight (zero_parts C))
  intro i
  obtain ⟨K, hK, hl⟩ := h0 i
  refine ⟨K, hK, fun m hm x => ?_⟩
  have hx := base_point M 0 (reading (coefficients C i) x)
  rw [Matrix.mulVec_zero] at hx
  rw [Pi.zero_apply, hx, den_mul h]
  exact hl m hm x

/-- Near zero momentum the plane can be turned back. -/
theorem Admissible.orbit (hA : Admissible P Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (h : IsSpinLift M S T) {Q : ℝ → Line C → Vec} (hQ : ContinuousAt Q 0) (hz : Q 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (e : Pins nf na),
      planeValue P Φ D g pIn qIn (Q t) e (cm M * Plane.diag) =
        planeValue P Φ D g pIn qIn (Q t) e Plane.diag := by
  obtain ⟨v, hv, hn, hm⟩ := direction (spin_orth h)
  have hg (s) : LineGood P Φ (Q 0) (family v s) := by
    rw [hz]
    exact hA.good_frame C (mirror_orth hv hn s)
  filter_upwards [line_good_compact (continuous_family hv hn) hQ hg] with t ht
  intro pIn qIn e
  exact same_frame (plane_change P Φ D g pIn qIn (Q t) e) h hv hn hm
    fun s => planeValue_change pIn qIn hA.toBlocks hb hc (ht s) e

/-- Without a shift the limit value is an integral over the tilted plane `Plane.diag`. -/
theorem limitValue_straight (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (ht : LineClear P Φ po pi q C 0) (e : Pins nf na) :
    limitValue P Φ D C g po pi q e.1 e.2.1 e.2.2 =
      Plane.scale (n C) * planeValue P Φ D g pi q (extPart C po pi q) e Plane.diag := by
  rw [limitValue_eq _ _ _ hB hb hc ht]
  simp only [LeptonFamilies.response, integralAtZero, LeptonFamilies.deformed, Plane.scale,
    planeValue, LeptonFamilies.evalOn, base_lines, integral_const_mul, mul_assoc]

theorem Admissible.clear_near (hA : Admissible P Φ rep) (C : Contraction nf na κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, LineClear P Φ (t • po) (t • pi) (t • q) C 0 :=
  LineClear.open_path (by simp only [zero_smul]; exact hA.straight (zero_parts C)) (scaling po pi q)

theorem Admissible.small (hA : Admissible P Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (h : IsSpinLift M S T) (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ e : Pins nf na,
      limitValue P Φ D C g (t • act M po) (t • act M pi) (t • act M q) e.1 e.2.1 e.2.2 =
        ∑ b, outer M S T e b *
          limitValue P Φ D C g (t • po) (t • pi) (t • q) b.1 b.2.1 b.2.2 := by
  have hr := hA.orbit (D := D) (g := g) hb hc h
    (cont_parts C (act M po) (act M pi) (act M q)).continuousAt
    (by simp only [zero_smul, zero_parts])
  filter_upwards [hr, hA.clear_near C po pi q,
    hA.clear_near C (act M po) (act M pi) (act M q)] with t ho ht ht'
  intro e
  rw [limitValue_straight hA.toBlocks hb hc ht', ← ho (t • act M pi) (t • act M q) e,
    act_scale, act_scale, act_scale, planeValue_moved hA.toBlocks hb hc ht h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [limitValue_straight hA.toBlocks hb hc ht]
    ring

/-- The external momenta, scaled by every `t` in `[0, 1]`, can be routed below the thresholds. -/
def RayClear (P : Params) (Φ : Lepton.Flavors F) (C : Contraction nf na κ)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ θ, LineClear P Φ (t • po) (t • pi) (t • q) C θ

theorem ray_analytic (hB : Blocks Φ rep) (hb : Blocked Φ D g rep C) (hc : External C)
    (hr : RayClear P Φ C po pi q) (e : Pins nf na) :
    AnalyticOnNhd ℝ (fun t : ℝ =>
      limitValue P Φ D C g (t • po) (t • pi) (t • q) e.1 e.2.1 e.2.2) (Set.Icc 0 1) := by
  intro s hs
  apply from_zero
  have hu (p : Vec) : Curve (fun t : ℝ => (s + t) • p) := by
    simpa only [add_smul] using Curve.linear (s • p) p
  have hv : ExternalCurve (fun t : ℝ => (s + t) • po) (fun t => (s + t) • pi)
      (fun t => (s + t) • q) :=
    ⟨fun i => hu (po i), fun i => hu (pi i), fun i => hu (q i)⟩
  exact limitValue_analytic e.1 e.2.1 e.2.2 hB hb hc
    (by simpa only [add_zero] using! hr s hs) hv

/-- **Lorentz covariance of the limit value of a graph.** -/
theorem limitValue_covariant (hA : Admissible P Φ rep) (hb : Blocked Φ D g rep C)
    (hc : External C) (h : IsSpinLift M S T) (hr : RayClear P Φ C po pi q)
    (hr' : RayClear P Φ C (act M po) (act M pi) (act M q)) (e : Pins nf na) :
    limitValue P Φ D C g (act M po) (act M pi) (act M q) e.1 e.2.1 e.2.2 =
      ∑ b, outer M S T e b * limitValue P Φ D C g po pi q b.1 b.2.1 b.2.2 := by
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => ∑ b, outer M S T e b *
      limitValue P Φ D C g (t • po) (t • pi) (t • q) b.1 b.2.1 b.2.2) (Set.Icc 0 1) :=
    fun x hx => analytic_sum _ _ fun b =>
      analyticAt_const.mul (ray_analytic hA.toBlocks hb hc hr b x hx)
  have he := (ray_analytic hA.toBlocks hb hc hr' e).eqOn_of_preconnected_of_eventuallyEq ha
    isPreconnected_Icc (z₀ := 0) (by simp)
    ((hA.small (D := D) (g := g) hb hc h po pi q).mono fun t ht => ht e)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  simpa only [one_smul] using he

end

end QED.LeptonFamilies

end
