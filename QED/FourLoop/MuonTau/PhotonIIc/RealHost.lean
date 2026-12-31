module

public import QED.FourLoop.SetTwo.HostMixRadial

/-! Linearity and continuity of the real marked host for dominated radial lines. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open OrderNine
open KS (Physical)
open Integration.TwoLoop
open TwoLoop.UnitLLink TwoLoop.UnitVPLink TwoLoop.UnitSCLimit
open ChainProof.SetCUnitM ChainProof.SetCRegDisp

variable {P : Params} {R S : ℝ → ℝ} {A B C D : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

theorem curve_congr {U V : ℝ → ℝ} (h : Curve C U) (he : EqOn U V (Ioi 0)) :
    Curve C V := by
  have ev (s : ℝ) (hs : 0 < s) : U =ᶠ[𝓝 s] V :=
    (lt_mem_nhds hs).mono fun _ hx => he hx
  have hd : EqOn (deriv U) (deriv V) (Ioi 0) :=
    fun s hs => (ev s hs).deriv_eq
  have ed (s : ℝ) (hs : 0 < s) : deriv U =ᶠ[𝓝 s] deriv V :=
    (lt_mem_nhds hs).mono fun _ hx => hd hx
  exact ⟨h.nonneg, fun s hs => (h.smooth s hs).congr_of_eventuallyEq (ev s hs).symm,
    fun s hs => (h.twice s hs).congr_of_eventuallyEq (ed s hs).symm,
    fun s hs => he hs ▸ h.bound s hs, fun s hs => hd hs ▸ h.slope s hs,
    fun s hs => (ed s hs).deriv_eq ▸ h.second s hs⟩

theorem curve_add {U V : ℝ → ℝ} (h : Curve A U) (k : Curve B V) :
    Curve (A+B) (U+V) := by
  have he : EqOn (deriv (U+V)) (deriv U+deriv V) (Ioi 0) :=
    fun s hs => ((h.smooth s hs).hasDerivAt.add (k.smooth s hs).hasDerivAt).deriv
  have ev (s : ℝ) (hs : 0 < s) : deriv (U+V) =ᶠ[𝓝 s] deriv U+deriv V :=
    (lt_mem_nhds hs).mono fun _ hx => he hx
  refine ⟨add_nonneg h.nonneg k.nonneg, fun s hs => (h.smooth s hs).add (k.smooth s hs),
    fun s hs => ((h.twice s hs).add (k.twice s hs)).congr_of_eventuallyEq (ev s hs),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Pi.add_apply, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h.bound s hs) (k.bound s hs))
  · rw [he hs, Pi.add_apply, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h.slope s hs) (k.slope s hs))
  · rw [(ev s hs).deriv_eq, ((h.twice s hs).hasDerivAt.add (k.twice s hs).hasDerivAt).deriv,
      add_div]
    exact (abs_add_le _ _).trans (add_le_add (h.second s hs) (k.second s hs))

theorem curve_scale {U : ℝ → ℝ} (h : Curve A U) (c : ℝ) :
    Curve (|c| * A) (c • U) := by
  have he : EqOn (deriv (c • U)) (c • deriv U) (Ioi 0) :=
    fun s hs => ((h.smooth s hs).hasDerivAt.const_mul c).deriv
  have ev (s : ℝ) (hs : 0 < s) : deriv (c • U) =ᶠ[𝓝 s] c • deriv U :=
    (lt_mem_nhds hs).mono fun _ hx => he hx
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, fun s hs => (h.smooth s hs).const_mul c,
    fun s hs => ((h.twice s hs).const_mul c).congr_of_eventuallyEq (ev s hs),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound s hs) (abs_nonneg _)
  · rw [he hs, Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.slope s hs) (abs_nonneg _)
  · rw [(ev s hs).deriv_eq]
    change |deriv (fun y => c * deriv U y) s| ≤ _
    rw [((h.twice s hs).hasDerivAt.const_mul c).deriv, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.second s hs) (abs_nonneg _)

theorem envelope_add (h : Envelope R A) (k : Envelope S B) :
    Envelope (R+S) (A+B) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.measurable.add k.measurable, fun s hs => by
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.decay s hs) (k.decay s hs))⟩

theorem envelope_scale (h : Envelope R A) (c : ℝ) :
    Envelope (c • R) (|c| * A) :=
  ⟨mul_nonneg (abs_nonneg _) h.nonneg, h.measurable.const_smul c, fun s hs => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.decay s hs) (abs_nonneg _)⟩

/-- A chart evaluated on a line in physical units. -/
def readLine (P : Params) (ν : Measure Ω) (M : (ℝ → ℝ) → Ω → ℝ) (R : ℝ → ℝ) :=
  ∫ u, M (normalize P R) u ∂ν

theorem normalize_add (P : Params) (R S : ℝ → ℝ) :
    normalize P (R + S) = normalize P R + normalize P S := by
  funext s
  simp [normalize, mul_add]

theorem normalize_scale (P : Params) (R : ℝ → ℝ) (c : ℝ) :
    normalize P (c • R) = c • normalize P R := by
  funext s
  simp [normalize, mul_left_comm]

theorem readLine_add (h : Chart ν M) (hR : Curve A (normalize P R))
    (hS : Curve B (normalize P S)) :
    readLine P ν M (R + S) = readLine P ν M R + readLine P ν M S := by
  unfold readLine
  rw [← integral_add (h.integrate hR) (h.integrate hS), normalize_add]
  refine integral_congr_ae (h.sites.mono fun u hu => ?_)
  obtain ⟨s,t,a,b,c,d,hs,ht,he⟩ := hu
  have hd (x : ℝ) (hx : 0 < x) :
      deriv (normalize P R + normalize P S) x =
        deriv (normalize P R) x + deriv (normalize P S) x :=
    ((hR.smooth _ hx).hasDerivAt.add (hS.smooth _ hx).hasDerivAt).deriv
  simp only [he, hd s hs, hd t ht, Pi.add_apply]
  ring

theorem readLine_scale (h : Chart ν M) (hR : Curve A (normalize P R)) (c : ℝ) :
    readLine P ν M (c • R) = c * readLine P ν M R := by
  unfold readLine
  rw [← integral_const_mul, normalize_scale]
  refine integral_congr_ae (h.sites.mono fun u hu => ?_)
  obtain ⟨s,t,a,b,e,d,hs,ht,he⟩ := hu
  have hd (x : ℝ) (hx : 0 < x) :
      deriv (c • normalize P R) x = c * deriv (normalize P R) x :=
    ((hR.smooth _ hx).hasDerivAt.const_mul c).deriv
  simp only [he, hd s hs, hd t ht, Pi.smul_apply, smul_eq_mul]
  ring

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {Z : ι → ℝ → ℝ}

theorem readLine_tendsto (h : Chart ν M) (hR : Curve A (normalize P R))
    (hZ : ∀ᶠ i in l, Curve A (normalize P (Z i)))
    (ht : ∀ x, 0 ≤ x → Tendsto (fun i => Z i x) l (𝓝 (R x))) :
    Tendsto (fun i => readLine P ν M (Z i)) l (𝓝 (readLine P ν M R)) := by
  have hv (s : ℝ) (hs : 0 < s) :
      Tendsto (fun i => normalize P (Z i) s) l (𝓝 (normalize P R s)) :=
    (ht _ (by positivity)).const_mul _
  have hd (s : ℝ) (hs : 0 < s) :=
    hR.stable hZ hv hs
  obtain ⟨G,hG,hM⟩ := h.major A hR.nonneg
  refine tendsto_integral_filter_of_dominated_convergence G
    (hZ.mono fun _ hi => h.smooth_meas hi) ?_ hG ?_
  · filter_upwards [hZ] with i hi
    exact hM.mono fun _ hu => (Real.norm_eq_abs _).le.trans (hu _ hi)
  · filter_upwards [h.sites] with u hu
    obtain ⟨s,t,a,b,c,d,hs,ht,he⟩ := hu
    simp only [he]
    exact (((hd s hs).const_mul a).add ((hv s hs).const_mul b)).sub
      (((hd t ht).const_mul c).add ((hv t ht).const_mul d))

theorem host_readings (P : Params) (R : ℝ → ℝ) :
    host P R =
      (readLine P (Δ 3) (onSimplex (ladder true (lo P ^ 2) (hi P ^ 2))) R +
       readLine P (Δ 3) (onSimplex (ladder false (lo P ^ 2) (hi P ^ 2))) R +
       2 * (readLine P (Δ 4) (onSimplex (corner true (lo P ^ 2) (hi P ^ 2))) R +
            readLine P (Δ 4) (onSimplex (corner false (lo P ^ 2) (hi P ^ 2))) R +
            readLine P (Δ 3) (onSimplex (self true (lo P ^ 2) (hi P ^ 2))) R +
            readLine P (Δ 3) (onSimplex (self false (lo P ^ 2) (hi P ^ 2))) R)) +
      ((readLine P (Δ 4) (cross (lo P) (hi P)) R +
        readLine P (Δ 4) (cross (lo P) (hi P)) R) +
       ladderDeltaOne 1 (lo P) (hi P) * readLine P interval valueAt R -
       scMassCt (lo P) (hi P) * readLine P interval massAt R +
       ((oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) * seShellSlope R P.m / 2 -
        dVm P.m P.mγ P.Λ * seShellVal R P.m)) := by
  rfl

theorem host_add (hp : Physical P) (hR : Curve A (normalize P R))
    (hS : Curve B (normalize P S)) (h₁ : Envelope R C) (h₂ : Envelope S D) :
    host P (R + S) = host P R + host P S := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  simp only [host_readings, readLine_add (chartL P ha hb _) hR hS,
    readLine_add (chartS P ha hb _) hR hS, readLine_add (chartC P ha hb _) hR hS,
    readLine_add (cross_chart _ _) hR hS, readLine_add value_chart hR hS,
    readLine_add mass_chart hR hS, h₁.sum_value h₂, h₁.sum_slope h₂]
  ring

theorem host_scale (hp : Physical P) (hR : Curve A (normalize P R)) (c : ℝ) :
    host P (c • R) = c * host P R := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  simp only [host_readings, readLine_scale (chartL P ha hb _) hR,
    readLine_scale (chartS P ha hb _) hR, readLine_scale (chartC P ha hb _) hR,
    readLine_scale (cross_chart _ _) hR, readLine_scale value_chart hR,
    readLine_scale mass_chart hR, scale_value, scale_slope]
  ring

theorem host_tendsto (hp : Physical P) (hR : Curve A (normalize P R))
    (hZ : ∀ᶠ i in l, Curve A (normalize P (Z i))) (hV : Varies B l Z R) :
    Tendsto (fun i => host P (Z i)) l (𝓝 (host P R)) := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  have hL (o : Bool) := readLine_tendsto (chartL P ha hb o) hR hZ hV.pointwise
  have hS (o : Bool) := readLine_tendsto (chartS P ha hb o) hR hZ hV.pointwise
  have hC (o : Bool) := readLine_tendsto (chartC P ha hb o) hR hZ hV.pointwise
  have hX := readLine_tendsto (cross_chart (lo P) (hi P)) hR hZ hV.pointwise
  have hv := readLine_tendsto value_chart hR hZ hV.pointwise
  have hm := readLine_tendsto mass_chart hR hZ hV.pointwise
  simp only [host_readings]
  exact (((hL true).add (hL false)).add
    (((((hC true).add (hC false)).add (hS true)).add (hS false)).const_mul 2)).add
      ((((hX.add hX).add (hv.const_mul _)).sub (hm.const_mul _)).add
        ((((hV.slope P.m).const_mul _).div_const 2).sub ((hV.value P.m).const_mul _)))

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

end

end
