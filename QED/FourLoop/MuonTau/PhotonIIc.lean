module

public import QED.FourLoop.MuonTau.PhotonChain
public import QED.FourLoop.SetOne.CubicHostFold
public import QED.FourLoop.SetTwo.HostMixRadial

/-! Joint photon removal for the two one-loop insertions on one photon. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open ChainPilot.Same.Folded (profile profile_suitable bubble_has mass factor evaluate resolvent_bound)
open ChainPilot.Insert (photon)
open ChainProof.SetCK (setCKQ setCKKernelPairSum)
open QFT.Corner (μ J inside square both lambdaRoot Has)
open QFT.Fold

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The complete one-loop density in the common electron mass units. -/
def foldedProfile (P : Params) (H : Fin n → HeavyLepton) (r : ℝ) : ℝ :=
  ∑ f, (leptonFlavors P H).coeff f *
    profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2) r

theorem Fermions.ratio_ge (hf : Fermions P H) (f : Flavour n) :
    1 ≤ (leptonFlavors P H).mass f ^ 2 / P.m ^ 2 := by
  have hm := GradedProof.RPi4.le_leptonFlavors_mass P H hf.electron.first hf.electron.second
    hf.heavy (fun i => (hf.pairs i).first) (fun i => (hf.pairs i).second) f
  exact (one_le_div (pow_pos hf.hm 2)).mpr (pow_le_pow_left₀ hf.hm.le hm 2)

theorem suitable_sum {ι : Type} (s : Finset ι) (c a : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ a i) :
    Suitable (fun r => ∑ i ∈ s, c i * profile (a i) r) (∑ i ∈ s, |c i|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show Suitable (fun _ => 0) 0 from
      ⟨le_rfl, measurable_const, fun _ _ => rfl, by simp, by simp⟩)
  | @insert i s hi ih =>
    have h₁ := (profile_suitable (h i (Finset.mem_insert_self _ _))).mul (c i)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, mul_one] using h₁.add h₂

theorem Fermions.folded_suitable (hf : Fermions P H) :
    Suitable (foldedProfile P H) (∑ f, |(leptonFlavors P H).coeff f|) :=
  suitable_sum _ _ _ (fun f _ => hf.ratio_ge f)

/-- The transform of the complete density includes every signed copy. -/
theorem Fermions.folded_transform (hf : Fermions P H) {q : ℝ} (hq : 0 ≤ q) :
    transform (foldedProfile P H) q = regulatedP P H (P.m ^ 2 * q) := by
  unfold transform regulatedP
  have he (r : ℝ) : integrand (foldedProfile P H) q r =
      ∑ f, (leptonFlavors P H).coeff f *
        integrand (profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2)) q r := by
    unfold foldedProfile integrand
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro f _
    rw [integral_const_mul]
    change _ * (∫ r, integrand (profile ((leptonFlavors P H).mass f ^ 2 / P.m ^ 2))
      q r ∂ChainPilot.Same.μ) = _
    rw [(bubble_has (hf.ratio_ge f) hq).2]
    congr 1
    rw [div_div_eq_mul_div, mul_comm q]
    rfl
  · intro f _
    exact (bubble_has (hf.ratio_ge f) hq).1.const_mul _

theorem Fermions.folded_square (hf : Fermions P H) {q : ℝ} (hq : 0 ≤ q) :
    Has square (applyTo (foldedProfile P H) (QFT.Fold.resolvent q))
      (regulatedP P H (P.m ^ 2 * q) ^ 2) := by
  obtain ⟨hi, he⟩ := square_formula hf.folded_suitable hq
  exact ⟨hi, he.trans (congrArg (· ^ 2) (hf.folded_transform hq))⟩

/-- The regulated scalar fold has a joint limit for every suitable density. -/
theorem folded_tendsto {h : ℝ → ℝ} {A : ℝ} (hh : Suitable h A)
    (he : P.e ≠ 0) (hm : 0 < P.m) :
    Tendsto (fun p : ℝ × ℝ => fold h (ChainPilot.Cubic.stage P p))
      photon (𝓝 (fold h (factor setCKKernelPairSum))) := by
  have hs := ChainPilot.Cubic.spectral P he hm
  obtain ⟨B, _, hb⟩ := ChainPilot.Same.Folded.rescale hs
  have ht : ∀ᵐ u ∂μ, Tendsto (fun p => ChainPilot.Cubic.stage P p u) photon
      (𝓝 (factor setCKKernelPairSum u)) := inside.mono fun u hu =>
    (hs.lim _ (ChainPilot.Same.Folded.supported hu)).div_const (u^2)
  exact (QFT.Fold.convergence hh (hb.mono fun _ hk => hk.1)
    (hb.mono fun _ hk => hk.2) ht).2

end QED.FourLoop.MuonTau

end

end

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

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open OrderNine
open KS (Physical)
open ChainProof.SetCRegDisp
open TwoLoop.UnitVPLink (photonD)

variable {P : Params} {T s : ℝ} {z : ℂ}

/-- A quadratic marked pole in electron mass units. -/
def poleField (P : Params) (T : ℝ) (z : ℂ) :=
  z ^ 2 * photon P z ^ 2 / (z + (T : ℂ))

def poleBudget (P : Params) : ℝ := 4 * factor P ^ 2 / (opening P / 2)

theorem poleField_analytic (hp : Regulated P) (hT : opening P ≤ T)
    (hs : 0 < s) (hz : Near P s z) : AnalyticAt ℂ (poleField P T) z := by
  have hh : AnalyticAt ℂ (photon P) z :=
    (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (hz.nz hp hs (opening_lo hp))).div (analyticAt_id.add analyticAt_const)
        (hz.nz hp hs (opening_hi hp))
  exact ((analyticAt_id.pow 2).mul (hh.pow 2)).div (analyticAt_id.add analyticAt_const)
    (hz.nz hp hs hT)

theorem poleField_bound (hp : Regulated P) (hT : opening P ≤ T)
    (hs : 0 < s) (hz : Near P s z) : ‖poleField P T z‖ ≤ poleBudget P / (1+s)^2 := by
  have h₀ := opening_pos hp
  have hs' : 0 < 1+s := by positivity
  rw [poleField, norm_div, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (2*(1+s))^2 * (factor P/(1+s)^2)^2 / (opening P/2*(1+s)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (hz.lower hp hs hT)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz.norm hp hs) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hz.photon_bound hp hs) 2) (by positivity) (by positivity)
    _ ≤ poleBudget P / (1+s)^2 := by
      have he : (2*(1+s))^2 * (factor P/(1+s)^2)^2 / (opening P/2*(1+s)) =
          (poleBudget P / (1+s)^2) / (1+s) := by
        unfold poleBudget
        field_simp
        ring
      rw [he]
      exact div_le_self (by unfold poleBudget; positivity) (by linarith)

theorem poleField_axis (hp : Regulated P) (T : ℝ) :
    EqOn (along (poleField P T)) (normalize P (radial P (signal P T))) (Ioi 0) := by
  intro s hs
  rw [← scale_line hp (signal P T) hs, shape_signal hp T hs, along, poleField,
    photon_eq hp hs, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_add,
    ← ofReal_div, ofReal_re, vpPhotonT]
  simp only [one_pow, mul_one]
  ring

theorem poleCurve (hp : Regulated P) (hT : opening P ≤ T) :
    Curve (budget (opening P/8) (poleBudget P)) (normalize P (radial P (signal P T))) := by
  have h₀ := opening_pos hp
  have h : Disks (opening P/8) (poleBudget P) (poleField P T) :=
    ⟨by positivity, by unfold poleBudget; positivity, fun _ hs _ hz =>
      ⟨poleField_analytic hp hT hs hz, poleField_bound hp hT hs hz⟩⟩
  exact curve_congr h.curve (poleField_axis hp T)

def poleCap (P : Params) := photonK P.mγ P.Λ / (opening P * P.m ^ 2)

theorem poleEnvelope (hp : Regulated P) (hT : opening P ≤ T) :
    Envelope (radial P (signal P T)) (poleCap P) := by
  have h₀ := opening_pos hp
  have ht := h₀.trans_le hT
  have hm := hp.hm
  refine ⟨div_nonneg (photonK_nonneg _ _) (by positivity), ?_, fun x hx => ?_⟩
  · unfold radial signal simple photonD
    fun_prop
  rw [radial_signal hp T hx, Balance.single, Real.norm_of_nonneg
    (vpPhotonT_nonneg hp.hγ hp.hΛ ht hp.hm hx)]
  refine (vpPhotonT_le hp.hγ hp.hΛ ht hp.hm hx).trans ?_
  unfold poleCap
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (photonK_nonneg _ _)
    (by positivity) (mul_le_mul_of_nonneg_right hT (sq_nonneg _))) (by positivity)

theorem pole_point (hp : Regulated P) {U : ℕ → ℝ} (hT : 0 < T)
    (hl : Tendsto U atTop (𝓝 T)) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i => radial P (signal P (U i)) x) atTop (𝓝 (radial P (signal P T) x)) := by
  simp only [radial_signal hp _ hx, Balance.single, vpPhotonT]
  have hm := hp.hm
  exact (tendsto_const_nhds.div (tendsto_const_nhds.add (hl.mul_const (P.m ^ 2)))
    (by positivity)).mul_const _

/-- The quadratic reading at every pole at or above the local disk opening.
This includes a pole at either cutoff, by taking the limit from larger masses. -/
theorem quadratic_pole (hp : Physical P) (hT : opening P ≤ T) :
    host P (radial P (signal P T)) = Cubic.host P P.mγ P.Λ T := by
  let U (i : ℕ) := T + 1 / ((i : ℝ) + 1)
  have hU (i : ℕ) : T < U i := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto U atTop (𝓝 T) := by
    simpa [U] using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (t : ℝ) : ∀ᶠ i in atTop, t ≠ U i := by
    by_cases h : t = T
    · exact .of_forall fun i => h ▸ (hU i).ne
    filter_upwards [hl.eventually (eventually_ne_nhds (Ne.symm h))] with i hi
    exact hi.symm
  have ht := (opening_pos hp.toRegulated).trans_le hT
  have hc := host_tendsto hp (poleCurve hp.toRegulated hT)
    (.of_forall fun i => poleCurve hp.toRegulated (hT.trans (hU i).le))
    (show Varies (poleCap P) atTop (fun i => radial P (signal P (U i)))
      (radial P (signal P T)) from
      ⟨.of_forall fun i => poleEnvelope hp.toRegulated (hT.trans (hU i).le),
        pole_point hp.toRegulated ht hl⟩)
  refine tendsto_nhds_unique hc
    (((Cubic.host_continuous hp.hm hp.hγ hp.hL ht).tendsto.comp hl).congr' ?_)
  filter_upwards [hn (lo P ^ 2), hn (hi P ^ 2)] with i ha hb
  exact ((SpectralLift.read_radial hp (signal P (U i))).symm.trans
    (formula_pole hp (ht.trans (hU i)) ha hb)).symm

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

end

end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex Metric

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open KS (Physical)
open OrderNine
open ChainProof.SetCRegDisp
open TwoLoop.UnitVPLink (photonD)

variable {P : Params} {f g : ℂ → ℂ} {B s T : ℝ} {z : ℂ}

/-- The extra adjacent photon factor in physical units. -/
def mark (P : Params) (x : ℝ) :=
  max x 0 * photonD P.mγ P.Λ (max x 0)

def radialThree (P : Params) (f : ℂ → ℂ) (x : ℝ) :=
  radial P f x * mark P x

def fieldThree (P : Params) (f : ℂ → ℂ) (z : ℂ) :=
  field P f z * (z * photon P z)

theorem radialThree_axis (hp : Regulated P) (f : ℂ → ℂ) :
    EqOn (along (fieldThree P f)) (normalize P (radialThree P f)) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hm : 0 ≤ P.m^2*s := by positivity
  have he : mark P (P.m^2*s) = s * photonD (lo P) (hi P) s := by
    rw [mark, max_eq_left hm, scaleD hp]
    ring
  rw [along, fieldThree, photon_eq hp hs, ← ofReal_mul, re_mul_ofReal]
  change shape P f s * _ = _
  rw [scale_line hp f hs, normalize, normalize, radialThree, he]
  ring

def sizeThree (P : Params) (B : ℝ) := size P B * (2 * factor P)

theorem cubicCurve (hp : Regulated P) (hf : Test P B f)
    (ha : AnalyticOnNhd ℂ f (zone P)) :
    Curve (budget (opening P/8) (sizeThree P B)) (normalize P (radialThree P f)) := by
  have hr := opening_pos hp
  have hB := hf.positive
  have hfac : 0 ≤ factor P := by unfold factor; positivity
  have hsize : 0 ≤ size P B := by unfold size; positivity
  have h : Disks (opening P/8) (sizeThree P B) (fieldThree P f) := by
    refine ⟨by positivity, by unfold sizeThree; positivity, fun s hs z hz => ?_⟩
    have hn : Near P s z := hz
    have hph : AnalyticAt ℂ (photon P) z :=
      (analyticAt_const.div (analyticAt_id.add analyticAt_const)
        (hn.nz hp hs (opening_lo hp))).div (analyticAt_id.add analyticAt_const)
          (hn.nz hp hs (opening_hi hp))
    refine ⟨(hn.analytic hp hs ha).mul (analyticAt_id.mul hph), ?_⟩
    have hp' : 0 < 1+s := by positivity
    rw [fieldThree, norm_mul, norm_mul]
    calc
      _ ≤ size P B/(1+s)^2 * (2*(1+s) * (factor P/(1+s)^2)) :=
        mul_le_mul (hn.bound hp hs hf)
          (mul_le_mul (hn.norm hp hs) (hn.photon_bound hp hs) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = (sizeThree P B/(1+s)^2)/(1+s) := by unfold sizeThree; field_simp
      _ ≤ _ := div_le_self (by unfold sizeThree; positivity) (by linarith)
  exact curve_congr h.curve (radialThree_axis hp f)

theorem cubicEnvelope (hp : Physical P) (hf : Test P B f) :
    Envelope (radialThree P f) (Single.cap P B) := by
  have h := hf.envelope hp.toRegulated
  refine ⟨h.nonneg, h.measurable.mul (by unfold mark photonD; fun_prop), fun x hx => ?_⟩
  have hb := Chain.ChainB.photonD_bounds hp.hγ hp.hL.le hx
  rw [radialThree, norm_mul, mark, max_eq_left hx, Real.norm_of_nonneg hb.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb.2).trans (h.decay x hx)

theorem radialThree_add (P : Params) (f g : ℂ → ℂ) :
    radialThree P (fun z => f z + g z) = radialThree P f + radialThree P g := by
  funext x
  simp only [radialThree, radial, Pi.add_apply, add_re, mul_add, add_mul]

theorem radialThree_scale (P : Params) (f : ℂ → ℂ) (c : ℝ) :
    radialThree P (fun z => c * f z) = c • radialThree P f := by
  funext x
  simp only [radialThree, radial, re_ofReal_mul, Pi.smul_apply, smul_eq_mul]
  ring

def cubicRead (P : Params) (f : ℂ → ℂ) := host P (radialThree P f)

theorem cubic_rule (hp : Physical P) : Resolvent.Rule P (cubicRead P) := by
  constructor
  · intro f g hf hg
    obtain ⟨B,hB⟩ := hf.1
    obtain ⟨C,hC⟩ := hg.1
    simp only [cubicRead, radialThree_add]
    exact host_add hp (cubicCurve hp.toRegulated hB hf.2) (cubicCurve hp.toRegulated hC hg.2)
      (cubicEnvelope hp hB) (cubicEnvelope hp hC)
  · intro f hf c
    obtain ⟨B,hB⟩ := hf.1
    simp only [cubicRead, radialThree_scale]
    exact host_scale hp (cubicCurve hp.toRegulated hB hf.2) c
  · intro Y f B h ha hb
    have hv := h.varies hp.toRegulated
    have hV : Varies (Single.cap P B) atTop (fun i => radialThree P (Y i)) (radialThree P f) :=
      ⟨h.bounded.mono fun _ hi => cubicEnvelope hp hi,
        fun x hx => (hv.pointwise x hx).mul_const (mark P x)⟩
    exact host_tendsto hp (cubicCurve hp.toRegulated h.limit ha)
      (h.bounded.mono fun i hi => cubicCurve hp.toRegulated hi (hb i)) hV

variable {R S : ℝ → ℝ}

/-- Common control for the real host at fixed regulators. -/
def LineControl (P : Params) (R : ℝ → ℝ) : Prop :=
  ∃ A B, Curve A (normalize P R) ∧ Envelope R B

theorem LineControl.add (h : LineControl P R) (k : LineControl P S) :
    LineControl P (R+S) := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  obtain ⟨C,D,k₁,k₂⟩ := k
  exact ⟨_,_,normalize_add P R S ▸ (curve_add h₁ k₁), envelope_add h₂ k₂⟩

theorem LineControl.scale (h : LineControl P R) (c : ℝ) :
    LineControl P (c • R) := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  exact ⟨_,_,normalize_scale P R c ▸ curve_scale h₁ c, envelope_scale h₂ c⟩

theorem LineControl.sub (h : LineControl P R) (k : LineControl P S) :
    LineControl P (R-S) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem LineControl.host_add (hp : Physical P) (h : LineControl P R) (k : LineControl P S) :
    host P (R+S) = host P R + host P S := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  obtain ⟨C,D,k₁,k₂⟩ := k
  exact Frame.host_add hp h₁ k₁ h₂ k₂

theorem LineControl.host_scale (hp : Physical P) (h : LineControl P R) (c : ℝ) :
    host P (c • R) = c * host P R := by
  obtain ⟨A,B,h₁,h₂⟩ := h
  exact Frame.host_scale hp h₁ c

theorem LineControl.host_sub (hp : Physical P) (h : LineControl P R) (k : LineControl P S) :
    host P (R-S) = host P R - host P S := by
  rw [sub_eq_add_neg R S, ← neg_one_smul ℝ S, h.host_add hp (k.scale (-1)),
    k.host_scale hp (-1)]
  ring

theorem poleControl (hp : Regulated P) (hT : opening P ≤ T) :
    LineControl P (radial P (signal P T)) :=
  ⟨_,_,poleCurve hp hT,poleEnvelope hp hT⟩

theorem cubic_normalized_pole (hp : Physical P) (hs : 0 < s) :
    normalize P (radialThree P (signal P T)) s = Cubic.line3 1 (lo P) (hi P) T s := by
  have hm : 0 ≤ P.m^2*s := by positivity
  have he : mark P (P.m^2*s) = s * photonD (lo P) (hi P) s := by
    rw [mark, max_eq_left hm, scaleD hp.toRegulated]
    ring
  have hab : lo P ≤ hi P := div_le_div_of_nonneg_right hp.hL.le hp.hm.le
  rw [normalize, radialThree, ← mul_assoc, ← normalize,
    ← scale_line hp.toRegulated _ hs, shape_signal hp.toRegulated T hs, he,
    Cubic.original (lo_pos hp.toRegulated) hab hs.le, Same.Third.radial]
  ring

theorem cubic_line_extra (hp : Physical P) (hT : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    radialThree P (signal P T) =
      (hi P ^ 2 / (hi P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (hi P ^ 2))) -
      (lo P ^ 2 / (lo P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (lo P ^ 2))) := by
  let R := (hi P ^ 2 / (hi P ^ 2 - T)) •
      (radial P (signal P T) - radial P (signal P (hi P ^ 2))) -
      (lo P ^ 2 / (lo P ^ 2 - T)) • (radial P (signal P T) - radial P (signal P (lo P ^ 2)))
  change radialThree P (signal P T) = R
  have hm := pow_ne_zero 2 hp.hm.ne'
  have hab : lo P ≤ hi P := div_le_div_of_nonneg_right hp.hL.le hp.hm.le
  have hn : EqOn (normalize P (radialThree P (signal P T))) (normalize P R) (Ioi 0) := by
    intro s hs
    rw [cubic_normalized_pole hp hs, Cubic.Sample.line_extra (lo_pos hp.toRegulated)
      hab hT ha hb hs]
    have he (t : ℝ) : normalize P (radial P (signal P t)) s =
        vpPhotonT 1 (lo P) (hi P) t s := by
      rw [← scale_line hp.toRegulated _ hs, shape_signal hp.toRegulated t hs]
    have hn (U V : ℝ → ℝ) : normalize P (U - V) = normalize P U - normalize P V := by
      funext x
      simp [normalize, mul_sub]
    simp only [R, hn, normalize_scale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he,
      Cubic.Sample.extra]
  funext x
  by_cases hx : 0 < x
  · have h := hn (show 0 < x / P.m ^ 2 from by positivity)
    simp only [normalize, mul_div_cancel₀ _ hm] at h
    exact mul_left_cancel₀ hm h
  · simp [R, radialThree, radial, mark, max_eq_right (not_lt.mp hx)]

theorem cubic_pole (hp : Physical P) (hT : opening P ≤ T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    cubicRead P (signal P T) = Cubic.response P P.mγ P.Λ T := by
  have h := poleControl hp.toRegulated hT
  have h₁ := poleControl hp.toRegulated (opening_lo hp.toRegulated)
  have h₂ := poleControl hp.toRegulated (opening_hi hp.toRegulated)
  have hc := (h.sub h₂).scale (hi P ^ 2 / (hi P ^ 2 - T))
  have hd := (h.sub h₁).scale (lo P ^ 2 / (lo P ^ 2 - T))
  rw [cubicRead, cubic_line_extra hp ((opening_pos hp.toRegulated).trans_le hT) ha hb,
    hc.host_sub hp hd, (h.sub h₂).host_scale hp, (h.sub h₁).host_scale hp,
    h.host_sub hp h₂, h.host_sub hp h₁, quadratic_pole hp hT,
    quadratic_pole hp (opening_hi hp.toRegulated), quadratic_pole hp (opening_lo hp.toRegulated)]
  rfl

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

end

end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainPilot.Same (qnn)
open ChainPilot.Same.Folded (mass factor resolvent_eq resolvent_bound mass_pos)
open ChainProof.SetCK
open ChainProof.SetCRegDisp
open QFT.Corner (μ J inside square both lambdaRoot)
open QFT.Fold

variable {h : ℝ → ℝ} {A : ℝ}

def foldedPlane (h : ℝ → ℝ) (x : ℝ) (u : ℝ × ℝ) :=
  Chain.setCLambda x * applyTo h (QFT.Fold.resolvent (setCKQ x)) u

theorem foldedPlane_integrable (hh : Suitable h A) :
    Integrable (Function.uncurry (foldedPlane h)) (μ.prod square) := by
  have hi := (QFT.Fold.total hh).1
  have hm : AEStronglyMeasurable (Function.uncurry (foldedPlane h)) (μ.prod square) := by
    refine aestronglyMeasurable_setCLambda.comp_fst.mul
      (hi.aestronglyMeasurable.comp_snd.mul (Measurable.aestronglyMeasurable ?_))
    unfold QFT.Fold.resolvent setCKQ
    fun_prop
  refine (ChainPilot.Insert.vertex_size.1.mul_prod hi.abs).mono' hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually inside,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually both] with u hu hv
  change ‖foldedPlane h u.1 u.2‖ ≤ lambdaRoot u.1 * |weight h u.2|
  rw [Real.norm_eq_abs, foldedPlane, applyTo, abs_mul, abs_mul, lambdaRoot,
    mul_comm |weight h u.2|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (resolvent_bound hv.1 (qnn hu)) (abs_nonneg _)) (abs_nonneg _)

theorem foldedPlane_mass {u : ℝ × ℝ} (hu : u.1 ∈ J) :
    (∫ x, foldedPlane h x u ∂μ) = applyTo h (factor setCKKernelPairSum) u := by
  rw [applyTo, factor, isSetCKStieltjes_proved _ (mass_pos hu), setCKStieltjes,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_div, ← integral_const_mul]
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  simp only [foldedPlane, applyTo, resolvent_eq hu (qnn hx)]
  ring

/-- The folded kernel reads the square of the full signed transform. -/
theorem folded_representation (hh : Suitable h A) :
    fold h (factor setCKKernelPairSum) =
      ∫ x, Chain.setCLambda x * transform h (setCKQ x) ^ 2 ∂μ := by
  have hi := foldedPlane_integrable hh
  have he := both.mono fun _ hv => foldedPlane_mass (h := h) hv.1
  refine (integral_congr_ae he).symm.trans ((integral_prod_symm _ hi).symm.trans
    ((integral_prod _ hi).trans ?_))
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change (∫ u, foldedPlane h x u ∂square) =
    Chain.setCLambda x * transform h (setCKQ x)^2
  simp only [foldedPlane, integral_const_mul]
  exact congrArg (Chain.setCLambda x * ·) (square_formula hh (qnn hx)).2

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem Fermions.folded_dispersion (hf : Fermions P H) :
    fold (foldedProfile P H) (factor setCKKernelPairSum) = Family.IIc.dispersion P H := by
  rw [folded_representation hf.folded_suitable, Family.dispersion_eq,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (inside.mono fun x hx => ?_)
  change Chain.setCLambda x * transform (foldedProfile P H) (setCKQ x)^2 = _
  rw [hf.folded_transform (qnn hx), regulatedP_eq]
  simp only [Family.pvDensity, Family.density, vertexWeight_eq]

end QED.FourLoop.MuonTau

end

end

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex

namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

open WickModel (Params)
open OrderNine
open KS (Physical)
open Integration.TwoLoop
open ChainProof.SetCRegDisp

variable {P : Params} {R S : ℝ → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

theorem readLine_congr (h : Chart ν M) (he : EqOn (normalize P R) (normalize P S) (Ioi 0)) :
    readLine P ν M R = readLine P ν M S :=
  integral_congr_ae (h.sites.mono fun _ hu => pair_congr hu he)

theorem host_congr (hp : Physical P) (h : ∀ x, 0 ≤ x → R x = S x) :
    host P R = host P S := by
  have hn : EqOn (normalize P R) (normalize P S) (Ioi 0) := by
    intro s hs
    have hs' : 0 < s := hs
    simp only [normalize, h _ (by positivity : 0 ≤ P.m^2*s)]
  have hv : seShellVal R P.m = seShellVal S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [tail_eq h (shellArg_nonneg P.m hx)]
  have hs : seShellSlope R P.m = seShellSlope S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have ha := shellArg_nonneg P.m hx
    simp only [tail_eq h ha, h _ ha]
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  simp only [host_readings, readLine_congr (chartL P ha hb _) hn,
    readLine_congr (chartS P ha hb _) hn, readLine_congr (chartC P ha hb _) hn,
    readLine_congr (cross_chart _ _) hn, readLine_congr value_chart hn,
    readLine_congr mass_chart hn, hs, hv]

end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainPilot
open ChainPilot.Same.Folded (mass factor supported resolvent_eq pull_null)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine.Frame (host radialThree cubicRead cubic_rule cubic_pole)
open ChainPilot.Insert (photon)
open ChainProof.SetCK (setCKKernelPairSum)
open QFT.Fold
open QFT.Corner (square both inside J μ)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {h : ℝ → ℝ} {A : ℝ}

/-- The folded weight divided by the spectral mass, in the fourth-root chart. -/
def poleWeight (h : ℝ → ℝ) (u : ℝ × ℝ) :=
  weight h u * u.1 ^ 2 / 4

theorem poleWeight_integrable (hh : Suitable h A) : Integrable (poleWeight h) square := by
  have hi := (QFT.Fold.total hh).1
  refine hi.abs.mono' (((weight_meas hh).mul (measurable_fst.pow_const 2)).div_const 4).aestronglyMeasurable ?_
  filter_upwards [both] with u hu
  rw [poleWeight, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg u.1), abs_of_pos
    (by norm_num : (0 : ℝ) < 4)]
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one (by norm_num : (0 : ℝ) < 4) |>.mpr
    ((pow_le_one₀ hu.1.1.le hu.1.2.le).trans (by norm_num)))

theorem poleWeight_eq {u : ℝ × ℝ} (hu : u.1 ∈ J) :
    poleWeight h u * mass u.1 = weight h u / u.1 ^ 2 := by
  have hx := hu.1
  unfold poleWeight mass
  field_simp

/-- The analytic square of the complete bubble in folded spectral form. -/
def foldedReference (P : Params) (h : ℝ → ℝ) : ℂ → ℂ :=
  TraceLine.SpectralLift.integral square (poleWeight h) (fun u => mass u.1)
    (TraceLine.SpectralLift.poles P)

theorem foldedReference_axis (hp : OrderNine.Regulated P) {q : ℝ} (hq : 0 ≤ q) :
    foldedReference P h ↑(P.m^2*q : ℝ) =
      ↑(strength P * fold h (QFT.Fold.resolvent q) : ℝ) := by
  rw [fold, ← integral_const_mul]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := square)
    (f := fun u => strength P * applyTo h (QFT.Fold.resolvent q) u))
  unfold foldedReference TraceLine.SpectralLift.integral
  refine integral_congr_ae (both.mono fun u hu => ?_)
  have ht := supported hu.1
  simp only [TraceLine.SpectralLift.poles, max_eq_right ht, TraceLine.signal_eq hp,
    Complex.real_smul, ← ofReal_mul, applyTo, resolvent_eq hu.1 hq]
  rw [← mul_assoc (poleWeight h u), poleWeight_eq hu.1]
  congr 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem foldedReference_line (hp : ChainPilot.KS.Physical P) (hf : Fermions P H)
    (x : ℝ) (hx : 0 ≤ x) :
    radialThree P (foldedReference P (foldedProfile P H)) x = lineC P H x := by
  have hm := pow_ne_zero 2 hp.hm.ne'
  let q := x / P.m^2
  have hq : 0 ≤ q := div_nonneg hx (sq_nonneg _)
  have hmul : P.m^2*q = x := mul_div_cancel₀ _ hm
  have he := foldedReference_axis (h := foldedProfile P H) hp.toRegulated hq
  have hq' : fold (foldedProfile P H) (QFT.Fold.resolvent q) =
      regulatedP P H (P.m ^ 2 * q) ^ 2 := (hf.folded_square hq).2
  rw [hq', hmul] at he
  rw [radialThree, radial, TraceLine.Frame.mark, max_eq_left hx, he, ofReal_re,
    ← mul_assoc (units P), strength_cancel hp.toRegulated, one_mul, lineC]
  ring

theorem folded_reading (hp : ChainPilot.KS.Physical P) (hh : Suitable h A) :
    cubicRead P (foldedReference P h) =
      fold h (factor (Cubic.response P P.mγ P.Λ)) := by
  have hmeas : Measurable (fun u : ℝ × ℝ => mass u.1) := by unfold mass; fun_prop
  unfold foldedReference
  rw [(TraceLine.SpectralLift.family hp.toRegulated).commute (cubic_rule hp)
    (poleWeight_integrable hh) hmeas]
  have hA : ∀ᵐ u ∂μ, (TraceLine.lo P)^2 ≠ mass u := by
    apply pull_null
    filter_upwards [ChainProof.SetCRegDisp.ae_ne_heavy_spectral_mass P.m P.mγ] with t ht
    exact ht.symm
  have hB : ∀ᵐ u ∂μ, (TraceLine.hi P)^2 ≠ mass u := by
    apply pull_null
    filter_upwards [ChainProof.SetCRegDisp.ae_ne_heavy_spectral_mass P.m P.Λ] with t ht
    exact ht.symm
  refine integral_congr_ae ?_
  filter_upwards [both, Measure.quasiMeasurePreserving_fst.ae hA,
    Measure.quasiMeasurePreserving_fst.ae hB] with u hu ha hb
  have ht := supported hu.1
  have he := TraceLine.SpectralLift.admitted hp.toRegulated ht
  have hT : TraceLine.opening P ≤ mass u.1 :=
    (TraceLine.opening_le hp.toRegulated).trans ((by norm_num : (1 : ℝ) ≤ 4).trans ht)
  change poleWeight h u * cubicRead P
    (fun z => (↑(max 4 (mass u.1)) : ℂ) * signal P (max 4 (mass u.1)) z) = _
  rw [max_eq_right ht,
    (cubic_rule hp).real (TraceLine.eligible hp.toRegulated he) (mass u.1),
    cubic_pole hp hT ha hb]
  rw [← mul_assoc, poleWeight_eq hu.1]
  unfold applyTo ChainPilot.Same.Folded.factor
  ring

theorem fixed_fold (hp : ChainPilot.KS.Physical P) (hf : Fermions P H) :
    Family.IIc.fixed P H = fold (foldedProfile P H) (Cubic.stage P (P.mγ,P.Λ)) := by
  have h := pull_null (Cubic.response_ae hp.he hp.hm hp.hγ hp.hL)
  have h' : ∀ᵐ u ∂square,
      Cubic.kernel P P.mγ P.Λ (mass u.1) = Cubic.response P P.mγ P.Λ (mass u.1) :=
    Measure.quasiMeasurePreserving_fst.ae h
  change host P (lineC P H) = _
  rw [← TraceLine.Frame.host_congr hp (foldedReference_line hp hf),
    ← cubicRead, folded_reading hp hf.folded_suitable]
  exact integral_congr_ae (h'.mono fun u hu => by
    simp only [applyTo, ChainPilot.Same.Folded.factor, Cubic.stage, hu])

theorem Fermions.photonIIc (hf : Fermions P H) :
    Tendsto (fun p : ℝ × ℝ => Family.IIc.fixed { P with mγ := p.1, Λ := p.2 } H)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Family.IIc.dispersion P H)) := by
  rw [← hf.folded_dispersion]
  refine (folded_tendsto (P := P) hf.folded_suitable hf.he hf.hm).congr' ?_
  have hm := hf.hm
  have e : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 (2 * P.m) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [e.prod_inl atTop, (eventually_ge_atTop (2 * P.m)).prod_inr (𝓝[>] (0 : ℝ))]
    with p ha hb
  let X := { P with mγ := p.1, Λ := p.2 }
  have hp : ChainPilot.KS.Physical X :=
    ⟨⟨hf.he,hf.hm,ha.1,(show 0 < 2*P.m by positivity).trans_le hb,
      hf.electron.first,hf.electron.second,hf.electron.charge,hf.electron.mass⟩,
      ha.2.trans_le hb,ha.2⟩
  have hfX : Fermions X H := ⟨hf.he,hf.hm,hf.heavy,hf.electron,hf.pairs⟩
  exact (fixed_fold hp hfX).symm

/-- The joint photon window for the group with two bubbles on one photon. -/
theorem photonIIc : PhotonLimit .IIc :=
  photon_of_tendsto fun hf => hf.photonIIc

#print axioms photonIIc

end QED.FourLoop.MuonTau

end

end
