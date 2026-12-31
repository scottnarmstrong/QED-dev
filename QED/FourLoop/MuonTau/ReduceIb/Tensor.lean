module

public import QED.FourLoop.MuonTau.ReduceIb.First
public import QED.FourLoop.Statement.KsIntegrated
public import QED.FourLoop.SetOne.SpectrumExpansion

@[expose] public section

open QED.WickModel QED.ChainProof QED.ChainProof.HCValue QED.ChainProof.SetANestedAt
open QED.ChainPilot.Spectral QED.ChainPilot.Dispersion
open QED.ChainPilot.Dispersion.Continuation
open QED.ChainPilot.KS (combine projector Converges)
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalfAtAssembly
open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton} {D : Terms n}

/-- The sum of the two tensor orders on the three photon propagators. -/
def mixedInsertion (P : Params) (H : Fin n → Lepton.HeavyLepton) (D : Terms n) : Current :=
  fun ε k =>
    combine (prop P ε k) (gradedPol P H D 1 ε k) (gradedPol P H D 2 ε k) +
    combine (prop P ε k) (gradedPol P H D 2 ε k) (gradedPol P H D 1 ε k)

/-- The real scalar coefficient of the transverse mixed insertion. -/
def mixedLine (P : Params) (H : Fin n → Lepton.HeavyLepton) (s : ℝ) : ℝ :=
  if 0 < s then
    2 * (P.e ^ 2 / (4 * Real.pi ^ 2) * regulatedP P H s) *
      (P.e ^ 4 / (16 * Real.pi ^ 4) * regulatedQ P H s) *
        s ^ 2 * photonD P.mγ P.Λ s ^ 3
  else 0

theorem Physical.positive (h : Physical P H) : Positive P :=
  ⟨h.hm,h.photon,h.photon.trans h.ordered⟩

theorem Physical.mixed_representation (h : Physical P H) (hd : Lower P H D) :
    Representation P 2 (mixedInsertion P H D) := by
  obtain ⟨a,b⟩ := (h.second_spectrum hd).attach h.positive le_rfl
    (h.first_simple (D := D))
  have ht : mixedInsertion P H D = dressed P
      (Attach P (gradedPol P H D 1) (gradedPol P H D 2) +
        Attach P (gradedPol P H D 2) (gradedPol P H D 1)) := by
    funext ε k u v
    simp only [mixedInsertion, dressed, combine, Attach, sandwich, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  rw [ht]
  exact (b.add a).representation (by decide)

theorem Physical.mixed_kernel (h : Physical P H) (hd : Lower P H D)
    {k : Momentum} (hk : 0 < Minkowski.dot k k) (u v : Fin 4) :
    Tendsto (fun ε => mixedInsertion P H D ε k u v) (𝓝[>] 0)
      (𝓝 ((mixedLine P H (Minkowski.dot k k) : ℂ) * projector k u v)) := by
  have h1 : Converges (fun ε => gradedPol P H D 1 ε k)
      (vpT ((P.e ^ 2 / (4 * Real.pi ^ 2) * regulatedP P H (Minkowski.dot k k) : ℝ) : ℂ) 0 k) :=
    h.first_limit hd hk
  have h2 : Converges (fun ε => gradedPol P H D 2 ε k)
      (vpT ((P.e ^ 4 / (16 * Real.pi ^ 4) * regulatedQ P H (Minkowski.dot k k) : ℝ) : ℂ) 0 k) :=
    h.second_limit hd hk
  have hp := ChainPilot.KS.prop_lim P hk
  have ht := (hp.combine_lim h1 h2 u v).add (hp.combine_lim h2 h1 u v)
  rw [ChainPilot.KS.combine_eq P hk, ChainPilot.KS.combine_eq P hk] at ht
  convert ht using 2
  · rfl
  · simp only [mixedLine, hk, ↓reduceIte]
    push_cast
    ring

theorem Physical.mixed_metric (h : Physical P H) (hd : Lower P H D) :
    MetricLimit (mixedInsertion P H D) (mixedLine P H) := by
  intro s hs
  have hk : 0 < Minkowski.dot (spVec s) (spVec s) := (dot_spVec hs.le).symm ▸ hs
  have he := h.mixed_kernel hd hk 2 2
  rw [dot_spVec hs.le] at he
  have hu : projector (spVec s) 2 2 = 1 := by
    simp [projector,TwoLoop.VPUnitNested.gPhoton,ChainPilot.Spectral.lower,Minkowski.metric,Minkowski.lower,spVec]
  simpa only [hu,mul_one] using he


private theorem photon_growth (h : Physical P H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s →
      |photonD P.mγ P.Λ s| * (1+s)^2 ≤ C := by
  let c := min 1 (P.mγ ^ 2)
  have hc : 0 < c := lt_min one_pos (sq_pos_of_pos h.photon)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hc₂ : c ≤ P.mγ ^ 2 := min_le_right _ _
  have hΛ := h.photon.trans h.ordered
  have hm : P.mγ ^ 2 ≤ P.Λ ^ 2 := pow_le_pow_left₀ h.photon.le h.ordered.le 2
  refine ⟨(P.Λ ^ 2 - P.mγ ^ 2) / c ^ 2, by positivity, fun s hs => ?_⟩
  have h1 : 0 < s + P.mγ ^ 2 := add_pos_of_nonneg_of_pos hs (sq_pos_of_pos h.photon)
  have h2 : 0 < s + P.Λ ^ 2 := add_pos_of_nonneg_of_pos hs (sq_pos_of_pos hΛ)
  have hd : photonD P.mγ P.Λ s = (P.Λ ^ 2 - P.mγ ^ 2) /
      ((s + P.mγ ^ 2) * (s + P.Λ ^ 2)) := by
    unfold photonD
    field_simp
    ring
  have h₁ : c * (1+s) ≤ s + P.mγ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hc₁ hs]
  have h₂ := h₁.trans (add_le_add_right hm s)
  rw [hd, abs_of_nonneg (by positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos h1 h2)]
  have hu := mul_le_mul h₁ h₂ (by positivity) h1.le
  calc
    _ = (P.Λ ^ 2 - P.mγ ^ 2) * ((c * (1+s)) * (c * (1+s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm)

/-- The spacelike metric function of the spectral representation is continuous
on the positive axis and bounded at fixed regulators. -/
theorem Physical.mixed_line_regular (h : Physical P H) (hd : Lower P H D) :
    Measurable (mixedLine P H) ∧ ContinuousOn (mixedLine P H) (Ioi 0) ∧
      ∃ C : ℝ, ∀ s, 0 ≤ s → |mixedLine P H s| ≤ C := by
  obtain ⟨W, hw⟩ := h.mixed_representation hd
  obtain ⟨f,hf,he⟩ := extend h.positive.lo W.metric
  have hs (s : ℝ) (hs : 0 < s) :
      (mixedLine P H s : ℂ) = (photonD P.mγ P.Λ s : ℂ)^3 * f s := by
    have hF := he s (by nlinarith [h.positive.lo])
    have ht := ((scalar_lim P hs).pow 3).mul hF
    have ht' : Tendsto (fun ε => mixedInsertion P H D ε (spVec s) 2 2)
        (𝓝[>] 0) (𝓝 ((photonD P.mγ P.Λ s : ℂ)^3 * f s)) := by
      refine ht.congr' ?_
      filter_upwards [ev_pos_le_one] with ε hε
      rw [hw ε hε.1 hε.2, photon_space P 2 W.F W.G hs]
    exact tendsto_nhds_unique (h.mixed_metric hd s hs) ht'
  let F : ℝ → ℝ := fun s => ((photonD P.mγ P.Λ s : ℂ)^3 * f s).re
  have hF (s : ℝ) (hs₀ : 0 < s) : mixedLine P H s = F s :=
    congrArg Complex.re (hs s hs₀)
  have hfcont : ContinuousOn (fun s : ℝ => f s) (Ioi 0) := by
    have hh := hf.holomorphic h.positive.lo
    intro s hs
    exact ((hh (s : ℂ) (ChainPilot.Dispersion.Continuation.real
      (by have : 0 < s := hs; nlinarith))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hcont : ContinuousOn F (Ioi 0) := by
    have ht := ChainProof.SetANestedAt.continuousOn_photonD h.photon h.ordered
    exact Complex.continuous_re.comp_continuousOn
      (((Complex.continuous_ofReal.comp_continuousOn ht).pow 3).mul hfcont)
  have hcont' : ContinuousOn (mixedLine P H) (Ioi 0) :=
    hcont.congr fun s hs => hF s hs
  have hzero : ContinuousOn (mixedLine P H) (Ioi (0:ℝ))ᶜ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun s hs => by
      simp [mixedLine, show ¬ 0 < s from hs]
  have hm : Measurable (mixedLine P H) := by
    have hh := hcont'.measurable_piecewise hzero measurableSet_Ioi
    simpa only [Set.piecewise_same] using hh
  obtain ⟨C,hC,hb⟩ := hf.growth h.positive.lo
  obtain ⟨T,hT,ht⟩ := photon_growth h
  refine ⟨hm,hcont', C * T^3, fun s hs₀ => ?_⟩
  rcases eq_or_lt_of_le hs₀ with rfl|hs₀
  · simp [mixedLine]
    positivity
  have hreg := hb (s : ℂ) (ChainPilot.Dispersion.Continuation.real
    (by nlinarith [h.positive.lo]))
  rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at hreg
  calc
    |mixedLine P H s| = ‖(mixedLine P H s : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = |photonD P.mγ P.Λ s|^3 * ‖f s‖ := by
      rw [hs s hs₀, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |photonD P.mγ P.Λ s|^3 * (C * (1+s)^4) :=
      mul_le_mul_of_nonneg_left hreg (by positivity)
    _ ≤ C * (|photonD P.mγ P.Λ s| * (1+s)^2)^3 := by
      have hh : (1+s)^4 ≤ (1+s)^6 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        _ ≤ |photonD P.mγ P.Λ s|^3 * (C * (1+s)^6) := by gcongr
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ht s hs₀.le) 3) hC


/-- At zero transfer the normalized mixed photon kernel is the stated interval integral. -/
theorem Physical.mixed_scalar_zero (h : Physical P H) :
    256 * Real.pi ^ 8 / P.e ^ 8 * (P.e ^ 2 * outerAt P.m 0 (mixedLine P H)) =
      Family.Ib.fixed P H := by
  rw [outerAt_zero, Family.fixed]
  let c := 256 * Real.pi ^ 8 / P.e ^ 8 * (P.e ^ 2 * (P.m ^ 2 * (1 / (4 * Real.pi ^ 2))))
  rw [show 256 * Real.pi ^ 8 / P.e ^ 8 *
    (P.e ^ 2 * (P.m ^ 2 * (1 / (4 * Real.pi ^ 2) *
      ∫ y in (0:ℝ)..1, y^2 * mixedLine P H (P.m^2 * photonVar y)))) =
      c * (∫ y in (0:ℝ)..1, y^2 * mixedLine P H (P.m^2 * photonVar y)) by
        dsimp only [c]; ring]
  rw [← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  let K := P.m ^ 2 * (y ^ 2 / (1-y))
  have hy₀ : 0 < y := hy.1
  have hy₁ : 0 < 1-y := sub_pos.mpr hy.2
  have hK : 0 < K := mul_pos (sq_pos_of_pos h.hm) (div_pos (sq_pos_of_pos hy₀) hy₁)
  change c * (y^2 * mixedLine P H K) = 2 * (1-y) *
    (K * photonD P.mγ P.Λ K)^3 * regulatedP P H K * regulatedQ P H K
  rw [mixedLine, ite_eq_left hK]
  dsimp only [c, K]
  field_simp [h.he, Real.pi_ne_zero, hy₁.ne']
  ring

end

end QED.FourLoop.MuonTau

end
