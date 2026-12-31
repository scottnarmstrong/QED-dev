module

public import QED.FourLoop.MuonTau.PhotonIIa.Reference
public import QED.FourLoop.MuonTau.PhotonIIa.Error

/-! Joint removal of the light and heavy photon cutoffs in group II(a). -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Real

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open Graded (leptonRep)
open OrderNine (Regulated)
open GradedProof.RPi4 (asmPolLim)
open ChainPilot.Marked.Coil.Panel.Ports.Single
open TraceLine SpectralLift
open Damped.Ray (atPair photons Ready subQ remainder)
open TwoLoop.UnitVPLink (photonD)

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- The radial reading uses only the actual polarization on the nonnegative axis. -/
theorem lineA_radial {f : ℂ → ℂ}
    (hf : ∀ K : ℝ, 0 ≤ K → f ↑K = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K) :
    lineA P H = radial P f := by
  funext K
  by_cases hK : 0 < K
  · rw [lineA, ite_eq_left hK, radial, max_eq_left hK.le, hf K hK.le]
    rfl
  · simp [lineA, hK, radial, max_eq_right (not_lt.mp hK)]

theorem Fermions.scalarError_axis (hf : Fermions P H) (hp : Regulated P) {f : ℂ → ℂ}
    (ha : ∀ K : ℝ, 0 ≤ K → f ↑K = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K)
    {s : ℝ} (hs : 0 ≤ s) :
    scalarError P H s = units P * ((f ↑(P.m^2*s : ℝ)) - referenceLift P H ↑(P.m^2*s : ℝ)).re := by
  have hK := mul_nonneg (sq_nonneg P.m) hs
  change units P * ((subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ (P.m^2*s) -
    asmPolLim (leptonFlavors P H) leptonRep P.e (P.m^2*s)).re) = _
  rw [← ha _ hK, Complex.sub_re, Complex.sub_re, mul_sub, mul_sub,
    hf.reference_axis hp hK]

theorem Fermions.error_shape (hf : Fermions P H) (hp : Regulated P) {f : ℂ → ℂ}
    (ha : ∀ K : ℝ, 0 ≤ K → f ↑K = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K) :
    EqOn (shape P (fun z => f z - referenceLift P H z)) (dressedError P H) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  rw [shape_eq hp hs', dressedError, Damped.insert, ite_eq_left hs',
    hf.scalarError_axis hp ha hs'.le, Damped.transport]
  ring

theorem Fermions.residual_line (hf : Fermions P H) (hp : Regulated P) {f : ℂ → ℂ}
    (ha : ∀ K : ℝ, 0 ≤ K → f ↑K = subQ (leptonFlavors P H) leptonRep P.e P.mγ P.Λ K) :
    radial P (fun z => f z - referenceLift P H z) = restore P (dressedError P H) := by
  rw [← restore_normalize hp (radial P (fun z => f z - referenceLift P H z))]
  congr 1
  funext s
  by_cases hs : 0 < s
  · rw [← Frame.scale_line hp _ hs, hf.error_shape hp ha hs]
  · have hK : P.m^2*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hs)
    simp [Frame.normalize, radial, max_eq_right hK, dressedError, Damped.insert, hs]

theorem curve_congr_pos {C : ℝ} {R S : ℝ → ℝ} (h : Curve C R)
    (he : EqOn R S (Ioi 0)) : Curve C S := by
  have e : ∀ x : ℝ, 0 < x → S =ᶠ[𝓝 x] R := fun x hx =>
    (lt_mem_nhds hx).mono fun z hz => (he hz).symm
  refine ⟨h.nonneg, fun x hx => (h.smooth x hx).congr_of_eventuallyEq (e x hx),
    fun x hx => (h.twice x hx).congr_of_eventuallyEq (e x hx).deriv, ?_, ?_, ?_⟩
  · intro x hx
    rw [← he hx]
    exact h.bound x hx
  · intro x hx
    rw [(e x hx).deriv_eq]
    exact h.slope x hx
  · intro x hx
    rw [(e x hx).deriv.deriv_eq]
    exact h.second x hx

/-- At fixed photon cutoffs the analytic difference gives the strong decay used
to justify integration; the uniform smallness comes separately from the ray bounds. -/
theorem Fermions.fixed_error (hf : Fermions P H) (hp : ChainPilot.KS.Physical P)
    (ham : P.mγ < P.m) :
    (∀ s : ℝ, 0 < s → DifferentiableAt ℝ (scalarError P H) s) ∧
    (∃ C, Curve C (dressedError P H)) ∧
    Family.IIa.fixed P H - referenceValue P H (P.mγ,P.Λ) =
      Frame.host P (restore P (dressedError P H)) := by
  obtain ⟨f,hf',ha⟩ := hf.actual_fits hp.hγ ham hp.hL
  have h := hp.toRegulated
  have hr := hf.reference_fits h
  have hd : Resolvent.Fits P (fun z => f z - referenceLift P H z) := by
    convert hf'.add (hr.scale (-1)) using 1
    funext z
    ring
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have hv := hd.2 _ (real_mem h (mul_nonneg (sq_nonneg P.m) hs.le))
    have hd' : DifferentiableAt ℝ
        (fun u : ℝ => (f ↑u - referenceLift P H ↑u).re) (P.m^2*s) :=
      hv.differentiableAt.hasDerivAt.real_of_complex.differentiableAt
    have he := (hd'.comp s (differentiableAt_id.const_mul (P.m^2))).const_mul (units P)
    apply he.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht
    exact hf.scalarError_axis h ha ht.le
  · obtain ⟨C,hC⟩ := curve h hd
    exact ⟨C,curve_congr_pos hC (hf.error_shape h ha)⟩
  · change Frame.host P (lineA P H) - referenceValue P H (P.mγ,P.Λ) = _
    rw [lineA_radial ha, ← read_radial hp f, ← hf.reference_reading hp,
      ← (Frame.closed hp).sub hf' hr, read_radial hp,
      hf.residual_line h ha]

/-- The centered real host bound gives a joint zero limit for any family
satisfying the radial estimates eventually at each accuracy. -/
theorem host_zero_of_ready (hm : 0 < P.m) {R : (ℝ × ℝ) → ℝ → ℝ}
    (hready : ∀ T : ℝ, 0 < T → ∀ᶠ p in photons, Ready T (R p)) :
    Tendsto (fun p => Frame.host (atPair P p) (restore (atPair P p) (R p))) photons (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := (2389 + Damped.crossCost)/2
  let t := 2 + |K|/ε
  have ht : 2 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := by linarith only [ht]
  have hT : 4 ≤ t^2 := by nlinarith only [ht]
  have he : K / Real.sqrt (t^2) < ε := by
    rw [Real.sqrt_sq ht'.le,div_lt_iff₀ ht']
    calc
      _ ≤ |K| := le_abs_self _
      _ < ε * t := by
        unfold t
        rw [mul_add,mul_div_cancel₀ _ hε.ne']
        exact lt_add_of_pos_left _ (by positivity)
  filter_upwards [hready _ (sq_pos_of_pos ht'), Damped.Ray.range (R := P.m) hm] with p h hpair
  rw [Real.dist_eq,sub_zero]
  exact (ChainPilot.Centered.host_bound (P := atPair P p) h hT hm (div_pos hpair.1 hm)
    ((div_le_one hm).2 hpair.2.1.le) ((one_le_div hm).2 hpair.2.2.le)).trans_lt he

theorem Fermions.photonIIa (hf : Fermions P H) :
    Tendsto (fun p : ℝ × ℝ => Family.IIa.fixed { P with mγ := p.1, Λ := p.2 } H)
      photons (𝓝 (Family.IIa.dispersion P H)) := by
  have hdata : ∀ᶠ p in photons,
      (∀ s : ℝ, 0 < s → DifferentiableAt ℝ (scalarError (atPair P p) H) s) ∧
      (∃ C, Curve C (dressedError (atPair P p) H)) ∧
      Family.IIa.fixed (atPair P p) H - referenceValue P H p =
        Frame.host (atPair P p) (restore (atPair P p) (dressedError (atPair P p) H)) := by
    filter_upwards [hf.physical_atPair] with p hp
    have h := (hf.withPhotons p).fixed_error hp.1 hp.2
    rw [show ((atPair P p).mγ,(atPair P p).Λ) = p from rfl] at h
    have e : referenceValue (atPair P p) H p = referenceValue P H p := referenceValue_atPair P H p
    rwa [e] at h
  have hsmooth := hdata.mono fun p h => h.1
  have hcurve := hdata.mono fun p h => h.2.1
  have hz := host_zero_of_ready hf.hm (fun T hT => hf.error_ready hT hsmooth hcurve)
  have hd : Tendsto (fun p => Family.IIa.fixed (atPair P p) H - referenceValue P H p)
      photons (𝓝 0) := hz.congr' (hdata.mono fun p h => h.2.2.symm)
  simpa only [sub_add_cancel, zero_add, atPair] using hd.add hf.reference_limit

/-- The two-loop insertion has the stated independent photon thresholds for
every fixed set of admissible fermion regulators. -/
theorem photonIIa : PhotonLimit .IIa :=
  photon_of_tendsto fun hf => hf.photonIIa

end QED.FourLoop.MuonTau

end

end
