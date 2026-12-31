module

public import QED.FourLoop.MuonTau.ReduceIIc.HostJoint
public import QED.FourLoop.SetOne.CubicHostFold

/-! Each chart of the real host agrees with the corresponding cubic spectral sample. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Ports
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Cubic (line3)
open QED.ChainPilot.Cubic.Sample (extra)
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit
open MeasureTheory Filter Topology Set
open scoped Real

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- Four admissible pole samples control every positive simple pole, including the regulator masses. -/
theorem chartSimple_integrable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (hp : Physical P H) {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M) {T : ℝ} (hT : 0 < T) :
    Integrable (M (vpPhotonT 1 (lo P) (hi P) T)) ν := by
  let f := fun t => M (vpPhotonT 1 (lo P) (hi P) t)
  let N := max 1 (Single.Resolvent.floorMass P / P.m^2)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hint (t : ℝ) (ht : N ≤ t) : Integrable (f t) ν := by
    have ha : admits P t := by
      -- admitted masses are above the common contour threshold
      unfold admits
      have h := (div_le_iff₀ (sq_pos_of_pos hp.hm)).mp ((le_max_right 1 (Single.Resolvent.floorMass P / P.m^2)).trans ht)
      simpa only [mul_comm] using h
    obtain ⟨C,hC⟩ := curve hp.electronPhysical.toRegulated (eligible hp.electronPhysical.toRegulated ha)
    exact (hM.integrate hC).congr (hM.sites.mono fun u hu => pair_signal hp.electronPhysical.toRegulated hu t)
  have hshape := hM.sites.mono fun _ h =>
    h.shape (Frame.lo_pos hp.electronPhysical.toRegulated) (div_pos (hp.photon.trans hp.ordered) hp.hm)
  obtain ⟨a,b,c,d,h⟩ := ChainPilot.Cubic.Sample.majorant (r := T+1) hT hN
  have hI := ((((hint N le_rfl).norm.const_mul a).add ((hint (N+1) (by linarith)).norm.const_mul b)).add
    ((hint (N+2) (by linarith)).norm.const_mul c)).add ((hint (N+3) (by linarith)).norm.const_mul d)
  have hm := hM.meas _ ((measurable_vpPhotonT 1 (lo P) (hi P)).comp (measurable_const (a := T) |>.prodMk measurable_id))
  exact hI.mono' hm (hshape.mono fun u hu => h (fun t => f t u) hu T ⟨le_rfl, (lt_add_one T).le⟩)

theorem chartPole {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (hp : Physical P H) {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M)
    {T : ℝ} (hT : 0 < T) (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T)
    {g : ℝ → ℝ} (hg : ∀ t, 0 < t → ContinuousAt g t)
    (h : ∀ t, 0 < t → lo P ^ 2 ≠ t → hi P ^ 2 ≠ t → read P ν M (Single.signal P t) = g t) :
    (∫ u, M (sampleLine P T) u ∂ν) = extra (lo P ^ 2) (hi P ^ 2) T g := by
  refine (ChainPilot.Cubic.Sample.transfer (Frame.lo_pos hp.electronPhysical.toRegulated)
    (div_lt_div_of_pos_right hp.ordered hp.hm) hT ha hb hg hM.sites ?_).2.symm
  intro t ht ha hb
  exact ⟨chartSimple_integrable hp hM ht, (h t ht ha hb).symm.trans (hM.signal hp.electronPhysical.toRegulated t)⟩

theorem sampleSingle_cont (hp : Physical P H) (i : Fin 12) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun t => ChainPilot.Cubic.Sample.single P i P.mγ P.Λ t) T := by
  have hu := continuousAt_uBDT P i hp.hm hp.photon (hp.photon.trans hp.ordered) hT
  exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hu))

theorem hostPole (hp : Physical P H) {T : ℝ} (hT : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    Frame.host P (Balance.triple P T) = ChainPilot.Cubic.response P P.mγ P.Λ T := by
  let p := hp.electronPhysical
  let a := lo P
  let b := hi P
  let E := extra (a^2) (b^2) T
  let R := Balance.triple P T
  let S := sampleLine P T
  let g := fun i t => ChainPilot.Cubic.Sample.single P i P.mγ P.Λ t
  have hcong {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
      {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M) :
      (∫ u, M (Frame.normalize P R) u ∂ν) = ∫ u, M S u ∂ν :=
    integral_congr_ae (hM.sites.mono fun _ hu => pair_congr hu (fun x hx => sampleLine_eq hp hT hx))
  have hL (o : Bool) :
      (∫ u, Frame.onSimplex (Frame.ladder o (a^2) (b^2)) (Frame.normalize P R) u ∂Frame.Δ 3) =
        E (g (if o then 0 else 1)) := by
    have h := Frame.chartL P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o
    rw [hcong h]
    exact chartPole hp h hT ha hb (fun _ ht => sampleSingle_cont hp _ ht)
      (fun _ ht ha hb => Frame.poleL p o ht ha hb)
  have hS (o : Bool) :
      (∫ u, Frame.onSimplex (Frame.self o (a^2) (b^2)) (Frame.normalize P R) u ∂Frame.Δ 3) =
        E (g (if o then 6 else 7)) := by
    have h := Frame.chartS P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o
    rw [hcong h]
    exact chartPole hp h hT ha hb (fun _ ht => sampleSingle_cont hp _ ht)
      (fun _ ht ha hb => Frame.poleS p true o ht ha hb)
  have hC (o : Bool) :
      (∫ u, Frame.onSimplex (Frame.corner o (a^2) (b^2)) (Frame.normalize P R) u ∂Frame.Δ 4) =
        E (g (if o then 4 else 5)) := by
    have h := Frame.chartC P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o
    rw [hcong h]
    exact chartPole hp h hT ha hb (fun _ ht => sampleSingle_cont hp _ ht)
      (fun _ ht ha hb => Frame.poleC p true o ht ha hb)
  have hX : (∫ u, cross a b (Frame.normalize P R) u ∂Frame.Δ 4) =
      E (fun t => xKer P P.mγ P.Λ t / 2) := by
    rw [hcong (cross_chart a b)]
    refine chartPole hp (cross_chart a b) hT ha hb (fun _ ht => (x_continuous p ht).div_const 2) ?_
    intro t ht ha hb
    have h := cross_pole p ht ha hb
    change crossed P (Single.signal P t) = _
    linarith
  have hc : (∫ x, valueAt (Frame.normalize P R) x ∂interval) = E (ChainPilot.Cubic.charge a b) := by
    rw [hcong value_chart]
    exact chartPole hp value_chart hT ha hb
      (fun _ ht => continuousAt_integral_regKernel (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) ht)
      (fun t _ _ _ => charge_pole p.toRegulated t)
  have hd : (∫ x, massAt (Frame.normalize P R) x ∂interval) =
      E (fun t => vpInsertW t (a^2) (b^2)) := by
    rw [hcong mass_chart]
    exact chartPole hp mass_chart hT ha hb
      (fun _ ht => continuousAt_vpInsertW (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) ht)
      (fun _ ht _ _ => mass_pole p.toRegulated ht)
  have hmain (t : ℝ) (ht : 0 < t) (ha : a^2 ≠ t) (hb : b^2 ≠ t) :
      ChainPilot.Cubic.main P P.mγ P.Λ t =
        g 0 t + g 1 t + 2 * (g 4 t + g 5 t + g 6 t + g 7 t) + xKer P P.mγ P.Λ t := by
    rw [Frame.main_pole p ht ha hb, Frame.main,
      Frame.poleL p true ht ha hb, Frame.poleL p false ht ha hb,
      Frame.poleC p true true ht ha hb, Frame.poleC p true false ht ha hb,
      Frame.poleS p true true ht ha hb, Frame.poleS p true false ht ha hb]
    rfl
  have hmainAll (t : ℝ) (ht : 0 < t) :
      ChainPilot.Cubic.main P P.mγ P.Λ t =
        g 0 t + g 1 t + 2 * (g 4 t + g 5 t + g 6 t + g 7 t) + xKer P P.mγ P.Λ t := by
    let u (k : ℕ) := t + 1 / ((k : ℝ)+1)
    have hu : Tendsto u atTop (𝓝 t) := by
      simpa [u] using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hne (s : ℝ) : ∀ᶠ k in atTop, s ≠ u k := by
      by_cases h : s = t
      · subst s; exact .of_forall fun k => (lt_add_of_pos_right t (show 0 < 1 / ((k : ℝ)+1) by positivity)).ne
      exact (hu.eventually (eventually_ne_nhds (Ne.symm h))).mono fun _ h => h.symm
    have hl : ContinuousAt (ChainPilot.Cubic.main P P.mγ P.Λ) t :=
      tendsto_finsetSum Finset.univ fun i _ => sampleSingle_cont hp i ht
    have hr := (((sampleSingle_cont hp 0 ht).add (sampleSingle_cont hp 1 ht)).add
      ( (continuousAt_const (y := (2 : ℝ))).mul ((((sampleSingle_cont hp 4 ht).add (sampleSingle_cont hp 5 ht)).add
        (sampleSingle_cont hp 6 ht)).add (sampleSingle_cont hp 7 ht)))).add (x_continuous p ht)
    apply tendsto_nhds_unique_of_eventuallyEq (hl.tendsto.comp hu) (hr.tendsto.comp hu)
    filter_upwards [hne (a^2), hne (b^2)] with k hk hk'
    exact hmain _ (by unfold u; positivity) hk hk'
  have hemain : E (ChainPilot.Cubic.main P P.mγ P.Λ) =
      E (g 0) + E (g 1) + 2 * (E (g 4) + E (g 5) + E (g 6) + E (g 7)) + E (fun t => xKer P P.mγ P.Λ t) := by
    unfold E ChainPilot.Cubic.Sample.extra
    rw [hmainAll T hT, hmainAll (a^2) (sq_pos_of_pos (Frame.lo_pos p.toRegulated)),
      hmainAll (b^2) (sq_pos_of_pos (div_pos (hp.photon.trans hp.ordered) hp.hm))]
    ring
  obtain ⟨hv,hs⟩ := ChainPilot.Cubic.shares_move hp.hm hp.photon hp.ordered hT ha hb
  have hshare : E (fun t => kerRe P (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P) P.mγ P.Λ t) =
      (oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) * seShellSlope R P.m / 2 - dVm P.m P.mγ P.Λ * seShellVal R P.m := by
    simp_rw [kerRe_uSF_eq P hp.he hp.hm hp.photon (hp.photon.trans hp.ordered)]
    simp only [E, ChainPilot.Cubic.Sample.extra_sub, ChainPilot.Cubic.Sample.extra_div,
      ChainPilot.Cubic.Sample.extra_mul, R, Balance.triple]
    rw [show a = P.mγ / P.m from rfl, show b = P.Λ / P.m from rfl, hs, hv]
  unfold Frame.host Frame.openTerms
  dsimp only
  change _ = E (ChainPilot.Cubic.host P P.mγ P.Λ)
  rw [hL true, hL false, hC true, hC false, hS true, hS false, hX, hc, hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold ChainPilot.Cubic.host
  simp only [E, ChainPilot.Cubic.Sample.extra_add, ChainPilot.Cubic.Sample.extra_sub,
    ChainPilot.Cubic.Sample.extra_mul, ChainPilot.Cubic.Sample.extra_div,
    hemain, hshare, show P.mγ / P.m = a from rfl, show P.Λ / P.m = b from rfl]
  change _ = E (g 0) + E (g 1) + 2 * (E (g 4) + E (g 5) + E (g 6) + E (g 7)) + E (xKer P P.mγ P.Λ) + ladderDeltaOne 1 a b * E (ChainPilot.Cubic.charge a b) - scMassCt a b * E (fun t => vpInsertW t (a^2) (b^2)) + ((oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) * seShellSlope R P.m / 2 - dVm P.m P.mγ P.Λ * seShellVal R P.m)
  ring

end QED.FourLoop.MuonTau

end

end
