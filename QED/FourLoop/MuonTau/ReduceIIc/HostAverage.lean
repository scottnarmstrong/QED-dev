module

public import QED.FourLoop.MuonTau.ReduceIIc.HostJoint

/-! The complete real host is the absolute folded spectral average of its triply propagated tests. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
open QED.ChainPilot.Same.Folded (mass supported)
open QFT.Corner (square J both)
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCK
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit
open MeasureTheory Filter Topology Set
open scoped Real

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- Any bounded measurable function of a supported spectral mass is integrable with the signed weight. -/
theorem Physical.weighted_integrable (hp : Physical P H) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ T, 1 ≤ T → ‖f T‖ ≤ B) :
    Integrable (fun v => chainWeight P H v * f (mass v.1)) square := by
  have hm : Measurable (fun v : ℝ × ℝ => mass v.1) := by unfold ChainPilot.Same.Folded.mass; fun_prop
  have hw := hp.toFermions.chainWeight_integrable
  refine (hw.norm.mul_const B).mono' (hw.aestronglyMeasurable.mul (hf.comp hm).aestronglyMeasurable) ?_
  filter_upwards [both] with v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ ((by norm_num : (1:ℝ) ≤ 4).trans (supported hv.1))) (norm_nonneg _)

theorem Physical.chainTail (hp : Physical P H) :
    photonTail (lineC P H) 0 = ∫ v, chainWeight P H v * photonTail (triple P (mass v.1)) 0 ∂square := by
  simp_rw [Shares.tail_eq]
  simpa only [mul_one] using hp.chainLine_radial (κ := fun _ => 1) measurable_const (B := 1) (by simp)

theorem Physical.shellIntegrable (hp : Physical P H) :
    Integrable (fun v => chainWeight P H v * slope P (mass v.1)) square ∧
    Integrable (fun v => chainWeight P H v * shift P (mass v.1)) square ∧
    Integrable (fun v => chainWeight P H v * photonTail (triple P (mass v.1)) 0) square := by
  refine ⟨hp.weighted_integrable (measurable P).1 (fun _ h => (bound hp.electronPhysical h).1),
    hp.weighted_integrable (measurable P).2 (fun _ h => (bound hp.electronPhysical h).2), ?_⟩
  exact hp.weighted_integrable ((ChainPilot.Cubic.measurable_tail3 P.m P.mγ P.Λ).comp
    (measurable_id.prodMk (measurable_const (a := 0)))) (fun T ht => by
      obtain ⟨h₀,h₁⟩ := tail_bound hp.electronPhysical ht
      change ‖photonTail (triple P T) 0‖ ≤ cap P
      rwa [Real.norm_of_nonneg h₀])

theorem Physical.chainSlope (hp : Physical P H) :
    Integrable (fun v => chainWeight P H v * seShellSlope (triple P (mass v.1)) P.m) square ∧
      seShellSlope (lineC P H) P.m = ∫ v, chainWeight P H v * seShellSlope (triple P (mass v.1)) P.m ∂square := by
  obtain ⟨hd,_,ht⟩ := hp.shellIntegrable
  have he : (fun v => chainWeight P H v * seShellSlope (triple P (mass v.1)) P.m) =
      (fun v => chainWeight P H v * slope P (mass v.1) -
        (chainWeight P H v * photonTail (triple P (mass v.1)) 0) / 2) := by
    funext v
    unfold ChainPilot.Marked.Coil.Panel.Ports.Balance.slope derivative
    ring
  rw [he]
  refine ⟨hd.sub (ht.div_const 2), ?_⟩
  rw [integral_sub hd (ht.div_const 2), integral_div, ← hp.chainDerivative, ← hp.chainTail]
  unfold derivative
  ring

/-- Each chart may read the physical line in place of its normalized formula. -/
theorem chartPhysicalFold {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    (hp : Physical P H) {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M) :
    Integrable (fun v => chainWeight P H v * (∫ u, M (Frame.normalize P (triple P (mass v.1))) u ∂ν)) square ∧
      (∫ u, M (Frame.normalize P (lineC P H)) u ∂ν) =
        ∫ v, chainWeight P H v * (∫ u, M (Frame.normalize P (triple P (mass v.1))) u ∂ν) ∂square := by
  obtain ⟨hi,he⟩ := chartFold hp hM (chartSample_meas hp hM)
  have h : (fun v => chainWeight P H v * (∫ u, M (sampleLine P (mass v.1)) u ∂ν)) =ᵐ[square]
      (fun v => chainWeight P H v * (∫ u, M (Frame.normalize P (triple P (mass v.1))) u ∂ν)) := by
    filter_upwards [both] with v hv
    apply congrArg (chainWeight P H v * ·)
    exact integral_congr_ae (hM.sites.mono fun _ hu => pair_congr hu
      (fun x hx => (sampleLine_eq hp (ChainPilot.Same.Folded.mass_pos hv.1) hx).symm))
  exact ⟨hi.congr h, he.trans (integral_congr_ae h)⟩

theorem hostAverage (hp : Physical P H) :
    Integrable (fun v => chainWeight P H v * Frame.host P (triple P (mass v.1))) square ∧
      Frame.host P (lineC P H) = ∫ v, chainWeight P H v * Frame.host P (triple P (mass v.1)) ∂square := by
  let a := lo P
  let b := hi P
  let p := hp.electronPhysical
  let w := chainWeight P H
  let R := fun v : ℝ × ℝ => triple P (mass v.1)
  let Q := Frame.normalize P
  let L (o : Bool) (S : ℝ → ℝ) := ∫ u, Frame.onSimplex (Frame.ladder o (a^2) (b^2)) (Q S) u ∂Frame.Δ 3
  let F (o : Bool) (S : ℝ → ℝ) := ∫ u, Frame.onSimplex (Frame.self o (a^2) (b^2)) (Q S) u ∂Frame.Δ 3
  let C (o : Bool) (S : ℝ → ℝ) := ∫ u, Frame.onSimplex (Frame.corner o (a^2) (b^2)) (Q S) u ∂Frame.Δ 4
  let X (S : ℝ → ℝ) := ∫ u, cross a b (Q S) u ∂Frame.Δ 4
  let A (S : ℝ → ℝ) := ∫ x, valueAt (Q S) x ∂interval
  let B (S : ℝ → ℝ) := ∫ x, massAt (Q S) x ∂interval
  let S (R : ℝ → ℝ) := seShellSlope R P.m
  let V (R : ℝ → ℝ) := seShellVal R P.m
  let c := ladderDeltaOne 1 a b
  let d := scMassCt a b
  let f := (oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) / 2
  let g := dVm P.m P.mγ P.Λ
  let Has (M : (ℝ → ℝ) → ℝ) := Integrable (fun v => w v * M (R v)) square ∧
      M (lineC P H) = ∫ v, w v * M (R v) ∂square
  have hadd {U V : (ℝ → ℝ) → ℝ} (hu : Has U) (hv : Has V) : Has (fun s => U s + V s) := by
    have h : (fun v => w v * (U (R v) + V (R v))) =
        (fun v => w v * U (R v) + w v * V (R v)) := funext fun v => mul_add .. 
    exact ⟨h ▸ hu.1.add hv.1, by rw [h, integral_add hu.1 hv.1]; exact congrArg₂ (· + ·) hu.2 hv.2⟩
  have hsub {U V : (ℝ → ℝ) → ℝ} (hu : Has U) (hv : Has V) : Has (fun s => U s - V s) := by
    have h : (fun v => w v * (U (R v) - V (R v))) =
        (fun v => w v * U (R v) - w v * V (R v)) := funext fun v => mul_sub ..
    exact ⟨h ▸ hu.1.sub hv.1, by rw [h, integral_sub hu.1 hv.1]; exact congrArg₂ (· - ·) hu.2 hv.2⟩
  have hmul {U : (ℝ → ℝ) → ℝ} (hu : Has U) (z : ℝ) : Has (fun s => z * U s) := by
    have h : (fun v => w v * (z * U (R v))) = (fun v => z * (w v * U (R v))) :=
      funext fun _ => mul_left_comm ..
    exact ⟨h ▸ hu.1.const_mul z, by rw [h, integral_const_mul]; exact congrArg (z * ·) hu.2⟩
  have hL (o : Bool) : Has (L o) :=
    chartPhysicalFold hp (Frame.chartL P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o)
  have hF (o : Bool) : Has (F o) :=
    chartPhysicalFold hp (Frame.chartS P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o)
  have hC (o : Bool) : Has (C o) :=
    chartPhysicalFold hp (Frame.chartC P (sq_pos_of_pos (Frame.lo_pos p.toRegulated)) (Frame.ordered p) o)
  have hX : Has X := chartPhysicalFold hp (cross_chart a b)
  have hA : Has A := chartPhysicalFold hp value_chart
  have hB : Has B := chartPhysicalFold hp mass_chart
  have hS : Has S := hp.chainSlope
  have hV : Has V := ⟨hp.shellIntegrable.2.1, hp.chainShellVal⟩
  have hl : Has (fun s => L true s + L false s) := hadd (hL true) (hL false)
  have hc₁ : Has (fun s => C true s + C false s) := hadd (hC true) (hC false)
  have hc₂ : Has (fun s => C true s + C false s + F true s) := hadd (U := fun s => C true s + C false s) hc₁ (hF true)
  have hc₃ : Has (fun s => C true s + C false s + F true s + F false s) := hadd (U := fun s => C true s + C false s + F true s) hc₂ (hF false)
  have hc₄ : Has (fun s => 2 * (C true s + C false s + F true s + F false s)) := hmul (U := fun s => C true s + C false s + F true s + F false s) hc₃ 2
  have ho : Has (fun s => L true s + L false s + 2 * (C true s + C false s + F true s + F false s)) := hadd (U := fun s => L true s + L false s) (V := fun s => 2 * (C true s + C false s + F true s + F false s)) hl hc₄
  have hx : Has (fun s => X s + X s) := hadd hX hX
  have ha : Has (fun s => c * A s) := hmul hA c
  have hb : Has (fun s => d * B s) := hmul hB d
  have hs : Has (fun s => f * S s) := hmul hS f
  have hv : Has (fun s => g * V s) := hmul hV g
  have hxa : Has (fun s => X s + X s + c * A s) := hadd (U := fun s => X s + X s) (V := fun s => c * A s) hx ha
  have hxb : Has (fun s => X s + X s + c * A s - d * B s) := hsub (U := fun s => X s + X s + c * A s) (V := fun s => d * B s) hxa hb
  have hvs : Has (fun s => f * S s - g * V s) := hsub (U := fun s => f * S s) (V := fun s => g * V s) hs hv
  have hr : Has (fun s => X s + X s + c * A s - d * B s + (f * S s - g * V s)) := hadd (U := fun s => X s + X s + c * A s - d * B s) (V := fun s => f * S s - g * V s) hxb hvs
  have h := hadd (U := fun s => L true s + L false s + 2 * (C true s + C false s + F true s + F false s))
    (V := fun s => X s + X s + c * A s - d * B s + (f * S s - g * V s)) ho hr
  have he (R : ℝ → ℝ) : Frame.host P R =
      L true R + L false R + 2 * (C true R + C false R + F true R + F false R) +
      (X R + X R + c * A R - d * B R + (f * S R - g * V R)) := by
    unfold Frame.host Frame.openTerms L F C X A B S V c d f g
    dsimp only
    ring
  simp_rw [he]
  exact h

end QED.FourLoop.MuonTau

end

end
