module

public import QED.FourLoop.MuonTau.ReduceIIc.HostExchange

/-! Joint measurability for the chart sampler follows from its two positive sites. -/

@[expose] public section

noncomputable section

open QED.WickModel (Params)
open QED.Lepton (HeavyLepton)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Same.Folded (mass supported)
open QFT.Corner (square J both)
open MeasureTheory Filter Topology Set

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem chartSample_meas {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    (hp : Physical P H) {M : (ℝ → ℝ) → Ω → ℝ} (hM : Chart ν M) :
    AEStronglyMeasurable (fun v : (ℝ × ℝ) × Ω => M (sampleLine P (mass v.1.1)) v.2)
      (square.prod ν) := by
  classical
  let S := (stronglyMeasurable_id : StronglyMeasurable (id : ℝ → ℝ))
  let q := S.approx
  have hmeas (a : ℝ) : AEStronglyMeasurable (M (sampleLine P a)) ν :=
    hM.meas _ ((ChainPilot.Cubic.measurable_line3 1 (lo P) (hi P)).comp
      (measurable_const.prodMk measurable_id))
  have hmass : Measurable (fun v : (ℝ × ℝ) × Ω => mass v.1.1) := by
    unfold ChainPilot.Same.Folded.mass
    fun_prop
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (k : ℕ) (v : (ℝ × ℝ) × Ω) => M (sampleLine P (q k (mass v.1.1))) v.2)
  · intro k
    let G (a : (q k).range) := (hmeas a).mk (M (sampleLine P a))
    have hg : Measurable (fun p : (q k).range × Ω => G p.1 p.2) :=
      by
        rw [show (fun p : (q k).range × Ω => G p.1 p.2) = (fun p : Ω × (q k).range => G p.2 p.1) ∘ Prod.swap from rfl, measurable_swap_iff]
        exact measurable_from_prod_countable_left fun a => (hmeas a).measurable_mk
    have hf : Measurable (fun v : (ℝ × ℝ) × Ω =>
        ((⟨q k (mass v.1.1), SimpleFunc.mem_range_self _ _⟩ : (q k).range), v.2)) :=
      (((q k).measurable.comp hmass).subtype_mk).prodMk measurable_snd
    refine (hg.comp hf).aestronglyMeasurable.congr ?_
    have ha : ∀ᵐ u ∂ν, ∀ a : (q k).range, M (sampleLine P a) u = G a u :=
      ae_all_iff.mpr fun a => (hmeas a).ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with v hv
    exact (hv ⟨q k (mass v.1.1), SimpleFunc.mem_range_self _ _⟩).symm
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae both,
      Measure.quasiMeasurePreserving_snd.ae hM.sites] with v hv hu
    let T := mass v.1.1
    have hT : 0 < T := ChainPilot.Same.Folded.mass_pos hv.1
    have hq : Tendsto (fun k => q k T) atTop (𝓝 T) := S.tendsto_approx T
    obtain ⟨s,t,A,B,C,D,hs,ht,he⟩ := hu
    change ∀ R, M R v.2 = _ at he
    have hc (x : ℝ) (hx : 0 < x) : ContinuousAt (fun a => sampleLine P a x) T := by
      unfold sampleLine ChainPilot.Cubic.line3
      have h : (x + T * 1 ^ 2) * (x + hi P ^ 2) ^ 3 ≠ 0 := by positivity
      fun_prop
    have hd (x : ℝ) (hx : 0 < x) : ContinuousAt (fun a => sampleSlope P a x) T := by
      unfold sampleSlope
      have h := hc x hx
      have h1 : x + T ≠ 0 := by positivity
      fun_prop
    have hr : Tendsto (fun a => M (sampleLine P a) v.2) (𝓝 T) (𝓝 (M (sampleLine P T) v.2)) := by
      rw [he, sampleSlope_eq hp hT hs, sampleSlope_eq hp hT ht]
      refine ((((hd s hs).tendsto.const_mul A).add ((hc s hs).tendsto.const_mul B)).sub
        (((hd t ht).tendsto.const_mul C).add ((hc t ht).tendsto.const_mul D))).congr' ?_
      filter_upwards [lt_mem_nhds hT] with a ha
      rw [he, sampleSlope_eq hp ha hs, sampleSlope_eq hp ha ht]
    exact hr.comp hq

end QED.FourLoop.MuonTau

end

end
