/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedChoiceExpansion
public import QED.ChainProof.SetDModelLiftedChoiceWeyl
public import QED.ChainProof.SetDModelLiftedJoint
import QED.ChainProof.SetDModelLiftedChoiceMeasurable
import QED.ChainProof.SetDPhotonLimChoiceIntegral

/-!
# Absolute integrability of the actual filled numerator

Each nonzero combined even term is bounded by the certified joint
majorant on the simplex of repeated denominators.
-/

public section

open MeasureTheory Set Matrix
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDModel

private theorem softAlpha_span (o : Bool) (y : Fin 3 → ℝ)
    (hy : ∀ i, ∑ k, sdSoftAlpha o i k * y k = 0) : y = 0 := by
  have h₀ : y 0 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 0
  have h₁ : y 1 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 1
  have h₂ : y 2 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 5
  funext k
  fin_cases k <;> assumption

private theorem softMerged_pos_ae {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (o : Bool) :
    ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      (∀ i, 0 < mergeWeights c (simplexPoint x) i) ∧
        (symanzikMatrix (sdSoftAlpha o) (mergeWeights c (simplexPoint x))).PosDef := by
  filter_upwards [sd_simplexPoint_pos_ae hn] with x hx
  have hz (i : Fin 8) : 0 < mergeWeights c (simplexPoint x) i := by
    obtain ⟨k, rfl⟩ := hc i
    exact (hx.2 k).trans_le (Finset.single_le_sum (fun i _ => (hx.2 i).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  exact ⟨hz, posDef_symanzikMatrix (sdSoftAlpha o) hz (softAlpha_span o)⟩

private theorem measurable_merged {n : ℕ} (c : Fin (n + 1) → Fin 8) :
    Measurable (fun x : Fin n → ℝ => mergeWeights c (simplexPoint x)) := by
  refine (continuous_pi fun i => ?_).measurable
  unfold mergeWeights
  exact continuous_finsetSum _ fun k _ => QED.Integration.TwoLoop.continuous_simplexPoint k

private theorem measurable_merged_pair {n : ℕ} (c : Fin (n + 1) → Fin 8) :
    Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      (mergeWeights c (simplexPoint q.1), q.2)) :=
  ((measurable_merged c).comp measurable_fst).prodMk measurable_snd

private noncomputable def choiceEnvelope (w : SdSoftWord) (T : Finset (Fin 7))
    (l : List (Fin 8 × Fin 4)) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  let st := sdSoftChoiceState w T
  let den := sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump
  let ctr := sdMomentCenter w.g w.j w.bump st (decide (0 ∈ T)) (decide (1 ∈ T))
  let sh := sdMomentShift w.g w.j w.bump st
  sdSoftRadialEnvelope w.o 1 den (ctr ++ sdModelLiftCenter l) (sh ++ sdModelLiftShift l) z ℓ

private theorem integrable_choiceEnvelope {n : ℕ} (hn : 0 < n)
    (w : SdSoftWord)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4))
    (hcols : l.map Prod.fst = sdModelLiftExtra w.g w.j w.bump)
    (hx : (Fin.last 6 ∈ T ↔ w.bump = true))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hDeriv : w.bump = false → w.flip w.j = true)
    (he : (T.card + (sdModelLiftCenter l).length) % 2 = 0) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      choiceEnvelope w T l (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let st := sdSoftChoiceState w T
  let op₀ := decide ((0 : Fin 7) ∈ T)
  let op₁ := decide ((1 : Fin 7) ∈ T)
  have hword : sdModelLiftChoice w.g w.j w.bump st = true :=
    sdModel_liftChoice_of_weyl w T hslot hFlip hDeriv
  have hlen : (sdMomentCenter w.g w.j w.bump st op₀ op₁).length = T.card :=
    sd_softChoice_center_length w T hT hx
  have heven : (sdMomentCenter w.g w.j w.bump st op₀ op₁ ++ sdModelLiftCenter l).length % 2 =
      0 := by rwa [List.length_append, hlen]
  exact sdModel_integrable_liftedRadialEnvelope hn w.o w.g w.j w.bump st op₀ op₁
    hword c hc hrows l hcols heven

private theorem choiceKernel_bound_ae {n : ℕ} (hn : 0 < n)
    (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4))
    (hcols : l.map Prod.fst = sdModelLiftExtra w.g w.j w.bump)
    (hx : (Fin.last 6 ∈ T ↔ w.bump = true))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (he : (T.card + (sdModelLiftCenter l).length) % 2 = 0) :
    ∃ C : ℝ, ∀ᵐ q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      ‖sdModelLiftedChoiceKernel w T l (mergeWeights c (simplexPoint q.1)) q.2‖ ≤
        C * choiceEnvelope w T l (mergeWeights c (simplexPoint q.1)) q.2 := by
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  obtain ⟨C, hC, hbounds⟩ := sd_softWord_factor_bounds w
  refine ⟨C ^ 7 * 4 ^ l.length, ?_⟩
  have hpos : ∀ᵐ q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)
      ∂((volume.restrict (simplexSet n)).prod volume),
      (∀ i, 0 < Z q.1 i) ∧ (symanzikMatrix (sdSoftAlpha w.o) (Z q.1)).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (softMerged_pos_ae hn c hc w.o)
  filter_upwards [hpos] with q hq
  obtain ⟨hconst, hlinear⟩ := hbounds (Z q.1) (fun i => (hq.1 i).le) hq.2 q.2
  exact sdModel_liftedChoiceKernel_le w hm hM T l hcols hT hx he (Z q.1) hq.1 hq.2 q.2
    (zero_le_one.trans hC) hconst hlinear

private theorem integrable_of_measurable_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (e : X → ℝ) (hf : Measurable f) (he : Integrable e μ)
    (h : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C * e x) : Integrable f μ := by
  obtain ⟨C, hC⟩ := h
  exact (he.const_mul C).mono' hf.aestronglyMeasurable hC

private theorem measurable_merged_choice {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (w : SdSoftWord) (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedChoiceKernel w T l (mergeWeights c (simplexPoint q.1)) q.2) := by
  let F (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelLiftedChoiceKernel w T l q.1 q.2
  let G (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) := (mergeWeights c (simplexPoint q.1), q.2)
  change Measurable (F ∘ G)
  have hF : Measurable F := sdModel_measurable_liftedChoiceKernel w T l
  have hG : Measurable G := measurable_merged_pair c
  exact hF.comp hG

private theorem integrable_liftedChoiceKernel_of_admissible {n : ℕ} (hn : 0 < n)
    (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4))
    (hl : l ∈ sdModelLiftSelections (sdModelLiftExtra w.g w.j w.bump))
    (hx : (Fin.last 6 ∈ T ↔ w.bump = true))
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hDeriv : w.bump = false → w.flip w.j = true)
    (he : (T.card + (sdModelLiftCenter l).length) % 2 = 0) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedChoiceKernel w T l (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let F (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    sdModelLiftedChoiceKernel w T l (mergeWeights c (simplexPoint q.1)) q.2
  let E (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    choiceEnvelope w T l (mergeWeights c (simplexPoint q.1)) q.2
  let μ := (volume.restrict (simplexSet n)).prod (volume : Measure (Fin 3 → Fin 4 → ℝ))
  have hcols : l.map Prod.fst = sdModelLiftExtra w.g w.j w.bump :=
    sdModel_liftSelection_rows hl
  have hE : Integrable E μ :=
    integrable_choiceEnvelope hn w hslot hFlip c hc hrows T l hcols hx hT hDeriv he
  have hbound : ∃ C : ℝ, ∀ᵐ q ∂μ, ‖F q‖ ≤ C * E q :=
    choiceKernel_bound_ae hn w hm hM c hc T l hcols hx hT he
  exact integrable_of_measurable_bound (μ := μ) F E
    (measurable_merged_choice c w T l) hE hbound

private theorem integrable_liftedChoiceKernel {n : ℕ} (hn : 0 < n)
    (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump)
    (T : Finset (Fin 7)) (l : List (Fin 8 × Fin 4))
    (hl : l ∈ sdModelLiftSelections (sdModelLiftExtra w.g w.j w.bump))
    (he : (T.card + (sdModelLiftCenter l).length) % 2 = 0) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedChoiceKernel w T l (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  by_cases hx : (Fin.last 6 ∈ T ↔ w.bump = true)
  swap
  · simp_rw [sdModel_liftedChoice_extra_zero w T hx]
    exact integrable_zero _ _ _
  by_cases hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true
  swap
  · push Not at hT
    obtain ⟨i, hi, hbad⟩ := hT
    simp_rw [sdModel_liftedChoice_bad_center_zero w T i hi (fun hh => hbad hh.1 hh.2)]
    exact integrable_zero _ _ _
  by_cases hDeriv : w.bump = false → w.flip w.j = true
  swap
  · push Not at hDeriv
    have hzero (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
        sdModelLiftedChoiceKernel w T l z ℓ = 0 := by
      rw [sdModelLiftedChoiceKernel,
        sd_softChoiceKernel_bad_diff_zero w T hDeriv.1 hDeriv.2, zero_mul]
    simp_rw [hzero]
    exact integrable_zero _ _ _
  exact integrable_liftedChoiceKernel_of_admissible hn w hm hM hslot hFlip c hc hrows
    T l hl hx hT hDeriv he

private theorem integrable_listSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (l : List ι) (f : ι → α → ℂ) (hf : ∀ i ∈ l, Integrable (f i) μ) :
    Integrable (fun x => (l.map fun i => f i x).sum) μ := by
  induction l with
  | nil => exact integrable_zero _ _ _
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf _ (List.mem_cons_self ..)).add (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))

/-- The actual reflected, raised word is jointly integrable on the repeated simplex. -/
theorem sdModel_integrable_liftedEvenKernel {n : ℕ} (hn : 0 < n)
    (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom w.g w.j w.bump ++ sdModelLiftExtra w.g w.j w.bump) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedEvenKernel w (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  simp_rw [sdModel_liftedEvenKernel_expand]
  refine integrable_finsetSum _ fun T _ => integrable_listSum _ _ fun l hl => ?_
  by_cases he : (T.card + (sdModelLiftCenter l).length) % 2 = 0
  · simpa only [he, ite_true] using
      integrable_liftedChoiceKernel hn w hm hM hslot hFlip c hc hrows T l hl he
  · simp only [he, ite_false]
    exact integrable_zero _ _ _

end QED.ChainProof.SetDModel
