/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.FourLoop.GroupV.HardLimit.MatchingSum
import QED.FourLoop.GroupV.HardLimit.WardMonomials
import QED.FourLoop.GroupV.HardLimit.WordLemmas
import Mathlib.MeasureTheory.Group.Prod

/-!
# The four integrands of a hard word are integrable

`integrableOn_coeffs`: for a hard word with at most five lines and a line `e` of it, the integrands
of the numbers `a`, `b`, `g` and of the vertex in `e` are integrable.

Each integrand is a finite sum over matchings of the lines, with constant traces as coefficients.
The product of the pairings for one matching (`matchingWeight`) is integrable by
`integrableOn_monomial_massless` if the number of the lines is right. This is so for a hard word
with one open line and for the word with one more point and no open line. The number `a` contains
also the length of `e` times a pairing of `e`; that term is the integral over the two parts of `e`
in the word with a unit point in `e` (`integrable_lengthsMerged`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open scoped Matrix ENNReal
open QED.FourLoop.GroupV.Word.Matching

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A hard word has two points for each photon, and one line less than points. -/
private theorem lineCount_add_one_eq {c : PhotonWord} (hc : IsHardWord c) :
    lineCount c + 1 = 2 * (photonsOf c).card := by
  have hl : loosePoints Finset.univ c = [] := by
    rw [loosePoints, List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := hc.2.2 x hx
    simp [IsHardPoint]
  have hlen := length_block_eq hl hc.1.2.1
  have hpos := List.length_pos_iff.mpr hc.1.1
  unfold lineCount
  omega

/-- Two lines for each edge, and the open lines, are all lines. -/
private theorem card_matching_of_open {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hE : IsMatching E) (X : Finset (Fin N))
    (hX : ∀ a, a ∉ matchedLines E ↔ a ∈ X) :
    2 * E.card + X.card = N := by
  have h : (matchedLines E)ᶜ = X := by
    ext a
    exact Finset.mem_compl.trans (hX a)
  simpa only [h, card_matchedLines hE, Fintype.card_fin] using
    (Finset.card_add_card_compl (matchedLines E))

/-- The word with a point in line `e` is the first part, the point, and the last part. -/
private theorem insertPoint_eq_append (c : PhotonWord) (x : Point 4) (e : Fin (lineCount c)) :
    insertPoint x c e = c.take (e.val + 1) ++ x :: c.drop (e.val + 1) := by
  have he : e.val + 1 ≤ c.length := by have := e.isLt; unfold lineCount at *; omega
  calc
    _ = (c.take (e.val + 1) ++ c.drop (e.val + 1)).insertIdx
          (c.take (e.val + 1)).length x := by
      rw [List.length_take_of_le he, List.take_append_drop]
      rfl
    _ = _ := insertIdx_length_append _ _ _

/-- It has one line more. -/
private theorem lineCount_insertPoint_line (c : PhotonWord) (x : Point 4) (e : Fin (lineCount c)) :
    lineCount (insertPoint x c e) = lineCount c + 1 := by
  have he : e.val + 1 ≤ c.length := by have := e.isLt; unfold lineCount at *; omega
  change (c.insertIdx (e.val + 1) x).length - 1 = c.length - 1 + 1
  rw [List.length_insertIdx_of_le_length he x]
  omega

/-- If the point is not a photon point, each photon occurs as often as before. -/
private theorem count_photon_insertPoint (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) (i : Photon) :
    (insertPoint x c e).count (.photon i) = c.count (.photon i) := by
  rw [insertPoint_eq_append]
  calc
    _ = (c.take (e.val + 1) ++ c.drop (e.val + 1)).count (.photon i) := by
      simp only [List.count_append, List.count_cons, beq_iff_eq, hx i, ite_false, Nat.add_zero]
    _ = _ := by rw [List.take_append_drop]

/-- The photons of the word are the same. -/
private theorem photonsOf_insertPoint (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) :
    photonsOf (insertPoint x c e) = photonsOf c := by
  ext i
  simp only [photonsOf, Finset.mem_filter, Finset.mem_univ, true_and, ← List.count_pos_iff]
  rw [count_photon_insertPoint c hx e i]

/-- The line behind the new point. -/
private def newLineIndex {n N : ℕ} (h : N = n + 1) (e : Fin n) : Fin N :=
  e.succ.cast h.symm

/-- The new numbers of the old lines. -/
private def oldLineIndex {n N : ℕ} (h : N = n + 1) (e : Fin n) : Fin n ↪ Fin N :=
  (Fin.succAboveEmb e.succ).trans (finCongr h.symm).toEmbedding

/-- The lines behind the new point move by one. -/
private theorem oldLineIndex_val {n N : ℕ} (h : N = n + 1) (e a : Fin n) :
    (oldLineIndex h e a).val = lineAfterInsert (e.val + 1) 1 a := by
  change (e.succ.succAbove a).val = _
  simp only [Fin.succAbove, lineAfterInsert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split <;> rfl

/-- All lines except the one behind the new point are old lines. -/
private theorem mem_range_oldLineIndex {n N : ℕ} (h : N = n + 1) (e : Fin n) (a : Fin N) :
    a ∈ Set.range (oldLineIndex h e) ↔ a ≠ newLineIndex h e := by
  subst N
  change a ∈ Set.range (e.succ.succAbove) ↔ a ≠ e.succ
  simp [Fin.range_succAbove]

/-- The old lines have the same photons over them. -/
private theorem photonsOver_oldLineIndex (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e a : Fin (lineCount c)) :
    photonsOver (insertPoint x c e) (oldLineIndex (lineCount_insertPoint_line c x e) e a) =
        photonsOver c a := by
  have he : e.val + 1 ≤ c.length := by have := e.isLt; unfold lineCount at *; omega
  rw [oldLineIndex_val, insertPoint_eq_append]
  have h := photonsOver_insert_old (c.take (e.val + 1)) (c.drop (e.val + 1)) x hx a
  simpa only [List.length_take_of_le he, List.take_append_drop] using h

/-- The line behind the new point has the photons of the line `e`. -/
private theorem photonsOver_newLineIndex (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) :
    photonsOver (insertPoint x c e) (newLineIndex (lineCount_insertPoint_line c x e) e) =
        photonsOver c e := by
  have he : e.val + 1 ≤ c.length := by have := e.isLt; unfold lineCount at *; omega
  have h := photonsOver_insert_new (c.take (e.val + 1)) (c.drop (e.val + 1)) x hx
  change photonsOver (insertPoint x c e) (e.val + 1) = _
  rw [insertPoint_eq_append]
  rw [List.length_take_of_le he] at h
  exact h

/-- The word with the new point is closed and covered. -/
private theorem isClosedCovered_insertPoint {c : PhotonWord} (hc : IsClosedCovered c) {x : Point 4}
    (hx : ∀ i, x ≠ .photon i) (e : Fin (lineCount c)) : IsClosedCovered (insertPoint x c e) := by
  have hg := lineCount_insertPoint_line c x e
  refine ⟨?_, fun i => count_photon_insertPoint c hx e i ▸ hc.2.1 i, ?_⟩
  · intro hn
    rw [hn] at hg
    simp [lineCount] at hg
  · intro a ha
    let f : Fin (lineCount (insertPoint x c e)) := ⟨a, ha⟩
    change (photonsOver (insertPoint x c e) f).Nonempty
    by_cases hz : f = newLineIndex hg e
    · rw [hz, photonsOver_newLineIndex c hx e]
      exact hc.2.2 e e.isLt
    · obtain ⟨b, hb⟩ := (mem_range_oldLineIndex hg e f).mpr hz
      rw [← hb, photonsOver_oldLineIndex c hx e b]
      exact hc.2.2 b b.isLt

/-- The lengths of the old word: the two parts of the line `e` are added. -/
private def lengthsMerged {n N : ℕ} (h : N = n + 1) (e : Fin n) (s : Fin N → ℝ) :
    Fin n → ℝ :=
  Function.update (s ∘ oldLineIndex h e) e (s (oldLineIndex h e e) + s (newLineIndex h e))

/-- The matrix of the word depends only on the sum of the two parts. -/
private theorem gram_insertPoint (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) (t : Times) (s : Fin (lineCount (insertPoint x c e)) → ℝ) :
    gram (insertPoint x c e) t s =
        gram c t (lengthsMerged (lineCount_insertPoint_line c x e) e s) := by
  let h := lineCount_insertPoint_line c x e
  have ht : photonTime (insertPoint x c e) t = photonTime c t := by
    rw [insertPoint_eq_append, photonTime_insert _ _ _ hx, List.take_append_drop]
  let R (v : PhotonWord) (f : ℕ) := Matrix.vecMulVec (lineVector v f) (lineVector v f)
  have hnew : R (insertPoint x c e) (newLineIndex h e) = R c e := by
    unfold R lineVector
    rw [photonsOver_newLineIndex c hx e]
  have hold (f : Fin (lineCount c)) : R (insertPoint x c e) (oldLineIndex h e f) = R c f := by
    unfold R lineVector
    rw [photonsOver_oldLineIndex c hx e f]
  change Matrix.diagonal (photonTime (insertPoint x c e) t) +
      (∑ f, s f • R (insertPoint x c e) f) =
    Matrix.diagonal (photonTime c t) + ∑ f, lengthsMerged h e s f • R c f
  rw [ht, add_right_inj, sum_insert_line h (show e.val + 1 ≤ lineCount c from e.isLt)]
  change s (newLineIndex h e) • R (insertPoint x c e) (newLineIndex h e) +
      (∑ f : Fin (lineCount c), s ⟨lineAfterInsert (e.val + 1) 1 f, _⟩ •
        R (insertPoint x c e) (lineAfterInsert (e.val + 1) 1 f)) = _
  have hidx (f : Fin (lineCount c)) : (⟨lineAfterInsert (e.val + 1) 1 f, by
      rw [h]; exact lineAfterInsert_lt _ _ _ f.isLt⟩ : Fin (lineCount (insertPoint x c e))) =
          oldLineIndex h e f :=
    Fin.ext (oldLineIndex_val h e f).symm
  have hsum : (∑ f : Fin (lineCount c), s ⟨lineAfterInsert (e.val + 1) 1 f, by
      rw [h]; exact lineAfterInsert_lt _ _ _ f.isLt⟩ •
          R (insertPoint x c e) (lineAfterInsert (e.val + 1) 1 f)) =
      ∑ f : Fin (lineCount c), s (oldLineIndex h e f) • R c f := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hidx f, ← oldLineIndex_val h e f, hold f]
  rw [hnew, hsum]
  have hadd (f : Fin (lineCount c)) :
      lengthsMerged h e s f • R c f = s (oldLineIndex h e f) • R c f +
        (if f = e then s (newLineIndex h e) • R c e else 0) := by
    by_cases hf : f = e
    · subst f
      simp [lengthsMerged, add_smul]
    · simp [lengthsMerged, hf]
  simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ac_rfl

/-- The measure on the positive half-line. -/
abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The measure on the positive lengths of `n` lines. -/
abbrev lengthsMeasure (n : ℕ) : Measure (Fin n → ℝ) := volume.restrict (orth (Fin n))

/-- It is the product of the measures on the half-lines. -/
theorem lengthsMeasure_eq_pi (n : ℕ) :
    lengthsMeasure n = Measure.pi (fun _ : Fin n => rayMeasure) := by
  rw [lengthsMeasure, volume_pi, orth, Measure.restrict_pi_pi]

/-- One length and the other ones. -/
private abbrev splitLength {n : ℕ} (e : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) e

/-- This preserves the measure. -/
private theorem measurePreserving_splitLength {n : ℕ} (e : Fin (n + 1)) :
    MeasurePreserving (splitLength e) (lengthsMeasure (n + 1))
      (rayMeasure.prod (lengthsMeasure n)) := by
  simp only [lengthsMeasure_eq_pi]
  exact measurePreserving_piFinSuccAbove (fun _ => rayMeasure) e

/-- The integral of a function of the sum of two positive numbers is the integral over the sum `u`
with the weight `u`. -/
private theorem lintegral_sum_rays (F : ℝ → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ p : ℝ × ℝ, F (p.1 + p.2) ∂rayMeasure.prod rayMeasure) =
      ∫⁻ u, F u * ENNReal.ofReal u ∂rayMeasure := by
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo 0 p.1}
  let L : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.shearAddRight ℝ).trans MeasurableEquiv.prodComm
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hFS : Measurable (S.indicator (fun p : ℝ × ℝ => F p.1)) :=
    (hm.comp measurable_fst).indicator hS
  have hL : MeasurePreserving L (rayMeasure.prod rayMeasure)
      ((volume.prod volume).restrict S) := by
    have h : MeasurePreserving L (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
    have hp : L ⁻¹' S = Ioi 0 ×ˢ Ioi 0 := by
      ext p
      change (0 < p.1 ∧ p.1 < p.1 + p.2) ↔ (0 < p.1 ∧ 0 < p.2)
      simp
    simpa only [hp, ← Measure.prod_restrict] using
      h.restrict_preimage_emb L.measurableEmbedding S
  calc
    _ = ∫⁻ p in S, F p.1 ∂volume.prod volume :=
      hL.lintegral_comp_emb L.measurableEmbedding (fun p => F p.1)
    _ = _ := by
      rw [← lintegral_indicator hS, lintegral_prod _ hFS.aemeasurable]
      change _ = ∫⁻ u in Ioi 0, F u * ENNReal.ofReal u
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro u
      change (∫⁻ x, (Ioo 0 u).indicator (fun _ => F u) x) = _
      rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu)]
      · simp [indicator_of_notMem (show u ∉ Ioi 0 from hu),
          ENNReal.ofReal_of_nonpos (le_of_not_gt hu)]

/-- If `F` with `s e` replaced by `s e + x` is integrable in `x` and the lengths, then `s e * F` is
integrable. -/
private theorem integrable_mul_of_integrable_add {n : ℕ} (e : Fin n) {F : (Fin n → ℝ) → ℝ}
    (hm : Measurable F)
    (hf : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      F (Function.update p.2 e (p.2 e + p.1))) (rayMeasure.prod (lengthsMeasure n))) :
    Integrable (fun s => s e * F s) (lengthsMeasure n) := by
  cases n with
  | zero => exact Fin.elim0 e
  | succ n =>
    let E := splitLength e
    let L : ((Fin n → ℝ) × (ℝ × ℝ)) ≃ᵐ (ℝ × (Fin (n + 1) → ℝ)) :=
      MeasurableEquiv.prodComm.trans <| MeasurableEquiv.prodAssoc.trans <|
        (MeasurableEquiv.refl ℝ).prodCongr E.symm
    have hL : MeasurePreserving L ((lengthsMeasure n).prod (rayMeasure.prod rayMeasure))
        (rayMeasure.prod (lengthsMeasure (n + 1))) :=
      ((MeasurePreserving.id rayMeasure).prod ((measurePreserving_splitLength e).symm E)).comp <|
        (measurePreserving_prodAssoc rayMeasure rayMeasure (lengthsMeasure n)).comp
          Measure.measurePreserving_swap
    have hF : Integrable (fun p : (Fin n → ℝ) × (ℝ × ℝ) =>
        F (e.insertNth (p.2.1 + p.2.2) p.1))
            ((lengthsMeasure n).prod (rayMeasure.prod rayMeasure)) := by
      convert (hL.integrable_comp_emb L.measurableEmbedding).mpr hf using 1
      funext p
      let s : Fin (n + 1) → ℝ := e.insertNth p.2.2 p.1
      change F (e.insertNth (p.2.1 + p.2.2) p.1) =
        F (Function.update s e (s e + p.2.1))
      dsimp only [s]
      rw [Fin.insertNth_apply_same, Fin.update_insertNth, add_comm p.2.1]
    let G (s : Fin (n + 1) → ℝ) := s e * F s
    have hG : Measurable G := (measurable_pi_apply e).mul hm
    have hGE : Measurable (fun p => ‖G (E.symm p)‖ₑ) := hG.enorm.comp E.symm.measurable
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    have hfinite := hasFiniteIntegral_iff_enorm.mp hF.hasFiniteIntegral
    rw [lintegral_prod _ hF.aestronglyMeasurable.aemeasurable.enorm] at hfinite
    rw [hasFiniteIntegral_iff_enorm]
    change (∫⁻ s, ‖G s‖ₑ ∂lengthsMeasure (n + 1)) < ∞
    rw [← ((measurePreserving_splitLength e).symm E).lintegral_comp_emb E.symm.measurableEmbedding
      (fun s => ‖G s‖ₑ), lintegral_prod_symm _ hGE.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun r => ?_) hfinite
    have hfr : Measurable (fun u => F (e.insertNth u r)) :=
      hm.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
    change (∫⁻ u, ‖(e.insertNth (α := fun _ => ℝ) u r) e * F (e.insertNth u r)‖ₑ ∂rayMeasure) =
      ∫⁻ p : ℝ × ℝ, ‖F (e.insertNth (p.1 + p.2) r)‖ₑ ∂rayMeasure.prod rayMeasure
    rw [lintegral_sum_rays _ hfr.enorm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Fin.insertNth_apply_same, enorm_mul, Real.enorm_eq_ofReal hu.le, mul_comm]

/-- If `F` is integrable as a function of the lengths with two parts of the line `e`, then `s e * F`
is integrable. -/
private theorem integrable_lengthsMerged {n N : ℕ} (h : N = n + 1) (e : Fin n)
    {F : (Fin n → ℝ) → ℝ} (hm : Measurable F)
    (hf : Integrable (fun s => F (lengthsMerged h e s)) (lengthsMeasure N)) :
    Integrable (fun s => s e * F s) (lengthsMeasure n) := by
  subst N
  let E := splitLength e.succ
  have hcomp := (((measurePreserving_splitLength e.succ).symm E).integrable_comp_emb
    E.symm.measurableEmbedding).mpr hf
  refine integrable_mul_of_integrable_add e hm ?_
  convert hcomp using 1
  funext p
  change F (Function.update p.2 e (p.2 e + p.1)) =
    F (lengthsMerged rfl e (e.succ.insertNth p.1 p.2))
  have hold (f : Fin n) :
      (e.succ.insertNth (α := fun _ => ℝ) p.1 p.2) (oldLineIndex rfl e f) = p.2 f :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) e.succ p.1 p.2 f
  have hnew : (e.succ.insertNth (α := fun _ => ℝ) p.1 p.2) (newLineIndex rfl e) = p.1 :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) e.succ p.1 p.2
  simp only [lengthsMerged, Function.comp_def, hold, hnew]

/-- The weight of an edge: half of the pairing of its two lines. -/
private def edgePairing (v : PhotonWord) (t : Times) (s : Fin (lineCount v) → ℝ)
    (u : Sym2 (Fin (lineCount v))) : ℝ :=
  edgeWeight (fun a b : Fin (lineCount v) => gramInv v t s (lineVector v a) (lineVector v b))
    (fun a b => gramInv_comm v t s (lineVector v a) (lineVector v b)) u

/-- The power of the determinant times the weights of the edges. -/
private def matchingWeight (v : PhotonWord) (d : ℝ) (t : Times)
    (E : Finset (Sym2 (Fin (lineCount v)))) (s : Fin (lineCount v) → ℝ) : ℝ :=
  (gram v t s).det ^ (-d / 2) * ∏ u ∈ E, edgePairing v t s u

/-- The matrix of a word is continuous in the lengths. -/
private theorem continuous_gram (v : PhotonWord) (t : Times) : Continuous (gram v t) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const)

/-- The pairings are measurable in the lengths. -/
private theorem measurable_gramInv (v : PhotonWord) (t : Times) (a b : Photon → ℝ) :
    Measurable (fun s => gramInv v t s a b) := by
  have hA := continuous_gram v t
  have hInv : Measurable (fun s : Fin (lineCount v) → ℝ => (gram v t s)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  unfold gramInv dotProduct Matrix.mulVec
  refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hInv).mul measurable_const

/-- The weight of a matching is measurable. -/
private theorem measurable_matchingWeight (v : PhotonWord) (d : ℝ) (t : Times)
    (E : Finset (Sym2 (Fin (lineCount v)))) : Measurable (matchingWeight v d t E) := by
  have hpow : Measurable (fun r : ℝ => r ^ (-d / 2)) :=
    measurable_of_continuousOn_compl_singleton 0 fun r hr =>
      (Real.continuousAt_rpow_const r _ (.inl hr)).continuousWithinAt
  refine (hpow.comp (continuous_gram v t).matrix_det.measurable).mul
    (Finset.measurable_prod _ fun u _ => ?_)
  induction u using Sym2.ind with
  | _ a b =>
    exact (measurable_gramInv v t (lineVector v a) (lineVector v b)).div measurable_const

/-- The weight of a matching is integrable if the number of the lines is the number of the photons
plus the number of the edges. -/
private theorem integrable_matchingWeight {v : PhotonWord} (hv : IsClosedCovered v)
    (hletters : ∀ x ∈ v, x = .unit ∨ ∃ i, x = .photon i) (hsmall : HasFewLines v)
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {E : Finset (Sym2 (Fin (lineCount v)))} (hE : IsMatching E)
    (hdegree : lineCount v = (photonsOf v).card + E.card) :
    Integrable (matchingWeight v d t E) (lengthsMeasure (lineCount v)) := by
  let σ := (partner_involutive hE).toPerm
  have hEdges : edgesOfPairing σ (pairRepresentatives σ) = E := edgesOfPairing_partner hE
  have hcard : (pairRepresentatives σ).card = E.card := by
    rw [← hEdges, card_edgesOfPairing (Subset.rfl)]
  have hσ : σ ∈ pairings (lineCount v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, partner_involutive hE⟩
  have hdegree' : lineCount v = (photonsOf v).card + (pairRepresentatives σ).card := by rwa [hcard]
  let M (s : Fin (lineCount v) → ℝ) := (gram v t s).det ^ (-d / 2) *
    ∏ a : Fin (lineCount v), if a <
        σ a then |gramInv v t s (lineVector v a) (lineVector v (σ a))| else 1
  have hmon : Integrable M (lengthsMeasure (lineCount v)) :=
    integrableOn_monomial_massless v hv hletters hsmall σ hσ hdegree' d hd t ht
  have heq : EqOn (fun s => ‖matchingWeight v d t E s‖)
      (fun s => M s / (2 : ℝ)^E.card) (orth (Fin (lineCount v))) := by
    intro s hs
    have hdet := (gram_posDef v ht fun i => (mem_orth.mp hs i).le).det_pos
    have hprod := prod_edgeWeight (σ := σ) (J := pairRepresentatives σ) Subset.rfl
      (fun a b => gramInv v t s (lineVector v a) (lineVector v b))
      (fun a b => gramInv_comm v t s (lineVector v a) (lineVector v b))
    change (∏ u ∈ edgesOfPairing σ (pairRepresentatives σ), edgePairing v t s u) =
      ∏ a ∈ pairRepresentatives σ, gramInv v t s (lineVector v a) (lineVector v (σ a)) / 2 at hprod
    rw [hEdges] at hprod
    change ‖matchingWeight v d t E s‖ = _
    rw [matchingWeight, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hdet.le _),
      hprod, Finset.abs_prod]
    simp only [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, pairRepresentatives, Finset.prod_filter,
        mul_div_assoc]
  have hn := (integrableOn_congr_fun heq measurableSet_orth).mpr (hmon.div_const _)
  exact (integrable_norm_iff (measurable_matchingWeight v d t E).aestronglyMeasurable).mp hn

/-- This is so for a matching of all lines of a hard word with one unit point. -/
private theorem integrable_insertUnit {c : PhotonWord} (hc : IsHardWord c) (hg : lineCount c ≤ 5)
    (e : Fin (lineCount c)) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {E : Finset (Sym2 (Fin (lineCount (insertPoint .unit c e))))}
    (hE : IsMatching E) (hfull : matchedLines E = Finset.univ) :
    Integrable (matchingWeight (insertPoint .unit c e) d t E)
      (lengthsMeasure (lineCount (insertPoint .unit c e))) := by
  have hx : ∀ i : Photon, (Point.unit : Point 4) ≠ .photon i := by simp
  have he : e.val + 1 ≤ c.length := by have := e.isLt; unfold lineCount at *; omega
  have hlen := lineCount_add_one_eq hc
  have hpos := Finset.card_pos.mpr hc.2.1
  refine integrable_matchingWeight (isClosedCovered_insertPoint hc.1 hx e) ?_ ?_ hd ht hE ?_
  · intro x hmem
    change x ∈ c.insertIdx (e.val + 1) .unit at hmem
    exact (List.mem_insertIdx he).mp hmem |>.imp id (hc.2.2 x)
  · unfold HasFewLines
    rw [photonsOf_insertPoint c hx e, lineCount_insertPoint_line]
    omega
  · have hcard := card_matchedLines hE
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    have hline := lineCount_insertPoint_line c .unit e
    rw [photonsOf_insertPoint c hx e]
    omega

/-- It is so for a matching of all lines but one of a hard word. -/
private theorem integrable_oneOpenLine {c : PhotonWord} (hc : IsHardWord c) (hg : lineCount c ≤ 5)
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) (f : Fin (lineCount c))
    {E : Finset (Sym2 (Fin (lineCount c)))} (hE : IsMatching E)
    (hopen : ∀ a, a ∉ matchedLines E ↔ a = f) :
    Integrable (matchingWeight c d t E) (lengthsMeasure (lineCount c)) := by
  have h := card_matching_of_open hE {f} (by simpa using hopen)
  have hlen := lineCount_add_one_eq hc
  refine integrable_matchingWeight hc.1 (fun x hx => Or.inr (hc.2.2 x hx)) ?_ hd ht hE ?_
  · unfold HasFewLines
    omega
  · rw [Finset.card_singleton] at h
    omega

/-- The weights of the edges are the same if the matrix and the lines are the same. -/
private theorem edgePairing_map {v w : PhotonWord} {t : Times} {s : Fin (lineCount v) → ℝ}
    {r : Fin (lineCount w) → ℝ} (i : Fin (lineCount w) ↪ Fin (lineCount v))
    (hA : gram v t s = gram w t r) (hrow : ∀ a, lineVector v (i a) = lineVector w a)
    (u : Sym2 (Fin (lineCount w))) :
    edgePairing v t s (i.sym2Map u) = edgePairing w t r u := by
  induction u using Sym2.ind with
  | _ a b =>
    change gramInv v t s (lineVector v (i a)) (lineVector v (i b)) / 2 =
      gramInv w t r (lineVector w a) (lineVector w b) / 2
    rw [hrow a, hrow b, gramInv, gramInv, hA]

/-- Lengths with another numbering of the lines, for equal numbers of lines. -/
abbrev reindexLines {M N : ℕ} (h : M = N) :
    (Fin M → ℝ) ≃ᵐ (Fin N → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr h)

/-- This preserves the measure. -/
theorem measurePreserving_reindexLines {M N : ℕ} (h : M = N) :
    MeasurePreserving (reindexLines h) (lengthsMeasure M) (lengthsMeasure N) := by
  simp only [lengthsMeasure_eq_pi]
  exact measurePreserving_piCongrLeft (fun _ => rayMeasure) (finCongr h)

/-- The matrix of the photon parameters does not change with the new point. -/
private theorem photonTime_insertPoint (c : PhotonWord) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) (t : Times) :
    photonTime (insertPoint x c e) t = photonTime c t := by
  rw [insertPoint_eq_append, photonTime_insert _ _ _ hx, List.take_append_drop]

/-- The lines of the word do not depend on the kind of the new point. -/
private theorem lineVector_insertPoint_congr (c : PhotonWord) {x y : Point 4}
    (hx : ∀ i, x ≠ .photon i) (hy : ∀ i, y ≠ .photon i) (e : Fin (lineCount c))
    (a : Fin (lineCount (insertPoint x c e))) :
    let h := (lineCount_insertPoint_line c x e).trans (lineCount_insertPoint_line c y e).symm
    lineVector (insertPoint y c e) (finCongr h a) = lineVector (insertPoint x c e) a := by
  let hxg := lineCount_insertPoint_line c x e
  let hyg := lineCount_insertPoint_line c y e
  let j := finCongr (hxg.trans hyg.symm)
  change lineVector (insertPoint y c e) (j a) = _
  by_cases ha : a = newLineIndex hxg e
  · have hj : j (newLineIndex hxg e) = newLineIndex hyg e := Fin.ext rfl
    rw [ha, hj]
    unfold lineVector
    rw [photonsOver_newLineIndex c hx e, photonsOver_newLineIndex c hy e]
  · obtain ⟨b, rfl⟩ := (mem_range_oldLineIndex hxg e a).mpr ha
    have hj : j (oldLineIndex hxg e b) = oldLineIndex hyg e b := by
      apply Fin.ext
      simp only [j, finCongr_apply, Fin.val_cast, oldLineIndex_val]
    rw [hj]
    unfold lineVector
    rw [photonsOver_oldLineIndex c hx e b, photonsOver_oldLineIndex c hy e b]

/-- The weight of a matching of all lines is integrable for each kind of the new point. -/
private theorem integrable_insertPoint {c : PhotonWord} (hc : IsHardWord c)
    (hg : lineCount c ≤ 5) {x : Point 4} (hx : ∀ i, x ≠ .photon i)
    (e : Fin (lineCount c)) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    {E : Finset (Sym2 (Fin (lineCount (insertPoint x c e))))}
    (hE : IsMatching E) (hfull : matchedLines E = Finset.univ) :
    Integrable (matchingWeight (insertPoint x c e) d t E)
      (lengthsMeasure (lineCount (insertPoint x c e))) := by
  let h := (lineCount_insertPoint_line c x e).trans (lineCount_insertPoint_line c .unit e).symm
  let j := finCongr h
  have hu : ∀ i : Photon, (Point.unit : Point 4) ≠ .photon i := by simp
  have hmap : matchedLines (E.map j.toEmbedding.sym2Map) = Finset.univ := by
    rw [matchedLines_map, hfull, Finset.map_univ_equiv]
  have hi := integrable_insertUnit hc hg e hd ht
    ((isMatching_map j.toEmbedding E).mpr hE) hmap
  have hp := (measurePreserving_reindexLines h).integrable_comp_emb
      (reindexLines h).measurableEmbedding
    (g := matchingWeight (insertPoint .unit c e) d t (E.map j.toEmbedding.sym2Map))
  refine (hp.mpr hi).congr (Eventually.of_forall fun s => ?_)
  have hs (a : Fin (lineCount (insertPoint x c e))) : (reindexLines h) s (j a) = s a :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) j s a
  have hr (a : Fin (lineCount (insertPoint x c e))) :
      lineVector (insertPoint .unit c e) (j a) = lineVector (insertPoint x c e) a :=
    lineVector_insertPoint_congr c hx hu e a
  have hA : gram (insertPoint .unit c e) t ((reindexLines h) s) = gram (insertPoint x c e) t s := by
    unfold gram
    rw [photonTime_insertPoint c hu e t, photonTime_insertPoint c hx e t, add_right_inj,
        ← Equiv.sum_comp j]
    exact Finset.sum_congr rfl fun a _ => by
      rw [hs a, hr a]
  change matchingWeight (insertPoint .unit c e) d t (E.map j.toEmbedding.sym2Map)
      ((reindexLines h) s) = matchingWeight (insertPoint x c e) d t E s
  unfold matchingWeight
  rw [hA, Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl fun u _ => edgePairing_map j.toEmbedding hA hr u

/-- An edge from the new line to the open line gives a matching of all lines. -/
private theorem isMatching_close_open_line {n N : ℕ} (h : N = n + 1) (e f : Fin n)
    {E : Finset (Sym2 (Fin n))} (hE : IsMatching E)
    (hopen : ∀ a, a ∉ matchedLines E ↔ a = f) :
    let i := oldLineIndex h e
    let z := newLineIndex h e
    let q := s(z, i f)
    let U := E.map i.sym2Map
    q ∉ U ∧ IsMatching (insert q U) ∧ matchedLines (insert q U) = Finset.univ := by
  let i := oldLineIndex h e
  let z := newLineIndex h e
  let q := s(z, i f)
  let U := E.map i.sym2Map
  have hne : i f ≠ z := (mem_range_oldLineIndex h e (i f)).mp ⟨f, rfl⟩
  have hz : z ∉ matchedLines U := by
    rw [matchedLines_map]
    rintro hz
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hz
    exact (mem_range_oldLineIndex h e z).mp ⟨a, ha⟩ rfl
  have hf : i f ∉ matchedLines U := by
    rw [matchedLines_map, Finset.mem_map']
    exact (hopen f).mpr rfl
  have hs : IsMatching ({q} : Finset (Sym2 (Fin N))) := by
    constructor
    · intro a ha
      simp only [Finset.mem_singleton, q, Sym2.eq_iff] at ha
      rcases ha with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> exact hne (hb.symm.trans ha)
    · intro a b b' hb hb'
      simp only [Finset.mem_singleton, q, Sym2.eq_iff] at hb hb'
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb' with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
        first | rfl | exact (hne ha).elim | exact (hne ha.symm).elim
  have hd : Disjoint (matchedLines ({q} : Finset (Sym2 (Fin N)))) (matchedLines U) := by
    have hvs : matchedLines ({q} : Finset (Sym2 (Fin N))) = {z, i f} := by
      ext a
      simp [matchedLines, q, Sym2.toFinset_mk_eq]
    rw [hvs, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hz, hf⟩
  refine ⟨fun hq => hz (mem_matchedLines.mpr ⟨i f, hq⟩), ?_, ?_⟩
  · rw [← Finset.singleton_union]
    exact IsMatching.union hs ((isMatching_map i E).mpr hE) hd
  · apply Finset.eq_univ_of_forall
    intro a
    by_cases ha : a = z
    · subst a
      exact mem_matchedLines.mpr ⟨i f, Finset.mem_insert_self q U⟩
    · obtain ⟨b, rfl⟩ := (mem_range_oldLineIndex h e a).mpr ha
      by_cases hb : b = f
      · subst b
        refine mem_matchedLines.mpr ⟨z, ?_⟩
        change s(i f, z) ∈ insert q U
        rw [show s(i f, z) = q from Sym2.eq_swap]
        exact Finset.mem_insert_self q U
      · have hm : i b ∈ matchedLines U := by
          rw [matchedLines_map, Finset.mem_map']
          by_contra hnot
          exact hb ((hopen b).mp hnot)
        obtain ⟨a, ha⟩ := mem_matchedLines.mp hm
        exact mem_matchedLines.mpr ⟨a, Finset.mem_insert_of_mem ha⟩

/-- The weight of a matching with the open line `f`, times the pairing of `e` with `f` and the
length of `e`, is integrable. It is the integral over the two parts of `e` of the weight of a
matching of all lines. -/
private theorem integrable_length_mul_matchingWeight {c : PhotonWord} (hc : IsHardWord c)
    (hg : lineCount c ≤ 5) (e f : Fin (lineCount c)) {d : ℝ} (hd : d ∈ dimBand) {t : Times}
    (ht : t ∈ orth Photon) {E : Finset (Sym2 (Fin (lineCount c)))} (hE : IsMatching E)
    (hopen : ∀ a, a ∉ matchedLines E ↔ a = f) :
    Integrable (fun s => s e * (gramInv c t s (lineVector c e) (lineVector c f) *
        matchingWeight c d t E s))
      (lengthsMeasure (lineCount c)) := by
  let W := insertPoint .unit c e
  let h := lineCount_insertPoint_line c .unit e
  let i := oldLineIndex h e
  let z := newLineIndex h e
  let q := s(z, i f)
  let U := E.map i.sym2Map
  let F (s : Fin (lineCount c) → ℝ) :=
    gramInv c t s (lineVector c e) (lineVector c f) * matchingWeight c d t E s
  have hx : ∀ j : Photon, (Point.unit : Point 4) ≠ .photon j := by simp
  obtain ⟨hq, hvalid, hfull⟩ := isMatching_close_open_line h e f hE hopen
  have hu := integrable_insertUnit hc hg e hd ht hvalid hfull
  have hm : Measurable F := (measurable_gramInv c t (lineVector c e) (lineVector c f)).mul
    (measurable_matchingWeight c d t E)
  refine integrable_lengthsMerged h e hm ((hu.const_mul 2).congr (Eventually.of_forall fun s => ?_))
  have hA : gram W t s = gram c t (lengthsMerged h e s) := gram_insertPoint c hx e t s
  have hr (a : Fin (lineCount c)) : lineVector W (i a) = lineVector c a := by
    unfold lineVector
    rw [photonsOver_oldLineIndex c hx e a]
  have hz : lineVector W z = lineVector c e := by
    unfold lineVector
    rw [photonsOver_newLineIndex c hx e]
  have hqweight : edgePairing W t s q =
      gramInv c t (lengthsMerged h e s) (lineVector c e) (lineVector c f) / 2 := by
    change gramInv W t s (lineVector W z) (lineVector W (i f)) / 2 = _
    rw [hz, hr f, gramInv, gramInv, hA]
  change 2 * matchingWeight W d t (insert q U) s = F (lengthsMerged h e s)
  have hprod : (∏ u ∈ U, edgePairing W t s u) =
      ∏ u ∈ E, edgePairing c t (lengthsMerged h e s) u := by
    rw [show U = E.map i.sym2Map from rfl, Finset.prod_map]
    exact Finset.prod_congr rfl fun u _ => edgePairing_map i hA hr u
  change q ∉ U at hq
  rw [matchingWeight, Finset.prod_insert hq, hqweight, hprod, hA]
  unfold F matchingWeight
  ring

/-- The integrand of a word without mass is integrable if this holds for the weights of its
matchings. -/
private theorem integrable_masslessIntegrand (v : PhotonWord) (d : ℝ) (t : Times)
    (F : List (Factor ℝ)) (X : Finset (Fin (lineCount v)))
    (h : ∀ E : Finset (Sym2 (Fin (lineCount v))), IsMatching E → (∀ a, a ∉ matchedLines E ↔ a ∈ X) →
      Integrable (matchingWeight v d t E) (lengthsMeasure (lineCount v))) :
    Integrable (masslessIntegrand v d F X t) (lengthsMeasure (lineCount v)) := by
  let S := Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a ∈ X)
  let T (E : Finset (Sym2 (Fin (lineCount v)))) :=
    traceIn d (F ++ matchedWordFactors v E pairIndex (fun _ => 0) (.idx 0) (.idx 1))
  have hi : Integrable (fun s => ∑ E ∈ S, matchingWeight v d t E s * T E)
      (lengthsMeasure (lineCount v)) := by
    refine integrable_finsetSum S fun E hE => ?_
    obtain ⟨hv, hx⟩ := (Finset.mem_filter.mp hE).2
    exact (h E hv hx).mul_const (T E)
  refine (hi.const_mul ((-1 : ℝ)^lineCount v)).congr (Eventually.of_forall fun s => ?_)
  change (-1 : ℝ)^lineCount v * (∑ E ∈ S, matchingWeight v d t E s * T E) =
      masslessIntegrand v d F X t s
  rw [masslessIntegrand_eq_sum_matchings]
  simp only [S, T, matchingWeight, edgePairing, Finset.mul_sum, mul_assoc]

/-- The matchings in which only the line `f` is open. -/
private abbrev openMatchings (c : PhotonWord) (f : Fin (lineCount c)) :
    Finset (Finset (Sym2 (Fin (lineCount c)))) :=
  Finset.univ.filter (fun E => IsMatching E ∧ ∀ a, a ∉ matchedLines E ↔ a = f)

/-- The trace for one matching in the vector part of the line `f`. -/
private def vectorPartTrace (c : PhotonWord) (d : ℝ) (f : Fin (lineCount c))
    (E : Finset (Sym2 (Fin (lineCount c)))) : ℝ :=
  let W := insertPoint .external c f
  let i := outerLine (f.val + 1)
    ((lineCount_insertPoint_line c .external f).trans (Nat.add_comm _ _))
  traceIn d ([externalFactor] ++ matchedWordFactors W (E.map i.sym2Map) pairIndex (fun _ => 0)
      (.idx 0) (.idx 1)) /
    (-(4 * d))

/-- The vector part as a sum over these matchings. -/
private theorem vectorPart_eq_sum_openMatchings (c : PhotonWord) (d : ℝ) (t : Times)
    (f : Fin (lineCount c)) (s : Fin (lineCount c) → ℝ) :
    vectorPart c d f t s = (-1 : ℝ)^lineCount c *
      ∑ E ∈ openMatchings c f, matchingWeight c d t E s * vectorPartTrace c d f E := by
  rw [vectorPart_eq_sum_matchings]
  simp only [vectorPartTrace, matchingWeight, edgePairing, Finset.mul_sum, mul_assoc]

/-- The vector part of a line is integrable. -/
private theorem integrable_vectorPart {c : PhotonWord} (hc : IsHardWord c) (hg : lineCount c ≤ 5)
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) (f : Fin (lineCount c)) :
    Integrable (vectorPart c d f t) (lengthsMeasure (lineCount c)) := by
  have hi : Integrable (fun s => ∑ E ∈ openMatchings c f,
      matchingWeight c d t E s * vectorPartTrace c d f E) (lengthsMeasure (lineCount c)) := by
    refine integrable_finsetSum _ fun E hE => ?_
    obtain ⟨hv, hx⟩ := (Finset.mem_filter.mp hE).2
    exact (integrable_oneOpenLine hc hg hd ht f hv hx).mul_const (vectorPartTrace c d f E)
  exact (hi.const_mul ((-1 : ℝ)^lineCount c)).congr
    (Eventually.of_forall fun s => (vectorPart_eq_sum_openMatchings c d t f s).symm)

/-- The vector part of `f` times the pairing of `e` with `f` and the length of `e` is integrable. -/
private theorem integrable_length_mul_vectorPart {c : PhotonWord} (hc : IsHardWord c)
    (hg : lineCount c ≤ 5) {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon)
    (e f : Fin (lineCount c)) :
    Integrable (fun s => s e * (gramInv c t s (lineVector c e) (lineVector c f) *
        vectorPart c d f t s))
      (lengthsMeasure (lineCount c)) := by
  have hi : Integrable (fun s => ∑ E ∈ openMatchings c f,
      (s e * (gramInv c t s (lineVector c e) (lineVector c f) * matchingWeight c d t E s)) *
      vectorPartTrace c d f E)
      (lengthsMeasure (lineCount c)) := by
    refine integrable_finsetSum _ fun E hE => ?_
    obtain ⟨hv, hx⟩ := (Finset.mem_filter.mp hE).2
    exact (integrable_length_mul_matchingWeight hc hg e f hd ht hv hx).mul_const
        (vectorPartTrace c d f E)
  refine (hi.const_mul ((-1 : ℝ)^lineCount c)).congr (Eventually.of_forall fun s => ?_)
  change (-1 : ℝ)^lineCount c * (∑ E ∈ openMatchings c f,
    (s e * (gramInv c t s (lineVector c e) (lineVector c f) * matchingWeight c d t E s)) *
    vectorPartTrace c d f E) =
    s e * (gramInv c t s (lineVector c e) (lineVector c f) * vectorPart c d f t s)
  simp only [vectorPart_eq_sum_openMatchings, Finset.mul_sum]
  exact Finset.sum_congr rfl fun E _ => by ring

/-- The integrand of the number `a` is integrable. -/
private theorem integrable_vectorCoeff {c : PhotonWord} (hc : IsHardWord c) (hg : lineCount c ≤ 5)
    {d : ℝ} (hd : d ∈ dimBand) {t : Times} (ht : t ∈ orth Photon) (e : Fin (lineCount c)) :
    Integrable (vectorCoeff c d e t) (lengthsMeasure (lineCount c)) := by
  have hi := integrable_finsetSum Finset.univ fun f _ =>
    integrable_length_mul_vectorPart hc hg hd ht e f
  exact ((integrable_vectorPart hc hg hd ht e).sub hi).congr
    (Eventually.of_forall fun s => by simp only [vectorCoeff, Finset.mul_sum, Pi.sub_apply])

/-- **The four integrands of a hard word are integrable**: those of the numbers `a` and `b`, and
those of the word with the external vertex or with a unit point in the line `e`. -/
theorem integrableOn_coeffs (c : PhotonWord) (hc : IsHardWord c) (hg : lineCount c ≤ 5) (d : ℝ)
    (hd : d ∈ dimBand) (t : Times) (ht : t ∈ orth Photon) (e : ℕ) (he : e < lineCount c) :
    IntegrableOn (vectorCoeff c d ⟨e, he⟩ t) (orth (Fin (lineCount c))) ∧
        IntegrableOn (scalarCoeff c d ⟨e, he⟩ t) (orth (Fin (lineCount c))) ∧
      IntegrableOn (vertexCoeff c d e t) (orth (Fin (lineCount (insertPoint .external c e)))) ∧
          IntegrableOn (unitCoeff c d e t) (orth (Fin (lineCount (insertPoint .unit c e)))) := by
  let f : Fin (lineCount c) := ⟨e, he⟩
  refine ⟨integrable_vectorCoeff hc hg hd ht f, ?_, ?_, ?_⟩
  · exact (integrable_masslessIntegrand c d t [] {f} (fun _ hE hX =>
      integrable_oneOpenLine hc hg hd ht f hE (by simpa using hX))).div_const 4
  · exact (integrable_masslessIntegrand (insertPoint .external c f) d t [externalFactor] ∅
        (fun _ hE hX =>
      integrable_insertPoint hc hg (by simp) f hd ht hE
        (Finset.eq_univ_of_forall fun a => by simpa using hX a))).div_const (-(4 * d))
  · exact (integrable_masslessIntegrand (insertPoint .unit c f) d t [] ∅ (fun _ hE hX =>
      integrable_insertUnit hc hg f hd ht hE
        (Finset.eq_univ_of_forall fun a => by simpa using hX a))).div_const 4

end

end QED.FourLoop.GroupV.Word

end
