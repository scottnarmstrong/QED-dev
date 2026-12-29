/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Degree
public import QED.FourLoop.ProperTime.ChartLogs
public import QED.FourLoop.ProperTime.CauchyBinet
public import QED.FourLoop.ProperTime.DeterminantBound
import Mathlib.Algebra.Order.Star.Real

/-!
# A uniform bound for the monomials of the cells

`Layout.abs_monomial_le`: the monomial of a cell is bounded by a constant times `exp (-∑ |z j| / 9)`
and any powers of the ratios up to its degree, uniformly in the chart, in the dimension and in the
ratios.

The logarithm of the monomial is written as an integral over the heights at which photons and gaps
are short. At each height the count of `Layout.leadingPairs_card` applies. Where the short gaps do
not match the short photons, two powers are left, which control the variables of the gaps.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

variable {L : Layout}

/-- A numbering of the hard ratios from the smallest group to the largest. -/
private def chartRank (C : Chart) (i : Photon) : ℤ := 4 * ((C.group i).card : ℤ) - i.val

private theorem chartRank_injective (C : Chart) : Function.Injective (chartRank C) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold chartRank at h
  omega

private theorem chartRank_subset (C : Chart) {i j : Photon} (hi : i ∈ C.hard) (hj : j ∈ C.hard)
    (h : chartRank C i ≤ chartRank C j) : C.group i ⊆ C.group j := by
  rcases C.nested i j (iff_of_true hi hj) with he | he
  · exact he
  · by_contra hn
    have hc := Finset.card_lt_card (lt_of_le_not_ge he hn)
    have hi' := i.isLt
    have hj' := j.isLt
    unfold chartRank at h
    omega

/-- The hard ratios with a larger group. -/
private def earlierHard (C : Chart) (i : Photon) : PhotonSet :=
  C.hard.filter fun j => chartRank C i < chartRank C j

/-- The height at which the photons of the group of `i` begin to be short. -/
private def hardBase (C : Chart) (r : Times) (i : Photon) : ℝ :=
  ∑ j ∈ earlierHard C i, logRatio r j

/-- The heights that belong to the hard ratio `i`. -/
private def hardInterval (C : Chart) (r : Times) (i : Photon) : Set ℝ :=
  Ioo (hardBase C r i) (hardBase C r i + logRatio r i)

private theorem hardBase_nonneg (C : Chart) {r : Times} (hr : r ∈ positiveCube) (i : Photon) :
    0 ≤ hardBase C r i :=
  Finset.sum_nonneg fun j _ => logRatio_nonneg hr j

private theorem hardInterval_left_mem {C : Chart} {r : Times} (hr : r ∈ positiveCube)
    {i : Photon} {x : ℝ} (hx : x ∈ hardInterval C r i) : x ∈ Ioi (0 : ℝ) :=
  lt_of_le_of_lt (hardBase_nonneg C hr i) hx.1

private theorem earlierHard_insert_sum (C : Chart) (r : Times) (i : Photon) :
    (∑ j ∈ insert i (earlierHard C i), logRatio r j) = hardBase C r i + logRatio r i := by
  rw [Finset.sum_insert (by simp [earlierHard])]
  exact add_comm _ _

/-- The hard group for an interval is the hard cut throughout its interior. -/
private theorem hardAt_eq_grp (C : Chart) {r : Times} (hr : r ∈ positiveCube) {i : Photon}
    (hi : i ∈ C.hard) {x : ℝ} (hx : x ∈ hardInterval C r i) :
    Layout.photonsAbove (C.times r) x = C.group i := by
  ext k
  simp only [Layout.photonsAbove, Finset.mem_filter, Finset.mem_univ, true_and,
    (chart_axis_logs C hr k).1]
  constructor
  · intro hh
    by_contra hn
    have hsub : hardGroups C k ⊆ earlierHard C i := by
      intro j hj
      obtain ⟨hj, hkj⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      by_contra! hji
      exact hn (chartRank_subset C hj hi hji hkj)
    have hle : axisHardLog C r k ≤ hardBase C r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => logRatio_nonneg hr j
    exact (not_lt_of_ge hle) (hx.1.trans hh)
  · intro hk
    have hsub : insert i (earlierHard C i) ⊆ hardGroups C k := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_filter.mpr ⟨hi, hk⟩
      · obtain ⟨hj, hjr⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj, chartRank_subset C hi hj hjr.le hk⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => logRatio_nonneg hr j
    rw [earlierHard_insert_sum] at hle
    exact hx.2.trans_le hle

/-- Consecutive hard intervals are disjoint even when some ratios equal one. -/
private theorem hardInterval_disjoint (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    {i j : Photon} (hi : i ∈ C.hard) (hj : j ∈ C.hard) (hne : i ≠ j) :
    Disjoint (hardInterval C r i) (hardInterval C r j) := by
  have hbefore {i j : Photon} (hi : i ∈ C.hard) (hij : chartRank C j < chartRank C i) :
      hardBase C r i + logRatio r i ≤ hardBase C r j := by
    have hsub : insert i (earlierHard C i) ⊆ earlierHard C j := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_filter.mpr ⟨hi, hij⟩
      · obtain ⟨hk, hki⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hk, hij.trans hki⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => logRatio_nonneg hr k
    rwa [earlierHard_insert_sum] at hle
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne (fun he => hne (chartRank_injective C he)) with h | h
  · exact (not_lt_of_ge ((hy.2.trans_le (hbefore hj h)).le)) hx.1
  · exact (not_lt_of_ge ((hx.2.trans_le (hbefore hi h)).le)) hy.1

/-- The indices whose weight is above `x`. -/
private def layerSet {α : Type*} [Fintype α] (w : α → ℝ) (x : ℝ) : Finset α :=
  Finset.univ.filter fun i => x < w i

private theorem layerSet_measurable {α : Type*} [Fintype α] (w : α → ℝ) (s : Finset α) :
    MeasurableSet {x | layerSet w x = s} := by
  have he : {x | layerSet w x = s} = ⋂ i, if i ∈ s then Iio (w i) else Ici (w i) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, layerSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ s <;> simp [hi, not_lt]
  rw [he]
  exact MeasurableSet.iInter fun i => by
    split
    · exact measurableSet_Iio
    · exact measurableSet_Ici

private theorem integrable_bounded_indicator {s : Set ℝ} (hs : MeasurableSet s) {a b : ℝ}
    (hsub : s ⊆ Ioo a b) (c : ℝ) :
    Integrable (s.indicator fun _ => c) := by
  rw [integrable_indicator_iff hs]
  exact (integrableOn_const (s := Ioo a b) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (C := c)).mono_set hsub

private theorem integral_Ioo_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ) :
    (∫ x in Ioi (0 : ℝ), (Ioo a b).indicator (fun _ => c) x) = (b - a) * c := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]

/-- A finite cut function vanishing at the empty cut is integrable on positive heights. -/
private theorem layer_integrable {α β : Type*} [Fintype α] [Fintype β] (w₁ : α → ℝ)
    (w₂ : β → ℝ) (g : Finset α → Finset β → ℝ) (hg : g ∅ ∅ = 0) :
    IntegrableOn (fun x => g (layerSet w₁ x) (layerSet w₂ x)) (Ioi (0 : ℝ)) := by
  let B := (∑ i, max 0 (w₁ i)) + ∑ j, max 0 (w₂ j) + 1
  have h₁ (i : α) : w₁ i < B := by
    have h := Finset.single_le_sum (f := fun i => max 0 (w₁ i))
      (fun i _ => le_max_left _ _) (Finset.mem_univ i)
    have hz : 0 ≤ ∑ j, max 0 (w₂ j) := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hw := le_max_right (0 : ℝ) (w₁ i)
    unfold B
    linarith
  have h₂ (j : β) : w₂ j < B := by
    have h := Finset.single_le_sum (f := fun i => max 0 (w₂ i))
      (fun i _ => le_max_left _ _) (Finset.mem_univ j)
    have hz : 0 ≤ ∑ i, max 0 (w₁ i) := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hw := le_max_right (0 : ℝ) (w₂ j)
    unfold B
    linarith
  let s (p : Finset α × Finset β) : Set ℝ :=
    (Ioo 0 B ∩ {x | layerSet w₁ x = p.1}) ∩ {x | layerSet w₂ x = p.2}
  let f (p : Finset α × Finset β) := (s p).indicator (fun _ => g p.1 p.2)
  have hf (p : Finset α × Finset β) : Integrable (f p) :=
    integrable_bounded_indicator
      ((measurableSet_Ioo.inter (layerSet_measurable w₁ p.1)).inter
        (layerSet_measurable w₂ p.2)) (fun _ hx => hx.1.1) _
  have hsum : Integrable (fun x => ∑ p, f p x) :=
    integrable_finsetSum _ fun p _ => hf p
  refine hsum.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change (∑ p, f p x) = _
  by_cases hb : x < B
  · rw [Finset.sum_eq_single (layerSet w₁ x, layerSet w₂ x)]
    · simp [f, s, Set.indicator_of_mem, (show 0 < x from hx), hb]
    · intro p _ hp
      apply Set.indicator_of_notMem
      intro hh
      exact hp (Prod.ext hh.1.2.symm hh.2.symm)
    · simp
  · have ha : layerSet w₁ x = ∅ := by
      ext i
      simp [layerSet, not_lt.mpr ((h₁ i).le.trans (le_of_not_gt hb))]
    have hc : layerSet w₂ x = ∅ := by
      ext j
      simp [layerSet, not_lt.mpr ((h₂ j).le.trans (le_of_not_gt hb))]
    rw [ha, hc, hg]
    apply Finset.sum_eq_zero
    intro p _
    exact Set.indicator_of_notMem (fun hh => hb hh.1.1.2) _

private theorem cut_integrable (t : Times) (u : L.GapVars) (g : PhotonSet →
    Finset (Fin L.gapCount) → ℝ)
    (hg : g ∅ ∅ = 0) :
    IntegrableOn (fun x => g (Layout.photonsAbove t x) (L.gapsAbove t u x)) (Ioi (0 : ℝ)) :=
  layer_integrable (Layout.photonHeight t) (fun j => -Real.log (L.relTime t u j) / 2) g hg

private theorem cost_integrable (t : Times) (u : L.GapVars) :
    IntegrableOn (L.cost t u) (Ioi (0 : ℝ)) := by
  refine cut_integrable t u (fun h f => (h.card : ℝ) - (L.fastDim h f : ℝ)) ?_
  have hd : L.fastDim ∅ (∅ : Finset (Fin L.gapCount)) = 0 :=
    Nat.eq_zero_of_le_zero (fastDim_le_card ∅ ∅)
  simp [hd]

private theorem offScale_integrable (t : Times) (u : L.GapVars) :
    IntegrableOn (L.mismatch t u) (Ioi (0 : ℝ)) := by
  refine cut_integrable t u (fun h f => if f = L.coveredGaps h then 0 else 1) ?_
  simp [Layout.coveredGaps]

/-- The hard exponent of a cell at the height `x`. -/
private def hardCut (a : L.Cell) (t : Times) (u : L.GapVars) (x : ℝ) : ℝ :=
  (hardExponent a (Layout.photonsAbove t x) (L.gapsAbove t u x) : ℝ)

private theorem hardCut_integrable (a : L.Cell) (t : Times) (u : L.GapVars) :
    IntegrableOn (hardCut a t u) (Ioi (0 : ℝ)) := by
  refine cut_integrable t u (fun h f => (hardExponent a h f : ℝ)) ?_
  have hd : L.fastDim ∅ (∅ : Finset (Fin L.gapCount)) = 0 :=
    Nat.eq_zero_of_le_zero (fastDim_le_card ∅ ∅)
  have he : quickCount (L := L) ∅ ∅ (L.parts a).flatten = 0 :=
    listSum_mark_false _ _ fun x => by cases x <;> simp [Layout.IsFast]
  simp [hardExponent, hd, he]

private theorem hardCut_ge_offScale (a : L.Cell) (t : Times)
    (u : L.GapVars) (x : ℝ) : 2 * L.mismatch t u x ≤ hardCut a t u x := by
  have hh := hardExponent_lower a (Layout.photonsAbove t x) (L.gapsAbove t u x)
  by_cases hm : L.gapsAbove t u x = L.coveredGaps (Layout.photonsAbove t x)
  · simp only [hm, ite_true, mul_zero] at hh
    have hh' : 0 ≤
        (hardExponent a (Layout.photonsAbove t x) (L.coveredGaps (Layout.photonsAbove t x)) : ℝ) :=
            by
      exact_mod_cast hh
    simpa [Layout.mismatch, hm, hardCut] using hh'
  · simp only [hm, ite_false, mul_one] at hh
    have hh' : (2 : ℝ) ≤ (hardExponent a (Layout.photonsAbove t x) (L.gapsAbove t u x) : ℝ) := by
      exact_mod_cast hh
    simpa [Layout.mismatch, hm, hardCut] using hh'

/-- The number of derivatives in the ratio `i`, on the interval of heights that belongs to it. -/
private def hardOrderWeight (C : Chart) (r : Times) (l : List Photon) (i : Photon) : ℝ → ℝ :=
  (hardInterval C r i).indicator fun _ => (l.count i : ℝ)

private theorem hardOrderWeight_integrable (C : Chart) (r : Times) (l : List Photon) (i : Photon) :
    Integrable (hardOrderWeight C r l i) :=
  integrable_bounded_indicator measurableSet_Ioo Subset.rfl _

private theorem hardOrderWeight_integral (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    (l : List Photon) (i : Photon) :
    (∫ x in Ioi (0 : ℝ), hardOrderWeight C r l i x) = logRatio r i * l.count i := by
  unfold hardOrderWeight hardInterval
  rw [integral_Ioo_indicator (hardBase_nonneg C hr i)
    (le_add_of_nonneg_right (logRatio_nonneg hr i)), add_sub_cancel_left]

/-- The hard cut pays for the allowed hard derivatives and reserves one mismatch power. -/
private theorem hard_integral_budget (a : L.Cell) (C : Chart)
    {r : Times} (hr : r ∈ positiveCube) (u : L.GapVars) (l : List Photon) (hl : C.IsAllowed l)
    (hd : ∀ i, (l.count i : ℤ) ≤ L.degree a C i) :
    (∑ i ∈ C.hard, logRatio r i * (l.count i : ℝ)) +
      (∫ x in Ioi (0 : ℝ), L.mismatch (C.times r) u x) ≤
        ∫ x in Ioi (0 : ℝ), hardCut a (C.times r) u x := by
  let f := fun x => ∑ i ∈ C.hard, hardOrderWeight C r l i x
  have hf : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun i _ => (hardOrderWeight_integrable C r l i).integrableOn
  have hfi : (∫ x in Ioi (0 : ℝ), f x) = ∑ i ∈ C.hard, logRatio r i * (l.count i : ℝ) := by
    dsimp only [f]
    rw [integral_finsetSum _ fun i _ => (hardOrderWeight_integrable C r l i).integrableOn]
    exact Finset.sum_congr rfl fun i _ => hardOrderWeight_integral C hr l i
  rw [← hfi, ← integral_add hf (offScale_integrable _ _)]
  refine setIntegral_mono_on (hf.add (offScale_integrable _ _)) (hardCut_integrable _ _ _)
    measurableSet_Ioi fun x _ => ?_
  have hlow := hardCut_ge_offScale a (C.times r) u x
  change f x + L.mismatch (C.times r) u x ≤ hardCut a (C.times r) u x
  by_cases he : ∃ i ∈ C.hard, x ∈ hardInterval C r i
  · obtain ⟨i, hi, hx⟩ := he
    have hfi' : f x = l.count i := by
      unfold f
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact Set.indicator_of_mem hx _
      · intro j hj hji
        exact Set.indicator_of_notMem (fun hy =>
          Set.disjoint_left.mp (hardInterval_disjoint C hr hj hi hji) hy hx) _
    rw [hfi']
    by_cases hm : L.gapsAbove (C.times r) u x = L.coveredGaps (Layout.photonsAbove (C.times r) x)
    · rw [show L.mismatch (C.times r) u x = 0 by simp [Layout.mismatch, hm], add_zero,
        hardCut, hm, hardAt_eq_grp C hr hi hx, ← degree_hard a C i hi]
      exact_mod_cast hd i
    · have hl' : l.count i ≤ 1 := by simpa [Chart.maxOrder, hi] using hl i
      have hn : (l.count i : ℝ) ≤ 1 := by exact_mod_cast hl'
      simp only [Layout.mismatch, hm, ite_false, mul_one] at hlow ⊢
      linarith
  · have hzero : f x = 0 := Finset.sum_eq_zero fun i hi =>
      Set.indicator_of_notMem (fun hx => he ⟨i, hi, hx⟩) _
    have hnonneg : 0 ≤ L.mismatch (C.times r) u x := by
      unfold Layout.mismatch
      split <;> norm_num
    rw [hzero]
    linarith

/-- The list of the four photons. -/
private def axisSlots (L : Layout) : List L.Slot := List.ofFn (fun j : Photon => Sum.inl j)

/-- The slots in the numerator of the monomial of a cell. -/
private def numeratorSlots (a : L.Cell) : List L.Slot :=
  List.ofFn (fun j : Fin L.gapCount => Sum.inr j) ++ (L.parts a).flatten

/-- The size of a slot on the logarithmic scale, `0` for large parameters. -/
private def slotHeight (t : Times) (u : L.GapVars) : L.Slot → ℝ
  | .inl i => Layout.photonHeight t i
  | .inr j => max 0 (-Real.log (L.relTime t u j) / 2)

/-- The logarithm of a gap that is longer than its natural size, else `0`. -/
private def largeLog (t : Times) (u : L.GapVars) (j : Fin L.gapCount) : ℝ :=
  max 0 (Real.log (L.relTime t u j) / 2)

/-- `largeLog` for a gap and `0` for a photon. -/
private def slotRise (t : Times) (u : L.GapVars) : L.Slot → ℝ
  | .inl _ => 0
  | .inr j => largeLog t u j

private theorem slotHeight_nonneg (t : Times) (u : L.GapVars) (x : L.Slot) :
    0 ≤ slotHeight t u x := by
  cases x <;> exact le_max_left _ _

private theorem listSum_natCast {α R : Type*} [AddMonoidWithOne R]
    (g : α → ℕ) (v : List α) :
    ((listSum g v : ℕ) : R) = listSum (fun x => (g x : R)) v := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change ((g x + listSum g v : ℕ) : R) = (g x : R) + listSum (fun x => (g x : R)) v
    rw [Nat.cast_add, ih]

/-- The number of slots of a list that are shorter than the height `b`. -/
private def layerWeight {α : Type*} (w : α → ℝ) (v : List α) (b : ℝ) : ℝ :=
  listSum (fun x => if b < w x then (1 : ℝ) else 0) v

private theorem single_layer_indicator (y : ℝ) :
    EqOn (fun b => (Ioo 0 y).indicator (fun _ => (1 : ℝ)) b)
      (fun b => if b < y then 1 else 0) (Ioi (0 : ℝ)) := by
  intro b hb
  change (Ioo 0 y).indicator (fun _ => (1 : ℝ)) b = (if b < y then 1 else 0)
  by_cases hy : b < y
  · rw [Set.indicator_of_mem (show b ∈ Ioo 0 y from ⟨hb, hy⟩)]
    simp [hy]
  · rw [Set.indicator_of_notMem (show b ∉ Ioo 0 y from fun h => hy h.2)]
    simp [hy]

private theorem single_layer_integrable (y : ℝ) :
    IntegrableOn (fun b => if b < y then (1 : ℝ) else 0) (Ioi (0 : ℝ)) :=
  (integrable_bounded_indicator measurableSet_Ioo Subset.rfl (1 : ℝ)).integrableOn.congr_fun
    (single_layer_indicator y) measurableSet_Ioi

private theorem layerWeight_integrable {α : Type*} (w : α → ℝ) (v : List α) :
    IntegrableOn (layerWeight w v) (Ioi (0 : ℝ)) := by
  induction v with
  | nil => exact integrableOn_zero
  | cons x v ih => exact (single_layer_integrable (w x)).add ih

/-- Integration of a count of crossed levels is the sum of the slot heights. -/
private theorem layerWeight_integral {α : Type*} (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (v : List α) :
    (∫ b in Ioi (0 : ℝ), layerWeight w v b) = listSum w v := by
  induction v with
  | nil => simp [layerWeight, listSum]
  | cons x v ih =>
    change (∫ b in Ioi (0 : ℝ), (if b < w x then (1 : ℝ) else 0) +
      layerWeight w v b) = w x + listSum w v
    rw [integral_add (single_layer_integrable (w x)) (layerWeight_integrable w v), ih,
      ← setIntegral_congr_fun measurableSet_Ioi (single_layer_indicator (w x)),
      integral_Ioo_indicator le_rfl (hw x) 1, sub_zero, mul_one]

private theorem layer_slot_eq (t : Times) (u : L.GapVars) {b : ℝ} (hb : 0 < b) (x : L.Slot) :
    (if b < slotHeight t u x then (1 : ℝ) else 0) =
      (countBit (L.IsFast (Layout.photonsAbove t b) (L.gapsAbove t u b)) x : ℝ) := by
  cases x with
  | inl i =>
    by_cases hi : b < Layout.photonHeight t i <;> simp [slotHeight, countBit, Layout.IsFast,
        Layout.photonsAbove, hi]
  | inr j =>
    have he : b < slotHeight t u (Sum.inr j) ↔ b < -Real.log (L.relTime t u j) / 2 := by
      simp [slotHeight, lt_max_iff, not_lt.mpr hb.le]
    by_cases hj : b < -Real.log (L.relTime t u j) / 2 <;> simp [he, countBit, Layout.IsFast,
        Layout.gapsAbove, hj]

private theorem hardCut_eq_layerWeight (a : L.Cell) (t : Times) (u : L.GapVars) {b : ℝ}
    (hb : 0 < b) :
    hardCut a t u b =
      2 * layerWeight (slotHeight t u) (numeratorSlots a) b -
      2 * ((L.parts a).length + 1) * layerWeight (slotHeight t u) (axisSlots L) b +
      (4 + 2 * (L.parts a).length) * L.cost t u b := by
  let h := Layout.photonsAbove t b
  let f := L.gapsAbove t u b
  have he (v : List L.Slot) : layerWeight (slotHeight t u) v b =
      (listSum (countBit (L.IsFast h f)) v : ℕ) := by
    rw [listSum_natCast]
    exact congrArg (fun g => listSum g v) (funext (layer_slot_eq t u hb))
  have ha : listSum (countBit (L.IsFast h f)) (axisSlots L) = h.card := by
    rw [axisSlots, listSum_ofFn]
    exact sum_countBit_mem h
  have hn : listSum (countBit (L.IsFast h f)) (numeratorSlots a) =
      f.card + quickCount h f (L.parts a).flatten := by
    rw [numeratorSlots, listSum_append, listSum_ofFn]
    exact congrArg (· + quickCount h f (L.parts a).flatten) (sum_countBit_mem f)
  rw [he, he, ha, hn]
  change (hardExponent a h f : ℝ) = _ + _ * ((h.card : ℝ) - (L.fastDim h f : ℝ))
  unfold hardExponent
  push_cast
  ring

/-- The determinant cost and the raw slot heights combine into the hard exponent. -/
private theorem hardCut_integral_eq (a : L.Cell) (t : Times) (u : L.GapVars) :
    (∫ b in Ioi (0 : ℝ), hardCut a t u b) =
      2 * listSum (slotHeight t u) (numeratorSlots a) -
      2 * ((L.parts a).length + 1) * listSum (slotHeight t u) (axisSlots L) +
      (4 + 2 * (L.parts a).length) * (∫ b in Ioi (0 : ℝ), L.cost t u b) := by
  have hn := (layerWeight_integrable (slotHeight t u) (numeratorSlots a)).const_mul 2
  have ha := (layerWeight_integrable (slotHeight t u) (axisSlots L)).const_mul
    (2 * ((L.parts a).length + 1) : ℝ)
  have hc := (cost_integrable t u).const_mul (4 + 2 * (L.parts a).length : ℝ)
  have h_add := integral_add (hn.sub ha) hc
  simp only [Pi.sub_apply] at h_add
  rw [setIntegral_congr_fun measurableSet_Ioi (fun b hb => hardCut_eq_layerWeight a t u hb),
    h_add, integral_sub hn ha]
  simp_rw [integral_const_mul, layerWeight_integral (slotHeight t u) (slotHeight_nonneg t u)]

/-- The logarithm of a slot that comes from the ratios that are not hard. -/
private def slotSoftLog (C : Chart) (r : Times) (x : L.Slot) : ℝ :=
  ∑ i ∈ C.hardᶜ, logRatio r i * (softWeight (C.group i) x : ℝ)

private theorem slotSoftLog_axis (C : Chart) (r : Times) (j : Photon) :
    slotSoftLog C r (Sum.inl j : L.Slot) = 2 * axisSoftLog C r j := by
  unfold slotSoftLog axisSoftLog softGroups
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : j ∈ C.group i <;> simp [softWeight, hi, mul_comm]

private theorem slotSoftLog_gap (C : Chart) (r : Times) (j : Fin L.gapCount) :
    slotSoftLog C r (Sum.inr j : L.Slot) = ∑ i ∈ gapSoftGroups L C j, logRatio r i := by
  rw [slotSoftLog, gapSoftGroups, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hj : L.active j ⊆ C.group i <;> simp [softWeight, internal, countBit, hj]

/-- Each slot log splits into its soft chart powers and its positive and negative heights. -/
private theorem log_wgt_split (C : Chart) {r : Times} (hr : r ∈ positiveCube) {u : L.GapVars}
    (hu : ∀ j, 0 < u j) (x : L.Slot) :
    Real.log (L.slotWeight (C.times r) u x) =
      slotSoftLog C r x + 2 * slotRise (C.times r) u x - 2 * slotHeight (C.times r) u x := by
  cases x with
  | inl i =>
    have hl := log_times C hr i
    change Real.log (C.times r i) = slotSoftLog C r (Sum.inl i : L.Slot) + 2 * 0 -
      2 * Layout.photonHeight (C.times r) i
    rw [slotSoftLog_axis, (chart_axis_logs C hr i).1]
    linarith
  | inr j =>
    have hmax : 0 < max 1 (L.gapLength (C.times r) j) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have he : Real.log (L.relTime (C.times r) u j) =
        Real.log (u j) - Real.log (max 1 (L.gapLength (C.times r) j)) :=
      Real.log_div (hu j).ne' hmax.ne'
    change Real.log (u j) = slotSoftLog C r (Sum.inr j : L.Slot) +
      2 * largeLog (C.times r) u j - 2 * max 0 (-Real.log (L.relTime (C.times r) u j) / 2)
    rw [slotSoftLog_gap, ← chart_gap_log C hr j, largeLog]
    by_cases hs : 0 ≤ Real.log (L.relTime (C.times r) u j)
    · have hp : 0 ≤ Real.log (L.relTime (C.times r) u j) / 2 := by linarith
      have hn : -Real.log (L.relTime (C.times r) u j) / 2 ≤ 0 := by linarith
      rw [max_eq_right hp, max_eq_left hn]
      linarith
    · have hp : Real.log (L.relTime (C.times r) u j) / 2 ≤ 0 := by linarith
      have hn : 0 ≤ -Real.log (L.relTime (C.times r) u j) / 2 := by linarith
      rw [max_eq_left hp, max_eq_right hn]
      linarith

private theorem listSum_wgt_split (C : Chart) {r : Times} (hr : r ∈ positiveCube)
    {u : L.GapVars} (hu : ∀ j, 0 < u j) (v : List L.Slot) :
    listSum (fun x => Real.log (L.slotWeight (C.times r) u x)) v =
      listSum (slotSoftLog C r) v + 2 * listSum (slotRise (C.times r) u) v -
      2 * listSum (slotHeight (C.times r) u) v := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    simp only [listSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, log_wgt_split C hr hu x]
    ring

private theorem listSum_slotSoftLog (C : Chart) (r : Times) (v : List L.Slot) :
    listSum (slotSoftLog C r) v =
      ∑ i ∈ C.hardᶜ, logRatio r i * ((listSum (softWeight (C.group i)) v : ℕ) : ℝ) := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change slotSoftLog C r x + listSum (slotSoftLog C r) v =
      ∑ i ∈ C.hardᶜ, logRatio r i *
        ((softWeight (C.group i) x + listSum (softWeight (C.group i)) v : ℕ) : ℝ)
    rw [slotSoftLog, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

/-- The soft portion of the log monomial is exactly the soft degree contribution. -/
private theorem soft_log_balance (a : L.Cell) (C : Chart) (r : Times) :
    -4 * (∑ i ∈ C.hardᶜ, logRatio r i) +
      listSum (slotSoftLog C r) (numeratorSlots a) -
      ((L.parts a).length + 1) * listSum (slotSoftLog C r) (axisSlots L) =
    -(∑ i ∈ C.hardᶜ, logRatio r i * (L.degree a C i : ℝ)) := by
  have ha (s : PhotonSet) : listSum (softWeight s) (axisSlots L) = 2 * s.card := by
    rw [axisSlots, listSum_ofFn, sum_softWeight_axis]
  have hn (s : PhotonSet) : listSum (softWeight s) (numeratorSlots a) =
      (internal (L := L) s).card + listSum (softWeight s) (L.parts a).flatten := by
    rw [numeratorSlots, listSum_append, listSum_ofFn, sum_softWeight_gap]
  simp_rw [listSum_slotSoftLog, ha, hn]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [degree_soft a C i (Finset.mem_compl.mp hi), softExponent]
  push_cast
  ring

/-- The determinant divided by the product of the photon parameters. -/
private def normalizedDet (L : Layout) (t : Times) (u : L.GapVars) : ℝ :=
  (L.gram t u).det / ∏ i, t i

private theorem cost_integral_nonneg (t : Times) (u : L.GapVars) :
    0 ≤ ∫ b in Ioi (0 : ℝ), L.cost t u b := by
  refine setIntegral_nonneg measurableSet_Ioi fun b _ => sub_nonneg.mpr ?_
  exact_mod_cast fastDim_le_card (Layout.photonsAbove t b) (L.gapsAbove t u b)

/-- The lower bound makes the determinant positive and bounds its normalized logarithm. -/
private theorem det_and_log_lower {t : Times} {u : L.GapVars}
    (ht : ∀ i, 0 < t i) (hu : ∀ j, 0 < u j) :
    0 < (L.gram t u).det ∧
    2 * (∫ b in Ioi (0 : ℝ), L.cost t u b) ≤ Real.log (normalizedDet L t u) := by
  have hb := L.exp_cost_le_det (mem_orth_pos ht) (mem_orth_pos hu)
  have hT : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  have hp := Real.exp_pos (2 * ∫ b in Ioi (0 : ℝ), L.cost t u b)
  refine ⟨(mul_pos hT hp).trans_le hb, ?_⟩
  have he : Real.exp (2 * ∫ b in Ioi (0 : ℝ), L.cost t u b) ≤ normalizedDet L t u :=
    (le_div_iff₀ hT).mpr (by rwa [mul_comm])
  have h := Real.log_le_log hp he
  rwa [Real.log_exp] at h

private theorem slotWeight_pos {t : Times} {u : L.GapVars} (ht : ∀ i, 0 < t i)
    (hu : ∀ j, 0 < u j) (x : L.Slot) : 0 < L.slotWeight t u x := by
  cases x with
  | inl i => exact ht i
  | inr j => exact hu j

/-- The quadratic is nonnegative by testing the positive semidefinite matrix on its inverse image.
-/
private theorem exponent_nonneg {t : Times} {u : L.GapVars} (ht : ∀ i, 0 < t i)
    (hu : ∀ j, 0 < u j) (hU : 0 < (L.gram t u).det) : 0 ≤ L.exponent t u := by
  have hA : (L.gram t u).PosSemidef := by
    unfold Layout.gram
    refine Matrix.posSemidef_sum _ fun x _ => ?_
    have hx : (Matrix.vecMulVec (L.slotVec x) (L.slotVec x)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (L.slotVec x)
    exact hx.smul (slotWeight_pos ht hu x).le
  let y := (L.gram t u)⁻¹.mulVec (L.source u)
  have hmul := Matrix.mul_nonsing_inv (L.gram t u) (isUnit_iff_ne_zero.mpr hU.ne')
  have hy : (L.gram t u).mulVec y = L.source u := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have h := hA.dotProduct_mulVec_nonneg y
  rw [hy] at h
  simpa [Layout.exponent, Layout.invForm, y, dotProduct_comm] using h

private theorem list_prod_pos {α : Type*} (g : α → ℝ) (hg : ∀ x, 0 < g x) (v : List α) :
    0 < (v.map g).prod := by
  refine List.prod_pos fun _ h => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact hg x

private theorem log_list_prod {α : Type*} (g : α → ℝ) (hg : ∀ x, 0 < g x) (v : List α) :
    Real.log ((v.map g).prod) = listSum (fun x => Real.log (g x)) v := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change Real.log (g x * (v.map g).prod) = Real.log (g x) + listSum (fun x => Real.log (g x)) v
    rw [Real.log_mul (hg x).ne' (list_prod_pos g hg v).ne', ih]

private theorem listSum_sub_const {α : Type*} (g : α → ℝ) (v : List α) (y : ℝ) :
    listSum (fun x => g x - y) v = listSum g v - v.length * y := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change g x - y + listSum (fun x => g x - y) v = g x + listSum g v - (v.length + 1 : ℕ) * y
    rw [ih]
    push_cast
    ring

private theorem log_parts_product (a : L.Cell) {t : Times} {u : L.GapVars}
    (ht : ∀ i, 0 < t i) (hu : ∀ j, 0 < u j) (hU : 0 < (L.gram t u).det) :
    Real.log (((L.parts a).map (fun v =>
        (v.map (L.slotWeight t u)).prod / (L.gram t u).det)).prod) =
      listSum (fun x => Real.log (L.slotWeight t u x)) (L.parts a).flatten -
        (L.parts a).length * Real.log (L.gram t u).det := by
  have hp (v : List L.Slot) := list_prod_pos (L.slotWeight t u) (slotWeight_pos ht hu) v
  have h (v : List L.Slot) :
      Real.log ((v.map (L.slotWeight t u)).prod / (L.gram t u).det) =
        listSum (fun x => Real.log (L.slotWeight t u x)) v - Real.log (L.gram t u).det := by
    rw [Real.log_div (hp v).ne' hU.ne', log_list_prod _ (slotWeight_pos ht hu)]
  rw [log_list_prod _ (fun v => div_pos (hp v) hU)]
  simp_rw [h, listSum_sub_const, ← listSum_flatten]

private theorem log_soft_clear (C : Chart) {r : Times} (hr : r ∈ positiveCube) :
    Real.log (∏ i ∈ C.hardᶜ, r i ^ 4) = -4 * ∑ i ∈ C.hardᶜ, logRatio r i := by
  rw [Real.log_prod fun i _ => (pow_pos (ratio_pos hr i) 4).ne']
  simp_rw [Real.log_pow]
  rw [← Finset.mul_sum]
  simp [logRatio, Finset.sum_neg_distrib]

/-- The log monomial consists of the slot logs, normalization and the Gaussian factor. -/
private theorem monomial_log (a : L.Cell) (C : Chart) (d : ℝ) (z : L.GapVars)
    {r : Times} (hr : r ∈ positiveCube)
    (hU : 0 < (L.gram (C.times r) (L.gapTimes (C.times r) z)).det) :
    let t := C.times r
    let u := L.gapTimes t z
    0 < L.monomial a C d z r ∧
    Real.log (L.monomial a C d z r) =
      -4 * (∑ i ∈ C.hardᶜ, logRatio r i) +
      listSum (fun x => Real.log (L.slotWeight t u x)) (numeratorSlots a) -
      ((L.parts a).length + 1) * listSum (fun x => Real.log (L.slotWeight t u x)) (axisSlots L) -
      (d / 2 + (L.parts a).length) * Real.log (normalizedDet L t u) - L.exponent t u := by
  dsimp only
  let t := C.times r
  let u := L.gapTimes t z
  let U := (L.gram t u).det
  let T := ∏ i, t i
  let P := normalizedDet L t u
  let S := ∏ i ∈ C.hardᶜ, r i ^ 4
  let G := ∏ j, u j
  let ps := ((L.parts a).map fun v => (v.map (L.slotWeight t u)).prod / U).prod
  have ht : ∀ i, 0 < t i := times_pos C hr
  have hu : ∀ j, 0 < u j := gapTimes_pos ht z
  have hU : 0 < U := hU
  have hT : 0 < T := Finset.prod_pos fun i _ => ht i
  have hP : 0 < P := div_pos hU hT
  have hS : 0 < S := Finset.prod_pos fun i _ => pow_pos (ratio_pos hr i) _
  have hG : 0 < G := Finset.prod_pos fun j _ => hu j
  have hps : 0 < ps :=
    list_prod_pos _ (fun v => div_pos (list_prod_pos _ (slotWeight_pos ht hu) v) hU) _
  have hpow : 0 < P ^ (-d / 2) := Real.rpow_pos_of_pos hP _
  change 0 < S * G / T * P ^ (-d / 2) * Real.exp (-L.exponent t u) * ps ∧
    Real.log (S * G / T * P ^ (-d / 2) * Real.exp (-L.exponent t u) * ps) = _
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul (by positivity) hps.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) hpow.ne', Real.log_div (mul_pos hS hG).ne' hT.ne',
    Real.log_mul hS.ne' hG.ne', Real.log_rpow hP, Real.log_exp]
  have hS' : Real.log S = _ := log_soft_clear C hr
  have hG' : Real.log G = ∑ j, Real.log (u j) := Real.log_prod fun j _ => (hu j).ne'
  have hT' : Real.log T = ∑ i, Real.log (t i) := Real.log_prod fun i _ => (ht i).ne'
  have hps' : Real.log ps = _ := log_parts_product a ht hu hU
  have hU' : Real.log U = Real.log P + Real.log T := by
    have h := Real.log_div hU.ne' hT.ne'
    change Real.log P = Real.log U - Real.log T at h
    linarith
  rw [hS', hG', hps', hU', hT', numeratorSlots, axisSlots, listSum_append, listSum_ofFn,
      listSum_ofFn]
  change _ = -4 * (∑ i ∈ C.hardᶜ, logRatio r i) +
    ((∑ j, Real.log (u j)) + listSum (fun x => Real.log (L.slotWeight t u x)) (L.parts a).flatten) -
    ((L.parts a).length + 1) * (∑ i, Real.log (t i)) -
    (d / 2 + (L.parts a).length) * Real.log P - L.exponent t u
  ring

private theorem listSum_axisRise (t : Times) (u : L.GapVars) :
    listSum (slotRise t u) (axisSlots L) = 0 := by
  rw [axisSlots, listSum_ofFn]
  simp [slotRise]

/-- Combining the determinant bound with the chart decomposition leaves only the hard cut and
large-gap logs. -/
private theorem monomial_log_le (a : L.Cell) (C : Chart) {d : ℝ} (hd : 4 ≤ d)
    (z : L.GapVars) {r : Times} (hr : r ∈ positiveCube) :
    let t := C.times r
    let u := L.gapTimes t z
    0 < L.monomial a C d z r ∧
    Real.log (L.monomial a C d z r) ≤
      -(∑ i ∈ C.hardᶜ, logRatio r i * (L.degree a C i : ℝ)) -
      (∫ b in Ioi (0 : ℝ), hardCut a t u b) +
      2 * listSum (slotRise t u) (numeratorSlots a) - L.exponent t u := by
  dsimp only
  let t := C.times r
  let u := L.gapTimes t z
  let n : ℝ := (L.parts a).length
  let c := ∫ b in Ioi (0 : ℝ), L.cost t u b
  have ht : ∀ i, 0 < t i := times_pos C hr
  have hu : ∀ j, 0 < u j := gapTimes_pos ht z
  obtain ⟨hU, hdet⟩ := det_and_log_lower ht hu
  obtain ⟨hpos, hmon⟩ := monomial_log a C d z hr hU
  refine ⟨hpos, ?_⟩
  have hc : 0 ≤ c := cost_integral_nonneg t u
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hP : 0 ≤ Real.log (normalizedDet L t u) := le_trans (by positivity : 0 ≤ 2 * c) hdet
  have hbudget : (4 + 2 * n) * c ≤ (d / 2 + n) * Real.log (normalizedDet L t u) := by
    calc
      _ = (2 + n) * (2 * c) := by ring
      _ ≤ (2 + n) * Real.log (normalizedDet L t u) := mul_le_mul_of_nonneg_left hdet (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP
  have hsplit :
      Real.log (L.monomial a C d z r) =
        -(∑ i ∈ C.hardᶜ, logRatio r i * (L.degree a C i : ℝ)) -
        (∫ b in Ioi (0 : ℝ), hardCut a t u b) +
        2 * listSum (slotRise t u) (numeratorSlots a) - L.exponent t u +
        ((4 + 2 * n) * c - (d / 2 + n) * Real.log (normalizedDet L t u)) := by
    rw [hmon, listSum_wgt_split C hr hu, listSum_wgt_split C hr hu, listSum_axisRise,
      hardCut_integral_eq, ← soft_log_balance]
    change _ = -4 * (∑ i ∈ C.hardᶜ, logRatio r i) +
      listSum (slotSoftLog C r) (numeratorSlots a) -
      (n + 1) * listSum (slotSoftLog C r) (axisSlots L) -
      (2 * listSum (slotHeight t u) (numeratorSlots a) -
        2 * (n + 1) * listSum (slotHeight t u) (axisSlots L) + (4 + 2 * n) * c) +
      2 * listSum (slotRise t u) (numeratorSlots a) - L.exponent t u +
      ((4 + 2 * n) * c - (d / 2 + n) * Real.log (normalizedDet L t u))
    simp only [n, c]
    ring
  rw [hsplit]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hbudget)

/-- A constant that depends only on the number of slots of the cell. -/
private def fibreConstant (a : L.Cell) : ℝ := 3 * ((numeratorSlots a).length + 1)

private theorem fibreConstant_pos (a : L.Cell) : 0 < fibreConstant a := by
  unfold fibreConstant
  positivity

/-- `Layout.half_relTime_le_exponent` absorbs one large-gap logarithm into a fraction of the
Gaussian exponent. -/
private theorem largeLog_le {t : Times} {u : L.GapVars}
    (ht : ∀ i, 0 < t i) (hu : ∀ j, 0 < u j) (hQ : 0 ≤ L.exponent t u)
    {k : ℝ} (hk : 0 < k) (j : Fin L.gapCount) :
    largeLog t u j ≤ L.exponent t u / k + k := by
  have hmax : 0 < max 1 (L.gapLength t j) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hv : 0 < L.relTime t u j := div_pos (hu j) hmax
  have hQk : 0 ≤ L.exponent t u / k := div_nonneg hQ hk.le
  by_cases h : 1 ≤ L.relTime t u j
  · have hC : L.relTime t u j / 2 ≤ L.exponent t u :=
      L.half_relTime_le_exponent (mem_orth_pos ht) (mem_orth_pos hu) j h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hk)
    rw [Real.log_div hv.ne' hk.ne'] at hlog
    have hlogk := Real.log_le_sub_one_of_pos hk
    have hdiv : L.relTime t u j / k ≤ (2 * L.exponent t u) / k :=
      div_le_div_of_nonneg_right (by linarith) hk.le
    have hnon : 0 ≤ Real.log (L.relTime t u j) / 2 := div_nonneg (Real.log_nonneg h) (by norm_num)
    rw [largeLog, max_eq_right hnon]
    rw [mul_div_assoc] at hdiv
    linarith
  · have hnon : Real.log (L.relTime t u j) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hv.le (le_of_not_ge h)) (by norm_num)
    rw [largeLog, max_eq_left hnon]
    linarith

private theorem listSum_le_length_mul_real {α : Type*} (g : α → ℝ) (v : List α) (b : ℝ)
    (h : ∀ x, g x ≤ b) : listSum g v ≤ v.length * b := by
  induction v with
  | nil => simp [listSum]
  | cons x v ih =>
    change g x + listSum g v ≤ ((v.length + 1 : ℕ) : ℝ) * b
    push_cast
    rw [add_mul, one_mul]
    exact (add_le_add (h x) ih).trans_eq (add_comm _ _)

/-- A cell-dependent constant absorbs the positive logarithms uniformly in the chart and fibre. -/
private theorem largeLogs_budget (a : L.Cell) {t : Times} {u : L.GapVars}
    (ht : ∀ i, 0 < t i) (hu : ∀ j, 0 < u j) (hU : 0 < (L.gram t u).det) :
    2 * listSum (slotRise t u) (numeratorSlots a) +
      (∑ j, largeLog t u j) / 9 ≤ L.exponent t u + fibreConstant a ^ 2 := by
  let k := fibreConstant a
  let B := L.exponent t u / k + k
  have hk : 0 < k := fibreConstant_pos a
  have hQ := exponent_nonneg ht hu hU
  have hB : 0 ≤ B := add_nonneg (div_nonneg hQ hk.le) hk.le
  have hV (j : Fin L.gapCount) : largeLog t u j ≤ B := largeLog_le ht hu hQ hk j
  have hslot (x : L.Slot) : slotRise t u x ≤ B := by
    cases x with
    | inl i => exact hB
    | inr j => exact hV j
  have hsum : (∑ j, largeLog t u j) ≤ (L.gapCount : ℝ) * B := by
    calc
      _ ≤ ∑ _j : Fin L.gapCount, B := Finset.sum_le_sum fun j _ => hV j
      _ = _ := by simp
  have hlist := listSum_le_length_mul_real (slotRise t u) (numeratorSlots a) B hslot
  have hlen : (L.gapCount : ℝ) ≤ (numeratorSlots a).length := by
    exact_mod_cast (show L.gapCount ≤ (numeratorSlots a).length by simp [numeratorSlots])
  have hcoeff : 2 * ((numeratorSlots a).length : ℝ) + (L.gapCount : ℝ) / 9 ≤ k := by
    dsimp [k, fibreConstant]
    linarith
  calc
    _ ≤ (2 * ((numeratorSlots a).length : ℝ) + (L.gapCount : ℝ) / 9) * B := by
      linarith only [hlist, hsum]
    _ ≤ k * B := mul_le_mul_of_nonneg_right hcoeff hB
    _ = _ := by
      dsimp [B]
      field_simp [hk.ne']
      rfl

private theorem log_ratio_powers {r : Times} (hr : r ∈ positiveCube) (l : List Photon) :
    Real.log (∏ i, r i ^ l.count i) = -(∑ i, logRatio r i * (l.count i : ℝ)) := by
  rw [Real.log_prod fun i _ => (pow_pos (ratio_pos hr i) _).ne']
  have he (i : Photon) : Real.log (r i ^ l.count i) = -(logRatio r i * (l.count i : ℝ)) := by
    rw [Real.log_pow, logRatio]
    ring
  simp_rw [he, Finset.sum_neg_distrib]

/-- The cell-dependent constant bounds every surviving derivative monomial, in every dimension from
`4` on. -/
theorem Layout.abs_monomial_le (L : Layout) (a : L.Cell) : ∃ M > 0, ∀ (C : Chart) l,
    C.IsAllowed l → (∀ i, (l.count i : ℤ) ≤ L.degree a C i) →
    ∀ d : ℝ, 4 ≤ d → ∀ z, ∀ r ∈ positiveCube,
      |L.monomial a C d z r| ≤ M * gapTail z * ∏ i, r i ^ l.count i := by
  refine ⟨Real.exp (fibreConstant a ^ 2), Real.exp_pos _, ?_⟩
  intro C l hl hdegree d hd z r hr
  let t := C.times r
  let u := L.gapTimes t z
  have ht : ∀ i, 0 < t i := times_pos C hr
  have hu : ∀ j, 0 < u j := gapTimes_pos ht z
  have hU := (det_and_log_lower ht hu).1
  obtain ⟨hpos, hmon⟩ := monomial_log_le a C hd z hr
  have hhard := hard_integral_budget a C hr u l hl hdegree
  have hsoft : (∑ i ∈ C.hardᶜ, logRatio r i * (l.count i : ℝ)) ≤
      ∑ i ∈ C.hardᶜ, logRatio r i * (L.degree a C i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (logRatio_nonneg hr i)
    exact_mod_cast hdegree i
  have htail : (∑ j, |z j|) ≤ 9 * (∫ b in Ioi (0 : ℝ), L.mismatch t u b) +
      ∑ j, largeLog t u j :=
    L.sum_abs_le_mismatch (mem_orth_pos ht) z
  have hlarge := largeLogs_budget a ht hu hU
  have hprod : 0 < ∏ i, r i ^ l.count i := Finset.prod_pos fun i _ => pow_pos (ratio_pos hr i) _
  have htailPos : 0 < gapTail z := Real.exp_pos _
  rw [abs_of_pos hpos]
  apply (Real.log_le_log_iff hpos (mul_pos (mul_pos (Real.exp_pos _) htailPos) hprod)).mp
  rw [Real.log_mul (mul_pos (Real.exp_pos _) htailPos).ne' hprod.ne',
    Real.log_mul (Real.exp_pos _).ne' htailPos.ne', log_ratio_powers hr l,
    ← Finset.sum_add_sum_compl C.hard (fun i => logRatio r i * (l.count i : ℝ))]
  simp only [gapTail, Real.log_exp]
  change Real.log (L.monomial a C d z r) ≤
      -(∑ i ∈ C.hardᶜ, logRatio r i * (L.degree a C i : ℝ)) -
      (∫ b in Ioi (0 : ℝ), hardCut a t u b) +
      2 * listSum (slotRise t u) (numeratorSlots a) - L.exponent t u at hmon
  change (∑ i ∈ C.hard, logRatio r i * (l.count i : ℝ)) +
    (∫ b in Ioi (0 : ℝ), L.mismatch t u b) ≤
      ∫ b in Ioi (0 : ℝ), hardCut a t u b at hhard
  linarith only [hmon, hhard, hsoft, htail, hlarge]

end

end QED.FourLoop.ProperTime

end
