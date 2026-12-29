/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import QED.FourLoop.GroupV.Link.Entries

/-!
# The sum over all graphs of one order
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Classical
open QED.Dirac (gamma slash)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)
open QED.TwoLoop.PauliZero (restMomentum dot_restMomentum)
open Filter Topology

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A representative has the stated number of photons, and each photon occurs twice in it. -/
private theorem key_mem_spec {q : Projection} {l : ℕ} {u : PlacedWord}
    (hu : u ∈ representatives (isVertex q) l) :
    u.IsFor q ∧ u.photonCount = l ∧ u.w.length = 2 * l := by
  obtain ⟨hu, horder, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨w, hw, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have hproper : IsIrreducibleWord (firstPhotons l) (List.ofFn w) := (Finset.mem_filter.mp hw).2
  have htags : (⟨List.ofFn w, p⟩ : PlacedWord).photons = firstPhotons l := hproper.2.1
  have hplace : IsPosition (List.ofFn w) p ∧ p.isSome = isVertex q := by
    unfold places at hp
    split at hp
    · rename_i hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hj
      exact ⟨⟨h₁, h₂⟩, hv.symm⟩
    · rename_i hv
      obtain rfl : p = none := Finset.mem_singleton.mp hp
      exact ⟨trivial, Bool.eq_false_of_not_eq_true hv |>.symm⟩
  refine ⟨⟨?_, hplace⟩, horder, ?_⟩
  · rw [htags]
    exact hproper
  · change (List.ofFn w).length = 2 * l
    rw [List.length_ofFn, ← htags]
    exact congrArg (2 * ·) horder

/-- The catalogue contains no zero-photon words. -/
private theorem keys_zero (q : Projection) : representatives (isVertex q) 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hf, ho, _⟩ := key_mem_spec hu
  exact (Nat.ne_of_gt (Finset.card_pos.mpr hf.1.1)) ho

/-- Total power among the sites before the cut. -/
private def leftDegree (u : PlacedWord) (a : u.Insertions) : ℕ :=
  ∑ i, if i.val < u.cut then (a i).val else 0

/-- Total power among the sites from the cut onward. -/
private def rightDegree (u : PlacedWord) (a : u.Insertions) : ℕ :=
  ∑ i, if u.cut ≤ i.val then (a i).val else 0

/-- Each site's power is counted on exactly one side of the cut. -/
private theorem degrees_add (u : PlacedWord) (a : u.Insertions) :
    leftDegree u a + rightDegree u a = u.insertionCount a := by
  unfold leftDegree rightDegree PlacedWord.insertionCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < u.cut
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_gt hi]

/-- The members of `massOrders` have given numbers of insertions on the two sides and none after the
last vertex. -/
private theorem mem_jets_iff (u : PlacedWord) (j k : ℕ) (a : u.Insertions) :
    a ∈ u.massOrders j k ↔
      (∀ i, i.val + 1 = u.sites.length → a i = 0) ∧
      leftDegree u a = j ∧ rightDegree u a = k := by
  simp [PlacedWord.massOrders, Reference.massOrders, leftDegree, rightDegree]

/-- A pattern satisfies the last-site condition and both degree bounds. -/
private theorem mem_patterns_iff (u : PlacedWord) (d : ℕ) (a : u.Insertions) :
    a ∈ insertionPatterns u d ↔
      ((∀ i, i.val + 1 = u.sites.length → a i = 0) ∧ u.photonCount + u.insertionCount a ≤ 4) ∧
      u.insertionCount a ≤ d := by
  exact ⟨fun ha => (Finset.mem_filter.mp ha).2,
    fun ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

/-- At a fixed total degree the left degree determines the right degree. -/
private theorem pattern_fiber (u : PlacedWord) {d e j : ℕ} (hd : u.photonCount + d ≤ 4)
    (he : e ≤ d) (hj : j ≤ e) :
    ((insertionPatterns u d).filter (fun a => u.insertionCount a = e)).filter
      (fun a => leftDegree u a = j) = u.massOrders j (e-j) := by
  ext a
  rw [Finset.mem_filter, Finset.mem_filter, mem_patterns_iff, mem_jets_iff]
  have hadd := degrees_add u a
  constructor
  · rintro ⟨⟨⟨⟨hlast, _⟩, _⟩, ht⟩, hleft⟩
    exact ⟨hlast, hleft, by omega⟩
  · rintro ⟨hlast, hleft, hright⟩
    have ht : u.insertionCount a = e := by omega
    exact ⟨⟨⟨⟨hlast, by omega⟩, by omega⟩, ht⟩, hleft⟩

/-- The patterns without mass insertions are those with none on either side of the external vertex.
-/
private theorem pattern_fiber_zero (u : PlacedWord) {d : ℕ} (hd : u.photonCount + d ≤ 4) :
    (insertionPatterns u d).filter (fun a => u.insertionCount a = 0) = u.massOrders 0 0 := by
  ext a
  rw [Finset.mem_filter, mem_patterns_iff, mem_jets_iff]
  have hadd := degrees_add u a
  constructor
  · rintro ⟨⟨⟨hlast, _⟩, _⟩, ht⟩
    exact ⟨hlast, by omega, by omega⟩
  · rintro ⟨hlast, hleft, hright⟩
    have ht : u.insertionCount a = 0 := by omega
    exact ⟨⟨⟨hlast, by omega⟩, by omega⟩, ht⟩

/-- Group the patterns first by total degree and then by left degree. -/
private theorem sum_patterns (u : PlacedWord) {d : ℕ} (hd : u.photonCount + d ≤ 4)
    (f : ℕ → u.Insertions → ℂ) :
    (∑ a ∈ insertionPatterns u d, f (u.insertionCount a) a) =
      ∑ e ∈ Finset.range (d+1), ∑ j ∈ Finset.range (e+1),
        ∑ a ∈ u.massOrders j (e-j), f e a := by
  have htotal : ∀ a ∈ insertionPatterns u d, u.insertionCount a ∈ Finset.range (d+1) := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2.2
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to htotal (fun a => f (u.insertionCount a) a)]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  let fiber := (insertionPatterns u d).filter (fun a => u.insertionCount a = e)
  have hleft : ∀ a ∈ fiber, leftDegree u a ∈ Finset.range (e+1) := by
    intro a ha
    have ht := (Finset.mem_filter.mp ha).2
    have hadd := degrees_add u a
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ a ∈ fiber, f e a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ j ∈ Finset.range (e+1), ∑ a ∈ fiber.filter
          (fun a => leftDegree u a = j), f e a :=
      (Finset.sum_fiberwise_of_maps_to hleft (f e)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show fiber.filter (fun a => leftDegree u a = j) = _ from
        pattern_fiber u hd hed (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- A finite sum commutes with a sum over a list. -/
private theorem sum_list_finset {R A : Type} (rs : List R) (s : Finset A)
    (f : R → A → ℂ) :
    (rs.map (fun r => ∑ a ∈ s, f r a)).sum = ∑ a ∈ s, (rs.map fun r => f r a).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- The value with counterterms is a sum of bare values, and the sum of the weights is the product
of the series. -/
private theorem sum_row_values (h04 : EntryValueEqSum) (h06 : SumInsertionWeight) (P : Params) (D :
    Ct)
    (hP : Physical P) (q : Projection) (z : ℝ) (hz : IsNearShell P q z) (u : PlacedWord)
    (hu : u.IsFor q) (d : ℕ) (hd : u.photonCount + d ≤ 4) :
    ((contactsOfOrder u.sites.length d).map (entryValue P D q z u)).sum =
      ∑ a ∈ insertionPatterns u d, chainWeight D (u.sites.length-1) (u.insertionCount a) d *
          bareValue P q z u a := by
  calc
    _ = ((contactsOfOrder u.sites.length d).map (fun r =>
          ∑ a ∈ insertionPatterns u d, insertionWeight D u r a * bareValue P q z u a)).sum := by
      congr 1
      exact List.map_congr_left (fun r hr => (h04 P D hP q z hz u hu d hd r hr).2)
    _ = ∑ a ∈ insertionPatterns u d,
          ((contactsOfOrder u.sites.length d).map fun r => insertionWeight D u r a * bareValue P q
              z u a).sum :=
      sum_list_finset _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [List.sum_map_mul_right, h06 D q u hu d hd a ha]

/-- The sum over the words may be done before the sum over the insertions. -/
private theorem jet_by_key (P : Params) (q : Projection) (z : ℝ) {l e : ℕ} (h : l+e ≤ 4) :
    (∑ u ∈ representatives (isVertex q) l, ∑ j ∈ Finset.range (e+1),
      ∑ a ∈ u.massOrders j (e-j), bareValue P q z u a) = massJet P q z e l := by
  simp only [massJet, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold massJetSplit
  have hj := Finset.mem_range.mp hj
  rw [ite_eq_left (by omega : l+j+(e-j) ≤ 4)]

/-- A coefficient that depends only on the number of insertions is a common factor. -/
private theorem sum_key_patterns (P : Params) (q : Projection) (z : ℝ) {l d : ℕ}
    (hd : l+d ≤ 4) (f : ℕ → ℂ) :
    (∑ u ∈ representatives (isVertex q) l, ∑ a ∈ insertionPatterns u d,
        f (u.insertionCount a) * bareValue P q z u a) =
      ∑ e ∈ Finset.range (d+1), f e * massJet P q z e l := by
  calc
    _ = ∑ u ∈ representatives (isVertex q) l, ∑ e ∈ Finset.range (d+1),
          f e * ∑ j ∈ Finset.range (e+1), ∑ a ∈ u.massOrders j (e-j), bareValue P q z u a := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have ho := (key_mem_spec hu).2.1
      rw [sum_patterns u (by omega : u.photonCount+d ≤ 4)
        (fun e a => f e * bareValue P q z u a)]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have he := Finset.mem_range.mp he
      rw [← Finset.mul_sum, jet_by_key P q z (by omega : l+e ≤ 4)]

/-- A vertex word with one photon has three vertices. -/
private theorem pauli_one_length {u : PlacedWord} (hu : u ∈ representatives (isVertex .pauli) 1) :
    u.sites.length = 3 := by
  obtain ⟨hf, _, hw⟩ := key_mem_spec hu
  have hp : u.p.isSome = true := hf.2.2
  cases h : u.p with
  | none => simp [h] at hp
  | some j =>
      simp only [PlacedWord.sites, h, markedWord, List.length_append, List.length_map,
          List.length_singleton,
        List.length_take, List.length_drop]
      omega

/-- The difference of the two counterterms contributes only at order four of the magnetic moment. -/
private theorem sum_mismatch (P : Params) (D : Ct) (q : Projection) (z : ℝ) (n : ℕ)
    (hz : IsNearShell P q z) (hn : IsOrderFor q n) :
    (∑ l ∈ Finset.Icc 1 n, ∑ u ∈ representatives (isVertex q) l, ∑ a ∈ insertionPatterns u (n-l),
      (if n-l = 3 ∧ u.insertionCount a = 0 then ((u.sites.length-1 : ℕ) :
          ℂ) * wardDefect D else 0) *
        bareValue P q z u a) =
      if q = .pauli ∧ n = 4 then wardCorrection P D else 0 := by
  by_cases hc : q = .pauli ∧ n = 4
  · obtain ⟨rfl, rfl⟩ := hc
    have hz₁ : z = 1 := hz.2 (by decide)
    subst z
    rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single_of_mem 1 (by decide)]
    · unfold wardCorrection
      rw [← jet_by_key P .pauli 1 (by decide : 1+0 ≤ 4)]
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.reduceSub, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have horder := (key_mem_spec hu).2.1
      simp only [pauli_one_length hu, Nat.reduceSub, Nat.cast_ofNat, ite_mul, zero_mul]
      rw [← Finset.sum_filter, pattern_fiber_zero u (by omega : u.photonCount + 3 ≤ 4),
        Finset.mul_sum]
    · intro l hl hl₁
      have hlo := (Finset.mem_Icc.mp hl).1
      have hd : 4-l ≠ 3 := by omega
      simp [hd]
  · rw [ite_eq_right hc]
    have hn₃ : n ≤ 3 := by
      have h := hn.2
      cases q <;> simp at h hc <;> omega
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlo := (Finset.mem_Icc.mp hl).1
    have hd : n-l ≠ 3 := by omega
    simp [hd]

/-- The sequence convolution is multiplication of formal power series. -/
private theorem mk_conv_aux (a b : Coefficients) :
    PowerSeries.mk (convolution a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolution]

/-- Exchange the first two factors of a three-factor convolution. -/
private theorem conv_exchange (a b c : Coefficients) :
    convolution a (convolution b c) = convolution b (convolution a c) := by
  have h : PowerSeries.mk (convolution a (convolution b c)) =
      PowerSeries.mk (convolution b (convolution a c)) := by
    simp only [mk_conv_aux]
    exact mul_left_comm _ _ _
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

/-- A convolution distributes over a finite sum of sequences. -/
private theorem conv_sum {F : Type} (s : Finset F) (a : Coefficients) (b : F → Coefficients) (n :
    ℕ) :
    convolution a (∑ j ∈ s, b j) n = ∑ j ∈ s, convolution a (b j) n := by
  unfold convolution
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- A zero constant term lets the convolution index start at one. -/
private theorem conv_from_one {a : Coefficients} (ha : a 0 = 0) (b : Coefficients) (n : ℕ) :
    convolution a b n = ∑ l ∈ Finset.Icc 1 n, a l * b (n-l) := by
  unfold convolution
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hi'
    have hn := Finset.mem_range.mp hi
    have h₀ : i = 0 := by rw [Finset.mem_Icc] at hi'; omega
    simp [h₀, ha]

/-- Counterterms have zero constant coefficient in the mass series. -/
private theorem mass_zero (D : Ct) : massSeries D 0 = 0 := by
  simp [massSeries, convolution, insertionSeries, countertermCoeff]

/-- A power of a series with vanishing constant term starts at its exponent. -/
private theorem power_zero_below {a : Coefficients} (ha : a 0 = 0) {e m : ℕ} (hm : m < e) :
    convolutionPower a e m = 0 := by
  induction e generalizing m with
  | zero => omega
  | succ e ih =>
      rw [convolutionPower, convolution]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases h₀ : i = 0
      · simp [h₀, ha]
      · have hi := Finset.mem_range.mp hi
        rw [ih (by omega : m-i < e), mul_zero]

/-- Multiplying by the vertex series preserves the lower degree bound. -/
private theorem conv_mass_power_zero (D : Ct) {e m : ℕ} (hm : m < e) :
    convolution (vertexSeries D) (convolutionPower (massSeries D) e) m = 0 := by
  unfold convolution
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [power_zero_below (mass_zero D) (by omega : m-i < e), mul_zero]

/-- There are no words without photons, so the sums vanish at order zero. -/
private theorem jet_zero (P : Params) (q : Projection) (z : ℝ) (d : ℕ) :
    massJet P q z d 0 = 0 := by
  simp [massJet, massJetSplit, keys_zero]

/-- The series with the mass inserted, ordered by the number of photons, with finitely many powers.
-/
private theorem insertMass_by_order (P : Params) (D : Ct) (q : Projection) (z : ℝ)
    {n : ℕ} (hn : n ≤ 4) :
    convolution (vertexSeries D) (withMass P q z (massSeries D)) n =
      ∑ l ∈ Finset.Icc 1 n, ∑ e ∈ Finset.range (n-l+1),
        convolution (vertexSeries D) (convolutionPower (massSeries D) e) (n-l) * massJet P q z e l
            := by
  calc
    _ = ∑ e ∈ Finset.range 5, convolution (massJet P q z e) (convolution (vertexSeries D)
        (convolutionPower (massSeries D) e)) n := by
      rw [withMass, conv_sum]
      exact Finset.sum_congr rfl fun e _ =>
        congrFun (conv_exchange (vertexSeries D) (massJet P q z e) (convolutionPower (massSeries D)
            e)) n
    _ = ∑ l ∈ Finset.Icc 1 n, ∑ e ∈ Finset.range 5,
          convolution (vertexSeries D) (convolutionPower (massSeries D) e) (n-l) * massJet P q z e
              l := by
      simp_rw [conv_from_one (jet_zero P q z _), mul_comm (massJet P q z _ _)]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
      intro e _ he
      rw [Finset.mem_range] at he
      rw [conv_mass_power_zero D (by omega : n-l < e), zero_mul]

/-- The sum over all entries is the series with the mass series in place of the mass insertions,
times `1 + δ₁`; at order four a term with the difference of `δ₁` and `δ₂` at the third level is
left; from the statements it depends on. -/
theorem loopSum_eq_of : EntryValueEqSum → SumInsertionWeight → ChainWeightEq → LoopSumEq := by
  intro h04 h06 h07 P D hP hL q z hz n hn
  have hn₄ : n ≤ 4 := by
    have h := hn.2
    cases q <;> simp at h <;> omega
  unfold loopSum
  calc
    _ = ∑ l ∈ Finset.Icc 1 n, ∑ u ∈ representatives (isVertex q) l, ∑ a ∈ insertionPatterns u (n-l),
          (convolution (vertexSeries D) (convolutionPower (massSeries D) (u.insertionCount a))
              (n-l) +
            (if n-l = 3 ∧ u.insertionCount a = 0 then ((u.sites.length-1 : ℕ) : ℂ) * wardDefect D
              else 0)) * bareValue P q z u a := by
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨hfit, hord, _⟩ := key_mem_spec hu
      obtain ⟨hl₁, hln⟩ := Finset.mem_Icc.mp hl
      rw [sum_row_values h04 h06 P D hP q z hz u hfit (n-l) (by omega)]
      simp only [h07 D hL (u.sites.length-1) _ (n-l) (by omega)]
    _ = (∑ l ∈ Finset.Icc 1 n, ∑ u ∈ representatives (isVertex q) l,
        ∑ a ∈ insertionPatterns u (n-l),
          convolution (vertexSeries D) (convolutionPower (massSeries D) (u.insertionCount a)) (n-l)
              * bareValue P q z u a) +
          (if q = .pauli ∧ n = 4 then wardCorrection P D else 0) := by
      simp only [add_mul, Finset.sum_add_distrib, sum_mismatch P D q z n hz hn]
    _ = _ := by
      rw [insertMass_by_order P D q z hn₄]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hln := (Finset.mem_Icc.mp hl).2
      exact sum_key_patterns P q z (by omega : l+(n-l) ≤ 4)
        (fun e => convolution (vertexSeries D) (convolutionPower (massSeries D) e) (n-l))

end

end QED.FourLoop.GroupV.Link
