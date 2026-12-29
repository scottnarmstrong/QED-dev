/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders
public import QED.FourLoop.GroupV.Link.Fubini

/-!
# The derivative of the self-energy and the third level of the Ward identity
-/

@[expose] public section

open QED.WickModel (Params)
open QED.OrderNine (Ct)
open QED.ChainPilot.KS (Physical)
open MeasureTheory Filter Topology
open scoped Classical
open QED
open QED.Dirac (gamma slash gamma_zero_mul_gamma_zero)
open QED.OrderNine (flavors electron)
open QED.WickModel (IsOnePI)
open QED.TwoLoop.PauliZero (restMomentum dot_restMomentum)
open QED.ThreeLoopD.SetDTrace (sdRestSpinSum)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The irreducible words with `n` photons in which the photons appear in increasing order. -/
private def canonicalWords_aux (n : ℕ) : Finset (Fin (2 * (firstPhotons n).card) → Photon) :=
  (irreducibleWords (firstPhotons n)).filter fun w =>
    (List.ofFn w).toFinset.card = n ∧ (List.ofFn w).eraseDups = (firstPhotons n).sort (· ≤ ·)

/-- A key consists of a canonical word and a position from that word's probe set. -/
private theorem sum_keys_words (v : Bool) (n : ℕ) (f : PlacedWord → ℂ) :
    (∑ u ∈ representatives v n, f u) =
      ∑ w ∈ canonicalWords_aux n, ∑ p ∈ places v (List.ofFn w), f ⟨List.ofFn w, p⟩ := by
  have hkeys : representatives v n =
      (canonicalWords_aux n).biUnion fun w =>
        (places v (List.ofFn w)).image fun p => (⟨List.ofFn w, p⟩ : PlacedWord) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hn, horder⟩ := Finset.mem_filter.mp hu
      obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hw, horder⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    · intro hu
      obtain ⟨w, hw, hm⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hw, horder⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, horder⟩
  rw [hkeys, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_image ?_
    intro p _ p' _ h
    exact congrArg PlacedWord.p h
  · intro w _ w' _ hne
    refine Finset.disjoint_left.mpr (fun u hu hu' => hne ?_)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hu
    obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hu'
    exact List.ofFn_injective (congrArg PlacedWord.w (hp.trans hp'.symm))

/-- At an admissible degree, group the jet first by word, then by probe. -/
private theorem jet_as_words (P : Params) (q : Projection) (z : ℝ) {j n : ℕ} (h : n + j ≤ 4) :
    massJet P q z j n =
      ∑ w ∈ canonicalWords_aux n, ∑ p ∈ places (isVertex q) (List.ofFn w),
        ∑ i ∈ Finset.range (j + 1),
          ∑ a ∈ (⟨List.ofFn w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P q z ⟨List.ofFn w,
              p⟩ a := by
  simp only [massJet, Finset.sum_apply, massJetSplit]
  calc
    _ = ∑ i ∈ Finset.range (j + 1), ∑ w ∈ canonicalWords_aux n,
          ∑ p ∈ places (isVertex q) (List.ofFn w),
            ∑ a ∈ (⟨List.ofFn w, p⟩ : PlacedWord).massOrders i (j - i),
                bareValue P q z ⟨List.ofFn w, p⟩ a := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi := Finset.mem_range.mp hi
          rw [ite_eq_left (by omega), sum_keys_words]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm

/-- The self-energy neighbourhood contains a ball around rest energy one. -/
private theorem eventually_near_self {P : Params} (hβ : 0 < contourShift P) :
    ∀ᶠ z in 𝓝 (1 : ℝ), IsNearShell P .self z := by
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (half_pos hβ)] with z hz
  exact ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hz, fun h => (h rfl).elim⟩

/-- The tag set of a proper word is unchanged by the choice of probe. -/
private theorem fits_of_proper {T : Finset Photon} {w : List Photon} {p : Option ℕ} {q : Projection}
    (hw : IsIrreducibleWord T w) (hp : IsPosition w p) (hq : p.isSome = isVertex q) :
    (⟨w, p⟩ : PlacedWord).IsFor q := by
  refine ⟨?_, hp, hq⟩
  change IsIrreducibleWord w.toFinset w
  rwa [hw.2.1]

/-- The integrand summed over the mass orders is integrable, and its integral is the sum of the
values. -/
private theorem integrate_key (h09 : IntegrableJointIntegrand) {P : Params} (hP : Physical P)
    {q : Projection} {z : ℝ} (hz : IsNearShell P q z) {u : PlacedWord} (hu : u.IsFor q)
    {j k : ℕ} (hDegree : u.photonCount + j + k ≤ 4) :
    Integrable (fun y => ∑ a ∈ u.massOrders j k, bareIntegrand P q z u a y) ∧
      (∫ y, ∑ a ∈ u.massOrders j k, bareIntegrand P q z u a y) = ∑ a ∈ u.massOrders j k,
          bareValue P q z u a := by
  have ha (a : u.Insertions) (hm : a ∈ u.massOrders j k) : Integrable (bareIntegrand P q z u a) :=
    (h09 P hP q u hu a (allowed_of_mem_jets hDegree hm) z hz).2
  exact ⟨integrable_finsetSum _ ha, integral_finsetSum _ ha⟩

/-- For the unmarked key only the term with left degree equal to the total survives. -/
private theorem self_atoms (P : Params) (w : List Photon) (z : ℝ) (j : ℕ) :
    (∑ p ∈ places false w, ∑ i ∈ Finset.range (j + 1),
      ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .self z ⟨w, p⟩ a) =
      ∑ a ∈ (⟨w, none⟩ : PlacedWord).massOrders j 0, bareValue P .self z ⟨w, none⟩ a := by
  change (∑ p ∈ ({none} : Finset (Option ℕ)), ∑ i ∈ Finset.range (j + 1),
    ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .self z ⟨w, p⟩ a) = _
  rw [Finset.sum_singleton]
  calc
    _ = ∑ a ∈ (⟨w, none⟩ : PlacedWord).massOrders j (j - j), bareValue P .self z ⟨w, none⟩ a := by
      apply Finset.sum_eq_single j
      · intro i hi hne
        have hi := Finset.mem_range.mp hi
        rw [jets_eq_empty_of_no_probe rfl (by omega : j - i ≠ 0), Finset.sum_empty]
      · simp
    _ = _ := by rw [Nat.sub_self]

/-- Integrate the self-energy kernel at one word. -/
private theorem integrate_self (h09 : IntegrableJointIntegrand) {P : Params} (hP : Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card + j ≤ 3)
    {z : ℝ} (hz : IsNearShell P .self z) :
    Integrable (selfEnergyIntegrand P w j z) ∧
      (∫ y, selfEnergyIntegrand P w j z y) =
        ∑ p ∈ places false w, ∑ i ∈ Finset.range (j + 1),
          ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .self z ⟨w, p⟩ a := by
  rw [self_atoms]
  have hDegree : (⟨w, none⟩ : PlacedWord).photonCount + j + 0 ≤ 4 := by
    change w.toFinset.card + j + 0 ≤ 4
    rw [hw.2.1]
    omega
  exact integrate_key h09 hP hz (fits_of_proper (p := none) hw trivial rfl) hDegree

/-- The summand at a fixed probe position and left degree. -/
private def probeKernel (P : Params) (w : List Photon) (j p i : ℕ) (y :
    Reference.PhotonMomenta w) : ℂ :=
  ∑ a ∈ (⟨w, some p⟩ : PlacedWord).massOrders i (j - i), bareIntegrand P .charge 1 ⟨w, some p⟩ a y

/-- The two split degrees contribute a total of at most the word's jet budget. -/
private theorem integrate_probe_key (h09 : IntegrableJointIntegrand) {P : Params} (hP : Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card + j ≤ 3)
    {p i : ℕ} (hp : p ∈ Finset.Ico 1 w.length) (hi : i ∈ Finset.range (j + 1)) :
    Integrable (probeKernel P w j p i) ∧
      (∫ y, probeKernel P w j p i y) =
        ∑ a ∈ (⟨w, some p⟩ : PlacedWord).massOrders i (j - i), bareValue P .charge 1 ⟨w,
            some p⟩ a := by
  have hu : (⟨w, some p⟩ : PlacedWord).IsFor .charge :=
    fits_of_proper (p := some p) hw (Finset.mem_Ico.mp hp) rfl
  have hDegree : (⟨w, some p⟩ : PlacedWord).photonCount + i + (j - i) ≤ 4 := by
    change w.toFinset.card + i + (j - i) ≤ 4
    rw [hw.2.1]
    have hi := Finset.mem_range.mp hi
    omega
  exact integrate_key h09 hP (near_one P hP .charge) hu hDegree

/-- The integral at each probe position sums the atoms over the split degrees. -/
private theorem integrate_probe_at (h09 : IntegrableJointIntegrand) {P : Params} (hP : Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card + j ≤ 3)
    {p : ℕ} (hp : p ∈ Finset.Ico 1 w.length) :
    Integrable (fun y => ∑ i ∈ Finset.range (j + 1), probeKernel P w j p i y) ∧
      (∫ y, ∑ i ∈ Finset.range (j + 1), probeKernel P w j p i y) =
        ∑ i ∈ Finset.range (j + 1),
          ∑ a ∈ (⟨w, some p⟩ : PlacedWord).massOrders i (j - i), bareValue P .charge 1 ⟨w,
              some p⟩ a := by
  have h (i : ℕ) (hi : i ∈ Finset.range (j + 1)) : Integrable (probeKernel P w j p i) :=
    (integrate_probe_key h09 hP hw hj hp hi).1
  refine ⟨integrable_finsetSum _ h, (integral_finsetSum _ h).trans ?_⟩
  exact Finset.sum_congr rfl fun i hi => (integrate_probe_key h09 hP hw hj hp hi).2

/-- Integrating the probe sum enumerates the same positions as the vertex catalogue. -/
private theorem integrate_probe (h09 : IntegrableJointIntegrand) {P : Params} (hP : Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card +
        j ≤ 3) :
    Integrable (chargeIntegrand P w j) ∧
      (∫ y, chargeIntegrand P w j y) =
        ∑ p ∈ places true w, ∑ i ∈ Finset.range (j + 1),
          ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .charge 1 ⟨w, p⟩ a := by
  change Integrable (fun y => ∑ p ∈ Finset.Ico 1 w.length,
      ∑ i ∈ Finset.range (j + 1), probeKernel P w j p i y) ∧
    (∫ y, ∑ p ∈ Finset.Ico 1 w.length, ∑ i ∈ Finset.range (j + 1), probeKernel P w j p i y) =
      ∑ p ∈ (Finset.Ico 1 w.length).image some, ∑ i ∈ Finset.range (j + 1),
        ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .charge 1 ⟨w, p⟩ a
  have h (p : ℕ) (hp : p ∈ Finset.Ico 1 w.length) :
      Integrable (fun y => ∑ i ∈ Finset.range (j + 1), probeKernel P w j p i y) :=
    (integrate_probe_at h09 hP hw hj hp).1
  refine ⟨integrable_finsetSum _ h, (integral_finsetSum _ h).trans ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  exact Finset.sum_congr rfl fun p hp => (integrate_probe_at h09 hP hw hj hp).2

/-- The derivative of the integrated self-energy word at the shell is minus the integrated charge
word. -/
private theorem integral_word_deriv (h01 : ContourShiftBounds) (h08 : IntegrableMajorant) (h09 :
    IntegrableJointIntegrand)
    (hE08 : HasDerivAtSelfEnergyIntegrand) (hE09 : NormSelfEnergyIntegrandSubLe) {P : Params} (hP :
        Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card +
        j ≤ 3) :
    HasDerivAt (fun z => ∫ y, selfEnergyIntegrand P w j z y) (-(∫ y, chargeIntegrand P w j y)) 1 :=
        by
  obtain ⟨C, _, hbound⟩ := hE09 P hP T w hw j hj
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1
  have hnear := eventually_near_self (h01 P hP).1
  have hmeas (z : ℝ) (hz : IsNearShell P .self z) :
      AEStronglyMeasurable (selfEnergyIntegrand P w j z) :=
    (integrate_self h09 hP hw hj hz).1.aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun y => L (-chargeIntegrand P w j y)) :=
    L.continuous.comp_aestronglyMeasurable (integrate_probe h09 hP hw hj).1.neg.aestronglyMeasurable
  have hLip : ∀ᵐ y : Reference.PhotonMomenta w, ∀ z, IsNearShell P .self z →
      ‖selfEnergyIntegrand P w j z y - selfEnergyIntegrand P w j 1 y‖ ≤ (C * majorant w y) * ‖z -
          1‖ :=
    Eventually.of_forall fun y z hz => by
      simpa only [Real.norm_eq_abs] using hbound y z hz
  have hDiff : ∀ᵐ y : Reference.PhotonMomenta w, HasFDerivAt (fun z => selfEnergyIntegrand P w j z
      y) (L (-chargeIntegrand P w j y)) 1 :=
    Eventually.of_forall fun y => (hE08 P hP T w hw j hj y).hasFDerivAt
  obtain ⟨hInt, hDeriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := {z | IsNearShell P .self z}) hnear hmeas
    (integrate_self h09 hP hw hj (near_one P hP .self)).1 hg hLip
    ((h08 w).const_mul C) hDiff
  have hEval : (∫ y, L (-chargeIntegrand P w j y)) 1 = -(∫ y, chargeIntegrand P w j y) := by
    rw [ContinuousLinearMap.integral_apply hInt, ← integral_neg]
    simp [L]
  simpa only [hEval] using hDeriv.hasDerivAt

/-- The integrated derivative of one word is the negative sum over its marked keys. -/
private theorem word_atoms_deriv (h01 : ContourShiftBounds) (h08 : IntegrableMajorant) (h09 :
    IntegrableJointIntegrand)
    (hE08 : HasDerivAtSelfEnergyIntegrand) (hE09 : NormSelfEnergyIntegrandSubLe) {P : Params} (hP :
        Physical P)
    {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) {j : ℕ} (hj : T.card +
        j ≤ 3) :
    HasDerivAt (fun z => ∑ p ∈ places false w, ∑ i ∈ Finset.range (j + 1),
        ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .self z ⟨w, p⟩ a)
      (-(∑ p ∈ places true w, ∑ i ∈ Finset.range (j + 1),
        ∑ a ∈ (⟨w, p⟩ : PlacedWord).massOrders i (j - i), bareValue P .charge 1 ⟨w, p⟩ a)) 1 := by
  have hd := integral_word_deriv h01 h08 h09 hE08 hE09 hP hw hj
  rw [(integrate_probe h09 hP hw hj).2] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_near_self (h01 P hP).1] with z hz
  exact (integrate_self h09 hP hw hj hz).2.symm

/-- The derivative of the self-energy in the energy is, up to sign, the charge, for each order and
each number of mass insertions; from the statements it depends on. -/
theorem hasDerivAt_massJet_of : ContourShiftBounds → IntegrableMajorant →
    IntegrableJointIntegrand → HasDerivAtSelfEnergyIntegrand → NormSelfEnergyIntegrandSubLe →
        HasDerivAtMassJet := by
  intro h01 h08 h09 hE08 hE09 P hP n j hj
  have hj₄ : n + j ≤ 4 := by omega
  simp_rw [jet_as_words P _ _ hj₄]
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro w hw
  obtain ⟨hw, hn, _⟩ := Finset.mem_filter.mp hw
  have hproper : IsIrreducibleWord (firstPhotons n) (List.ofFn w) := (Finset.mem_filter.mp hw).2
  have hbudget : (firstPhotons n).card + j ≤ 3 := by rw [← hproper.2.1, hn]; exact hj
  exact word_atoms_deriv h01 h08 h09 hE08 hE09 hP hproper hbudget

/-- Every factor in a positive power of a zero-constant series costs one degree. -/
private theorem power_zero_below {a : Coefficients} (ha : a 0 = 0) {d n : ℕ} (h : n < d) :
    convolutionPower a d n = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
      rw [convolutionPower, convolution]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases h₀ : i = 0
      · simp [h₀, ha]
      · have hi := Finset.mem_range.mp hi
        rw [ih (by omega : n - i < d), mul_zero]

/-- Differentiate the mass insertion through degree three using the vanishing low powers. -/
private theorem insert_mass_deriv (h10 : HasDerivAtMassJet) {P : Params} (hP : Physical P)
    (D : Ct) {n : ℕ} (hn : n ≤ 3) :
    HasDerivAt (fun z => withMass P .self z (massSeries D) n) (-withMass P .charge 1 (massSeries D)
        n) 1 := by
  have hH₀ : massSeries D 0 = 0 := by simp [massSeries, convolution, insertionSeries,
      countertermCoeff]
  simp only [withMass, Finset.sum_apply, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro d _
  simp only [convolution, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  have hi := Finset.mem_range.mp hi
  by_cases h : i + d ≤ 3
  · simpa only [neg_mul] using (h10 P hP i d h).mul_const (convolutionPower (massSeries D) d (n -
      i))
  · have hz := power_zero_below hH₀ (by omega : n - i < d)
    simp only [hz, mul_zero, neg_zero]
    exact hasDerivAt_const 1 (0 : ℂ)

/-- A fixed left convolution commutes with differentiation. -/
private theorem conv_left_deriv (a : Coefficients) {f : ℝ → Coefficients} {g : Coefficients} {n : ℕ}
    (hf : ∀ i ≤ n, HasDerivAt (fun z => f z i) (-g i) 1) :
    HasDerivAt (fun z => convolution a (f z) n) (-convolution a g n) 1 := by
  simp only [convolution, ← Finset.sum_neg_distrib, ← mul_neg]
  exact HasDerivAt.fun_sum fun i _ => (hf (n - i) (Nat.sub_le n i)).const_mul (a i)

/-- At the third order the self and charge loop sums are the convolutions of the vertex series with
the mass series. -/
private theorem loops_three_eq (h08 : LoopSumEq) {P : Params} {D : Ct}
    (hP : Physical P) (hL : HasLowerWard D) {q : Projection} (hq : q ≠ .pauli) {z : ℝ}
    (hz : IsNearShell P q z) (hn : IsOrderFor q 3) :
    loopSum P D q z 3 = convolution (vertexSeries D) (withMass P q z (massSeries D)) 3 := by
  have he := h08 P D hP hL q z hz 3 hn
  rwa [ite_eq_right (fun h => hq h.1), add_zero] at he

/-- The mass tree is constant and the wave-function tree is linear in rest energy. -/
private theorem self_tree_deriv (D : Ct) :
    HasDerivAt (fun z => treeValue D .self z 3) (-(countertermCoeff D.d₂ 3)) 1 := by
  have hz : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 1 := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' (1 : ℝ)).ofReal_comp
  simpa only [treeValue, one_mul] using (hz.mul_const (countertermCoeff D.d₂ 3)).const_sub
      (countertermCoeff D.dm 3)

/-- The derivative of the self-energy with all counterterms at the third order, in terms of the
charge and the difference of `δ₁` and `δ₂`; from the statements it depends on. -/
theorem hasDerivAt_orderSum_of : LoopSumEq → HasDerivAtMassJet → HasDerivAtOrderSum := by
  intro h08 h10 P D hP hL
  have hconv := conv_left_deriv (vertexSeries D) (n := 3)
    (fun _ hi => insert_mass_deriv h10 hP D hi)
  have hloop := hconv.congr_of_eventuallyEq (f₁ := fun z => loopSum P D .self z 3) (by
    have hβ : 0 < contourShift P := lt_min (by norm_num) (div_pos hP.hγ (mul_pos two_pos hP.hm))
    filter_upwards [eventually_near_self hβ] with z hz
    exact loops_three_eq h08 hP hL (by decide) hz (by simp [IsOrderFor]))
  have hrow : HasDerivAt (fun z => orderSum P D .self z 3)
      (-(countertermCoeff D.d₂ 3) - convolution (vertexSeries D) (withMass P .charge 1 (massSeries
          D)) 3) 1 := by
    simpa only [orderSum, sub_eq_add_neg] using (self_tree_deriv D).fun_add hloop
  have hcharge := loops_three_eq h08 hP hL (q := .charge) (by decide)
    (near_one P hP .charge) (by simp [IsOrderFor])
  convert hrow using 1
  simp only [orderSum, treeValue, hcharge, wardDefect, kineticSeries, Pi.add_apply,
      unitCoefficients,
    ite_eq_right (by decide : (3 : ℕ) ≠ 0), zero_add]
  ring

/-- The covariant scalar whose derivative vanishes by the shell hypothesis. -/
private def shellScalar (m : ℝ) (A B : ℝ → ℂ) (y : ℝ) : ℂ :=
  A (-y ^ 2) * (y : ℂ) + B (-y ^ 2) * (m : ℂ)

/-- The rest-spin trace weights the time gamma and the identity equally. -/
private theorem selfTrace_gamma_add (a b : ℂ) :
    restTrace (a • gamma 0 + b • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (a + b) * restTrace 1 := by
  have hspin : sdRestSpinSum * gamma 0 = sdRestSpinSum := by
    simp [sdRestSpinSum, Matrix.add_mul, gamma_zero_mul_gamma_zero, add_comm]
  simp only [restTrace, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hspin,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- On the rest ray the spin projection reads the shell scalar at energy `-t`. -/
private theorem selfTrace_rest (A B : ℝ → ℂ) (m t : ℝ) :
    restTrace (A (Minkowski.dot (restMomentum t) (restMomentum t)) • slash (restMomentum t) +
      (B (Minkowski.dot (restMomentum t) (restMomentum t)) * (m : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      shellScalar m A B (-t) * restTrace 1 := by
  rw [dot_restMomentum, QED.ChainProof.SetCRegDisp.slash_restMomentum]
  simp only [← neg_smul, smul_smul, selfTrace_gamma_add, shellScalar, neg_sq, Complex.ofReal_neg]

/-- Entrywise limits pass through the rest-spin trace. -/
private theorem tendsto_selfTrace {F : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {M : Matrix (Fin 4) (Fin 4) ℂ} {l : Filter ℝ}
    (h : ∀ i j, Tendsto (fun ε => F ε i j) l (𝓝 (M i j))) :
    Tendsto (fun ε => restTrace (F ε)) l (𝓝 (restTrace M)) := by
  have hm : Tendsto F l (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have hc : Continuous restTrace := by
    unfold restTrace
    exact ((continuous_const.matrix_mul continuous_id).matrix_trace).div_const 4
  exact (hc.tendsto M).comp hm

/-- An open interval on the rest ray lies in the region of the shell limit. -/
private theorem eventually_shell_region {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (1 : ℝ), -(m + r) ^ 2 < Minkowski.dot (restMomentum (m * z))
      (restMomentum (m * z)) := by
  simp only [dot_restMomentum]
  have h : -(m + r) ^ 2 < -(m * (1 : ℝ)) ^ 2 := by
    rw [mul_one]
    nlinarith [mul_pos hm hr, sq_nonneg r]
  have hc : Continuous (fun z : ℝ => -(m * z) ^ 2) :=
    ((continuous_const.mul continuous_id).pow 2).neg
  exact (hc.tendsto 1).eventually (eventually_gt_nhds h)

/-- Near the shell the third-order self sum is a scalar function of the energy whose derivative
vanishes on the shell. -/
private theorem eventually_scaled_rows (h01 : TendstoOpenSelfEnergy 3) {P : Params} {D : Ct}
    (hP : Physical P) (hj : IsOpenLineOnShell P D) :
    ∃ A B : ℝ → ℂ, HasDerivAt (shellScalar P.m A B) 0 (-P.m) ∧
      (fun z => unitFactor P .self 3 * orderSum P D .self z 3) =ᶠ[𝓝 (1 : ℝ)]
      (fun z => shellScalar P.m A B (-(P.m * z)) * restTrace 1) := by
  obtain ⟨r, hr, A, B, hLim, _, hDeriv⟩ := (hj 3 (by decide) (by decide)).1
  refine ⟨A, B, hDeriv, ?_⟩
  have hβ : 0 < contourShift P := lt_min (by norm_num) (div_pos hP.hγ (mul_pos two_pos hP.hm))
  filter_upwards [eventually_near_self hβ, eventually_shell_region hP.hm hr] with z hz hs
  let p := restMomentum (P.m * z)
  let F (ε : ℝ) := Graded.selfEnergySelPart {P with ε} (flavors P) D
    (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C) electron 3 p
  let M : Matrix (Fin 4) (Fin 4) ℂ := A (Minkowski.dot p p) • slash p +
    (B (Minkowski.dot p p) * (P.m : ℂ)) • 1
  have hF : Tendsto (fun ε => openSelfEnergy P D 3 z ε) (𝓝[>] 0) (𝓝 (restTrace M)) :=
    tendsto_selfTrace (F := F) (M := M) (hLim p hs)
  exact (tendsto_nhds_unique (h01 P D hP 3 (by decide) (by decide) z hz) hF).trans
    (selfTrace_rest A B P.m (P.m * z))

/-- The physical mass and coupling make the self-energy scale nonzero. -/
private theorem self_scale_ne_zero {P : Params} (hP : Physical P) : unitFactor P .self 3 ≠ 0 := by
  have hm : (P.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.hm.ne'
  have he : (P.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.he
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx : loopFactor P ≠ 0 :=
    div_ne_zero (pow_ne_zero _ he) (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  have hscale : unitFactor P .self 3 = -(P.m : ℂ) * (loopFactor P) ^ 3 := by simp [unitFactor]
  rw [hscale]
  exact mul_ne_zero (neg_ne_zero.mpr hm) (pow_ne_zero 3 hx)

/-- By the conditions on the counterterms this derivative vanishes; from the statements it depends
on. -/
theorem hasDerivAt_orderSum_zero_of : TendstoOpenSelfEnergy 3 → HasDerivAtOrderSumZero := by
  intro h01 P D hP hj
  obtain ⟨A, B, hscalar, heq⟩ := eventually_scaled_rows h01 hP hj
  have harg : HasDerivAt (fun z : ℝ => -(P.m * z)) (-P.m) 1 := by
    exact (hasDerivAt_const_mul (x := (1 : ℝ)) P.m).fun_neg
  have hd : HasDerivAt (fun z => shellScalar P.m A B (-(P.m * z))) 0 1 := by
    simpa only [Function.comp_def, smul_zero] using
      hscalar.scomp_of_eq 1 harg (by rw [mul_one])
  have hscaled := (hd.mul_const (restTrace 1)).congr_of_eventuallyEq heq
  simpa only [zero_mul, mul_zero, ← mul_assoc, inv_mul_cancel₀ (self_scale_ne_zero hP), one_mul]
    using hscaled.const_mul (unitFactor P .self 3)⁻¹

end

end QED.FourLoop.GroupV.Link
