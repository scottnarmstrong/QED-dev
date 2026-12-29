/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.ContactWeights
public import QED.FourLoop.GroupV.Link.WardCancellation

/-!
# The mass series solves the mass condition
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open PowerSeries (X mk coeff)
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A series with constant term one is inverted by `recip` through degree four. -/
private theorem conv_recip {a : Coefficients} (ha : a 0 = 1) {n : ℕ} (hn : n ≤ 4) :
    AgreeUpTo n (convolution a (reciprocal a)) unitCoefficients := by
  have hx : (X : PowerSeries ℂ) ∣ 1 - mk a := by
    simp [PowerSeries.X_dvd_iff, ha]
  intro i hi
  have hzero := PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx 5) i (by omega)
  have heq := congrArg (coeff (R := ℂ) i) (mul_mk_recip a)
  rw [← mk_conv, PowerSeries.coeff_mk, map_sub, hzero, sub_zero, ← mk_unit,
    PowerSeries.coeff_mk] at heq
  exact heq

/-- Convolution inherits commutativity from power series multiplication. -/
private theorem conv_comm (a b : Coefficients) : convolution a b = convolution b a := by
  funext i
  simpa only [← mk_conv, PowerSeries.coeff_mk] using
    congrArg (coeff (R := ℂ) i) (mul_comm (mk a) (mk b))

/-- Convolution inherits associativity from power series multiplication. -/
private theorem conv_assoc (a b c : Coefficients) : convolution (convolution a b) c =
    convolution a (convolution b c) := by
  funext i
  simpa only [← mk_conv, PowerSeries.coeff_mk] using
    congrArg (coeff (R := ℂ) i) (mul_assoc (mk a) (mk b) (mk c))

/-- Convolution with `unit` preserves each coefficient. -/
private theorem conv_unit (a : Coefficients) (i : ℕ) : convolution a unitCoefficients i = a i := by
  have heq : mk (convolution a unitCoefficients) = mk a := by rw [mk_conv, mk_unit, mul_one]
  simpa only [PowerSeries.coeff_mk] using congrArg (coeff (R := ℂ) i) heq

/-- Convolution distributes over addition in its second input. -/
private theorem conv_add_right (a b c : Coefficients) (i : ℕ) :
    convolution a (b + c) i = convolution a b i + convolution a c i := by
  simp only [convolution, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negating the second input negates the convolution. -/
private theorem conv_neg_right (a b : Coefficients) (i : ℕ) : convolution a (-b) i =
    -(convolution a b i) := by
  simp only [convolution, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- The convolution through degree `n` only uses inputs through degree `n`. -/
private theorem conv_congr {n : ℕ} {a b c d : Coefficients} (ha : AgreeUpTo n a c)
    (hb : AgreeUpTo n b d) : AgreeUpTo n (convolution a b) (convolution c d) := by
  intro i hi
  unfold convolution
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji := Finset.mem_range.mp hj
  rw [ha j (by omega), hb (i - j) (by omega)]

/-- A zero constant term in the left factor lowers the degree needed on the right. -/
private theorem conv_congr_right_of_zero {n : ℕ} {a b c : Coefficients} (ha : a 0 = 0)
    (hbc : ∀ j < n, b j = c j) : AgreeUpTo n (convolution a b) (convolution a c) := by
  intro i hi
  unfold convolution
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases hj0 : j = 0
  · subst j
    rw [ha, zero_mul, zero_mul]
  · have hji := Finset.mem_range.mp hj
    rw [hbc (i - j) (by omega)]

/-- A normalized factor can be removed from a convolution through degree four. -/
private theorem undo_conv_left {n : ℕ} {a b c : Coefficients} (hn : n ≤ 4) (ha : a 0 = 1)
    (heq : AgreeUpTo n (convolution a b) c) : AgreeUpTo n b (convolution c (reciprocal a)) := by
  intro i hi
  calc
    b i = convolution b unitCoefficients i := (conv_unit b i).symm
    _ = convolution b (convolution a (reciprocal a)) i :=
      (conv_congr (fun _ _ => rfl) (conv_recip ha hn) i hi).symm
    _ = convolution (convolution a b) (reciprocal a) i := by rw [← conv_assoc, conv_comm b a]
    _ = convolution c (reciprocal a) i := conv_congr heq (fun _ _ => rfl) i hi

/-- Every catalogue word uses a nonempty set of photons. -/
private theorem keys_zero (v : Bool) : representatives v 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨w, hw, _⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1
  have ht : (firstPhotons 0).Nonempty := (Finset.mem_filter.mp hw).2.1
  simp [firstPhotons] at ht

/-- The bare jets have zero constant term. -/
private theorem jet_zero (P : Params) (q : Projection) (z : ℝ) (d : ℕ) : massJet P q z d 0 = 0 := by
  simp [massJet, massJetSplit, Finset.sum_apply, keys_zero]

/-- Mass substitution preserves the zero constant term of the jets. -/
private theorem insertMass_zero (P : Params) (q : Projection) (z : ℝ) (a : Coefficients) :
    withMass P q z a 0 = 0 := by
  simp [withMass, Finset.sum_apply, conv_zero, jet_zero]

/-- Both budgets are within the range of the shell rows. -/
private theorem budget_le_three {h : ℕ} (hh : IsShellOrder h) : h ≤ 3 := by
  rcases hh with rfl | rfl <;> decide

/-- Both versions of the shell jets include the first two orders. -/
private theorem lower_of_jets (h0 : HasLowerWardOfConditions) {P : Params} {D : Ct} {h : ℕ}
    (hp : Physical P) (hj : ShellConditions P D h) : HasLowerWard D := by
  unfold ShellConditions at hj
  split at hj
  · exact h0 P D hp hj
  · exact h0 P D hp (isOnShellTwo_of_isOpenLineOnShell hj)

/-- `Lower` identifies the vertex and kinetic coefficients below degree three. -/
private theorem vertex_agrees {D : Ct} (hl : HasLowerWard D) {i : ℕ} (hi : i < 3) :
    vertexSeries D i = kineticSeries D i := by
  by_cases hz : i = 0
  · subst i
    simp [vertexSeries, kineticSeries, countertermCoeff]
  · simp [vertexSeries, kineticSeries, countertermCoeff, hz, hl (i - 1) (by omega : i - 1 ≤ 1)]

/-- At the shell point the self and charge loop sums are the convolutions of the vertex series with
the mass series. -/
private theorem loops_at_one (hd : LoopSumEq) {P : Params} {D : Ct} (hp : Physical P)
    (hl : HasLowerWard D) {q : Projection} (hq : q ≠ .pauli) {i : ℕ} (hi : 1 ≤ i) (hi3 : i ≤ 3) :
    loopSum P D q 1 i = convolution (vertexSeries D) (withMass P q 1 (massSeries D)) i := by
  have hr : IsOrderFor q i := ⟨hi, by simpa [hq] using hi3⟩
  simpa [hq] using hd P D hp hl q 1 (near_one P hp q) i hr

/-- The vanishing self rows give the mass equation after removing the kinetic factor. -/
private theorem mass_shell (hd : LoopSumEq) {P : Params} {D : Ct} {h : ℕ}
    (hp : Physical P) (hl : HasLowerWard D) (hh : h ≤ 3)
    (hrows : ∀ i, 1 ≤ i → i ≤ h → orderSum P D .self 1 i = 0) :
    AgreeUpTo h (massSeries D) (-withMass P .self 1 (massSeries D)) := by
  let f := withMass P .self 1 (massSeries D)
  have hf : f 0 = 0 := insertMass_zero P .self 1 (massSeries D)
  have hk : kineticSeries D 0 = 1 := by simp [kineticSeries, unitCoefficients, countertermCoeff]
  have hreplace : AgreeUpTo 3 (convolution (vertexSeries D) f) (convolution (kineticSeries D) f) :=
      by
    rw [conv_comm (vertexSeries D) f, conv_comm (kineticSeries D) f]
    exact conv_congr_right_of_zero hf (fun _ hi => vertex_agrees hl hi)
  have hmass : AgreeUpTo h (convolution (kineticSeries D) (-f)) (insertionSeries D) := by
    intro i hi
    rw [conv_neg_right]
    by_cases hz : i = 0
    · subst i
      simp [conv_zero, hf, insertionSeries, countertermCoeff]
    · have hi₁ : 1 ≤ i := by omega
      have hloop := loops_at_one hd hp hl (q := .self) (by decide) hi₁ (hi.trans hh)
      have hsum : insertionSeries D i + convolution (vertexSeries D) f i = 0 := by
        simpa only [orderSum, treeValue, hloop, Complex.ofReal_one, one_mul, insertionSeries,
            Pi.sub_apply]
          using hrows i hi₁ hi
      rw [hreplace i (hi.trans hh)] at hsum
      linear_combination -hsum
  exact fun i hi => (undo_conv_left (hh.trans (by decide)) hk hmass i hi).symm

/-- The charge tree supplies the unit term of the normalized charge series. -/
private theorem charge_shell (hd : LoopSumEq) {P : Params} {D : Ct} {h : ℕ}
    (hp : Physical P) (hl : HasLowerWard D) (hh : h ≤ 3)
    (hrows : ∀ i, 1 ≤ i → i ≤ h → orderSum P D .charge 1 i = 0) :
    AgreeUpTo h (convolution (vertexSeries D) (chargeSeries P (massSeries D))) unitCoefficients :=
        by
  intro i hi
  rw [chargeSeries, conv_add_right, conv_unit]
  by_cases hz : i = 0
  · subst i
    simp [unitCoefficients, vertexSeries, countertermCoeff, conv_zero, insertMass_zero]
  · have hi₁ : 1 ≤ i := by omega
    have hloop := loops_at_one hd hp hl (q := .charge) (by decide) hi₁ (hi.trans hh)
    simpa only [orderSum, treeValue, hloop, unitCoefficients, ite_eq_right hz] using hrows i hi₁ hi

/-- The mass series solves the mass condition, and `1 + δ₁` is the inverse of the charge series,
through order `h`; from the statements it depends on. -/
theorem massSeries_equation_of : ∀ h, IsShellOrder h → HasLowerWardOfConditions →
    OrderSumEqZero h → LoopSumEq → MassSeriesEquation h := by
  intro h hh h0 h3 hd P D hp hj
  have hl := lower_of_jets h0 hp hj
  have hbound := budget_le_three hh
  have hrows := h3 P D hp hj
  exact ⟨mass_shell hd hp hl hbound (fun i hi hi' => (hrows i hi hi').1),
    charge_shell hd hp hl hbound (fun i hi hi' => (hrows i hi hi').2)⟩

/-- Agreement below degree `n` is preserved by taking powers. -/
private theorem power_congr_below {n : ℕ} {a b : Coefficients} (hab : ∀ i < n, a i = b i)
    (d : ℕ) : ∀ i < n, convolutionPower a d i = convolutionPower b d i := by
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hi
    exact conv_congr (n := i) (fun j hj => hab j (hj.trans_lt hi))
      (fun j hj => ih j (hj.trans_lt hi)) i le_rfl

/-- Each jet raises the degree of agreement by one after mass substitution. -/
private theorem insertMass_agrees {n : ℕ} (P : Params) (q : Projection) (z : ℝ) {a b : Coefficients}
    (hab : ∀ i < n, a i = b i) : AgreeUpTo n (withMass P q z a) (withMass P q z b) := by
  intro i hi
  simp only [withMass, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact conv_congr_right_of_zero (jet_zero P q z d) (power_congr_below hab d) i hi

/-- If two mass series agree below the index `n`, the self-energies with these series agree up to
`n`. -/
theorem withMass_congr : WithMassCongr := by
  intro P _ a b n _ hab
  exact insertMass_agrees P .self 1 hab

/-- The charge series agrees through degree `n` when its mass inputs do. -/
private theorem charge_agrees {n : ℕ} (P : Params) {a b : Coefficients}
    (hab : AgreeUpTo n a b) : AgreeUpTo n (chargeSeries P a) (chargeSeries P b) := by
  have h := insertMass_agrees (n := n) P .charge 1 (fun i hi => hab i hi.le)
  intro i hi
  simp only [chargeSeries, Pi.add_apply, h i hi]

/-- The counterterms of the open line in terms of the words: `δ₁ = δ₂` at the first two levels, the
mass series is `bareMassSeries`, and `1 + δ₁` is the inverse of the charge series; from the
statements it depends on. -/
theorem series_eq_of_conditions_of : ∀ h, IsShellOrder h → HasLowerWardOfConditions →
    MassSeriesEquation h → BareMassSeriesUnique → SeriesEqOfConditions h := by
  intro h hh h0 h4 h5 P D hp hj
  have hbound := budget_le_three hh
  obtain ⟨hm, hz⟩ := h4 P D hp hj
  have hmass := h5 P hp h hbound (massSeries D) hm
  refine ⟨lower_of_jets h0 hp hj, hmass, ?_⟩
  have hcharge := charge_agrees P hmass
  have hfixed : AgreeUpTo h (convolution (chargeSeries P (bareMassSeries P)) (vertexSeries D))
      unitCoefficients := by
    rw [conv_comm (chargeSeries P (bareMassSeries P)) (vertexSeries D)]
    intro i hi
    exact (conv_congr (fun _ _ => rfl) hcharge i hi).symm.trans (hz i hi)
  have hnorm : chargeSeries P (bareMassSeries P) 0 = 1 := by simp [chargeSeries, unitCoefficients,
      insertMass_zero]
  intro i hi
  have hinv := undo_conv_left (hbound.trans (by decide)) hnorm hfixed i hi
  rw [conv_comm unitCoefficients, conv_unit] at hinv
  exact hinv

end

end QED.FourLoop.GroupV.Link
