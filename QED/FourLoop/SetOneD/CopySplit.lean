/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
public import QED.FourLoop.SetOneD.CopyNone
public import QED.FourLoop.SetOneD.ElectronMeasure

/-!
# The density as a sum over the flavours

`splitFlavours` proves `SplitFlavours`: the density of the polarization with a single closed loop is
the sum over the electron and its Pauli-Villars copies of `copyDensity`, in the units of each
flavour. For the loops without photons this uses that the subtracted integrand of one flavour is
integrable (`noneRest_integrable`), although its first coefficient alone is not.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron
open scoped Pointwise

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

/-! ### The subtracted loops as integrals -/

theorem subtracted_expansion {ι A : Type} [Fintype ι] [MeasurableSpace A] {μ : Measure A}
    {T : ℝ → ℝ} {r : ι → A → ℝ} {q : ι → Fin 4 → A → ℝ} (h : Expansion μ T r q) (h0 : T 0 = 0)
    {s : ℝ} (hs : 0 < s) :
    subtracted T s = (∑ i, ∫ α, expRest (r i α) (fun k => q i k α) s ∂μ) / s := by
  have e := ((expansionStatement _ _ _ _ _ _ h).2.2.2 √s).2
  rw [h0, sub_zero, Real.sq_sqrt hs.le] at e
  rw [← e, subtracted]
  field_simp

section Rest

variable {A : Type} [MeasurableSpace A] {μ : Measure A} {r : A → ℝ} {q : Fin 4 → A → ℝ}

theorem rest_integrable (hm : AEStronglyMeasurable r μ) (hr : ∀ᵐ α ∂μ, 0 ≤ r α)
    (hq : ∀ k, Integrable (q k) μ) (hrq : ∀ k, Integrable (fun α => r α * q k α) μ) {z : ℝ}
    (hz : 0 ≤ z) : Integrable (fun α => expRest (r α) (fun k => q k α) z) μ := by
  simp only [expRest_eq]
  exact ((curve_integrable hm hr hq hrq hz).sub (hq 0)).sub
    ((slope_integrable hq hrq).const_mul _)

end Rest

theorem wordRest_integrable {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) {t : Fin 2 → ℝ}
    (ht : ∀ i, 0 < t i) {z : ℝ} (hz : 0 ≤ z) : IntegrableOn (wordRest l t z) (posT 6) := by
  refine rest_integrable (q := fun k α => wordCoeff l t α k) (rate_meas l t).aestronglyMeasurable ?_
    (fun k => ?_) (fun k => ?_) hz
  · filter_upwards [ae_restrict_mem (measurableSet_posT 6)] with α hα using (rate_bounds l ht hα).1
  · simpa only [pow_zero, one_mul, IntegrableOn]
      using coeff_integrable hl ht (j := 0) (by norm_num) k
  · simpa only [pow_one, IntegrableOn] using coeff_integrable hl ht (j := 1) le_rfl k

theorem photonRest_integrable {l : List (Letter 1)} (hl : l ∈ loopWords 1 1) {t : Fin 1 → ℝ}
    (ht : ∀ i, 0 < t i) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun α => expRest (massRate l t α) (massCoeff l t α) z) (posT 5) := by
  refine rest_integrable (q := fun k α => massCoeff l t α k)
    (photonRate_meas l t).aestronglyMeasurable ?_ (fun k => ?_) (fun k => ?_) hz
  · filter_upwards [ae_restrict_mem (measurableSet_posT 5)] with α hα
      using (photonRate_bounds l ht hα).1
  · simpa only [pow_zero, one_mul, IntegrableOn]
      using photonCoeff_integrable hl ht (j := 0) (by norm_num) k
  · simpa only [pow_one, IntegrableOn] using photonCoeff_integrable hl ht (j := 1) le_rfl k

/-- `rest_units` at the squared external momentum `s`. -/
theorem rest_scaled {M : ℝ} (hM : 0 < M) (C r : ℝ) (q : Fin 4 → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    expRest (r / M ^ 2) (fun k => C * (q k / (M ^ 2) ^ (k : ℕ))) s =
      C * expRest r q (s / M ^ 2) := by
  have h := rest_units hM.ne' C r q √s
  rwa [div_pow, Real.sq_sqrt hs] at h

/-! ### The three kinds of loops -/

variable {X : Params} {s : ℝ}

theorem mass_pos (hX : Regulated X) (f : Fields) : 0 < relMass X f :=
  lt_of_lt_of_le one_pos (relMass_ge hX f)

theorem two_flavours (hX : Regulated X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    subtracted (loopTensor X 2 0 ![a, b]) s = ∑ f, (flavors X).coeff f * ((relMass X f ^ 2) ^ 2 *
      twoPart (relMass X f ^ 2 * a, relMass X f ^ 2 * b) (s / relMass X f ^ 2)) := by
  have ht : ∀ i, 0 < (![a, b] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨ha, hb⟩
  rw [subtracted_expansion (twoPhotonExpansion X hX _ ht)
    (vanishStatement X hX 2 0 (by simp) _ ht) hs, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hM := mass_pos hX f
  have hM2 : 0 < relMass X f ^ 2 := by positivity
  have et : (fun j => relMass X f ^ 2 * (![a, b] : Fin 2 → ℝ) j) =
      ![relMass X f ^ 2 * a, relMass X f ^ 2 * b] := by
    funext j
    fin_cases j <;> rfl
  have ht' : ∀ i, 0 < (![relMass X f ^ 2 * a, relMass X f ^ 2 * b] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨mul_pos hM2 ha, mul_pos hM2 hb⟩
  simp only [twoRate, twoCoeff, rest_scaled hM _ _ _ hs.le, integral_const_mul, et]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (loopWords 2 0) fun l => ∫ α in posT 6,
    expRest (wordRate l ![relMass X f ^ 2 * a, relMass X f ^ 2 * b] α)
      (fun k => wordCoeff l ![relMass X f ^ 2 * a, relMass X f ^ 2 * b] α k) (s / relMass X f ^ 2),
    twoPart, integral_const_mul, integral_finsetSum _ fun l hl =>
      wordRest_integrable hl ht' (div_pos hs hM2).le]
  simp only [wordRest]
  field_simp

theorem one_flavours (hX : Regulated X) {a : ℝ} (ha : 0 < a) (hs : 0 < s) :
    subtracted (loopTensor X 1 1 ![a]) s = ∑ f, (flavors X).coeff f * (relMass X f ^ 2 *
      onePart (relMass X f ^ 2 * a) (s / relMass X f ^ 2)) := by
  have ht : ∀ i, 0 < (![a] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  rw [subtracted_expansion (onePhotonExpansion X hX _ ht)
    (vanishStatement X hX 1 1 (by simp) _ ht) hs, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hM := mass_pos hX f
  have hM2 : 0 < relMass X f ^ 2 := by positivity
  have et : (fun j => relMass X f ^ 2 * (![a] : Fin 1 → ℝ) j) = ![relMass X f ^ 2 * a] := by
    funext j
    fin_cases j
    rfl
  have ht' : ∀ i, 0 < (![relMass X f ^ 2 * a] : Fin 1 → ℝ) i :=
    Fin.forall_fin_one.mpr (mul_pos hM2 ha)
  simp only [oneRate, oneCoeff, rest_scaled hM _ _ _ hs.le, integral_const_mul, et]
  rw [← Finset.mul_sum, Finset.sum_coe_sort (loopWords 1 1) fun l => ∫ α : Fin 5 → ℝ in posT 5,
    expRest (massRate l ![relMass X f ^ 2 * a] α)
      (fun k => massCoeff l ![relMass X f ^ 2 * a] α k) (s / relMass X f ^ 2),
    onePart, integral_const_mul, integral_finsetSum _ fun l hl =>
      photonRest_integrable hl ht' (div_pos hs hM2).le]
  field_simp

theorem posT_smul {n : ℕ} {c : ℝ} (hc : 0 < c) : c • posT n = posT n := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp [posT, hc]

/-- Scaling of all electron parameters. -/
theorem scale_params {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IntegrableOn F (posT n)) {c : ℝ}
    (hc : 0 < c) : IntegrableOn (fun α => F fun i => c * α i) (posT n) ∧
      ∫ α in posT n, F (fun i => c * α i) = (c ^ n)⁻¹ * ∫ α in posT n, F α := by
  have e (α : Fin n → ℝ) : (fun i => c * α i) = c • α := rfl
  simp only [e]
  have hS := measurableSet_posT n
  constructor
  · have h : Integrable (fun α => (posT n).indicator F (c • α)) volume :=
      (integrable_comp_smul_iff volume _ hc.ne').mpr ((integrable_indicator_iff hS).mpr hF)
    refine (integrable_indicator_iff hS).mp (h.congr (ae_of_all _ fun α => ?_))
    have hm : c • α ∈ posT n ↔ α ∈ posT n := by
      conv_lhs => rw [← posT_smul hc]
      exact smul_mem_smul_set_iff₀ hc.ne' _ _
    by_cases ht : α ∈ posT n
    · simp only [indicator_of_mem ht, indicator_of_mem (hm.mpr ht)]
    · simp only [indicator_of_notMem ht, indicator_of_notMem fun h => ht (hm.mp h)]
  · rw [Measure.setIntegral_comp_smul_of_pos volume F (posT n) hc, posT_smul hc]
    simp only [Module.finrank_fin_fun, smul_eq_mul]

theorem rest_sum {ι : Type} [Fintype ι] (r C : ℝ) (A : ι → ℝ) (q : ι → Fin 4 → ℝ) (z : ℝ) :
    expRest r (fun k => C * ∑ f, A f * q f k) z = C * ∑ f, A f * expRest r (q f) z := by
  simp only [expRest, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem none_flavours (hX : Regulated X) {r : ℕ} (hr : r = 1 ∨ r = 2)
    (hs : 0 < s) : subtracted (loopTensor X 0 r ![]) s =
      ∑ f, (flavors X).coeff f * nonePart r (s / relMass X f ^ 2) := by
  have hmem : (0, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)] := by rcases hr with rfl | rfl <;> simp
  have hm : r + 2 ≤ 6 := by omega
  have hM (f : Fields) := mass_pos hX f
  have hM2 (f : Fields) : 0 < relMass X f ^ 2 := pow_pos (hM f) 2
  let F (l : List (Letter 0)) (f : Fields) (α : Fin (r + 2) → ℝ) : ℝ :=
    expRest (massRate l ![] α) (massCoeff l ![] α) (s / relMass X f ^ 2)
  have hF (l) (hl : l ∈ loopWords 0 r) (f : Fields) : IntegrableOn (F l f) (posT (r + 2)) :=
    noneRest_integrable r hr l hl _ (div_pos hs (hM2 f)).le
  have e (l : List (Letter 0)) (α : Fin (r + 2) → ℝ) :
      expRest (massRate l ![] α) (fun k => noneCoeff X r l k α) s =
        (-1) ^ r / 3 * ∑ f, (flavors X).coeff f * relMass X f ^ (2 * (r + 3)) *
          F l f fun i => relMass X f ^ 2 * α i := by
    simp only [noneCoeff]
    rw [rest_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    have h := rest_scaled (hM f) 1 (massRate l ![] fun i => relMass X f ^ 2 * α i)
      (massCoeff l ![] fun i => relMass X f ^ 2 * α i) hs.le
    rw [massRate_smul l hm (hM2 f).ne', mul_div_cancel_left₀ _ (hM2 f).ne'] at h
    simp only [one_mul] at h
    rw [h, ← massRate_smul l hm (hM2 f).ne']
  have key (l) (hl : l ∈ loopWords 0 r) :
      ∫ α in posT (r + 2), expRest (massRate l ![] α) (fun k => noneCoeff X r l k α) s =
        (-1) ^ r / 3 * ∑ f, (flavors X).coeff f * relMass X f ^ 2 * ∫ α in posT (r + 2),
          F l f α := by
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun f _ =>
      ((scale_params (hF l hl f) (hM2 f)).1.const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    have h0 := (hM f).ne'
    rw [integral_const_mul, (scale_params (hF l hl f) (hM2 f)).2, ← pow_mul,
      show 2 * (r + 3) = 2 + 2 * (r + 2) by ring, pow_add]
    field_simp
  rw [subtracted_expansion (noPhotonExpansion X hX r hr)
    (vanishStatement X hX 0 r hmem _ fun i => i.elim0) hs,
    Finset.sum_coe_sort (loopWords 0 r) fun l => ∫ α in posT (r + 2),
      expRest (massRate l ![] α) (fun k => noneCoeff X r l k α) s,
    Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [nonePart, integral_const_mul, integral_finsetSum _ fun l hl => hF l hl f,
    ← Finset.mul_sum]
  have h0 := (hM f).ne'
  field_simp

/-! ### The density -/

/-- **The density as a sum over the flavours.** -/
theorem splitFlavours : SplitFlavours := by
  intro X hX t ht s hs
  have h2 : ∀ i, 0 < (![t.1, t.2] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨ht.1, ht.2⟩
  have hr := ((subtractedStatement X hX _ h2).2.2 √s).2
  rw [Real.sq_sqrt hs.le] at hr
  have e : (∫ α in posT 6, twoRest X ![t.1, t.2] √s α) / s =
      subtracted (loopTensor X 2 0 ![t.1, t.2]) s := by
    rw [← hr, subtracted]
    field_simp
  rw [splitStatement X hX t ht s hs, e, two_flavours hX ht.1 ht.2 hs, one_flavours hX ht.1 hs,
    one_flavours hX ht.2 hs, none_flavours hX (Or.inl rfl) hs,
    none_flavours hX (Or.inr rfl) hs]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h0 : relMass X f ^ 2 ≠ 0 := (pow_pos (mass_pos hX f) 2).ne'
  generalize relMass X f ^ 2 = x at h0 ⊢
  have e3 (a : ℝ) : x * a / x = a := mul_div_cancel_left₀ a h0
  simp only [copyDensity, shift, shiftTwo, e3]
  field_simp

end

end QED.FourLoop.QuenchedLoop.Copies
end
