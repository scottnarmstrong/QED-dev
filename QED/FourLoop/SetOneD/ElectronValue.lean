/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLeg
public import QED.FourLoop.SetOneD.ElectronMean
public import QED.FourLoop.SetOneD.TraceProof
public import QED.FourLoop.SetOneD.ValueUnits
public import QED.FourLoop.SetOneD.TraceComponent
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with two photons in the parameters of the electron lines

`loopTensor_two` proves `LoopTensorTwo`: the loops with two photons at fixed photon parameters are a
finite sum of integrals over the parameters of the six electron lines, with integrands that are
explicit and integrable. The proof splits the integral over the loop momenta into the integrals of
the single flavours and words, each of which converges absolutely by `word_integrable`.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open scoped Matrix

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Scaling -/

/-- **Scaling to electron mass one.** -/
theorem scalingStatement : ScalingStatement := by
  intro a l hl t M κ hM
  have hM0 : M ≠ 0 := hM.ne'
  have hc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
  let F : Vec × (Fin 2 → Vec) → ℂ := fun z =>
    (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) * wordTraceAt a M z.1 ![0, κ, 0, 0] z.2 l
  have : (volume : Measure Vec).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Fin 2 → Vec)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Vec × (Fin 2 → Vec))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h := Measure.integral_comp_smul (volume : Measure (Vec × (Fin 2 → Vec))) F M
  have hr : Module.finrank ℝ (Vec × (Fin 2 → Vec)) = 12 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  have hF (z : Vec × (Fin 2 → Vec)) : F (M • z) = ((M : ℂ)⁻¹) ^ 6 *
      ((Real.exp (-∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ / M, 0, 0] z.2 l) := by
    have hk : (![0, κ, 0, 0] : Vec) = M • ![0, κ / M, 0, 0] := by
      funext i
      fin_cases i <;> simp [mul_div_cancel₀, hM0]
    have h1 := Euclid.trace_scale a hM0 hl 1 z.1 ![0, κ / M, 0, 0] z.2
    rw [mul_one, ← hk] at h1
    have h2 : ∑ i, t i * ∑ j, (M • z).2 i j ^ 2 = ∑ i, M ^ 2 * t i * ∑ j, z.2 i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [F]
    rw [h2, Prod.smul_fst, Prod.smul_snd, h1]
    ring
  simp only [hF] at h
  rw [integral_const_mul, hr, abs_of_pos (by positivity), Complex.real_smul] at h
  change ∫ z, F z = _
  set A := ∫ z, F z
  push_cast at h ⊢
  field_simp at h ⊢
  rw [h]

/-! ### The matrix of the lines -/

theorem posDef_word (l : List (Letter 2)) {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {α : Fin 6 → ℝ}
    (hα : α ∈ posT 6) : (gMat (lineRow l) (lineParam t α)).PosDef := by
  have hα' : ∀ i, 0 < α i := hα
  have hβ (i : Fin 9) : 0 ≤ lineParam t α i := by
    fin_cases i
    · exact (hα' 0).le
    · exact (hα' 1).le
    · exact (hα' 2).le
    · exact (hα' 3).le
    · exact (hα' 4).le
    · exact (hα' 5).le
    · exact (ht 0).le
    · exact (ht 1).le
    · exact le_rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun a c => ?_)
    fun x hx => ?_
  · simp only [gMat, Matrix.of_apply, star_trivial, mul_comm]
  have e : star x ⬝ᵥ gMat (lineRow l) (lineParam t α) *ᵥ x =
      ∑ i, lineParam t α i * (∑ a, (lineRow l i a : ℝ) * x a) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Fin.sum_univ_three,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have key : ∃ i, 0 < lineParam t α i ∧ ∑ a, (lineRow l i a : ℝ) * x a ≠ 0 := by
    by_cases h1 : x 1 = 0
    · by_cases h2 : x 2 = 0
      · refine ⟨0, hα' 0, ?_⟩
        have h0 : x 0 ≠ 0 := fun h0 => hx (by funext a; fin_cases a <;> assumption)
        simpa [lineRow, Fin.sum_univ_three, h1, h2] using h0
      · exact ⟨7, ht 1, by simpa [lineRow, Fin.sum_univ_three] using h2⟩
    · exact ⟨6, ht 0, by simpa [lineRow, Fin.sum_univ_three] using h1⟩
  obtain ⟨i, h1, h2⟩ := key
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hβ j) (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos h1 (by positivity)⟩

/-! ### The numerators -/

theorem dotE_le (v w : Vec) : |dotE v w| ≤ √(dotE v v + 1) * √(dotE w w + 1) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  rw [← dotE_self, ← dotE_self] at h
  have hv : 0 ≤ dotE v v := (sq_nonneg _).trans (norm_sq_le v)
  have hw : 0 ≤ dotE w w := (sq_nonneg _).trans (norm_sq_le w)
  rw [← Real.sqrt_mul (by linarith)]
  refine Real.abs_le_sqrt (h.trans ?_)
  exact mul_le_mul (by linarith) (by linarith) hw (by linarith)

theorem pairs_le (v : Fin 9 → Vec) (P : List (Fin 9 × Fin 9)) : |pairProduct v P| ≤
    ((P.flatMap fun p => [p.1, p.2]).map fun i => √(dotE (v i) (v i) + 1)).prod := by
  induction P with
  | nil => simp [pairProduct]
  | cons p P ih =>
    rw [pairProduct, List.map_cons, List.prod_cons, abs_mul]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
    rw [← mul_assoc]
    exact mul_le_mul (dotE_le _ _) ih (abs_nonneg _) (by positivity)

/-- A product of scalar products in which each electron line occurs at most once grows at most
linearly in the momentum of every electron line. -/
theorem pairProduct_le (v : Fin 9 → Vec) {P : List (Fin 9 × Fin 9)}
    (hn : (P.flatMap fun p => [p.1, p.2]).Nodup) (hP : ∀ p ∈ P, p.1 < 6 ∧ p.2 < 6) :
    |pairProduct v P| ≤ ∏ i : Fin 9 with i < 6, √(dotE (v i) (v i) + 1) := by
  refine (pairs_le v P).trans ?_
  rw [← List.prod_toFinset _ hn]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (fun i hi => ?_) (fun _ _ => Real.sqrt_nonneg _)
    fun i _ _ => ?_
  · rw [List.mem_toFinset, List.mem_flatMap] at hi
    obtain ⟨p, hp, h⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP p hp).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP p hp).2⟩
  · rw [Real.one_le_sqrt]
    linarith [(sq_nonneg _).trans (norm_sq_le (v i))]

theorem lineMom_cont (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (κ : ℝ) (i : Fin 9) :
    Continuous fun ℓ => lineMom L e κ ℓ i := by
  unfold lineMom
  fun_prop

theorem pairProduct_cont (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (κ : ℝ)
    (P : List (Fin 9 × Fin 9)) : Continuous fun ℓ => pairProduct (lineMom L e κ ℓ) P := by
  unfold pairProduct
  refine continuous_list_prod _ fun p _ => ?_
  have h1 := lineMom_cont L e κ p.1
  have h2 := lineMom_cont L e κ p.2
  unfold dotE
  fun_prop

/-- The numerator of the word `l`. -/
def numerator (l : List (Letter 2)) (κ : ℝ) (ℓ : Fin 3 → Vec) : ℝ :=
  tableSum l (pairProduct (lineMom (lineRow l) (lineExt l) κ ℓ))

theorem numerator_cont (l : List (Letter 2)) (κ : ℝ) : Continuous (numerator l κ) := by
  unfold numerator tableSum
  exact continuous_list_sum _ fun r _ => continuous_const.mul (pairProduct_cont _ _ κ r.2)

theorem numerator_le {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) (κ : ℝ) (ℓ : Fin 3 → Vec) :
    let v := lineMom (lineRow l) (lineExt l) κ
    |numerator l κ ℓ| ≤ ((traceTable l).map fun r => |(r.1 : ℝ)|).sum *
      ∏ i : Fin 9 with i < 6, √(dotE (v ℓ i) (v ℓ i) + 1) := by
  intro v
  have h (T : List (ℤ × List (Fin 9 × Fin 9))) (hT : ∀ r ∈ T, r ∈ traceTable l) :
      |(T.map fun r => (r.1 : ℝ) * pairProduct (v ℓ) r.2).sum| ≤
        (T.map fun r => |(r.1 : ℝ)|).sum *
          ∏ i : Fin 9 with i < 6, √(dotE (v ℓ i) (v ℓ i) + 1) := by
    induction T with
    | nil => simp
    | cons r T ih =>
      obtain ⟨_, h2, h3⟩ := (traceTable_spec l hl).2 r (hT r List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons, add_mul]
      refine (abs_add_le _ _).trans
        (add_le_add ?_ (ih fun s hs => hT s (List.mem_cons_of_mem r hs)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (pairProduct_le _ h2 h3) (abs_nonneg _)
  exact h _ fun _ hr => hr

/-! ### A single word -/

/-- The Gaussian integral of the numerator of a word. -/
theorem numerator_integral {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) {t : Fin 2 → ℝ}
    (ht : ∀ i, 0 < t i) (κ : ℝ) {α : Fin 6 → ℝ} (hα : α ∈ posT 6) :
    let v := lineMom (lineRow l) (lineExt l) κ
    Real.exp (-∑ i, α i) * ∫ ℓ : Fin 3 → Vec, numerator l κ ℓ *
      Real.exp (-∑ i, lineParam t α i * dotE (v ℓ i) (v ℓ i)) =
        Real.pi ^ 6 * wordDensity l t κ α := by
  intro v
  set β := lineParam t α with hβ
  set W : (Fin 3 → Vec) → ℝ := fun ℓ => Real.exp (-∑ i, β i * dotE (v ℓ i) (v ℓ i)) with hW
  set G := Real.pi ^ 6 * ((gU (lineRow l) β)⁻¹ ^ 2 *
    Real.exp (-(κ ^ 2 * rad (lineRow l) (lineExt l) β))) with hG
  set m := pairMean (cov (lineRow l) β) (mean (lineRow l) (lineExt l) β) (κ ^ 2) with hm
  have hA := posDef_word l ht hα
  have h (T : List (ℤ × List (Fin 9 × Fin 9))) (hT : ∀ r ∈ T, r ∈ traceTable l) :
      Integrable (fun ℓ => (T.map fun r => (r.1 : ℝ) * pairProduct (v ℓ) r.2).sum * W ℓ) ∧
      ∫ ℓ, (T.map fun r => (r.1 : ℝ) * pairProduct (v ℓ) r.2).sum * W ℓ =
        G * (T.map fun r => (r.1 : ℝ) * m r.2).sum := by
    induction T with
    | nil => simp
    | cons r T ih =>
      obtain ⟨i1, i2⟩ := ih fun s hs => hT s (List.mem_cons_of_mem r hs)
      obtain ⟨g1, g2⟩ := gaussStatement (lineRow l) (lineExt l) β hA κ r.2
        ((traceTable_spec l hl).2 r (hT r List.mem_cons_self)).1
      have e : (fun ℓ => ((r :: T).map fun r => (r.1 : ℝ) * pairProduct (v ℓ) r.2).sum * W ℓ) =
          fun ℓ => (r.1 : ℝ) * (pairProduct (v ℓ) r.2 * W ℓ) +
            (T.map fun r => (r.1 : ℝ) * pairProduct (v ℓ) r.2).sum * W ℓ := by
        funext ℓ
        rw [List.map_cons, List.sum_cons]
        ring
      rw [e]
      refine ⟨(g1.const_mul _).add i1, ?_⟩
      rw [integral_add (g1.const_mul _) i1, integral_const_mul, i2, List.map_cons, List.sum_cons]
      refine (congrArg (fun y => (r.1 : ℝ) * y + _) g2).trans ?_
      ring
  have h1 := (h _ fun _ hr => hr).2
  change Real.exp (-∑ i, α i) * ∫ ℓ, tableSum l (pairProduct (v ℓ)) * W ℓ = _
  refine (congrArg _ h1).trans ?_
  rw [wordDensity]
  simp only [← hβ]
  rw [sub_eq_add_neg, Real.exp_add, hG]
  change _ = Real.pi ^ 6 * ((gU (lineRow l) β)⁻¹ ^ 2 * _ * (List.map _ (traceTable l)).sum)
  ring

theorem wordDensity_integrable {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) {t : Fin 2 → ℝ}
    (ht : ∀ i, 0 < t i) (κ : ℝ) : IntegrableOn (wordDensity l t κ) (posT 6) := by
  obtain ⟨_, h, _⟩ := schwingerStatement l hl t ht κ (numerator l κ) (numerator_cont l κ)
    ⟨_, numerator_le hl κ⟩
  have h1 : IntegrableOn (fun α => Real.pi ^ 6 * wordDensity l t κ α) (posT 6) :=
    IntegrableOn.congr_fun h (fun α hα => numerator_integral hl ht κ hα) (measurableSet_posT 6)
  have h2 := h1.const_mul (Real.pi ^ 6)⁻¹
  refine h2.congr (ae_of_all _ fun α => ?_)
  simp only
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- **The trace of a single word** at electron mass one, integrated over the loop momenta. -/
theorem word_integral {l : List (Letter 2)} (hl : l ∈ loopWords 2 0) {t : Fin 2 → ℝ}
    (ht : ∀ i, 0 < t i) (κ : ℝ) :
    ∑ a, (Minkowski.metric a a : ℂ) * ∫ z : Vec × (Fin 2 → Vec),
      ((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l =
      ((-4 * Real.pi ^ 6 * ∫ α in posT 6, wordDensity l t κ α : ℝ) : ℂ) := by
  obtain ⟨_, _, h⟩ := schwingerStatement l hl t ht κ (numerator l κ) (numerator_cont l κ)
    ⟨_, numerator_le hl κ⟩
  rw [setIntegral_congr_fun (measurableSet_posT 6)
    (fun α hα => numerator_integral hl ht κ hα), integral_const_mul] at h
  rw [mul_assoc, ← h, ← integral_const_mul, ← integral_complex_ofReal]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (word_integrable le_rfl a (words_two l hl).1
    (words_two l hl).2 (by norm_num) ht κ).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h1 := Trace.traceStatement l hl z.1 z.2 κ
  have e : ∑ a, (Minkowski.metric a a : ℂ) *
      (((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l) =
      ((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only
  rw [e, h1, ← Complex.ofReal_mul]
  congr 1
  simp only [numerator, Prod.mk.eta]
  ring

/-! ### The sum over the words and the flavours -/

/-- **The loops with two photons in the parameters of the electron lines.** For every word the
integrand is integrable. -/
theorem loopTensor_two : LoopTensorTwo := by
  intro X hX t ht κ hκ
  have hM (f : Fields) : 0 < relMass X f := lt_of_lt_of_le one_pos (relMass_ge hX f)
  have ht' (f : Fields) (i : Fin 2) : 0 < relMass X f ^ 2 * t i :=
    mul_pos (pow_pos (hM f) 2) (ht i)
  refine ⟨fun f l hl => wordDensity_integrable hl (ht' f) _, ?_⟩
  rw [← loopTensorAt_two, Trace.component_third X t κ (leg_vanishes hX (by simp) ht hκ)]
  have hI (a : Fin 4) : ∫ z, loopIntegrandAt a X 2 0 t κ z = ∑ f, ((flavors X).coeff f : ℂ) *
      ((relMass X f : ℂ) ^ 6 * ∑ l ∈ loopWords 2 0, ∫ z : Vec × (Fin 2 → Vec),
        ((Real.exp (-∑ i, relMass X f ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
          wordTraceAt a 1 z.1 ![0, κ / relMass X f, 0, 0] z.2 l) := by
    have hw (f : Fields) (l) (hl : l ∈ loopWords 2 0) := word_integrable (relMass_ge hX f) a
      (words_two l hl).1 (words_two l hl).2 (by norm_num) ht κ
    rw [loopIntegrand_words, integral_finsetSum _ fun f _ =>
      (integrable_finsetSum _ fun l hl => hw f l hl).const_mul _]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun l hl => hw f l hl, pow_zero, mul_one]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => scalingStatement a l hl t _ κ (hM f)
  have hS : ∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 2 0 t κ z =
      ((-4 * Real.pi ^ 6 * ∑ f, (flavors X).coeff f * (relMass X f ^ 6 * ∑ l ∈ loopWords 2 0,
        ∫ α in posT 6, wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α) :
          ℝ) : ℂ) := by
    simp only [hI, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := congrArg (fun y => ((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 6 * y)
      (word_integral hl (ht' f) (κ / relMass X f))
    simp only [Finset.mul_sum] at h
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans ?_)
    · ring
    · push_cast
      ring
  have hR : ∑ a, Minkowski.metric a a * loopTensorAt a X 2 0 t κ =
      -((2 : ℝ) * (4 * Real.pi ^ 2) ^ 3)⁻¹ *
        (∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 2 0 t κ z).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_ofReal_mul, loopTensorAt]
    norm_num [Nat.factorial]
    ring
  rw [hR, hS, Complex.ofReal_re]
  simp only [wordSum]
  have hp := Real.pi_ne_zero
  rw [show ∑ f, (flavors X).coeff f * relMass X f ^ 6 * (1 / 96 * ∑ l ∈ loopWords 2 0,
      ∫ α in posT 6, wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α) =
    1 / 96 * ∑ f, (flavors X).coeff f * (relMass X f ^ 6 * ∑ l ∈ loopWords 2 0,
      ∫ α in posT 6, wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring]
  generalize ∑ f, (flavors X).coeff f * (relMass X f ^ 6 * ∑ l ∈ loopWords 2 0,
      ∫ α in posT 6, wordDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α) = S
  field_simp
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
