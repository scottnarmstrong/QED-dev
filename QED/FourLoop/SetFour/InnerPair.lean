/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerFeyn
public import QED.FourLoop.SetFour.InnerSlit
import QED.ChainProof.SetCMainBFub
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Group IV(d): one order of the loop at a positive prescription

`integral_pair`: for real Minkowski line momenta and `ε > 0` the energy-first integral of the
difference of two masses in one order of the loop exists, and it is `i π²` times the integral of
the difference of the values `valueAt` over the Feynman parameters.

After the energy integral the integrand of the difference is bounded by `(1 + ‖L‖)⁻⁵`, uniformly in
the parameters. So the integrals over the spatial momentum and over the parameters commute, and
`ring_moment_slit` gives the value.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

section Order

variable (H : Fin 4 → Spin) (U : Fin 4 → Fin 4 → ℝ) (M M' : ℝ) {ε : ℝ}

variable (ε) in
/-- The value of one order at fixed Feynman parameters, up to a constant which cancels between two
masses. -/
noncomputable def valueAt (x : Fin 3 → ℝ) : ℂ :=
  slitValue H (fun j => numE M (realE (U j - meanR U x))) (constAt U M ε x)

theorem constAt_mem (hε : 0 < ε) (x : Fin 3 → ℝ) : constAt U M ε x ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by rw [constAt_im]; exact (neg_neg_of_pos hε).ne))

theorem continuous_top (x₀ : Fin 4) :
    Continuous fun x => numE M (realE (U x₀ - meanR U x)) :=
  continuous_numE M (continuous_realE.comp (continuous_const.sub (continuous_meanR U)))

theorem continuous_valueAt (hε : 0 < ε) : Continuous fun x => valueAt H U M ε x := by
  have hD := continuous_constAt U M ε
  have h0 (x : Fin 3 → ℝ) : constAt U M ε x ≠ 0 := slitPlane_ne_zero (constAt_mem U M hε x)
  have h1 := continuous_word H fun j => continuous_top U M j
  have h2 : Continuous fun x => ringWord₂ H fun j => numE M (realE (U j - meanR U x)) := by
    unfold ringWord₂
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun τ _ => ?_
    refine continuous_word H (S := fun l x => Function.update (Function.update (fun j =>
      numE M (realE (U j - meanR U x))) i (gammaE τ)) j (gammaE τ) l) fun l => ?_
    by_cases hl : l = j
    · subst hl
      simpa using continuous_const
    · by_cases hi : l = i
      · subst hi
        simpa [Function.update_of_ne hl] using continuous_const
      · simpa [Function.update_of_ne hl, Function.update_of_ne hi] using continuous_top U M l
  unfold valueAt slitValue
  exact ((h1.div (hD.pow 2) fun x => pow_ne_zero 2 (h0 x)).add (h2.div
    (continuous_const.mul hD) fun x => mul_ne_zero two_ne_zero (h0 x))).sub
      (((hD.clog fun x => constAt_mem U M hε x).div_const 4).mul continuous_const)

variable (ε) in
/-- The difference of two masses after the rotation. -/
noncomputable def turnedPair (x : Fin 3 → ℝ) (L : Fin 4 → ℝ) : ℂ :=
  turned H U M ε x L - turned H U M' ε x L

theorem continuous_turned (hε : 0 < ε) :
    Continuous fun p : (Fin 3 → ℝ) × (Fin 4 → ℝ) => turned H U M ε p.1 p.2 := by
  have h1 : Continuous fun p : (Fin 3 → ℝ) × (Fin 4 → ℝ) => slashE (castE p.2) := by
    unfold slashE castE
    fun_prop
  have h2 : Continuous fun p : (Fin 3 → ℝ) × (Fin 4 → ℝ) =>
      (sqE p.2 : ℂ) + constAt U M ε p.1 := by
    refine Continuous.add ?_ ((continuous_constAt U M ε).comp continuous_fst)
    unfold sqE
    fun_prop
  exact (continuous_word H fun j => ((continuous_top U M j).comp continuous_fst).sub h1).mul
    ((h2.pow 4).inv₀ fun p => pow_ne_zero 4 (denominator_ne U M hε _ _))

/-- The integral over the centred loop momentum. -/
theorem moment_pair (hε : 0 < ε) (x : Fin 3 → ℝ) :
    Integrable (turnedPair H U M M' ε x) ∧ 6 * ∫ L, turnedPair H U M M' ε x L =
      (Real.pi : ℂ) ^ 2 * (valueAt H U M ε x - valueAt H U M' ε x) :=
  ring_moment_slit H _ _ (constAt_mem U M hε x) (constAt_mem U M' hε x)

/-! ### The majorant -/

theorem entrySize_slash (L : Fin 4 → ℝ) :
    entrySize (slashE (castE L)) ≤ (∑ μ, entrySize (gammaE μ)) * ‖L‖ := by
  refine (entrySize_sum _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [entrySize_smul, castE, norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm L μ) (entrySize_nonneg _)

/-- The denominators after the rotation, uniformly in the parameters. -/
theorem turned_low (hε : 0 < ε) : ∃ c > 0, ∀ x ∈ simplex, ∀ L : Fin 4 → ℝ,
    c * (1 + ‖L‖) ^ 2 ≤ ‖(sqE L : ℂ) + constAt U M ε x‖ := by
  obtain ⟨K, hK, b⟩ := bounded_simplex (f := fun x => gapM U x + M ^ 2)
    ((continuous_gapM U).add continuous_const)
  set a : ℝ := 2 * ((1 + K) / ε + 1)
  have ha : 0 < a := by positivity
  refine ⟨a⁻¹, by positivity, fun x hx L => ?_⟩
  have h1 := low_im hε (r := sqE L) (b x hx)
  have h0 : 0 ≤ sqE L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg h0, ← constAt_eq] at h1
  rw [inv_mul_le_iff₀ ha, mul_assoc]
  nlinarith [lblLoop_norm_sq_le L, sq_nonneg (1 - ‖L‖)]

/-- The difference of two masses is of order five. -/
theorem turnedPair_le (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ simplex, ∀ L : Fin 4 → ℝ,
    ‖turnedPair H U M M' ε x L‖ ≤ K * ((1 + ‖L‖) ^ 5)⁻¹ := by
  obtain ⟨c₁, hc₁, l₁⟩ := turned_low U M hε
  obtain ⟨c₂, hc₂, l₂⟩ := turned_low U M' hε
  have hsize (N : ℝ) : Continuous fun x => ∑ j, entrySize (numE N (realE (U j - meanR U x))) :=
    continuous_finsetSum _ fun j _ => continuous_entrySize.comp (continuous_top U N j)
  obtain ⟨B₁, hB₁, b₁⟩ := bounded_simplex (hsize M)
  obtain ⟨B₂, hB₂, b₂⟩ := bounded_simplex (hsize M')
  set G : ℝ := ∑ μ, entrySize (gammaE μ)
  have hG : 0 ≤ G := Finset.sum_nonneg fun μ _ => entrySize_nonneg _
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set B : ℝ := B₁ + B₂ + G
  have hB : 0 ≤ B := by positivity
  set P : ℝ := ∏ j, entrySize (H j)
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => entrySize_nonneg _
  set d : ℝ := entrySize (((M : ℂ) - M') • (1 : Spin))
  have hd : 0 ≤ d := entrySize_nonneg _
  have each (N : ℝ) {b : ℝ} (hb : b ≤ B₁ + B₂) (hb0 : 0 ≤ b) {x : Fin 3 → ℝ}
      (h : |∑ j, entrySize (numE N (realE (U j - meanR U x)))| ≤ b) (L : Fin 4 → ℝ) (j : Fin 4) :
      entrySize (numE N (realE (U j - meanR U x)) - slashE (castE L)) ≤ B * (1 + ‖L‖) := by
    have h1 : entrySize (numE N (realE (U j - meanR U x))) ≤ b :=
      (Finset.single_le_sum (f := fun j => entrySize (numE N (realE (U j - meanR U x))))
        (fun j _ => entrySize_nonneg _) (Finset.mem_univ j)).trans ((le_abs_self _).trans h)
    refine (entrySize_sub _ _).trans ((add_le_add h1 (entrySize_slash L)).trans ?_)
    have := norm_nonneg L
    calc b + G * ‖L‖ ≤ (B₁ + B₂) + G * ‖L‖ := by linarith
      _ ≤ _ := by
        simp only [B]
        nlinarith [mul_nonneg hB₁ this, mul_nonneg hB₂ this]
  refine ⟨P * B ^ 4 * (4 * |M ^ 2 - M' ^ 2| / c ^ 5) + 4 * (P * (d * B ^ 3)) / c ^ 4,
    by positivity, fun x hx L => ?_⟩
  have hL : 0 < 1 + ‖L‖ := by positivity
  set e := c * (1 + ‖L‖) ^ 2 with he
  have he0 : 0 < e := by positivity
  have low₁ : e ≤ ‖(sqE L : ℂ) + constAt U M ε x‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (l₁ x hx L)
  have low₂ : e ≤ ‖(sqE L : ℂ) + constAt U M' ε x‖ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (l₂ x hx L)
  have s₁ := each M (by linarith : B₁ ≤ B₁ + B₂) hB₁ (b₁ x hx) L
  have s₂ := each M' (by linarith : B₂ ≤ B₁ + B₂) hB₂ (b₂ x hx) L
  have n1 := word_entrySize_le H s₁
  have n2 := word_entrySize_sub H (d := d) s₁ s₂ fun j => le_of_eq (congrArg entrySize (by
    simp only [numE, sub_smul]
    abel))
  have n3 := norm_inv_four_sub he0 low₁ low₂
  have e3 : (sqE L : ℂ) + constAt U M ε x - ((sqE L : ℂ) + constAt U M' ε x) =
      ((M ^ 2 - M' ^ 2 : ℝ) : ℂ) := by
    simp only [constAt]
    push_cast
    ring
  rw [e3, norm_real, Real.norm_eq_abs] at n3
  have n4 : ‖(((sqE L : ℂ) + constAt U M' ε x) ^ 4)⁻¹‖ ≤ (e ^ 4)⁻¹ := by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ he0.le low₂ 4)
  have e1 : turnedPair H U M M' ε x L =
      ringWord H (fun j => numE M (realE (U j - meanR U x)) - slashE (castE L)) *
        ((((sqE L : ℂ) + constAt U M ε x) ^ 4)⁻¹ - (((sqE L : ℂ) + constAt U M' ε x) ^ 4)⁻¹) +
      (ringWord H (fun j => numE M (realE (U j - meanR U x)) - slashE (castE L)) -
        ringWord H fun j => numE M' (realE (U j - meanR U x)) - slashE (castE L)) *
          (((sqE L : ℂ) + constAt U M' ε x) ^ 4)⁻¹ := by
    simp only [turnedPair, turned]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ P * (B * (1 + ‖L‖)) ^ 4 * (4 * |M ^ 2 - M' ^ 2| / e ^ 5) :=
          mul_le_mul n1 n3 (norm_nonneg _) (by positivity)
      _ = P * B ^ 4 * (4 * |M ^ 2 - M' ^ 2| / c ^ 5) * ((1 + ‖L‖) ^ 6)⁻¹ := by
          rw [he]
          field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
          exact pow_le_pow_right₀ (by linarith [norm_nonneg L]) (by norm_num)
  · calc _ ≤ 4 * (P * (d * (B * (1 + ‖L‖)) ^ 3)) * (e ^ 4)⁻¹ :=
          mul_le_mul n2 n4 (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [he]
          field_simp

/-- The integrand of the energy, the parameters and the spatial momentum. -/
theorem pair_integrable (hε : 0 < ε) :
    Integrable (fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        turnedPair H U M M' ε p.1.2 ((Fin.cons p.2 p.1.1 : Fin 4 → ℝ) + drift U p.1.2))
      ((volume.prod (volume.restrict simplex)).prod volume) := by
  obtain ⟨K, hK, hb⟩ := turnedPair_le H U M M' hε
  have hdrift : Continuous fun x => drift U x := by
    have h := continuous_meanR U
    refine continuous_pi fun μ => Fin.cases ?_ (fun l => ?_) μ
    · simpa [drift] using continuous_const
    · simpa [drift, Function.comp_def] using (continuous_apply l.succ).comp h
  obtain ⟨T, hT, bT⟩ := bounded_simplex (f := fun x => ‖drift U x‖) hdrift.norm
  have hfin : IsFiniteMeasure (volume.restrict simplex) :=
    isFiniteMeasure_restrict.mpr isCompact_simplex.measure_lt_top.ne
  have i1 : Integrable (fun v : Fin 3 → ℝ => K * (1 + T) ^ 5 * (1 + ‖v‖) ^ (-(7 / 2 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have i2 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  refine ((i1.mul_prod (integrable_const (μ := volume.restrict simplex) (1 : ℝ))).mul_prod
    i2).mono' ?_ ?_
  · have hc : Continuous fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        (Fin.cons p.2 p.1.1 : Fin 4 → ℝ) + drift U p.1.2 := by
      refine Continuous.add (continuous_pi fun μ => ?_) (hdrift.comp (by fun_prop))
      refine Fin.cases ?_ (fun l => ?_) μ
      · simpa using continuous_snd
      · simp only [Fin.cons_succ]
        fun_prop
    have hx : Continuous fun p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ => p.1.2 := by fun_prop
    exact (((continuous_turned H U M hε).comp (hx.prodMk hc)).sub
      ((continuous_turned H U M' hε).comp (hx.prodMk hc))).aestronglyMeasurable
  · have hae : ∀ᵐ p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ
        ∂((volume.prod (volume.restrict simplex)).prod volume), p.1.2 ∈ simplex :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae
        (ae_restrict_mem measurableSet_simplex)
    filter_upwards [hae] with p hp
    obtain ⟨⟨v, x⟩, t⟩ := p
    set q : Fin 4 → ℝ := Fin.cons t v with hq
    have hs : ‖drift U x‖ ≤ T := by simpa using bT x hp
    have h1 : 1 + ‖q‖ ≤ (1 + T) * (1 + ‖q + drift U x‖) := by
      have h : ‖q‖ ≤ ‖q + drift U x‖ + ‖drift U x‖ := by
        simpa using norm_sub_le (q + drift U x) (drift U x)
      nlinarith [norm_nonneg (q + drift U x)]
    have hv : ‖v‖ ≤ ‖q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => by
      simpa [hq] using norm_le_pi_norm q l.succ
    have ht : ‖t‖ ≤ ‖q‖ := by simpa [hq] using norm_le_pi_norm q 0
    have hq0 : 0 < 1 + ‖q‖ := by positivity
    have hv0 : 0 < 1 + ‖v‖ := by positivity
    have ht0 : 0 < 1 + ‖t‖ := by positivity
    have h2 : ((1 + ‖q + drift U x‖) ^ 5)⁻¹ ≤ (1 + T) ^ 5 * ((1 + ‖q‖) ^ 5)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        ← mul_pow, mul_comm (1 + ‖q + drift U x‖)]
      exact pow_le_pow_left₀ hq0.le h1 5
    have h3 : ((1 + ‖q‖) ^ 5)⁻¹ ≤ (1 + ‖v‖) ^ (-(7 / 2 : ℝ)) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
      have e : ((1 + ‖q‖) ^ 5)⁻¹ = (1 + ‖q‖) ^ (-(7 / 2 : ℝ)) * (1 + ‖q‖) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hq0, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
        norm_num
      rw [e]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by norm_num))
        (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)) (by positivity)
          (by positivity)
    calc _ ≤ K * ((1 + ‖q + drift U x‖) ^ 5)⁻¹ := hb x hp _
      _ ≤ K * ((1 + T) ^ 5 * ((1 + ‖v‖) ^ (-(7 / 2 : ℝ)) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hK
      _ = _ := by ring

/-- **One order of the loop at a positive prescription**: the difference of two masses. -/
theorem integral_pair (hε : 0 < ε) :
    Integrable (fun v : Fin 3 → ℝ => (∫ t : ℝ, wordAt H U M ε (Fin.cons t v)) -
        ∫ t : ℝ, wordAt H U M' ε (Fin.cons t v)) ∧
      ∫ v : Fin 3 → ℝ, ((∫ t : ℝ, wordAt H U M ε (Fin.cons t v)) -
          ∫ t : ℝ, wordAt H U M' ε (Fin.cons t v)) =
        I * (Real.pi : ℂ) ^ 2 * ∫ x in simplex, (valueAt H U M ε x - valueAt H U M' ε x) := by
  have hint := (pair_integrable H U M M' hε).integral_prod_left
  have hv (v : Fin 3 → ℝ) : (∫ t : ℝ, wordAt H U M ε (Fin.cons t v)) -
      ∫ t : ℝ, wordAt H U M' ε (Fin.cons t v) = 6 * I * ∫ x in simplex, ∫ t : ℝ,
        turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x) := by
    obtain ⟨-, i1, v1⟩ := integral_wordAt H U M hε v
    obtain ⟨-, i2, v2⟩ := integral_wordAt H U M' hε v
    rw [v1, v2, ← mul_sub, ← integral_sub i1 i2]
    refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
    exact (integral_sub (turn_fey H U M hε x v).2.1 (turn_fey H U M' hε x v).2.1).symm
  have hx (x : Fin 3 → ℝ) : 6 * ∫ v : Fin 3 → ℝ, ∫ t : ℝ,
      turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x) =
        (Real.pi : ℂ) ^ 2 * (valueAt H U M ε x - valueAt H U M' ε x) := by
    obtain ⟨i, e⟩ := moment_pair H U M M' hε x
    have i' := i.comp_add_right (drift U x)
    have i'' := (QED.ChainProof.SetCMainB.integrable_fin_cons_iff _).mp i'
    have h1 := QED.ChainProof.SetCMainB.integral_fin_cons
      (fun L : Fin 4 → ℝ => turnedPair H U M M' ε x (L + drift U x))
    rw [integral_add_right_eq_self (turnedPair H U M M' ε x)] at h1
    rw [← e, h1]
    exact congrArg _ (integral_prod_symm _ i'').symm
  simp only [hv]
  refine ⟨hint.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hint, mul_comm (6 : ℂ) I, mul_assoc, mul_assoc,
    ← integral_const_mul (6 : ℂ)]
  simp only [hx]
  rw [integral_const_mul]

end Order

end QED.FourLoop.InnerLight

end
