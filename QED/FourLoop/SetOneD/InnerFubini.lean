/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyNone
public import QED.FourLoop.SetOneD.ElectronPieceBound
public import QED.FourLoop.SetOneD.InnerForm
import QED.DimReg.OrthantFTC
import QED.ThreeLoopE.SetEGaussLetter
import QED.ThreeLoopE.SetEOneWard
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integrals over the lines of the inner loops

A subtraction term of a table is a weight, which depends on the lines of an inner loop, times a
function of the other lines, the loop that remains when the inner loop is contracted. For a
self-energy a part of the weight stands in front of the derivative of the remaining loop in one
line, and this line has the sum of two parameters.

* `rest_of_second`: from the second derivative of `expCurve` to `expRest`;
* `rest_line`: the derivative of `expRest` in a line is `expRest` with the same rate and with the
  coefficients `lineCoeff`;
* `block_product`: the integral of a weight times a function of the other lines;
* `merged_weight`: the integral of a function of merged lines;
* `merged_integral`: integration by parts in one line. The boundary values vanish since the function
  and its weighted derivative are integrable;
* `LineDeriv.merged`: the same for a second line;
* `self_term`: the integral of a subtraction term of a self-energy;
* `LineDeriv.rest`: the integrability of `expRest` and of its derivative from bounds of the
  coefficients;
* `verBlock_integral`, `markBlock_integral`, `waveBlock_integral`: the weights of the inner loops
  with one photon.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {N p q : ℕ}

/-! ### Rates and coefficients -/

/-- The second derivative of `expCurve`, integrated as in `piece`, is `expRest`. -/
theorem rest_of_second {r s : ℝ} {c : Fin 4 → ℝ} {F : ℝ → ℝ} (hs : 0 < s)
    (h : ∀ y, 0 < y → 8 * iteratedDeriv 2 (expCurve r c) (y ^ 2) = F y) :
    (∫ u in (0 : ℝ)..s, (s - u) * F √u) / (8 * s) = expRest r c s / s := by
  have e : ∫ u in (0 : ℝ)..s, (s - u) * F √u = 8 * expRest r c s := by
    rw [expRest_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hs.le] at hu
    rw [← h √u (Real.sqrt_pos.mpr hu.1), Real.sq_sqrt hu.1.le]
    ring
  rw [e, mul_div_mul_left _ _ (by norm_num)]

theorem rest_comb (r a b : ℝ) (c c' : Fin 4 → ℝ) (s : ℝ) :
    expRest r (fun k => a * c k + b * c' k) s = a * expRest r c s + b * expRest r c' s := by
  simp only [expRest]
  ring

theorem rest_scale (r a : ℝ) (c : Fin 4 → ℝ) (s : ℝ) :
    expRest r (fun k => a * c k) s = a * expRest r c s := by
  simp only [expRest]
  ring

/-- The coefficients of the derivative of `expCurve r c` in a parameter on which `r` and `c`
depend, with the derivatives `r'` and `c'`, for `c 3 = 0`. -/
def lineCoeff (r' : ℝ) (c c' : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c' 0, c' 1 - r' * c 0, c' 2 - r' * c 1, c' 3 - r' * c 2]

/-- **The derivative of `expRest` in a parameter** is `expRest` with the same rate. -/
theorem rest_line {r : ℝ → ℝ} {c : ℝ → Fin 4 → ℝ} {r' x : ℝ} {c' : Fin 4 → ℝ}
    (hr : HasDerivAt r r' x) (hc : ∀ k, HasDerivAt (fun y => c y k) (c' k) x) (h3 : c x 3 = 0)
    (s : ℝ) : HasDerivAt (fun y => expRest (r y) (c y) s)
      (expRest (r x) (lineCoeff r' (c x) c') s) x := by
  have h1 : HasDerivAt (fun y => Real.exp (-(s * r y))) (Real.exp (-(s * r x)) * -(s * r')) x :=
    ((hr.const_mul s).neg).exp
  have h := ((((h1.sub_const 1).add (hr.const_mul s)).mul (hc 0)).add
    (((h1.sub_const 1).const_mul s).mul (hc 1))).add
      (h1.mul (((hc 2).const_mul (s ^ 2)).add ((hc 3).const_mul (s ^ 3))))
  refine h.congr_deriv ?_
  simp only [expRest, lineCoeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.add_apply, h3]
  ring

/-- The bounds of the coefficients under which `expRest` is at most a constant times `s √s`. -/
def RestBound (r : ℝ) (c : Fin 4 → ℝ) (B : ℝ) : Prop :=
  |c 0| * (r * √r) ≤ B ∧ |c 1| * √r ≤ B ∧ |c 2| ≤ B * √r ∧ |c 3| ≤ B * (r * √r)

/-- **The bound of `expRest`** from bounds of all four coefficients. -/
theorem rest_bound_four {r s B : ℝ} {c : Fin 4 → ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : RestBound r c B) : |expRest r c s| ≤ 4 * B * (s * √s) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have k := (Copies.rest_bound (q := ![c 0, c 1, c 2, 0]) hr hs h0 h1 h2 rfl).1
  have e : expRest r c s = expRest r ![c 0, c 1, c 2, 0] s +
      Real.exp (-(s * r)) * (s ^ 3 * c 3) := by
    simp only [expRest, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hB : 0 ≤ B := (by positivity : (0 : ℝ) ≤ |c 1| * √r).trans h1
  have ea : s * r = (√s * √r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hr.le]
  obtain ⟨p0, -, -, -, -, -, p6⟩ := Copies.exp_root (mul_nonneg (Real.sqrt_nonneg s)
    (Real.sqrt_nonneg r))
  have k3 : |Real.exp (-(s * r)) * (s ^ 3 * c 3)| ≤ B * (s * √s) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hs 3)]
    calc _ ≤ Real.exp (-(s * r)) * (s ^ 3 * (B * (r * √r))) := by gcongr
      _ = B * (s * √s) * ((√s * √r) ^ 3 * Real.exp (-(√s * √r) ^ 2)) := by
          rw [← ea]
          have e1 : (√s * √r) ^ 3 = s * r * (√s * √r) := by rw [ea]; ring
          have e2 : √s * √s = s := Real.mul_self_sqrt hs.le
          rw [e1]
          calc _ = Real.exp (-(s * r)) * B * r * √r * s ^ 2 * s := by ring
            _ = Real.exp (-(s * r)) * B * r * √r * s ^ 2 * (√s * √s) := by rw [e2]
            _ = _ := by ring
      _ ≤ B * (s * √s) * 1 := by gcongr
      _ = _ := mul_one _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### Splitting the lines -/

private theorem posT_orth (n : ℕ) : posT n = DimReg.DilVal.orth (Fin n) :=
  Set.ext fun _ => DimReg.DilVal.mem_orth.symm

/-- **The lines of the inner loop and the other lines**, listed by `σ`, separate. -/
theorem block_product (σ : Fin p ⊕ Fin q ≃ Fin N) {W : (Fin p → ℝ) → ℝ} {G : (Fin q → ℝ) → ℝ}
    (hW : IntegrableOn W (posT p)) (hG : IntegrableOn G (posT q)) :
    IntegrableOn (fun α => W (fun i => α (σ (.inl i))) * G (fun i => α (σ (.inr i)))) (posT N) ∧
      ∫ α in posT N, W (fun i => α (σ (.inl i))) * G (fun i => α (σ (.inr i))) =
        (∫ x in posT p, W x) * ∫ β in posT q, G β := by
  simp only [posT_orth] at *
  exact ⟨ThreeLoopE.GaussLetter.integrableOn_orth_mul σ hW hG,
    ThreeLoopE.GaussLetter.integral_orth_mul σ W G⟩

/-! ### Merged lines -/

/-- The parameters of the remaining loop: the line `k` is added to the line `j`. The lines are
counted without `k`. -/
def merged (k : Fin (q + 1)) (j : Fin q) (β : Fin (q + 1) → ℝ) : Fin q → ℝ :=
  fun i => β (k.succAbove i) + if i = j then β k else 0

theorem merged_mem {k : Fin (q + 1)} {j : Fin q} {β : Fin (q + 1) → ℝ} (h : β ∈ posT (q + 1)) :
    merged k j β ∈ posT q := fun i => by
  have h1 := h (k.succAbove i)
  have h2 := h k
  unfold merged
  split <;> linarith

/-- The shear that adds the first variable to the variable `j`. -/
private def shear (j : Fin q) : ℝ × (Fin q → ℝ) ≃ᵐ ℝ × (Fin q → ℝ) where
  toFun z := (z.1, fun i => z.2 i + if i = j then z.1 else 0)
  invFun z := (z.1, fun i => z.2 i - if i = j then z.1 else 0)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
    split <;> fun_prop
  measurable_invFun := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
    split <;> fun_prop

private theorem shear_preserving (j : Fin q) :
    MeasurePreserving (shear j) (volume.prod volume) (volume.prod volume) := by
  refine (MeasurePreserving.id volume).skew_product 
    (g := fun (a : ℝ) (γ : Fin q → ℝ) i => γ i + if i = j then a else 0) ?_
    (Eventually.of_forall fun a => ?_)
  · refine measurable_pi_iff.2 fun i => ?_
    simp only [Function.uncurry]
    split <;> fun_prop
  · exact map_add_right_eq_self volume fun i => if i = j then a else 0

private theorem posT_succ (k : Fin (q + 1)) : posT (q + 1) =
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k ⁻¹' (Ioi 0 ×ˢ posT q) := by
  ext β
  exact Fin.forall_iff_succAbove (P := fun i => 0 < β i) k

/-- **The integral of a function of merged lines**: the line that is added gives the weight
`β j`. -/
theorem merged_weight {f : (Fin q → ℝ) → ℝ} {j : Fin q}
    (hf : IntegrableOn (fun β => β j * f β) (posT q)) (k : Fin (q + 1)) :
    IntegrableOn (fun β => f (merged k j β)) (posT (q + 1)) ∧
      ∫ β in posT (q + 1), f (merged k j β) = ∫ β in posT q, β j * f β := by
  set S₀ : Set (ℝ × (Fin q → ℝ)) := {z | 0 < z.1 ∧ z.1 < z.2 j} with hS₀
  have hS : MeasurableSet S₀ := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst (by fun_prop))
  have hP := measurableSet_posT q
  -- the function on the sheared set
  have hm : AEStronglyMeasurable f (volume.restrict (posT q)) := by
    have h1 : Measurable fun β : Fin q → ℝ => (β j)⁻¹ := by fun_prop
    refine (h1.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hP] with β hβ
    have : β j ≠ 0 := (hβ j).ne'
    simp only [Pi.mul_apply]
    field_simp
  have e0 (δ : Fin q → ℝ) (c : ℝ) : (fun a : ℝ => S₀.indicator (fun _ => c) (a, δ)) =
      (Ioo 0 (δ j)).indicator fun _ => c := by
    funext a
    simp only [indicator, hS₀, mem_ofPred_eq, mem_Ioo]
  have hi : Integrable (S₀.indicator fun z => f z.2) (volume.prod (volume.restrict (posT q))) := by
    have hm' : AEStronglyMeasurable (S₀.indicator fun z : ℝ × (Fin q → ℝ) => f z.2)
        (volume.prod (volume.restrict (posT q))) := hm.comp_snd.indicator hS
    refine (integrable_prod_iff' hm').2 ⟨Eventually.of_forall fun δ => ?_, ?_⟩
    · change Integrable (fun a : ℝ => S₀.indicator (fun z => f z.2) (a, δ))
      have : (fun a : ℝ => S₀.indicator (fun z => f z.2) (a, δ)) =
          (Ioo 0 (δ j)).indicator fun _ => f δ := e0 δ (f δ)
      rw [this, integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    · refine hf.norm.congr ?_
      filter_upwards [ae_restrict_mem hP] with δ hδ
      have : (fun a : ℝ => ‖S₀.indicator (fun z => f z.2) (a, δ)‖) =
          (Ioo 0 (δ j)).indicator fun _ => ‖f δ‖ := by
        rw [← e0 δ ‖f δ‖]
        funext a
        exact norm_indicator_eq_indicator_norm _ _
      rw [this, integral_indicator measurableSet_Ioo, setIntegral_const, norm_mul,
        Real.norm_of_nonneg (hδ j).le]
      simp [(hδ j).le]
  have hv : ∫ z, S₀.indicator (fun z => f z.2) z ∂(volume.prod (volume.restrict (posT q))) =
      ∫ β in posT q, β j * f β := by
    rw [integral_prod_symm _ hi]
    refine setIntegral_congr_fun hP fun δ hδ => ?_
    have : (fun a : ℝ => S₀.indicator (fun z => f z.2) (a, δ)) =
        (Ioo 0 (δ j)).indicator fun _ => f δ := e0 δ (f δ)
    simp only [this]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const]
    simp [(hδ j).le]
  -- the measure on the sheared set
  have hμ : (volume.prod (volume.restrict (posT q))).restrict S₀ =
      ((volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ))).restrict
        (S₀ ∩ univ ×ˢ posT q) := by
    rw [← Measure.restrict_restrict hS, ← Measure.prod_restrict, Measure.restrict_univ]
  have hT : shear j ⁻¹' (S₀ ∩ univ ×ˢ posT q) = Ioi 0 ×ˢ posT q := by
    ext ⟨a, γ⟩
    simp only [shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage, mem_inter_iff, hS₀,
      mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Ioi, posT, ite_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i => ?_⟩
      by_cases h : i = j
      · subst h
        linarith
      · simpa [h] using h3 i
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by linarith [h2 j]⟩, fun i => ?_⟩
      have := h2 i
      split <;> linarith
  have hs := shear_preserving j
  have hse := (shear j).measurableEmbedding
  have hk := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) k
  have hke := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) k).measurableEmbedding
  have h1 : IntegrableOn (fun z : ℝ × (Fin q → ℝ) => f z.2) (S₀ ∩ univ ×ˢ posT q)
      (volume.prod volume) := by
    rw [IntegrableOn, ← hμ]
    exact (integrable_indicator_iff hS).1 hi
  have v1 : ∫ z in S₀ ∩ univ ×ˢ posT q, f z.2 ∂(volume.prod volume) = ∫ β in posT q, β j * f β := by
    rw [← hμ, ← hv, integral_indicator hS]
  have h2 := (hs.integrableOn_comp_preimage hse).2 h1
  have v2 := hs.setIntegral_preimage_emb hse (fun z => f z.2) (S₀ ∩ univ ×ˢ posT q)
  rw [hT] at h2 v2
  rw [posT_succ k]
  exact ⟨(hk.integrableOn_comp_preimage hke).2 h2,
    (hk.setIntegral_preimage_emb hke (fun z => f (shear j z).2) _).trans (v2.trans v1)⟩

/-! ### Integration by parts in one line -/

/-- `G'` is the derivative of `G` in the line `j`, and both are integrable, `G'` with the weight of
the line. -/
structure LineDeriv (j : Fin q) (G G' : (Fin q → ℝ) → ℝ) : Prop where
  deriv : ∀ β ∈ posT q, HasDerivAt (fun x => G (Function.update β j x)) (G' β) (β j)
  int : IntegrableOn G (posT q)
  weighted : IntegrableOn (fun β => β j * G' β) (posT q)

/-- Integration by parts in the line `j`, without merged lines. -/
theorem weighted_integral {j : Fin q} {G G' : (Fin q → ℝ) → ℝ} (h : LineDeriv j G G') :
    ∫ β in posT q, β j * G' β = -∫ β in posT q, G β := by
  have hs : posT q = DimReg.posOrthant q := Set.ext fun β => DimReg.mem_posOrthant.symm
  have hi := Integrable.add h.int h.weighted
  have h0 := DimReg.integral_posOrthant_eq_zero_of_hasDerivAt (N := q) j
    (φ := fun β => β j * G β) (φ' := fun β => G β + β j * G' β) ?_ ?_ ?_
  · rw [← hs, integral_add h.int h.weighted] at h0
    linarith
  · intro β hβ
    rw [← hs] at hβ
    refine ((hasDerivAt_id' (β j)).mul (h.deriv β hβ)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp [Function.update_eq_self]
    · exact Eventually.of_forall fun x => by simp
  · rw [← hs]
    exact hi
  · rw [← hs]
    refine h.int.congr_fun (fun β hβ => ?_) (measurableSet_posT q)
    have : β j ≠ 0 := (hβ j).ne'
    simp only [smul_eq_mul]
    field_simp

/-- **Integration by parts in a merged line.** -/
theorem merged_integral {j : Fin q} {G G' : (Fin q → ℝ) → ℝ} (h : LineDeriv j G G')
    (k : Fin (q + 1)) : IntegrableOn (fun β => G' (merged k j β)) (posT (q + 1)) ∧
      ∫ β in posT (q + 1), G' (merged k j β) = -∫ β in posT q, G β := by
  obtain ⟨h1, h2⟩ := merged_weight h.weighted k
  exact ⟨h1, h2.trans (weighted_integral h)⟩

/-- **The derivative in a second line** `i`, which may be the line `j`, before the lines are
merged. -/
theorem LineDeriv.merged {i j : Fin q} {F F₁ F₂ : (Fin q → ℝ) → ℝ} (h : LineDeriv j F F₁)
    (hd : ∀ β ∈ posT q, HasDerivAt (fun x => F₁ (Function.update β i x)) (F₂ β) (β i))
    (hw : IntegrableOn (fun β => β i * (β j * F₂ β)) (posT q)) (k : Fin (q + 1)) :
    LineDeriv (k.succAbove i) (fun β => F₁ (Electron.merged k j β))
      fun β => F₂ (Electron.merged k j β) where
  int := (merged_integral h k).1
  deriv β hβ := by
    have h1 := hd _ (merged_mem (k := k) (j := j) hβ)
    have h2 : HasDerivAt (fun x => F₁ (Function.update (Electron.merged k j β) i
        (x + if i = j then β k else 0))) (F₂ (Electron.merged k j β)) (β (k.succAbove i)) :=
      HasDerivAt.comp_add_const (f := fun x => F₁ (Function.update (Electron.merged k j β) i x)) _ _
        h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => congrArg F₁ ?_)
    funext i'
    by_cases e : i' = i
    · subst e
      simp [Electron.merged]
    · have e' : k.succAbove i' ≠ k.succAbove i := fun h => e (Fin.succAbove_right_injective h)
      simp [Electron.merged, Function.update_of_ne e, Function.update_of_ne e']
  weighted := by
    have h1 := (merged_weight (f := fun β => β i * F₂ β) (j := j)
      (hw.congr_fun (fun β _ => by ring) (measurableSet_posT q)) k).1
    have hm : Measurable fun β : Fin (q + 1) → ℝ =>
        β (k.succAbove i) / Electron.merged k j β i := by
      unfold Electron.merged
      split <;> fun_prop
    refine (h1.norm.mono' (hm.aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_).congr ?_
    · filter_upwards [ae_restrict_mem (measurableSet_posT (q + 1))] with β hβ
      have p1 := hβ (k.succAbove i)
      have p2 := hβ k
      have p3 : 0 < Electron.merged k j β i := merged_mem hβ i
      have p4 : β (k.succAbove i) ≤ Electron.merged k j β i := by
        unfold Electron.merged
        split <;> linarith
      rw [Pi.mul_apply, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_one p3).2 p4
    · filter_upwards [ae_restrict_mem (measurableSet_posT (q + 1))] with β hβ
      have p3 : Electron.merged k j β i ≠ 0 := (merged_mem hβ i).ne'
      simp only [Pi.mul_apply]
      field_simp

/-- **The integral of a subtraction term of a self-energy.** `σ` lists the lines of the inner loop
and the other lines; in the second part the line `k` of the latter is merged into the line `j`. -/
theorem self_term (σ : Fin p ⊕ Fin (q + 1) ≃ Fin N) {M X : (Fin p → ℝ) → ℝ}
    {H : (Fin (q + 1) → ℝ) → ℝ} {j : Fin q} {G G' : (Fin q → ℝ) → ℝ}
    (hM : IntegrableOn M (posT p)) (hX : IntegrableOn X (posT p))
    (hH : IntegrableOn H (posT (q + 1))) (h : LineDeriv j G G') (k : Fin (q + 1)) :
    let f := fun α : Fin N → ℝ => M (fun i => α (σ (.inl i))) * H (fun i => α (σ (.inr i))) +
      X (fun i => α (σ (.inl i))) * G' (merged k j fun i => α (σ (.inr i)))
    IntegrableOn f (posT N) ∧ ∫ α in posT N, f α =
      (∫ x in posT p, M x) * (∫ β in posT (q + 1), H β) -
        (∫ x in posT p, X x) * ∫ β in posT q, G β := by
  obtain ⟨h1, e1⟩ := merged_integral h k
  obtain ⟨i2, e2⟩ := block_product σ hM hH
  obtain ⟨i3, e3⟩ := block_product σ hX h1
  refine ⟨Integrable.add i2 i3, ?_⟩
  rw [integral_add i2 i3, e2, e3, e1]
  ring

/-! ### Integrability -/

/-- **`expRest` and its derivative in a line are integrable**, if the bounds of `RestBound` hold for
the coefficients and for the coefficients of the derivative with the weight of the line. -/
theorem LineDeriv.rest {j : Fin q} {R R' B : (Fin q → ℝ) → ℝ} {C C' : (Fin q → ℝ) → Fin 4 → ℝ}
    (hR : Measurable R) (hR' : Measurable R') (hC : ∀ k, Measurable fun β => C β k)
    (hC' : ∀ k, Measurable fun β => C' β k)
    (dR : ∀ β ∈ posT q, HasDerivAt (fun x => R (Function.update β j x)) (R' β) (β j))
    (dC : ∀ β ∈ posT q, ∀ k, HasDerivAt (fun x => C (Function.update β j x) k) (C' β k) (β j))
    (h3 : ∀ β ∈ posT q, C β 3 = 0) (hB : IntegrableOn B (posT q))
    (b : ∀ β ∈ posT q, 0 < R β ∧ RestBound (R β) (C β) (B β) ∧
      RestBound (R β) (fun k => β j * lineCoeff (R' β) (C β) (C' β) k) (B β)) {s : ℝ}
    (hs : 0 < s) : LineDeriv j (fun β => expRest (R β) (C β) s)
      fun β => expRest (R β) (lineCoeff (R' β) (C β) (C' β)) s where
  deriv β hβ := by
    have h := rest_line (dR β hβ) (dC β hβ) (by rw [Function.update_eq_self]; exact h3 β hβ) s
    simpa only [Function.update_eq_self] using h
  int := by
    refine ((hB.const_mul 4).mul_const (s * √s)).mono'
      (Copies.rest_measurable (q := fun k β => C β k) hR hC s).1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_posT q)] with β hβ
    exact rest_bound_four (b β hβ).1 hs (b β hβ).2.1
  weighted := by
    have hL (k : Fin 4) : Measurable fun β => β j * lineCoeff (R' β) (C β) (C' β) k := by
      have c0 := hC 0
      have c1 := hC 1
      have c2 := hC 2
      have d0 := hC' 0
      have d1 := hC' 1
      have d2 := hC' 2
      have d3 := hC' 3
      fin_cases k <;> simp only [lineCoeff] <;> simp <;> fun_prop
    simp only [← rest_scale]
    refine ((hB.const_mul 4).mul_const (s * √s)).mono' (Copies.rest_measurable
      (q := fun k β => β j * lineCoeff (R' β) (C β) (C' β) k) hR hL s).1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_posT q)] with β hβ
    exact rest_bound_four (b β hβ).1 hs (b β hβ).2.2

/-! ### One photon -/

/-- The weight of a vertex with the photon parameter `t`; `x` are its two lines. -/
def verBlock (t : ℝ) (x : Fin 2 → ℝ) : ℝ := 2 / (t + (x 0 + x 1)) ^ 3

/-- The weight of a self-energy with one photon in front of the loop with a mass insertion. -/
def markBlock (t : ℝ) (x : Fin 1 → ℝ) : ℝ := -4 / (t + x 0) ^ 2 + 2 * t / (t + x 0) ^ 3

/-- The weight of a self-energy with one photon in front of the derivative in a line. -/
def waveBlock (t : ℝ) (x : Fin 1 → ℝ) : ℝ := 2 * t / (t + x 0) ^ 3

theorem verBlock_eq (t : ℝ) (x : Fin 2 → ℝ) : verBlock t x = vertexWeight t (x 0 + x 1) := rfl

theorem markBlock_eq (t : ℝ) (x : Fin 1 → ℝ) : markBlock t x = markWeight t (x 0) := rfl

theorem waveBlock_eq (t : ℝ) (x : Fin 1 → ℝ) : waveBlock t x = waveWeight t (x 0) := rfl

/-- A function of one line with an explicit primitive. -/
private theorem line_integral {F f : ℝ → ℝ} {m : ℝ} (hd : ∀ x, 0 ≤ x → HasDerivAt F (f x) x)
    (hn : ∀ x, 0 < x → 0 ≤ f x) (hl : Tendsto F atTop (𝓝 0)) (hm : F 0 = -m) :
    IntegrableOn (fun x : Fin 1 → ℝ => f (x 0)) (posT 1) ∧ ∫ x in posT 1, f (x 0) = m := by
  have h1 := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x hx => hd x hx) hn hl
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x hx => hd x hx) hn hl
  have h : posT 1 = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 := by
    ext x
    simp [posT]
  constructor
  · rw [h]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integrableOn_comp_preimage
      (MeasurableEquiv.measurableEmbedding _)).2 h1
  · rw [posT_orth, ThreeLoopE.OneBlock.integral_orth_one, h2, hm]
    ring

private theorem tendsto_inv_line (t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun x : ℝ => ((t + x) ^ k)⁻¹) atTop (𝓝 0) :=
  ((tendsto_pow_atTop hk).comp (tendsto_atTop_add_const_left _ t tendsto_id)).inv_tendsto_atTop

private theorem deriv_inv_line {t x : ℝ} (h : 0 < t + x) (k : ℕ) :
    HasDerivAt (fun x : ℝ => ((t + x) ^ k)⁻¹) (-(k * (t + x) ^ (k - 1)) / ((t + x) ^ k) ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => (t + x) ^ k) (k * (t + x) ^ (k - 1)) x :=
    (((hasDerivAt_id' x).const_add t).pow k).congr_deriv (by simp)
  exact h1.inv (pow_pos h k).ne'

theorem waveBlock_integral {t : ℝ} (ht : 0 < t) : IntegrableOn (waveBlock t) (posT 1) ∧
    ∫ x in posT 1, waveBlock t x = 1 / t := by
  refine line_integral (F := fun x => -t * ((t + x) ^ 2)⁻¹) (f := fun x => 2 * t / (t + x) ^ 3)
    (fun x hx => ?_) (fun x hx => by positivity) ?_ ?_
  · have h : 0 < t + x := by positivity
    refine ((deriv_inv_line h 2).const_mul (-t)).congr_deriv ?_
    norm_num
    field_simp
  · simpa using (tendsto_inv_line t 2 two_ne_zero).const_mul (-t)
  · field_simp
    ring

private theorem square_integral {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : Fin 1 → ℝ => 4 / (t + x 0) ^ 2) (posT 1) ∧
      ∫ x in posT 1, 4 / (t + x 0) ^ 2 = 4 / t := by
  refine line_integral (F := fun x => -4 * ((t + x) ^ 1)⁻¹) (f := fun x => 4 / (t + x) ^ 2)
    (fun x hx => ?_) (fun x hx => by positivity) ?_ ?_
  · have h : 0 < t + x := by positivity
    refine ((deriv_inv_line h 1).const_mul (-4)).congr_deriv ?_
    norm_num
    field_simp
  · simpa using (tendsto_inv_line t 1 one_ne_zero).const_mul (-4)
  · field_simp
    ring

theorem markBlock_integral {t : ℝ} (ht : 0 < t) : IntegrableOn (markBlock t) (posT 1) ∧
    ∫ x in posT 1, markBlock t x = -3 / t := by
  obtain ⟨i1, e1⟩ := waveBlock_integral ht
  obtain ⟨i2, e2⟩ := square_integral ht
  have e : markBlock t = fun x => waveBlock t x - 4 / (t + x 0) ^ 2 := by
    funext x
    simp only [markBlock, waveBlock]
    ring
  rw [e]
  refine ⟨Integrable.sub i1 i2, ?_⟩
  rw [integral_sub i1 i2, e1, e2]
  field_simp
  norm_num

theorem verBlock_integral {t : ℝ} (ht : 0 < t) : IntegrableOn (verBlock t) (posT 2) ∧
    ∫ x in posT 2, verBlock t x = 1 / t := by
  have h : IntegrableOn (fun x : Fin 1 → ℝ => x 0 * (2 / (t + x 0) ^ 3)) (posT 1) ∧
      ∫ x in posT 1, x 0 * (2 / (t + x 0) ^ 3) = 1 / t := by
    refine line_integral (F := fun x => -2 * ((t + x) ^ 1)⁻¹ + t * ((t + x) ^ 2)⁻¹)
      (f := fun x => x * (2 / (t + x) ^ 3)) (fun x hx => ?_) (fun x hx => by positivity) ?_ ?_
    · have h : 0 < t + x := by positivity
      refine (((deriv_inv_line h 1).const_mul (-2)).add
        ((deriv_inv_line h 2).const_mul t)).congr_deriv ?_
      norm_num
      field_simp
      ring
    · simpa using ((tendsto_inv_line t 1 one_ne_zero).const_mul (-2)).add
        ((tendsto_inv_line t 2 two_ne_zero).const_mul t)
    · field_simp
      ring
  obtain ⟨h1, h2⟩ := merged_weight (f := fun x : Fin 1 → ℝ => 2 / (t + x 0) ^ 3) (j := 0) h.1 1
  have e : (fun β : Fin 2 → ℝ => 2 / (t + merged 1 0 β 0) ^ 3) = verBlock t := by
    funext β
    simp [merged, verBlock]
  rw [e] at h1 h2
  exact ⟨h1, h2.trans h.2⟩

end

end QED.FourLoop.QuenchedLoop.Electron
end
