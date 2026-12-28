/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Explicit bounds for parameter integrals by integrals of one variable

The variables are of two kinds. Those in `O` have a power and a weight of their own; each of the
others has a function `g e` whose integral over the variable `e` is at most
`A e + B e ∑ j ∈ K e, x j ^ α e`, with `j ∈ O`. Then the integral over all variables is at most a
finite sum of products of integrals of one variable.

* `total`: this finite sum, a recursion over the list of the variables outside `O`;
* `lintegral_le_total`: **the bound**;
* `lintegral_gamma`, `lintegral_small`, `lintegral_large`: the integrals of one variable;
* `lintegral_shell_le`: the integral of `x ^ (a - 1) exp (-c x² / (x + S))`.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace QED.DimReg.LineBound

/-! ### Products -/

section Products

theorem lintegral_fin_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ x, f i x := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succ,
      ← ih _ fun i => hf i.succ, ← lintegral_prod_mul (hf 0).aemeasurable
        (Finset.measurable_prod _ fun i _ =>
          (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

variable {ι : Type*} [Fintype ι]

theorem lintegral_pi_prod (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ x, f i x := by
  let e := (Fintype.equivFin ι).symm
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod _ fun i => hf _

end Products

/-! ### The functions of one variable -/

variable {ι : Type*}

/-- The function of a variable in `O`. -/
noncomputable def pw (w : ι → ℝ → ℝ≥0∞) (i : ι) (b : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi 0).indicator fun r => ENNReal.ofReal (r ^ (b - 1)) * w i r

/-- The integral of one variable. -/
noncomputable def one (w : ι → ℝ → ℝ≥0∞) (i : ι) (b : ℝ) : ℝ≥0∞ := ∫⁻ r, pw w i b r

theorem measurable_pw {w : ι → ℝ → ℝ≥0∞} (hw : ∀ i, Measurable (w i)) (i : ι) (b : ℝ) :
    Measurable (pw w i b) := by
  have := hw i
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem pw_add (w : ι → ℝ → ℝ≥0∞) (i : ι) (b α r : ℝ) :
    pw w i (b + α) r = pw w i b r * ENNReal.ofReal (r ^ α) := by
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [pw, pw, indicator_of_mem hr, indicator_of_mem hr, add_sub_right_comm,
      Real.rpow_add hr, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hr) _)]
    ring
  · rw [pw, pw, indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]

variable [DecidableEq ι]

/-- The factor of one variable while the list `l` is not yet integrated. -/
noncomputable def lineFac (w : ι → ℝ → ℝ≥0∞) (O : Finset ι) (l : List ι) (b : ι → ℝ) (i : ι) :
    ℝ → ℝ≥0∞ :=
  if i ∈ O then pw w i (b i) else if i ∈ l then 1 else (Icc 0 1).indicator 1

theorem measurable_lineFac {w : ι → ℝ → ℝ≥0∞} {O : Finset ι} (hw : ∀ i, Measurable (w i))
    (l : List ι) (b : ι → ℝ) (i : ι) : Measurable (lineFac w O l b i) := by
  unfold lineFac
  split_ifs
  · exact measurable_pw hw _ _
  · exact measurable_const
  · exact measurable_const.indicator measurableSet_Icc

variable [Fintype ι]

/-- The integral of a product in which one factor depends on the variable `e` and on others. -/
theorem lintegral_le_of_one (e : ι) {F G : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ x, ∫⁻ r, F (update x e r) ≤ ∫⁻ r, G (update x e r)) :
    ∫⁻ x, F x ≤ ∫⁻ x, G x := by
  refine lintegral_le_of_lmarginal_le {e} hF hG ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  exact h

/-! ### The finite sum -/

/-- **The bound**: a sum of products of the numbers `J i b`, `i ∈ O`, over all choices for the
variables of the list. -/
noncomputable def total (J : ι → ℝ → ℝ≥0∞) (O : Finset ι) (A B : ι → ℝ≥0∞) (α : ι → ℝ)
    (K : ι → List ι) : List ι → (ι → ℝ) → ℝ≥0∞
  | [], b => ∏ i ∈ O, J i (b i)
  | e :: l, b => A e * total J O A B α K l b +
      B e * ((K e).map fun j => total J O A B α K l (update b j (b j + α e))).sum

section Main

variable {w : ι → ℝ → ℝ≥0∞} {O : Finset ι} {A B : ι → ℝ≥0∞} {α : ι → ℝ} {K : ι → List ι}
  {g : ι → (ι → ℝ) → ℝ≥0∞}

/-- **The integral over all variables is at most the finite sum.** The function `g e` depends on
`x e` and on the variables in `O`. -/
theorem lintegral_le_total (hw : ∀ i, Measurable (w i)) (hgm : ∀ e, Measurable (g e))
    (hK : ∀ e, ∀ j ∈ K e, j ∈ O)
    (hgO : ∀ e e', e ≠ e' → e' ∉ O → ∀ x r, g e (update x e' r) = g e x)
    (hg : ∀ e ∉ O, ∀ x : ι → ℝ, (∀ i ∈ O, 0 < x i) → ∫⁻ r, g e (update x e r) ≤
      A e + B e * ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum) :
    ∀ (l : List ι), l.Nodup → (∀ e ∈ l, e ∉ O) → ∀ b : ι → ℝ,
      ∫⁻ x : ι → ℝ, (∏ i, lineFac w O l b i (x i)) * (l.map fun e => g e x).prod ≤
        total (one w) O A B α K l b
  | [], _, _, b => by
    simp only [List.map_nil, List.prod_nil, mul_one, total]
    rw [lintegral_pi_prod _ fun i => measurable_lineFac hw [] b i,
      ← Finset.prod_subset (Finset.subset_univ O) fun i _ hi => ?_]
    · exact (Finset.prod_congr rfl fun i hi => by rw [lineFac, ite_eq_left hi]; rfl).le
    · rw [lineFac, ite_eq_right hi, ite_eq_right List.not_mem_nil,
        lintegral_indicator measurableSet_Icc]
      simp
  | e :: l, hn, hl, b => by
    have heO : e ∉ O := hl e List.mem_cons_self
    have hel : e ∉ l := (List.nodup_cons.1 hn).1
    have hmP (l' : List ι) (b : ι → ℝ) :
        Measurable fun x : ι → ℝ => ∏ i, lineFac w O l' b i (x i) :=
      Finset.measurable_prod _ fun i _ =>
        (measurable_lineFac hw l' b i).comp (measurable_pi_apply i)
    have hmL (l' : List ι) : Measurable fun x : ι → ℝ => (l'.map fun e => g e x).prod := by
      induction l' with
      | nil => simp
      | cons e l' ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hgm e).mul ih
    have hmF (l' : List ι) (b : ι → ℝ) : Measurable fun x : ι → ℝ =>
        (∏ i, lineFac w O l' b i (x i)) * (l'.map fun e => g e x).prod := (hmP l' b).mul (hmL l')
    have hS : Measurable fun x : ι → ℝ =>
        ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum := by
      induction K e with
      | nil => simp
      | cons j K ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Measurable.add (by fun_prop) ih
    -- the factors without the variable `e`
    let R : (ι → ℝ) → ℝ≥0∞ := fun x =>
      (∏ i ∈ Finset.univ.erase e, lineFac w O l b i (x i)) * (l.map fun e' => g e' x).prod
    have hR (x : ι → ℝ) (r : ℝ) : R (update x e r) = R x := by
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) (congrArg List.prod ?_)
      · rw [update_of_ne (Finset.ne_of_mem_erase hi)]
      · refine List.map_congr_left fun e' he' => ?_
        exact hgO e' e (fun h => hel (h ▸ he')) heO x r
    have h1 (x : ι → ℝ) :
        (∏ i, lineFac w O (e :: l) b i (x i)) * ((e :: l).map fun e => g e x).prod =
        R x * g e x := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), List.map_cons, List.prod_cons]
      have h2 : lineFac w O (e :: l) b e (x e) = 1 := by
        rw [lineFac, ite_eq_right heO, ite_eq_left List.mem_cons_self]
        rfl
      have h3 : ∏ i ∈ Finset.univ.erase e, lineFac w O (e :: l) b i (x i) =
          ∏ i ∈ Finset.univ.erase e, lineFac w O l b i (x i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [lineFac, List.mem_cons, Finset.ne_of_mem_erase hi, false_or]
      rw [h2, h3, one_mul]
      simp only [R]
      ring
    have h4 (x : ι → ℝ) : (∏ i, lineFac w O l b i (x i)) * (l.map fun e' => g e' x).prod =
        R x * (Icc 0 1).indicator 1 (x e) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
      have h2 : lineFac w O l b e (x e) = (Icc 0 1).indicator 1 (x e) := by
        rw [lineFac, ite_eq_right heO, ite_eq_right hel]
      rw [h2]
      simp only [R]
      ring
    have hR0 (x : ι → ℝ) (hx : ¬ ∀ i ∈ O, 0 < x i) : R x = 0 := by
      push Not at hx
      obtain ⟨i, hi, h⟩ := hx
      have h5 : ∏ i ∈ Finset.univ.erase e, lineFac w O l b i (x i) = 0 := by
        refine Finset.prod_eq_zero (i := i)
          (Finset.mem_erase.2 ⟨fun h => heO (h ▸ hi), Finset.mem_univ _⟩) ?_
        rw [lineFac, ite_eq_left hi, pw, indicator_of_notMem (by simpa using h)]
      simp only [R, h5, zero_mul]
    have hmG : Measurable fun x : ι → ℝ => (∏ i, lineFac w O l b i (x i)) *
        (l.map fun e' => g e' x).prod * (A e + B e *
          ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum) :=
      ((hmP l b).mul (hmL l)).mul (measurable_const.add (measurable_const.mul hS))
    calc _ ≤ ∫⁻ x : ι → ℝ, (∏ i, lineFac w O l b i (x i)) * (l.map fun e' => g e' x).prod *
          (A e + B e * ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum) := by
          refine lintegral_le_of_one e ((hmP _ b).mul (hmL _)) hmG fun x => ?_
          have h5 (r : ℝ) : ((K e).map fun j => ENNReal.ofReal (update x e r j ^ α e)).sum =
              ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum := by
            refine congrArg _ (List.map_congr_left fun j hj => ?_)
            rw [update_of_ne fun h : j = e => heO (h ▸ hK e j hj)]
          simp only [h1, h4, hR, h5, update_self]
          have hme : Measurable fun r : ℝ => g e (update x e r) :=
            (hgm e).comp (measurable_update x)
          have hmi : Measurable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) :=
            measurable_const.indicator measurableSet_Icc
          rw [lintegral_const_mul _ hme, lintegral_mul_const _ (hmi.const_mul _),
            lintegral_const_mul _ hmi, lintegral_indicator measurableSet_Icc]
          by_cases hx : ∀ i ∈ O, 0 < x i
          · simpa using mul_le_mul_right (hg e heO x hx) (R x)
          · simp [hR0 x hx]
      _ = A e * (∫⁻ x : ι → ℝ, (∏ i, lineFac w O l b i (x i)) * (l.map fun e' => g e' x).prod) +
          B e * ((K e).map fun j => ∫⁻ x : ι → ℝ,
            (∏ i, lineFac w O l (update b j (b j + α e)) i (x i)) *
              (l.map fun e' => g e' x).prod).sum := by
          have h6 (j : ι) (hj : j ∈ K e) (x : ι → ℝ) :
              ∏ i, lineFac w O l (update b j (b j + α e)) i (x i) =
                (∏ i, lineFac w O l b i (x i)) * ENNReal.ofReal (x j ^ α e) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase _ (fun i => lineFac w O l b i (x i)) (Finset.mem_univ j)]
            have h7 : lineFac w O l (update b j (b j + α e)) j (x j) =
                lineFac w O l b j (x j) * ENNReal.ofReal (x j ^ α e) := by
              rw [lineFac, lineFac, ite_eq_left (hK e j hj), ite_eq_left (hK e j hj),
                update_self, pw_add]
            have h8 : ∏ i ∈ Finset.univ.erase j, lineFac w O l (update b j (b j + α e)) i (x i) =
                ∏ i ∈ Finset.univ.erase j, lineFac w O l b i (x i) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [lineFac, lineFac, update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [h7, h8]
            ring
          have h9 (L : List ι) (hL : ∀ j ∈ L, j ∈ K e) : ∫⁻ x : ι → ℝ,
              (∏ i, lineFac w O l b i (x i)) * (l.map fun e' => g e' x).prod *
                (L.map fun j => ENNReal.ofReal (x j ^ α e)).sum =
              (L.map fun j => ∫⁻ x : ι → ℝ,
                (∏ i, lineFac w O l (update b j (b j + α e)) i (x i)) *
                  (l.map fun e' => g e' x).prod).sum := by
            induction L with
            | nil => simp
            | cons j L ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [← ih fun j hj => hL j (List.mem_cons_of_mem _ hj),
                ← lintegral_add_left (hmF l _)]
              refine lintegral_congr fun x => ?_
              rw [h6 j (hL j List.mem_cons_self)]
              ring
          have hmS : Measurable fun x : ι → ℝ => (∏ i, lineFac w O l b i (x i)) *
              (l.map fun e' => g e' x).prod *
                ((K e).map fun j => ENNReal.ofReal (x j ^ α e)).sum := (hmF l b).mul hS
          rw [← h9 _ fun _ h => h, ← lintegral_const_mul _ (hmF l b),
            ← lintegral_const_mul _ hmS, ← lintegral_add_left ((hmF l b).const_mul _)]
          exact lintegral_congr fun x => by ring
      _ ≤ _ := by
          rw [total]
          have h := fun b => lintegral_le_total hw hgm hK hgO hg l (List.nodup_cons.1 hn).2
            (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) b
          refine add_le_add (mul_le_mul_right (h b) _) (mul_le_mul_right ?_ _)
          exact List.sum_le_sum fun j _ => h _

end Main

/-! ### Integrals of one variable -/

theorem lintegral_ofReal_Ioi {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s) (h0 : ∀ r ∈ s, 0 ≤ f r) :
    ∫⁻ r, s.indicator (fun r => ENNReal.ofReal (f r)) r = ENNReal.ofReal (∫ r in s, f r) := by
  rw [lintegral_indicator hs, ofReal_integral_eq_lintegral_ofReal hf]
  exact (ae_restrict_iff' hs).2 (.of_forall h0)

/-- The integral with a decreasing exponential. -/
theorem lintegral_gamma {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    ∫⁻ r, (Ioi 0).indicator (fun r => ENNReal.ofReal (r ^ (b - 1) * Real.exp (-(t * r)))) r =
      ENNReal.ofReal ((1 / t) ^ b * Real.Gamma b) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := b - 1) (b := t) (by linarith)
    one_pos ht
  simp only [Real.rpow_one, neg_mul] at h
  rw [lintegral_ofReal_Ioi measurableSet_Ioi h, Real.integral_rpow_mul_exp_neg_mul_Ioi hb ht]
  exact fun r hr => mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le

/-- The integral with a decreasing exponential of the square. -/
theorem lintegral_square {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫⁻ r, (Ioi 0).indicator
      (fun r => ENNReal.ofReal (r ^ (a - 1) * Real.exp (-(t * r ^ 2)))) r =
        ENNReal.ofReal ((1 / t) ^ (a / 2) * (Real.Gamma (a / 2) / 2)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := a - 1) (b := t) (by linarith)
    two_pos ht
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := a - 1) (b := t) two_pos
    (by linarith) ht
  simp only [Real.rpow_two, neg_mul, sub_add_cancel] at h h1
  rw [lintegral_ofReal_Ioi measurableSet_Ioi h, h1]
  · have h2 : (1 / t) ^ (a / 2) = t ^ (-a / 2) := by
      rw [one_div, Real.inv_rpow ht.le, neg_div, Real.rpow_neg ht.le]
    rw [h2]
    congr 1
    ring
  · exact fun r hr => mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le

theorem lintegral_small {b : ℝ} (hb : 0 < b) :
    ∫⁻ r, (Ioc 0 1).indicator (fun r => ENNReal.ofReal (r ^ (b - 1))) r =
      ENNReal.ofReal (1 / b) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := b - 1)
    (by linarith))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  rw [lintegral_ofReal_Ioi measurableSet_Ioc h fun r hr => Real.rpow_nonneg hr.1.le _,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow hb.ne']

theorem lintegral_large {b : ℝ} (hb : b < 0) :
    ∫⁻ r, (Ioi 1).indicator (fun r => ENNReal.ofReal (r ^ (b - 1))) r =
      ENNReal.ofReal (1 / -b) := by
  rw [lintegral_ofReal_Ioi measurableSet_Ioi (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
    fun r hr => Real.rpow_nonneg (zero_le_one.trans (le_of_lt hr)) _,
    integral_Ioi_rpow_of_lt (by linarith) one_pos]
  simp [neg_div, div_neg]

/-- **The integral of one variable on the mass shell.** -/
theorem lintegral_shell_le {a c S : ℝ} (ha : 0 < a) (hc : 0 < c) (hS : 0 ≤ S) :
    ∫⁻ r, (Ioi 0).indicator (fun r => ENNReal.ofReal
      (r ^ (a - 1) * Real.exp (-(c * (r ^ 2 / (r + S)))))) r ≤
        ENNReal.ofReal ((2 / c) ^ a * Real.Gamma a) +
          ENNReal.ofReal ((2 / c) ^ (a / 2) * (Real.Gamma (a / 2) / 2)) *
            ENNReal.ofReal (S ^ (a / 2)) := by
  have h1 := lintegral_gamma (b := a) (t := c / 2) ha (by positivity)
  rw [one_div_div] at h1
  rw [← h1]
  rcases hS.eq_or_lt with rfl | hS
  · refine le_add_right (lintegral_mono fun r => indicator_le_indicator' fun hr => ?_)
    have hr : 0 < r := hr
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.rpow_nonneg hr.le _))
    have h2 : r ^ 2 / (r + 0) = r := by field_simp; ring
    rw [h2]
    nlinarith
  · have h2 := lintegral_square (a := a) (t := c / (2 * S)) ha (by positivity)
    have h3 : (1 / (c / (2 * S))) ^ (a / 2) = (2 / c) ^ (a / 2) * S ^ (a / 2) := by
      rw [← Real.mul_rpow (by positivity) hS.le]
      congr 1
      field_simp
    rw [h3, mul_right_comm, ENNReal.ofReal_mul (by positivity)] at h2
    rw [← h2, ← lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr, indicator_of_mem hr, indicator_of_mem hr]
      have hr : 0 < r := hr
      rcases le_total S r with h4 | h4
      · refine le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.rpow_nonneg hr.le _)))
        have h5 : r / 2 ≤ r ^ 2 / (r + S) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]
          nlinarith
        calc c / 2 * r = c * (r / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 hc.le
      · refine le_add_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.rpow_nonneg hr.le _)))
        have h5 : r ^ 2 / (2 * S) ≤ r ^ 2 / (r + S) := by gcongr; linarith
        calc c / (2 * S) * r ^ 2 = c * (r ^ 2 / (2 * S)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 hc.le
    · simp [indicator_of_notMem hr]

omit [Fintype ι] in
/-- A power of a sum is at most a constant times the sum of the powers. -/
theorem rpow_sum_le {K : List ι} (c x : ι → ℝ) (hc : ∀ i ∈ K, 0 ≤ c i) (hx : ∀ i ∈ K, 0 ≤ x i)
    {β : ℝ} (hβ : 0 < β) : (K.map fun i => c i * x i).sum ^ β ≤
      (K.map c).sum ^ β * (K.map fun i => x i ^ β).sum := by
  classical
  rcases K.eq_nil_or_concat with rfl | hK
  · simp [Real.zero_rpow hβ.ne']
  have hne : K.toFinset.Nonempty := by
    obtain ⟨K', i, rfl⟩ := hK
    exact ⟨i, by simp⟩
  obtain ⟨j, hj, hm⟩ := K.toFinset.exists_max_image x hne
  simp only [List.mem_toFinset] at hj hm
  have h1 : (K.map fun i => c i * x i).sum ≤ (K.map c).sum * x j := by
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hc i hi)
  have h2 : 0 ≤ (K.map fun i => c i * x i).sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (hc i hi) (hx i hi)
  have h3 : 0 ≤ (K.map c).sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hc i hi
  refine (Real.rpow_le_rpow h2 h1 hβ.le).trans ?_
  rw [Real.mul_rpow h3 (hx j hj)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h3 _)
  exact List.single_le_sum (fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact Real.rpow_nonneg (hx i hi) _) _ (List.mem_map_of_mem hj)

end QED.DimReg.LineBound

end
