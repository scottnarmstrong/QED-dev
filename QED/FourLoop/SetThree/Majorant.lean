/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossBG
import QED.ThreeLoopE.SetEF3aDom
import QED.ThreeLoopE.SetEF3dDom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Majorants with logarithms of the photon parameters

A one-loop vacuum polarization on a photon line replaces the weight `1` of the photon parameter `a`
by a weight that is bounded by a constant times `1 + |log a|`. The densities of the three-loop
vertex must therefore have an integrable majorant after multiplication with

`photonLog a = ∏ i, (1 + |log (a i)|)`,

the product over the photon parameters.

* `ETerm.logW`: the term whose density is multiplied by `photonLog` of its photon parameters; its
  value is `photonLog a` times the value of the term.
* `CrossSum.logW`: all terms of a finite sum multiplied in this way; since `photonLog` is a product
  over the photons and symmetric in them, the value of the sum is multiplied by `photonLog`.
* `logDom_of_pMaj`: a density with a bound by the majorant `pMaj δ` of Theorem R has an integrable
  majorant after multiplication with `photonLog`, because
  `(1 + |log t|) exp(-δ |log t|) ≤ (1 + 2 / δ) exp(-δ |log t| / 2)`.
* `crossSum_logW_dom`: every density of the finite sum for the three-loop vertex, multiplied by
  `photonLog`, is dominated, if this holds for the densities of f3c and f3j.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg.DilVal QED.ThreeLoopE.SetESep
open QED.ChainProof.SetECrossDom QED.ChainProof.SetECrossMaj
open QED.ThreeLoopE

namespace QED.FourLoop.SetThree

/-- The product of `1 + |log (a i)|` over the photon parameters. -/
noncomputable def photonLog {p : ℕ} (a : Fin p → ℝ) : ℝ := ∏ i, (1 + |Real.log (a i)|)

theorem one_le_photonLog {p : ℕ} (a : Fin p → ℝ) : 1 ≤ photonLog a := by
  unfold photonLog
  induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _)) ih

theorem photonLog_pos {p : ℕ} (a : Fin p → ℝ) : 0 < photonLog a :=
  one_pos.trans_le (one_le_photonLog a)

theorem photonLog_perm {p : ℕ} (a : Fin p → ℝ) (s : Equiv.Perm (Fin p)) :
    photonLog (a ∘ s) = photonLog a :=
  Equiv.prod_comp s fun i => 1 + |Real.log (a i)|

/-- The product over two groups of photons. -/
theorem photonLog_add {m n : ℕ} (a : Fin (m + n) → ℝ) :
    photonLog a = photonLog (a ∘ Fin.castAdd n) * photonLog (a ∘ Fin.natAdd m) := by
  simp only [photonLog, Fin.prod_univ_add, Function.comp_apply]

theorem measurable_photonLog {p : ℕ} : Measurable (photonLog (p := p)) := by
  unfold photonLog
  refine Finset.measurable_prod _ fun i _ => ?_
  exact measurable_const.add
    (by simpa only [Real.norm_eq_abs, Function.comp_apply] using
      (Real.measurable_log.comp (measurable_pi_apply i)).norm)

/-! ### Terms and sums with the weight -/

/-- The density multiplied by `photonLog` of the first `p` parameters. -/
noncomputable def logF {p q : ℕ} (f : ℂ → (Fin (p + q) → ℝ) → ℂ) (d : ℂ)
    (α : Fin (p + q) → ℝ) : ℂ := (photonLog (α ∘ Fin.castAdd q) : ℂ) * f d α

/-- The term whose density is multiplied by `photonLog` of its photon parameters. -/
noncomputable def logW {p : ℕ} (T : ETerm p) : ETerm p := ⟨T.q, T.c, logF T.f⟩

theorem logW_val {p : ℕ} (T : ETerm p) (d : ℂ) (a : Fin p → ℝ) :
    (logW T).val d a = photonLog a * T.val d a := by
  have e (y : Fin T.q → ℝ) : Fin.append a y ∘ Fin.castAdd T.q = a := by ext; simp
  have h : partInt (logF T.f d) a = photonLog a * partInt (T.f d) a := by
    simp only [partInt, logF, e]
    exact integral_const_mul _ _
  change T.c d * partInt (logF T.f d) a = _
  rw [h, ETerm.val]
  ring

/-- All terms of the sum multiplied by `photonLog` of their photon parameters. -/
noncomputable def sumLogW (S : CrossSum) : CrossSum where
  three := S.three.map logW
  prod := S.prod.map fun T => (logW T.1, logW T.2)
  triple := S.triple.map fun T => (logW T.1, logW T.2.1, logW T.2.2)

/-- **The value of the sum is multiplied by `photonLog`.** -/
theorem sumLogW_val (S : CrossSum) (d : ℂ) (a : Fin 3 → ℝ) :
    (sumLogW S).val d a = photonLog a * S.val d a := by
  have h (a : Fin 3 → ℝ) := photonLog_add (m := 1) (n := 2) a
  have h' (a : Fin 2 → ℝ) := photonLog_add (m := 1) (n := 1) a
  simp only [CrossSum.val, sumLogW, photonSym, List.map_map]
  rw [mul_left_comm]
  refine congrArg _ ((Finset.sum_congr rfl fun s _ => ?_).trans (Finset.mul_sum _ _ _).symm)
  rw [← photonLog_perm a s, mul_add, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  congr 1
  · congr 1
    · exact congrArg List.sum (List.map_congr_left fun T _ => logW_val T d _)
    · refine congrArg List.sum (List.map_congr_left fun T _ => ?_)
      simp only [Function.comp_apply, logW_val]
      rw [h (a ∘ s)]
      push_cast
      ring
  · refine congrArg List.sum (List.map_congr_left fun T _ => ?_)
    simp only [Function.comp_apply, logW_val]
    rw [h (a ∘ s), h' ((a ∘ s) ∘ Fin.natAdd 1)]
    push_cast
    ring

/-! ### Densities with the majorant of Theorem R -/

/-- A small power absorbs the logarithm. -/
theorem log_mul_pMaj₁_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    (1 + |Real.log t|) * SetEPC.pMaj₁ δ t ≤ (1 + 2 / δ) * SetEPC.pMaj₁ (δ / 2) t := by
  have hx := abs_nonneg (Real.log t)
  set x := |Real.log t| with hxd
  have e : Real.exp (-(δ * x)) = Real.exp (-(δ / 2 * x)) * Real.exp (-(δ / 2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (1 + x) * Real.exp (-(δ / 2 * x)) ≤ 1 + 2 / δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 := Real.add_one_le_exp (δ / 2 * x)
    have h3 : x = 2 / δ * (δ / 2 * x) := by field_simp
    have h4 : 0 ≤ 2 / δ := by positivity
    have h5 : 0 ≤ δ / 2 * x := by positivity
    calc 1 + x = 1 + 2 / δ * (δ / 2 * x) := by rw [← h3]
      _ ≤ (1 + 2 / δ) * (δ / 2 * x + 1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  simp only [SetEPC.pMaj₁, ← hxd]
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
  gcongr

/-- The product over all parameters. -/
theorem photonLog_mul_pMaj_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    photonLog α * SetEPC.pMaj δ α ≤ (1 + 2 / δ) ^ n * SetEPC.pMaj (δ / 2) α := by
  have e : (1 + 2 / δ) ^ n = ∏ _i : Fin n, (1 + 2 / δ) := by simp
  rw [photonLog, SetEPC.pMaj, SetEPC.pMaj, e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => log_mul_pMaj₁_le hδ (hα i)
  have := hα i
  unfold SetEPC.pMaj₁
  positivity

theorem photonLog_castAdd_le {p q : ℕ} (α : Fin (p + q) → ℝ) :
    photonLog (α ∘ Fin.castAdd q) ≤ photonLog α := by
  rw [photonLog_add α]
  exact le_mul_of_one_le_right (photonLog_pos _).le (one_le_photonLog _)

theorem norm_logF {p q : ℕ} (f : ℂ → (Fin (p + q) → ℝ) → ℂ) (d : ℂ) (α : Fin (p + q) → ℝ) :
    ‖logF f d α‖ = photonLog (α ∘ Fin.castAdd q) * ‖f d α‖ := by
  rw [logF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (photonLog_pos _).le]

/-- **A bound by the majorant of Theorem R stays such a bound**, with half the exponent, after
multiplication with the logarithms of the photon parameters. -/
theorem logF_le_of_pMaj {p q : ℕ} {f : ℂ → (Fin (p + q) → ℝ) → ℂ} {ρ δ : ℝ} (hδ : 0 < δ)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin (p + q) → ℝ, (∀ i, 0 < α i) →
      ‖f d α‖ ≤ K * SetEPC.pMaj δ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin (p + q) → ℝ, (∀ i, 0 < α i) →
      ‖logF f d α‖ ≤ K * SetEPC.pMaj (δ / 2) α := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K * (1 + 2 / δ) ^ (p + q), by positivity, fun d hd α hα => ?_⟩
  rw [norm_logF]
  calc _ ≤ photonLog α * (K * SetEPC.pMaj δ α) :=
        mul_le_mul (photonLog_castAdd_le α) (h d hd α hα) (norm_nonneg _) (photonLog_pos _).le
    _ = K * (photonLog α * SetEPC.pMaj δ α) := by ring
    _ ≤ K * ((1 + 2 / δ) ^ (p + q) * SetEPC.pMaj (δ / 2) α) :=
        mul_le_mul_of_nonneg_left (photonLog_mul_pMaj_le hδ hα) hK
    _ = _ := by ring

/-- A term with a bound by the majorant of Theorem R is dominated with the logarithms. -/
theorem logW_dom_of_pMaj {p : ℕ} {T : ETerm p} (hc : ContinuousAt T.c 4) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin (p + T.q) → ℝ,
      (∀ i, 0 < α i) → ‖T.f d α‖ ≤ K * SetEPC.pMaj δ α) : (logW T).Dom :=
  ETerm.dom_of_pMaj (T := logW T) hc hρ (half_pos hδ) (logF_le_of_pMaj hδ h)

/-- The order of the two bounds in the statements for f3a and f3d. -/
theorem pMaj_bound_swap {n : ℕ} {f : ℂ → (Fin n → ℝ) → ℂ} {ρ δ : ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Fin n → ℝ) (d : ℂ), (∀ e, 0 < α e) → ‖d - 4‖ ≤ ρ →
      ‖f d α‖ ≤ C * SetEPC.pMaj δ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℂ, ‖d - 4‖ ≤ ρ → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) →
      ‖f d α‖ ≤ K * SetEPC.pMaj δ α := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun d hd α hα => h α d hα hd⟩

/-! ### The finite sum for the three-loop vertex -/

theorem crossProd_logW_dom : ∀ T ∈ crossProd, (logW T.1).Dom ∧ (logW T.2).Dom := by
  have h1 : ContinuousAt (1 : ℂ → ℂ) 4 := continuousAt_const
  have hP : ContinuousAt projP 4 := by unfold projP; fun_prop
  simp only [crossProd, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact logW_dom_of_pMaj (hP.div_const _) (by norm_num) (by norm_num) ThmR.J1.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.A2a.dominated
  · exact logW_dom_of_pMaj (hP.div_const _) (by norm_num) (by norm_num) ThmR.J1.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.A2b.dominated
  · exact logW_dom_of_pMaj (hP.neg.div_const _) (by norm_num) (by norm_num) ThmR.F1.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.J2a.dominated
  · exact logW_dom_of_pMaj (hP.neg.div_const _) (by norm_num) (by norm_num) ThmR.F1.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.J2b.dominated
  · exact logW_dom_of_pMaj (hP.div_const _) (by norm_num) (by norm_num) ThmR.F1p.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.Y2a.dominated
  · exact logW_dom_of_pMaj (hP.div_const _) (by norm_num) (by norm_num) ThmR.F1p.dominated
  · exact logW_dom_of_pMaj h1 (by norm_num) (by norm_num) ThmR.Y2b.dominated

/-- **Every density of the finite sum for the three-loop vertex is dominated with the logarithms of
the photon parameters**, if this holds for the densities of f3c and f3j. -/
theorem crossSum_logW_dom (hC : (logW (⟨5, 1, SetEF3c.cSharp⟩ : ETerm 3)).Dom)
    (hJ : (logW (⟨3, fun _ => 1 / 4, SetEF3j.jSharp⟩ : ETerm 3)).Dom) :
    (sumLogW (crossSum termB termG)).Dom := by
  refine ⟨?_, ?_, by simp [crossSum, sumLogW]⟩
  · simp only [crossSum, sumLogW, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, hC, ?_, ?_, ?_, ?_, hJ⟩
    · exact logW_dom_of_pMaj continuousAt_const (by norm_num) (by norm_num)
        (pMaj_bound_swap SetEF3a.aSharp_le)
    · exact logW_dom_of_pMaj continuousAt_const (by norm_num) (by norm_num) SetEF3b.R.data_le
    · exact logW_dom_of_pMaj continuousAt_const (by norm_num) (by norm_num)
        (pMaj_bound_swap SetEF3d.dSharp_le)
    · exact logW_dom_of_pMaj continuousAt_const (by norm_num) (by norm_num) SetEF3g.R.data_le
    · exact logW_dom_of_pMaj (by fun_prop) (by norm_num) (by norm_num) SetEF3h.R.data_le
    · exact logW_dom_of_pMaj continuousAt_const (by norm_num) (by norm_num) SetEF3i.R.data_le
  · intro T hT
    simp only [crossSum, sumLogW, List.mem_map] at hT
    obtain ⟨T, hT, rfl⟩ := hT
    exact crossProd_logW_dom T hT

end QED.FourLoop.SetThree
