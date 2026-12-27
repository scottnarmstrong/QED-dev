/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussDecay
public import QED.DimReg.GaussSmooth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Dropping a line

`IsVal.contract`: a value of the label `n` for the lines `g`, in which the power of the line `i` is
at most `0`, is the value of the same label for the lines without `i`, where the line `i` is a
numerator. The integral over the parameter of the line `i` gives the density at the parameter `0`.
-/

@[expose] public section

open Matrix Set MvPolynomial MeasureTheory QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.DilVal

namespace QED.DimReg.GaussForm

variable {L K N : ℕ} {E : GaussForm L K} {d s : ℝ}

/-- The determinant grows along the ray of a line that carries a loop momentum. -/
theorem Lines.ray_bound {g : Fin N ↪ Fin K} (h : E.Lines g s) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) {b : Fin K} (hb : b ∉ range g) {u : Fin (L + 1) → ℝ}
    (hu : E.B b = vecMulVec u u) (hu' : ∃ j : Fin L, u j.castSucc ≠ 0) :
    ∃ κ > 0, ∀ t : ℝ, 0 ≤ t →
      κ * (1 + t) ≤ eval (Function.update (mellinZeroExtend g x) b t) E.polyU := by
  let w : Fin L → ℝ := fun j => u j.castSucc
  let A := loopBlock (E.Q (mellinZeroExtend g x))
  have hdet : 0 < A.det := h.mem_dom hx
  have hpsd : A.PosSemidef := by
    have h1 : A = ∑ i, x i • loopBlock (E.B (g i)) := by
      simp only [A, Q_extend]
      refine Matrix.ext fun a c => ?_
      simp [loopBlock, Matrix.sum_apply]
    rw [h1]
    refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (hx i).le
    obtain ⟨v, hv, -⟩ := h.line i
    rw [hv]
    exact posSemidef_vecMulVec_self_star fun a : Fin L => v a.castSucc
  have hpd : A.PosDef := hpsd.posDef_iff_det_ne_zero.2 hdet.ne'
  have hw : w ≠ 0 := fun h0 => hu'.elim fun j hj => hj (congrFun h0 j)
  have hρ : 0 < w ⬝ᵥ A⁻¹.mulVec w := hpd.inv.dotProduct_mulVec_pos hw
  have key (t : ℝ) : eval (Function.update (mellinZeroExtend g x) b t) E.polyU =
      A.det * (1 + t * (w ⬝ᵥ A⁻¹.mulVec w)) := by
    have h1 : loopBlock (E.Q (Function.update (mellinZeroExtend g x) b t)) =
        A + replicateCol Unit (t • w) * replicateRow Unit w := by
      have h2 : E.Q (Function.update (mellinZeroExtend g x) b t) =
          E.Q (mellinZeroExtend g x) + t • E.B b := by
        simp only [Q]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
          ← Finset.sum_erase_add _ (fun h => mellinZeroExtend g x h • E.B h) (Finset.mem_univ b),
          Function.update_self, mellinZeroExtend_off g x hb, zero_smul, add_zero]
        refine congrArg (· + _) (Finset.sum_congr rfl fun h hh => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]
      rw [h2, hu]
      refine Matrix.ext fun a c => ?_
      simp [A, loopBlock, w, vecMulVec_apply, Matrix.mul_apply]
    rw [eval_polyU, h1, det_add_replicateCol_mul_replicateRow hdet.ne'.isUnit]
    congr 1
    rw [det_unique, Matrix.add_apply, one_apply_eq, Matrix.mul_assoc]
    simp [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  refine ⟨A.det * min 1 (w ⬝ᵥ A⁻¹.mulVec w), mul_pos hdet (lt_min one_pos hρ), fun t ht => ?_⟩
  rw [key, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hdet.le
  have h1 := min_le_left 1 (w ⬝ᵥ A⁻¹.mulVec w)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (w ⬝ᵥ A⁻¹.mulVec w)) ht
  nlinarith

/-- The extension by `0` of a point with one more coordinate. -/
theorem mellinZeroExtend_insertNth (g : Fin (N + 1) ↪ Fin K) (i : Fin (N + 1)) (t : ℝ)
    (x : Fin N → ℝ) : mellinZeroExtend g (i.insertNth t x) =
      Function.update (mellinZeroExtend (i.succAboveEmb.trans g) x) (g i) t := by
  funext b
  by_cases hb : b ∈ range g
  · obtain ⟨j, rfl⟩ := hb
    rw [mellinZeroExtend_apply]
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
    · simp
    · rw [Function.update_of_ne (g.injective.ne (Fin.succAbove_ne i j)),
        Fin.insertNth_apply_succAbove]
      exact (mellinZeroExtend_apply (i.succAboveEmb.trans g) x j).symm
  · have h1 : b ∉ range (i.succAboveEmb.trans g) := fun ⟨j, hj⟩ => hb ⟨_, hj⟩
    rw [mellinZeroExtend_off _ _ hb, Function.update_of_ne fun h => hb ⟨i, h.symm⟩,
      mellinZeroExtend_off _ _ h1]

/-- **A line with a power at most `0` can be dropped.** -/
theorem IsVal.contract {g : Fin (N + 1) ↪ Fin K} {i : Fin (N + 1)} (hd : 0 < d)
    (h : E.Lines g s) (h' : E.Lines (i.succAboveEmb.trans g) s) {n : Fin K → ℤ} {v : ℂ}
    (hi : n (g i) ≤ 0) (hv : E.IsVal g d s n v) :
    E.IsVal (i.succAboveEmb.trans g) d s n v := by
  intro k hk
  have hoff : g i ∉ range (i.succAboveEmb.trans g) := fun ⟨j, hj⟩ =>
    Fin.succAbove_ne i j (g.injective hj)
  have hki := hk.off _ hoff
  have hl : Lift g n (k + Pi.single (g i) 1) := by
    refine ⟨fun j => ?_, fun b hb => ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simp only [Pi.add_apply, Pi.single_eq_same]
        push_cast
        omega
      · simpa [g.injective.ne (Fin.succAbove_ne i j)] using hk.one_le j
    · have h1 : b ≠ g i := fun h => hb ⟨i, h.symm⟩
      simpa [h1] using hk.off b fun ⟨j, hj⟩ => hb ⟨_, hj⟩
  let e : Fin (N + 1) ≃ Fin N ⊕ Unit := (finSuccEquiv' i).trans (Equiv.optionEquivSumPUnit _)
  have he (a : Fin N → ℝ) (z : Unit → ℝ) : Sum.elim a z ∘ e = i.insertNth (z ()) a := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩ <;> simp [e]
  have hdens (a : Fin N → ℝ) (t : ℝ) :
      E.dens g d s n (k + Pi.single (g i) 1) (i.insertNth t a) =
        (∏ j, (a j : ℂ) ^ (n (g (i.succAbove j)) + k (g (i.succAbove j)) - 1) *
          (Complex.Gamma (n (g (i.succAbove j)) + k (g (i.succAbove j))))⁻¹) *
        insPow (k + Pi.single (g i) 1) (fun y => (E.gauss d s y : ℂ))
          (Function.update (mellinZeroExtend (i.succAboveEmb.trans g) a) (g i) t) := by
    rw [dens, mellinZeroExtend_insertNth, Fin.prod_univ_succAbove _ i]
    congr 1
    have h1 : (n (g i) : ℤ) + ((k + Pi.single (g i) 1 : Fin K → ℕ) (g i) : ℤ) = 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      push_cast
      omega
    have h2 : (n (g i) : ℂ) + ((k + Pi.single (g i) 1 : Fin K → ℕ) (g i) : ℂ) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
    rw [h1, h2, sub_self, zpow_zero, Complex.Gamma_one, inv_one, one_mul, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [g.injective.ne (Fin.succAbove_ne i j)]
  obtain ⟨u, hu, hu'⟩ := h.line i
  have hs : Smooth {y | 0 < eval y E.polyU} fun y => (E.gauss d s y : ℂ) := by
    have h1 : {y | 0 < eval y E.polyU} = E.dom := by
      ext y
      simp only [dom, eval_polyU]
    rw [h1]
    exact E.smooth_gauss d s
  have hray (a : Fin N → ℝ) (ha : a ∈ orth (Fin N)) :=
    let h1 := h'.ray_bound (mem_orth.1 ha) hoff hu hu'
    integral_insPow_ray h.symm hu (h.mass i) (mellinZeroExtend_off _ a hoff)
      h1.choose_spec.1 h1.choose_spec.2 hd hs k
  have hunit (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi 0)) :
      IntegrableOn (fun z : Unit → ℝ => f (z ())) (orth Unit) ∧
        ∫ z in orth Unit, f (z ()) = ∫ t in Ioi 0, f t := by
    have hm := (volume_preserving_funUnique Unit ℝ).restrict_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (Ioi 0)
    have h1 : MeasurableEquiv.funUnique Unit ℝ ⁻¹' Ioi 0 = orth Unit := by
      ext z
      rw [mem_orth]
      exact ⟨fun h _ => h, fun h => h ()⟩
    rw [h1] at hm
    exact ⟨(hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf,
      hm.integral_comp (MeasurableEquiv.measurableEmbedding _) f⟩
  have h1 := (hv _ hl).comp_equiv e
  refine (h1.proj fun a ha => ?_).congr fun a ha => ?_
  · simp only [he, hdens]
    exact Integrable.const_mul (hunit _ (hray a ha).1).1 _
  · simp only [he, hdens]
    rw [integral_const_mul, (hunit _ (hray a ha).1).2, (hray a ha).2, dens]
    rfl

/-- Existence of values passes to the smaller set of lines. -/
theorem Valued.contract {g : Fin (N + 1) ↪ Fin K} {i : Fin (N + 1)} (hd : 0 < d)
    (h : E.Lines g s) (h' : E.Lines (i.succAboveEmb.trans g) s) (hv : E.Valued g d s) :
    E.Valued (i.succAboveEmb.trans g) d s := by
  intro n hn
  have hoff : g i ∉ range (i.succAboveEmb.trans g) := fun ⟨j, hj⟩ =>
    Fin.succAbove_ne i j (g.injective hj)
  have hn' : Off g n := fun b hb => hn b fun ⟨j, hj⟩ => hb ⟨_, hj⟩
  obtain ⟨v, h1⟩ := hv n hn'
  exact ⟨v, h1.contract hd h h' (hn _ hoff)⟩

end QED.DimReg.GaussForm
