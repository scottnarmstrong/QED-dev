/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Convergence
public import QED.FourLoop.LoopA.RankOne
import QED.DimReg.GaussPower
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limits of the functions for `T → ∞`

A label with the power `1` of the line with the constant `T`, multiplied by `T`, has for `T → ∞`
the limit of the label without this line. The error is at most `C T ^ (-1 / 4)`: the integral of
the other parameters, as a function of the parameter `x` of this line, changes by `C x ^ (1 / 4)`.
The momentum of the line is the difference of the momenta of two other lines.

* `integrable_weight`: the integral of `U ^ (-2) (1 + S) ^ (-2)` converges, where `S` is the
  exponent and the sum of the powers is less than `10`;
* `exists_gauss_sub_le`: the change of the integrand with `x`;
* `decays_inf_lim`: **the two limits at infinity**, and the bounds of the derivatives.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm QED.DimReg.F3cJet
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopA

/-! ### The determinant and the exponent -/

section Form

variable {L K m : ℕ}

/-- The determinant of the loop momenta. -/
@[expose] noncomputable def detU (E : GaussForm L K) (g : Fin m ↪ Fin K) (x : Fin m → ℝ) : ℝ :=
  (loopBlock (E.Q (mellinZeroExtend g x))).det

/-- The exponent for the external square `-1`. -/
@[expose] noncomputable def expS (E : GaussForm L K) (g : Fin m ↪ Fin K) (x : Fin m → ℝ) : ℝ :=
  ∑ i, x i * E.m (g i) - schur (E.Q (mellinZeroExtend g x))

variable {E : GaussForm L K}

theorem gauss_four {g : Fin m ↪ Fin K} {x : Fin m → ℝ} (h : 0 < detU E g x) :
    E.gauss 4 (-1) (mellinZeroExtend g x) = (detU E g x ^ 2)⁻¹ * Real.exp (-expS E g x) := by
  rw [gauss, sum_extend_mul]
  congr 1
  · rw [show (-4 / 2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by exact h.le), Real.rpow_two]
    rfl
  · congr 1
    rw [expS]
    ring

/-- The lines without the first one. -/
@[expose] def tailEmb {N : ℕ} (g : Fin (m + 1) ↪ Fin N) : Fin m ↪ Fin N :=
  ⟨fun i => g i.succ, fun _ _ h => Fin.succ_injective _ (g.injective h)⟩

variable {g : Fin (m + 1) ↪ Fin K} {u : Fin (m + 1) → Fin (L + 1) → ℝ}

theorem Q_cons (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) (x₀ : ℝ) (x : Fin m → ℝ) :
    E.Q (mellinZeroExtend g (Fin.cons x₀ x)) =
      E.Q (mellinZeroExtend (tailEmb g) x) + x₀ • vecMulVec (u 0) (u 0) := by
  rw [Q_extend, Q_extend, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hB 0]
  exact add_comm _ _

theorem posDef_loopBlock {g : Fin m ↪ Fin K} {u : Fin m → Fin (L + 1) → ℝ}
    (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i)) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hU : 0 < detU E g x) : (loopBlock (E.Q (mellinZeroExtend g x))).PosDef := by
  have h1 : (loopBlock (E.Q (mellinZeroExtend g x))).PosSemidef := by
    rw [loopBlock_Q_extend hB]
    exact posSemidef_sum _ fun i _ =>
      (by simpa using posSemidef_vecMulVec_self_star (loopPart u i) :
        (vecMulVec (loopPart u i) (loopPart u i)).PosSemidef).smul (hx i).le
  exact h1.posDef_iff_det_ne_zero.2 hU.ne'

/-- **The change of the integrand with the parameter of the first line.** The vector of this line is
the difference of the vectors of the lines `a` and `b`. -/
theorem exists_gauss_sub_le (hB : ∀ i, E.B (g i) = vecMulVec (u i) (u i))
    (h0 : u 0 (Fin.last L) = 0) (hm : E.m (g 0) = 0) {a b : Fin m} (hab : a ≠ b)
    (hv : loopPart u 0 = loopPart u b.succ - loopPart u a.succ)
    (hU : ∀ x ∈ orth (Fin m), 0 < detU E (tailEmb g) x)
    (hS : ∀ x ∈ orth (Fin (m + 1)), 0 ≤ expS E g x) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ : ℝ, 0 < x₀ → ∀ x ∈ orth (Fin m),
      |E.gauss 4 (-1) (mellinZeroExtend g (Fin.cons x₀ x)) -
        E.gauss 4 (-1) (mellinZeroExtend (tailEmb g) x)| ≤ C * x₀ ^ α *
          ((x a ^ (-α) + x b ^ (-α)) * (detU E (tailEmb g) x * (1 + expS E (tailEmb g) x)) ^
            (-2 : ℝ)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_exp_sub_le hα hα1
  refine ⟨C, hC, fun x₀ hx₀ x hx => ?_⟩
  have hx' := mem_orth.1 hx
  have hu' : ∀ i, E.B (tailEmb g i) = vecMulVec (u i.succ) (u i.succ) := fun i => hB i.succ
  have hA := posDef_loopBlock hu' hx' (hU x hx)
  set Q := E.Q (mellinZeroExtend (tailEmb g) x) with hQ
  set A := loopBlock Q with hAdef
  set v := loopPart u 0 with hvdef
  set w : Fin L → ℝ := fun i => Q i.castSucc (Fin.last L) with hw
  set s := v ⬝ᵥ A⁻¹ *ᵥ v with hs
  set t := v ⬝ᵥ A⁻¹ *ᵥ w with ht
  have hs0 : 0 ≤ s := dot_inv_nonneg hA v
  -- the first line
  have h2 (y : ℝ) : loopBlock (E.Q (mellinZeroExtend g (Fin.cons y x))) =
      A + y • vecMulVec v v := by
    rw [Q_cons hB]
    exact Matrix.ext fun i j => rfl
  have h3 (y : ℝ) : detU E g (Fin.cons y x) = detU E (tailEmb g) x * (1 + y * s) := by
    rw [detU, h2, det_add_rankOne hA]
    rfl
  have h4 (y : ℝ) (hy : 0 ≤ y) : expS E g (Fin.cons y x) =
      expS E (tailEmb g) x - y * t ^ 2 / (1 + y * s) := by
    have h5 : (fun i : Fin L => E.Q (mellinZeroExtend g (Fin.cons y x)) i.castSucc (Fin.last L)) =
        w := by
      funext i
      rw [Q_cons hB]
      change Q i.castSucc (Fin.last L) + y * (u 0 i.castSucc * u 0 (Fin.last L)) = _
      rw [h0, mul_zero, mul_zero, add_zero]
    have h6 : E.Q (mellinZeroExtend g (Fin.cons y x)) (Fin.last L) (Fin.last L) =
        Q (Fin.last L) (Fin.last L) := by
      rw [Q_cons hB]
      change Q (Fin.last L) (Fin.last L) + y * (u 0 (Fin.last L) * u 0 (Fin.last L)) = _
      rw [h0, mul_zero, mul_zero, add_zero]
    have h7 : schur (E.Q (mellinZeroExtend g (Fin.cons y x))) =
        schur Q + y * t ^ 2 / (1 + y * s) := by
      rw [schur, h5, h6, h2, dot_inv_add_rankOne hA v w hy, schur]
      ring
    rw [expS, h7, Fin.sum_univ_succ, Fin.cons_zero, hm, mul_zero, zero_add, expS]
    simp only [Fin.cons_succ]
    change _ = ∑ i : Fin m, x i * E.m (g i.succ) - schur Q - _
    ring
  have hpos (y : ℝ) (hy : 0 ≤ y) : 0 < 1 + y * s := by
    have := mul_nonneg hy hs0
    linarith
  have h5 (y : ℝ) (hy : 0 < y) : y * t ^ 2 ≤ expS E (tailEmb g) x * (1 + y * s) := by
    have h6 := hS (Fin.cons y x) (mem_orth.2 (Fin.forall_fin_succ.2
      ⟨by simpa using hy, fun i => by simpa using hx' i⟩))
    rw [h4 y hy.le, sub_nonneg, div_le_iff₀ (hpos y hy.le)] at h6
    exact h6
  set S₀ := expS E (tailEmb g) x with hS₀
  have hS0 : 0 ≤ S₀ := by
    have h6 := h5 x₀ hx₀
    by_contra h7
    nlinarith [mul_nonneg hx₀.le (sq_nonneg t), mul_pos (neg_pos.2 (not_le.1 h7)) (hpos x₀ hx₀.le)]
  have hst : t ^ 2 ≤ s * S₀ := by
    by_contra h6
    have h7 : 0 < t ^ 2 - s * S₀ := by linarith [not_le.1 h6]
    have h8 := h5 ((S₀ + 1) / (t ^ 2 - s * S₀)) (by positivity)
    have h9 : (S₀ + 1) / (t ^ 2 - s * S₀) * (t ^ 2 - s * S₀) = S₀ + 1 := div_mul_cancel₀ _ h7.ne'
    nlinarith
  -- the estimate
  have hU0 := hU x hx
  have hμ : 1 ≤ 1 + x₀ * s := by linarith [mul_nonneg hx₀.le hs0]
  have h6 := h1 (1 + x₀ * s) S₀ (S₀ - x₀ * t ^ 2 / (1 + x₀ * s)) hμ hS0 (by
    rw [div_le_iff₀ (hpos x₀ hx₀.le), sub_mul, div_mul_cancel₀ _ (hpos x₀ hx₀.le).ne']
    nlinarith [mul_le_mul_of_nonneg_left hst hx₀.le])
    (sub_le_self _ (div_nonneg (mul_nonneg hx₀.le (sq_nonneg t)) (hpos x₀ hx₀.le).le))
  have h7 : (x₀ * s) ^ α ≤ x₀ ^ α * (x a ^ (-α) + x b ^ (-α)) := by
    have h8 : s ≤ 1 / x a + 1 / x b := by
      refine dot_inv_le hA (ε := -1) (δ := 1) (a := loopPart u a.succ) (b := loopPart u b.succ)
        (hx' a) (hx' b) (by simp) (by simp) ?_ fun y => ?_
      · rw [hv, neg_one_smul, one_smul, sub_eq_neg_add]
      · have h9 : y ⬝ᵥ A *ᵥ y = ∑ i, x i * (loopPart u i.succ ⬝ᵥ y) ^ 2 := by
          rw [hAdef, hQ, loopBlock_Q_extend (u := fun i => u i.succ) hu', sum_mulVec,
            dotProduct_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec]
          congr 1
          change y ⬝ᵥ (MulOpposite.op (loopPart u i.succ ⬝ᵥ y) • loopPart u i.succ) = _
          rw [dotProduct_smul, dotProduct_comm y]
          simp [sq]
        rw [h9]
        exact add_le_sum (f := fun i => x i * (loopPart u i.succ ⬝ᵥ y) ^ 2)
          (fun i _ => mul_nonneg (hx' i).le (sq_nonneg _)) (mem_univ a) (mem_univ b) hab
    rw [Real.mul_rpow hx₀.le hs0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx₀.le _)
    have h9 (i : Fin m) : x i ^ (-α) = (1 / x i) ^ α := by
      rw [one_div, Real.inv_rpow (hx' i).le, Real.rpow_neg (hx' i).le]
    rw [h9, h9]
    have ha := (one_div_pos.2 (hx' a)).le
    have hb := (one_div_pos.2 (hx' b)).le
    exact (Real.rpow_le_rpow hs0 h8 hα).trans (Real.rpow_add_le_add_rpow ha hb hα hα1)
  rw [gauss_four (by rw [h3]; exact mul_pos hU0 (hpos x₀ hx₀.le)), gauss_four hU0, h3,
    h4 x₀ hx₀.le, mul_pow, mul_inv, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (detU E (tailEmb g) x ^ 2)⁻¹)]
  rw [add_sub_cancel_left] at h6
  have h8 : (detU E (tailEmb g) x * (1 + S₀)) ^ (-2 : ℝ) =
      (detU E (tailEmb g) x ^ 2)⁻¹ * ((1 + S₀) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, mul_pow, mul_inv]
  rw [h8]
  calc (detU E (tailEmb g) x ^ 2)⁻¹ * _
      ≤ (detU E (tailEmb g) x ^ 2)⁻¹ * (C * (x₀ * s) ^ α * ((1 + S₀) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ (detU E (tailEmb g) x ^ 2)⁻¹ * (C * (x₀ ^ α * (x a ^ (-α) + x b ^ (-α))) *
        ((1 + S₀) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

end Form

/-! ### The weight -/

variable {P : Prob} {k : ℕ} {D : ℤ} {m : ℕ}

/-- The exponent is not negative. -/
theorem expS_nonneg (hP : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    {f : Fin m ↪ Fin (P.sec k).N} {ν : Fin m → ℝ} (hc : Conv0 P k f ν) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) :
    0 ≤ expS ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x := by
  have ho := onShell_zero hP f
  have hs : Signs (P.vecs k ∘ f) (P.masses k 0 ∘ f) := (signs_zero hP hab).comp f.injective
  let A : ((P.sec k).form P.L 0).Family (f.trans (P.sec k).lines) (-1) :=
    ho.family hs ((P.sec k).form_symm P.L 0) (fun i => hP.shell.form_eq (f i)) hc.base
      (hc.bounds.nonSplit hc.base)
  have h1 := A.evalΦ x hx
  have h2 : 0 ≤ A.S.evΦ x := A.S.Φ_nonneg hx
  rw [← h1] at h2
  have h3 := nonneg_of_mul_nonneg_right h2 (det_pos_zero hP hc.base hx)
  rw [expS]
  linarith

/-- **The weight is integrable.** -/
theorem integrable_weight (hP : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    {f : Fin m ↪ Fin (P.sec k).N} {ν : Fin m → ℝ} (hc : Conv0 P k f ν)
    (hν : ∑ i, ν i < (P.L + 1) * 2) :
    IntegrableOn (fun x => (∏ i, x i ^ (ν i - 1)) *
      (detU ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x *
        (1 + expS ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x)) ^ (-2 : ℝ))
          (orth (Fin m)) := by
  have ho := onShell_zero hP f
  have hs : Signs (P.vecs k ∘ f) (P.masses k 0 ∘ f) := (signs_zero hP hab).comp f.injective
  let A : ((P.sec k).form P.L 0).Family (f.trans (P.sec k).lines) (-1) :=
    ho.family hs ((P.sec k).form_symm P.L 0) (fun i => hP.shell.form_eq (f i)) hc.base
      (hc.bounds.nonSplit hc.base)
  have h1 : RowsPos A.W.F A.S.l 0 ν 2 := by
    intro t ht
    obtain ⟨r, e, -, hg, rfl⟩ := (mem_allRows (u := loopPart (P.vecs k ∘ f))).1 ht
    simp only [rowL_getD, rowL_getD_last]
    exact hc.bounds.row_pos (ho.kinds hs) hc.base two_pos hν hg
  refine (integrable_split_rpow A.S h1).congr_fun (fun x hx => ?_) measurableSet_orth
  have h2 : detU ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x = A.S.evU x := A.evalU x hx
  have h3 : detU ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x *
      (1 + expS ((P.sec k).form P.L 0) (f.trans (P.sec k).lines) x) = A.W.g x := by
    rw [A.S.eval_G, ← A.evalΦ x hx, ← h2, detU, expS]
    ring
  simp only [h3, pow_zero, one_mul, Nat.cast_zero, add_zero]

/-! ### The integral over the first parameter -/

theorem setIntegral_orth_succ {F : (Fin (m + 1) → ℝ) → ℝ}
    (hF : IntegrableOn F (orth (Fin (m + 1)))) : ∫ x in orth (Fin (m + 1)), F x =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in orth (Fin m), F (Fin.cons y x) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h1 (p : ℝ × (Fin m → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p =
        Fin.cons p.1 p.2 := by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
      orth (Fin (m + 1)) = Set.Ioi 0 ×ˢ orth (Fin m) := by
    ext p
    rw [Set.mem_preimage, h1, mem_orth, Fin.forall_fin_succ, Set.mem_prod, mem_orth]
    simp
  have h3 := h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F
    (orth (Fin (m + 1)))
  have h4 := (h.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [h2] at h3 h4
  refine h3.symm.trans ((setIntegral_prod _ h4).trans ?_)
  simp only [Function.comp_apply, h1]

theorem measurable_cons : Measurable fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 :
    Fin (m + 1) → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem prod_rpow_sub {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) (ν : Fin m → ℝ) (i₀ : Fin m)
    (α : ℝ) : ∏ i, x i ^ ((ν i - if i = i₀ then α else 0) - 1) =
      (∏ i, x i ^ (ν i - 1)) * x i₀ ^ (-α) := by
  have h1 : x i₀ ^ (-α) = ∏ i, x i ^ (if i = i₀ then -α else 0) := by
    rw [prod_eq_single i₀ (fun i _ hi => by rw [ite_eq_right hi, Real.rpow_zero]) (by simp),
      ite_eq_left rfl]
  rw [h1, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (mem_orth.1 hx i)]
  congr 1
  split <;> ring

/-- **The limit at infinity**: the integral with `exp (-T x)` for the first parameter `x`, times
`T`, against the integral without this line. -/
theorem exists_limit_top (hP : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    {f : Fin (m + 1) ↪ Fin (P.sec k).N} {ν ν₁ : Fin (m + 1) → ℝ} (hν : ν 0 = 1)
    (hc : Conv0 P k f ν₁) (hint : ∀ T : ℝ, 0 < T → IntegrableOn (fun x =>
      Real.exp (-(T * x 0)) * lineDens P k f ν 4 x) (orth (Fin (m + 1))))
    (hc' : Conv0 P k (tailEmb f) fun i => ν i.succ) {a b : Fin m} (hne : a ≠ b) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : Conv0 P k (tailEmb f) fun i => ν i.succ - if i = a then α else 0)
    (hb : Conv0 P k (tailEmb f) fun i => ν i.succ - if i = b then α else 0)
    (hsa : ∑ i : Fin m, (ν i.succ - if i = a then α else 0) < (P.L + 1) * 2)
    (hsb : ∑ i : Fin m, (ν i.succ - if i = b then α else 0) < (P.L + 1) * 2)
    (h0 : P.vecs k (f 0) (Fin.last P.L) = 0) (hm : P.masses k 0 (f 0) = 0)
    (hv : loopPart (P.vecs k) (f 0) =
      loopPart (P.vecs k) (f b.succ) - loopPart (P.vecs k) (f a.succ)) :
    ∃ C : ℝ, ∀ T : ℝ, 1 < T →
      |T * (∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * lineDens P k f ν 4 x) -
        ∫ x in orth (Fin m), lineDens P k (tailEmb f) (fun i => ν i.succ) 4 x| ≤ C * T ^ (-α) ∧
      |deriv (fun T => T * ∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) *
        lineDens P k f ν 4 x) T| ≤ C * T ^ (-(α + 1)) := by
  let E := (P.sec k).form P.L 0
  let g := f.trans (P.sec k).lines
  let ν' : Fin m → ℝ := fun i => ν i.succ
  let F : (Fin (m + 1) → ℝ) → ℝ := lineDens P k f ν 4
  let F' : (Fin m → ℝ) → ℝ := lineDens P k (tailEmb f) ν' 4
  let W : (Fin m → ℝ) → ℝ := fun x => (detU E (tailEmb g) x * (1 + expS E (tailEmb g) x)) ^
    (-2 : ℝ)
  obtain ⟨C, hC, h1⟩ := exists_gauss_sub_le (E := E) (g := g) (u := P.vecs k ∘ f)
    (fun i => hP.shell.form_eq (f i)) h0 hm hne hv
    (fun x hx => det_pos_zero hP hc'.base hx) (fun x hx => expS_nonneg hP hab hc hx) hα hα1
  -- the bound
  let H : (Fin m → ℝ) → ℝ := fun x => (∏ i, x i ^ (ν' i - 1)) *
    ((x a ^ (-α) + x b ^ (-α)) * W x)
  have hH : IntegrableOn H (orth (Fin m)) := by
    refine ((integrable_weight hP hab ha hsa).add (integrable_weight hP hab hb hsb)).congr
      ((ae_restrict_mem measurableSet_orth).mono fun x hx => ?_)
    change (∏ i, x i ^ ((ν' i - if i = a then α else 0) - 1)) * W x +
      (∏ i, x i ^ ((ν' i - if i = b then α else 0) - 1)) * W x = _
    rw [prod_rpow_sub hx, prod_rpow_sub hx]
    ring
  have hF' : IntegrableOn F' (orth (Fin m)) := hc'.integrable hP hab
  have h2 (y : ℝ) (hy : 0 < y) (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      |F (Fin.cons y x) - F' x| ≤ C * y ^ α * H x := by
    have hpr : 0 ≤ ∏ i, x i ^ (ν' i - 1) :=
      prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _
    have h3 : F (Fin.cons y x) = (∏ i, x i ^ (ν' i - 1)) *
        E.gauss 4 (-1) (mellinZeroExtend g (Fin.cons y x)) := by
      change (∏ i, _) * _ = _
      rw [Fin.prod_univ_succ, hν]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_self, Real.rpow_zero, one_mul]
      rfl
    rw [h3]
    change |_ - (∏ i, x i ^ (ν' i - 1)) * E.gauss 4 (-1) (mellinZeroExtend (tailEmb g) x)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hpr]
    refine (mul_le_mul_of_nonneg_left (h1 y hy x hx) hpr).trans_eq ?_
    ring
  -- the function of the first parameter
  have hmF : Measurable fun p : ℝ × (Fin m → ℝ) => F (Fin.cons p.1 p.2) - F' p.2 :=
    ((measurable_lineDens ν 4).comp measurable_cons).sub
      ((measurable_lineDens ν' 4).comp measurable_snd)
  let ψ : ℝ → ℝ := fun y => ∫ x in orth (Fin m), (F (Fin.cons y x) - F' x)
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)) :=
    (hmF.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hD (y : ℝ) (hy : 0 < y) :
      IntegrableOn (fun x => F (Fin.cons y x) - F' x) (orth (Fin m)) :=
    (hH.const_mul (C * y ^ α)).mono' (hmF.comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_orth).mono fun x hx => h2 y hy x hx)
  have hψ (y : ℝ) (hy : 0 < y) : |ψ y| ≤ (C * ∫ x in orth (Fin m), H x) * y ^ α := by
    have h3 := norm_integral_le_of_norm_le (f := fun x => F (Fin.cons y x) - F' x)
      (hH.const_mul (C * y ^ α))
      ((ae_restrict_mem measurableSet_orth).mono fun x hx => h2 y hy x hx)
    rw [integral_const_mul] at h3
    refine h3.trans_eq ?_
    ring
  obtain ⟨C', h3⟩ := exists_laplace_top hα hψm hψ
  -- the integral
  have h4 (T : ℝ) (hT : 0 < T) : T * (∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * F x) =
      T * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(T * y)) * ψ y) + ∫ x in orth (Fin m), F' x := by
    have h5 : ∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * F x =
        ∫ y in Set.Ioi (0 : ℝ), (Real.exp (-(T * y)) * ψ y +
          Real.exp (-(T * y)) * ∫ x in orth (Fin m), F' x) := by
      rw [setIntegral_orth_succ (hint T hT)]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      change ∫ x in orth (Fin m), Real.exp (-(T * y)) * F (Fin.cons y x) =
        Real.exp (-(T * y)) * ψ y + Real.exp (-(T * y)) * ∫ x in orth (Fin m), F' x
      rw [integral_const_mul, ← mul_add]
      congr 1
      rw [← integral_add (hD y hy) hF']
      simp only [sub_add_cancel]
    have h6 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (by norm_num) one_pos hT
    simp only [Real.rpow_one, Real.rpow_zero, one_mul, neg_mul] at h6
    have h7 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hT
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h7
    rw [h5, integral_add (integrable_exp_mul hα hT hψm hψ) (h6.mul_const _), integral_mul_const,
      h7]
    field_simp
  refine ⟨C', fun T hT => ?_⟩
  obtain ⟨h5, h6⟩ := h3 T hT
  have h7 : (fun T => T * ∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * F x) =ᶠ[𝓝 T]
      fun T => T * (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(T * y)) * ψ y) +
        ∫ x in orth (Fin m), F' x := (lt_mem_nhds (by linarith : (0 : ℝ) < T)).mono h4
  constructor
  · change |T * (∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * F x) -
      ∫ x in orth (Fin m), F' x| ≤ _
    rw [h4 T (by linarith), add_sub_cancel_right]
    exact h5
  · change |deriv (fun T => T * ∫ x in orth (Fin (m + 1)), Real.exp (-(T * x 0)) * F x) T| ≤ _
    rw [h7.deriv_eq, deriv_add_const]
    exact h6

/-! ### The two functions -/

/-- The data for a limit at infinity: the numbers of the two functions, the line with the constant
`T`, the other lines, and the certificates of the first label, of the second label, and of the
second label with a power that is smaller by `1 / 4` for the first or for the second line. -/
structure TopCert where
  /-- The function. -/
  src : ℕ
  /-- The function which is the limit. -/
  dst : ℕ
  /-- The line with the constant `T`. -/
  line : ℕ
  /-- The other lines. -/
  on : List ℕ
  /-- The powers for the first label. -/
  nu : List ℕ
  /-- The bases for large momenta. -/
  uv : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir : List (ℕ × ℕ)
  /-- The powers for the second label. -/
  nu' : List ℕ
  /-- The bases for large momenta. -/
  uv' : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  ir' : List (ℕ × ℕ)
  /-- The powers with a smaller power of the first line. -/
  nuA : List ℕ
  /-- The bases for large momenta. -/
  uvA : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  irA : List (ℕ × ℕ)
  /-- The powers with a smaller power of the second line. -/
  nuB : List ℕ
  /-- The bases for large momenta. -/
  uvB : List (ℕ × ℕ)
  /-- The bases for small momenta. -/
  irB : List (ℕ × ℕ)

namespace TopCert

/-- The check of the certificates with a smaller power of the line number `j`. -/
@[expose] def LowOk (c : TopCert) (k j : ℕ) (nu : List ℕ) (uv ir : List (ℕ × ℕ)) : Prop :=
  convOk prob k ⟨c.on, 4, nu, uv, ir⟩ = true ∧
    (∀ i < c.on.length, 4 * c.nu'.getD i 0 = nu.getD i 0 + if i = j then 1 else 0) ∧
      ∑ i : Fin c.on.length, nu.getD i 0 < 40

instance (c : TopCert) (k j : ℕ) (nu : List ℕ) (uv ir : List (ℕ × ℕ)) :
    Decidable (c.LowOk k j nu uv ir) := by
  unfold LowOk
  infer_instance

/-- **The check of the data for a limit.** -/
@[expose] def Ok (c : TopCert) : Prop :=
  certOk (labels.getD c.src 0) (⟨c.line :: c.on, 4, c.nu, c.uv, c.ir⟩, 1) = true ∧
    certOk (labels.getD c.dst 0) (⟨c.on, 1, c.nu', c.uv', c.ir'⟩, 0) = true ∧
      labels.getD c.dst 0 / 16 ^ 14 = labels.getD c.src 0 / 16 ^ 14 ∧ 2 ≤ c.on.length ∧
        dgt (labels.getD c.src 0) c.line = 7 ∧ (∀ i < c.on.length,
          dgt (labels.getD c.src 0) (c.on.getD i 0) = dgt (labels.getD c.dst 0) (c.on.getD i 0)) ∧
            ∀ k : Fin 2, labels.getD c.src 0 / 16 ^ 14 = k →
              c.LowOk k 0 c.nuA c.uvA c.irA ∧ c.LowOk k 1 c.nuB c.uvB c.irB ∧
                ((prob.sec k).var (c.on.getD 0 0)).b ≠ 1 ∧ ((prob.sec k).var c.line).a = 0 ∧
                  ((prob.sec k).var c.line).u.getD prob.L 0 = 0 ∧ ∀ j : Fin prob.L,
                    ((prob.sec k).var c.line).u.getD j 0 =
                      ((prob.sec k).var (c.on.getD 1 0)).u.getD j 0 -
                        ((prob.sec k).var (c.on.getD 0 0)).u.getD j 0

instance (c : TopCert) : Decidable c.Ok := by
  unfold Ok
  infer_instance

/-- What the check of a smaller power gives. -/
theorem LowOk.conv {c : TopCert} {k : Fin 2} {j : ℕ} {nu : List ℕ} {uv ir : List (ℕ × ℕ)}
    (h : c.LowOk k j nu uv ir) (hl : linesOk (prob.sec k).N c.on = true)
    (hj : j < c.on.length) {ν : Fin c.on.length → ℝ} (hν : ∀ i, ν i = c.nu'.getD i 0) :
    Conv0 prob k (lineEmb hl) (fun i => ν i - if i = ⟨j, hj⟩ then 1 / 4 else 0) ∧
      ∑ i, (ν i - if i = ⟨j, hj⟩ then 1 / 4 else 0) < ((prob.L : ℝ) + 1) * 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (fun i : Fin c.on.length => ν i - if i = ⟨j, hj⟩ then 1 / 4 else 0) =
      ConvCert.pow ⟨c.on, 4, nu, uv, ir⟩ := by
    funext i
    have h5 : (4 : ℝ) * c.nu'.getD i 0 = nu.getD i 0 + if (i : ℕ) = j then 1 else 0 := by
      exact_mod_cast h2 i i.2
    rw [ConvCert.pow, hν]
    push_cast
    by_cases h6 : (i : ℕ) = j
    · rw [ite_eq_left h6] at h5
      rw [ite_eq_left (Fin.ext h6)]
      linarith
    · rw [ite_eq_right h6] at h5
      rw [ite_eq_right fun h => h6 (congrArg Fin.val h)]
      linarith
  rw [h4]
  refine ⟨conv0_of_convOk (Families.shell k) hl h1, ?_⟩
  have h5 : (∑ i : Fin c.on.length, (nu.getD i 0 : ℝ)) < 40 := by exact_mod_cast h3
  have h6 : ((prob.L : ℕ) : ℝ) = 4 := by
    change ((4 : ℕ) : ℝ) = 4
    norm_num
  change ∑ i : Fin c.on.length, (nu.getD i 0 : ℝ) / (4 : ℕ) < _
  rw [h6, ← sum_div]
  push_cast
  linarith

/-- **What the check gives.** -/
theorem Ok.exists_le {c : TopCert} (h : c.Ok) : ∃ C : ℝ, ∀ T : ℝ, 1 < T →
    |T * labVal T (labels.getD c.src 0) - labVal T (labels.getD c.dst 0)| ≤
        C * T ^ (-(1 / 4) : ℝ) ∧
      |deriv (fun T => T * labVal T (labels.getD c.src 0)) T| ≤ C * T ^ (-(1 / 4 + 1) : ℝ) := by
  obtain ⟨h1, h2, hkk, hlen, hd0, hd, h3⟩ := h
  obtain ⟨k, hl, hk, hc, hlab, h4⟩ := labVal_eq_of_certOk h1
  obtain ⟨k', hl', hk', hc', hlab', h4'⟩ := labVal_eq_of_certOk h2
  obtain rfl : k' = k := Fin.ext (by rw [← hk, ← hk', hkk])
  obtain ⟨hA, hB, hb, ha0, hu, hu'⟩ := h3 k' hk
  have hP := Families.shell k'
  let f : Fin (c.on.length + 1) ↪ Fin (prob.sec k').N := lineEmb hl
  let κ := labels.getD c.src 0
  let κ' := labels.getD c.dst 0
  have hf : tailEmb f = lineEmb hl' := rfl
  have hf1 (i : Fin c.on.length) : (f i.succ : ℕ) = c.on.getD i 0 := (getD_line i).symm
  -- the powers
  have hν (i : Fin c.on.length) : powers κ f i.succ = c.nu'.getD i 0 := by
    have h5 := powers_of_labelOk hl' hlab' i
    have h6 : powers κ f i.succ = powers κ' (lineEmb hl') i := by
      rw [powers, powers, hf1, hd i i.2, getD_line]
      rfl
    rw [h6, h5, ConvCert.pow]
    simp
  have hfac : labFac κ f = labFac κ' (lineEmb hl') := by
    rw [labFac, Fin.prod_univ_succ, labFac]
    have h5 : dgt κ (f 0) = 7 := hd0
    rw [h5, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    refine prod_congr rfl fun i _ => ?_
    rw [hf1, hd i i.2, getD_line]
    rfl
  -- the lines with the constant `T`
  have hX : ∀ x, massSum prob k' f x = x 0 := by
    obtain ⟨hm, h | h⟩ := massSum_of_labelOk hl hlab
    · exact h.2
    · exact absurd h.1 one_ne_zero
  have hX' : ∀ x, massSum prob k' (lineEmb hl') x = 0 := by
    obtain ⟨hm, h | h⟩ := massSum_of_labelOk hl' hlab'
    · refine absurd h.1 ?_
      rw [lineEmb_val, ← getD_line (on := c.on) ⟨0, hm⟩]
      exact hb
    · exact h.2
  -- the integrals
  have hint (T : ℝ) (hT : 0 < T) : IntegrableOn (fun x => Real.exp (-(T * x 0)) *
      lineDens prob k' f (powers κ f) 4 x) (orth (Fin (c.on.length + 1))) := by
    have h5 := integrable_laplace (θ := ((1 : ℕ) : ℝ) / (4 : ℕ))
      (measurable_massSum (P := prob) (k := k') (f := f))
      ((ae_restrict_mem measurableSet_orth).mono fun _ hx => massSum_nonneg hP hx)
      ((conv0_of_convOk hP hl hc).integrable hP (sec_ab k')) (by positivity) hT
    refine h5.congr ((ae_restrict_mem measurableSet_orth).mono fun x hx => ?_)
    have h6 := lineDens_of_labelOk hl hlab hx
    change _ = Real.exp (-(T * x 0)) * lineDens prob k' f (powers κ f) 4 x
    rw [h6, ← hX x]
    ring
  have hc0 : Conv0 prob k' (tailEmb f) fun i => powers κ f i.succ := by
    have h5 : (fun i : Fin c.on.length => powers κ f i.succ) =
        ConvCert.pow ⟨c.on, 1, c.nu', c.uv', c.ir'⟩ := by
      funext i
      rw [hν, ConvCert.pow]
      simp
    rw [h5]
    exact conv0_of_convOk hP hl' hc'
  obtain ⟨hA1, hA2⟩ := hA.conv hl' (by omega) hν
  obtain ⟨hB1, hB2⟩ := hB.conv hl' (by omega) hν
  obtain ⟨C, h5⟩ := exists_limit_top (α := 1 / 4) hP (sec_ab k') (f := f) (ν := powers κ f)
    (by
      have h5 : dgt κ (f 0) = 7 := hd0
      rw [powers, h5]
      norm_num) (conv0_of_convOk hP hl hc) hint hc0
    (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (by norm_num) (by norm_num)
    hA1 hB1 hA2 hB2
    (by
      change (((prob.sec k').var c.line).u.getD prob.L 0 : ℝ) = 0
      rw [hu, Int.cast_zero])
    (by
      change (((prob.sec k').var c.line).a : ℝ) + ((prob.sec k').var c.line).b * 0 = 0
      rw [ha0, Int.cast_zero, mul_zero, add_zero])
    (by
      funext j
      change (((prob.sec k').var c.line).u.getD j 0 : ℝ) =
        ((prob.sec k').var (f (Fin.succ ⟨1, by omega⟩))).u.getD j 0 -
          ((prob.sec k').var (f (Fin.succ ⟨0, by omega⟩))).u.getD j 0
      rw [hf1, hf1, hu' j, Int.cast_sub])
  have hF : 0 ≤ labFac κ f := labFac_nonneg κ f
  refine ⟨labFac κ f * C, fun T hT => ?_⟩
  obtain ⟨h6, h7⟩ := h5 T hT
  have h8 (T : ℝ) (hT : 0 < T) : T * labVal T κ = labFac κ f * (T *
      ∫ x in orth (Fin (c.on.length + 1)), Real.exp (-(T * x 0)) *
        lineDens prob k' f (powers κ f) 4 x) := by
    rw [(h4 T hT).2, labInt]
    simp only [← hX]
    exact mul_left_comm _ _ _
  have h9 : labVal T κ' = labFac κ f * ∫ x in orth (Fin c.on.length),
      lineDens prob k' (tailEmb f) (fun i => powers κ f i.succ) 4 x := by
    rw [(h4' T (by linarith)).2, labInt, hfac]
    simp only [hX', mul_zero, neg_zero, Real.exp_zero, one_mul]
    have h10 : powers κ' (lineEmb hl') = fun i : Fin c.on.length => powers κ f i.succ := by
      funext i
      rw [hν i, powers_of_labelOk hl' hlab' i, ConvCert.pow]
      simp
    rw [h10, hf]
  constructor
  · change |T * labVal T κ - labVal T κ'| ≤ _
    rw [h8 T (by linarith), h9, ← mul_sub, abs_mul, abs_of_nonneg hF, mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 hF
  · have h10 : (fun T => T * labVal T κ) =ᶠ[𝓝 T] fun T => labFac κ f * (T *
        ∫ x in orth (Fin (c.on.length + 1)), Real.exp (-(T * x 0)) *
          lineDens prob k' f (powers κ f) 4 x) :=
      (lt_mem_nhds (by linarith : (0 : ℝ) < T)).mono h8
    change |deriv (fun T => T * labVal T κ) T| ≤ _
    rw [h10.deriv_eq, deriv_const_mul_field, abs_mul, abs_of_nonneg hF, mul_assoc]
    exact mul_le_mul_of_nonneg_left h7 hF

end TopCert

/-- **The data for the limits.** -/
def topTable : List TopCert := [
  ⟨0, 7, 0, [1, 2, 3, 4, 5, 6, 7, 8], [3, 4, 4, 4, 4, 4, 4, 4, 12], [(1, 34576), (1, 34113),
  (1, 34098), (1, 34354), (1, 34660)], [(6, 34592), (1, 34593), (3, 34609), (4, 34625), (1, 34610)],
  [1, 1, 1, 1, 1, 1, 1, 3], [(1, 29968), (1, 30240), (1, 29744), (2, 30289), (2, 29746)],
  [(1, 30224), (1, 30256), (1, 30241)], [3, 4, 4, 4, 4, 4, 4, 12], [(1, 29712), (1, 30240),
  (1, 30000), (3, 30289), (3, 29746)], [(1, 30224), (2, 30256), (2, 30241), (1, 30289)], [4, 3, 4,
  4, 4, 4, 4, 12], [(2, 30240), (1, 29744), (1, 30000), (1, 30016), (3, 30289), (3, 29746)],
  [(1, 30224), (1, 30256), (1, 30241)]⟩,
  ⟨1, 21, 1, [0, 2, 3, 4, 5, 6, 7, 8], [3, 4, 4, 4, 4, 4, 4, 4, 12], [(1, 34576), (1, 34593),
  (1, 34354), (1, 34115), (1, 34388)], [(3, 34592), (3, 34608), (4, 34593), (4, 34625), (1, 34610)],
  [1, 1, 1, 1, 1, 1, 1, 3], [(2, 29968), (2, 30224), (4, 29746), (1, 30290), (1, 30291),
  (1, 30292)], [(1, 30224), (1, 30256), (1, 30241)], [3, 4, 4, 4, 4, 4, 4, 12], [(3, 30224),
  (1, 30017), (2, 29746), (2, 30002), (1, 30292)], [(1, 30224), (2, 30256), (2, 30241), (1, 30289)],
  [4, 3, 4, 4, 4, 4, 4, 12], [(1, 29968), (2, 30224), (1, 30000), (3, 29746), (1, 30290),
  (1, 30292)], [(1, 30224), (1, 30256), (1, 30241)]⟩]

theorem topTable_ok : ∀ c ∈ topTable, c.Ok := by decide +kernel

/-- **The limits at infinity.** -/
theorem decays_inf_lim (e : Fin 57 × Fin 57) (he : e ∈ [(0, 7), (1, 21)]) :
    Decays atTop (fun T => T * labVal T (label e.1) - labVal T (label e.2)) (1 / 4) ∧
      Decays atTop (deriv fun T => T * labVal T (label e.1)) (5 / 4) := by
  have h : ∀ e : Fin 57 × Fin 57, e ∈ [(0, 7), (1, 21)] →
      ∃ c ∈ topTable, c.src = e.1 ∧ c.dst = e.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> decide
  obtain ⟨c, hc, h1, h2⟩ := h e he
  obtain ⟨C, h3⟩ := (topTable_ok c hc).exists_le
  rw [h1, h2] at h3
  refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩ <;> filter_upwards [eventually_gt_atTop 1] with T hT
  · exact (h3 T hT).1
  · rw [show (-(5 / 4) : ℝ) = -(1 / 4 + 1) by norm_num]
    exact (h3 T hT).2

end QED.FourLoop.LoopA

end
