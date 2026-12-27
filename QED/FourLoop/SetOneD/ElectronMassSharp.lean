/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetERelYP
public import QED.FourLoop.SetOneD.ElectronMassRational
public import QED.FourLoop.SetOneD.ElectronMassTwo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtraction in both photons at four dimensions

The tables `Y2a`, `Y2b` of the two-loop self-energy contain one term each that subtracts the
region where both photon parameters are small. For dimensions `d > 4` its electron integral is
`lowInt`. This file finds the limit `d → 4` from above and its value.

* `tendsto_vtxVal`: an integral over a two-loop block is continuous at `d = 4` from the right, if
  `loopU ^ (-2)` is integrable;
* `tendsto_crossed`, `tendsto_rainbow`: the limits of the two terms are
  `exp (-(a + b))` times `crossedValue a b` and `rainbowValue a b`;
* `massRatio_eq`: the sum of these values over the two orders of the photons gives `massRatio`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossMaj

namespace QED.FourLoop.QuenchedLoop.Electron

/-! ### The limit under the integral -/

section Limit
variable {q : List (ℤ × ℤ)} {a b : ℝ}

private theorem exists_atom_le (q : List (ℤ × ℤ)) (ha : 0 < a) (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 2 ≤ s → s ≤ 3 → ∀ x ∈ orth (Fin q.length), ∀ i,
      |vtxAtom q a b s i x| ≤ B := by
  have h1 : 0 ≤ ∑ j, |vtxU q j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ j, |vtxV q j| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h3 : 0 < 1 / a + 1 / b := by positivity
  refine ⟨3 + (1 / a + 1 / b) + (1 + ∑ j, |vtxU q j| + ∑ j, |vtxV q j|), by positivity,
    fun s hs hs' x hx i => ?_⟩
  have hx' := mem_orth.1 hx
  match i with
  | 0 =>
    change |s| ≤ _
    rw [abs_of_nonneg (by linarith)]
    linarith
  | 1 => exact (abs_loopR_le ha hb hx' 0).trans (by linarith)
  | 2 => exact (abs_loopR_le ha hb hx' 1).trans (by linarith)
  | 3 => exact (abs_loopR_le ha hb hx' 2).trans (by linarith)
  | i + 4 =>
    simp only [vtxAtom]
    split
    · have h4 := abs_loopRq_le (u := vtxU q) (v := vtxV q) (fun _ => ⟨_, rfl⟩)
        (fun _ => ⟨_, rfl⟩) ha hb hx' ⟨i / 2, by assumption⟩ (Nat.mod_lt i two_pos)
      linarith
    · rw [abs_zero]
      linarith

private theorem continuousOn_atom (ha : 0 < a) (hb : 0 < b) (s : ℝ) (i : ℕ) :
    ContinuousOn (fun x => vtxAtom q a b s i x) (orth (Fin q.length)) := by
  match i with
  | 0 => exact continuousOn_const
  | 1 => exact continuousOn_loopR ha hb 0
  | 2 => exact continuousOn_loopR ha hb 1
  | 3 => exact continuousOn_loopR ha hb 2
  | i + 4 =>
    simp only [vtxAtom]
    split
    · exact (by fun_prop : Continuous fun x : Fin q.length → ℝ => x _).continuousOn.mul
        ((continuousOn_const.mul (continuousOn_loopR ha hb _)).add
          (continuousOn_const.mul (continuousOn_loopR ha hb _)))
    · exact continuousOn_const

private theorem continuousOn_vtx (ha : 0 < a) (hb : 0 < b) (V : CPoly) (s : ℝ) :
    ContinuousOn (fun x => V.eval (fun i => vtxAtom q a b s i x) *
      loopU (vtxU q) (vtxV q) a b x ^ (-s)) (orth (Fin q.length)) :=
  (V.continuousOn_eval fun i => continuousOn_atom ha hb s i).mul
    (continuousOn_loopU.rpow_const fun _ hx => .inl (loopU_pos ha hb (mem_orth.1 hx)).ne')

/-- One integrable majorant for all dimensions between four and six. -/
private theorem exists_vtx_le (ha : 0 < a) (hb : 0 < b) (V : CPoly) :
    ∃ C : ℝ, ∀ s : ℝ, 2 ≤ s → s ≤ 3 → ∀ x ∈ orth (Fin q.length),
      ‖V.eval (fun i => vtxAtom q a b s i x) * loopU (vtxU q) (vtxV q) a b x ^ (-s)‖ ≤
        C * loopU (vtxU q) (vtxV q) a b x ^ (-2 : ℝ) := by
  obtain ⟨B, hB, h⟩ := exists_atom_le q ha hb
  refine ⟨(V.map fun t => |(t.2 : ℝ)| * t.1.eval fun _ => B).sum * (1 + (a * b)⁻¹),
    fun s hs hs' x hx => ?_⟩
  have h1 := V.abs_eval_le hB (h s hs hs' x hx)
  have hU := loopU_pos (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx)
  have hL := loopU_ge (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx)
  have hab := mul_pos ha hb
  set U := loopU (vtxU q) (vtxV q) a b x
  have h2 : U ^ (-s) ≤ (1 + (a * b)⁻¹) * U ^ (-2 : ℝ) := by
    rw [show -s = -(s - 2) + -2 by ring, Real.rpow_add hU]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU.le _)
    refine (Real.rpow_le_rpow_of_nonpos hab hL (by linarith)).trans ?_
    rw [Real.rpow_neg hab.le, ← Real.inv_rpow hab.le]
    have hi : 0 < (a * b)⁻¹ := inv_pos.2 hab
    rcases le_total (a * b)⁻¹ 1 with h1 | h1
    · exact (Real.rpow_le_one hi.le h1 (by linarith)).trans (by linarith)
    · refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : s - 2 ≤ 1)).trans ?_
      rw [Real.rpow_one]
      linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hU.le _), mul_assoc]
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hU.le _) ((abs_nonneg _).trans h1)

variable (hI : IntegrableOn (fun x => loopU (vtxU q) (vtxV q) a b x ^ (-2 : ℝ))
  (orth (Fin q.length)))

include hI in
private theorem integrableOn_vtx (ha : 0 < a) (hb : 0 < b) (V : CPoly) :
    IntegrableOn (fun x => V.eval (fun i => vtxAtom q a b (4 / 2) i x) *
      loopU (vtxU q) (vtxV q) a b x ^ (-(4 / 2) : ℝ)) (orth (Fin q.length)) := by
  obtain ⟨C, h⟩ := exists_vtx_le (q := q) ha hb V
  exact (hI.const_mul C).mono'
    ((continuousOn_vtx ha hb V _).aestronglyMeasurable measurableSet_orth)
    ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun x hx =>
      h _ (by norm_num) (by norm_num) x hx))

include hI in
/-- **An integral over a two-loop block is continuous at four dimensions from the right.** -/
theorem tendsto_vtxVal (ha : 0 < a) (hb : 0 < b) (V : CPoly) :
    Tendsto (fun d : ℝ => vtxVal q V d a b) (𝓝[>] 4) (𝓝 (vtxVal q V 4 a b)) := by
  obtain ⟨C, h⟩ := exists_vtx_le (q := q) ha hb V
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 4, 2 ≤ d / 2 ∧ d / 2 ≤ 3 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (4 : ℝ) < 6 by norm_num))] with d (h1 : 4 < d) (h2 : d < 6)
    constructor <;> linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * loopU (vtxU q) (vtxV q) a b x ^ (-2 : ℝ)) (.of_forall fun d =>
      (continuousOn_vtx ha hb V _).aestronglyMeasurable measurableSet_orth)
    (hd.mono fun d hd => (ae_restrict_iff' measurableSet_orth).2 (.of_forall fun x hx =>
      h _ hd.1 hd.2 x hx)) (hI.const_mul C)
    ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun x hx => ?_))
  have hU := loopU_pos (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx)
  have h1 : Continuous fun d : ℝ => V.eval fun i => vtxAtom q a b (d / 2) i x := by
    rw [← continuousOn_univ]
    refine V.continuousOn_eval fun i => Continuous.continuousOn ?_
    match i with
    | 0 => exact (by fun_prop : Continuous fun d : ℝ => d / 2)
    | 1 => exact continuous_const
    | 2 => exact continuous_const
    | 3 => exact continuous_const
    | i + 4 => exact continuous_const
  have h2 : Continuous fun d : ℝ => loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2)) :=
    Continuous.rpow continuous_const (by fun_prop) fun _ => .inl hU.ne'
  exact ((h1.mul h2).tendsto 4).mono_left nhdsWithin_le_nhds

end Limit

/-! ### The determinants -/

/-- A product of negative powers of the parameters is integrable. -/
private theorem integrableOn_prod_rpow (n : ℕ) {r m : ℝ} (hr : r < -1) (hm : 0 < m) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, (x i + m) ^ r) (orth (Fin n)) := by
  rw [orth, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => integrableOn_add_rpow_Ioi_of_lt hr (by linarith)

theorem loopU_crossed (a b : ℝ) (x : Fin 3 → ℝ) : loopU (vtxU j2aPq) (vtxV j2aPq) a b x =
    ((a + x 0) + (b + x 2)) * x 1 + (a + x 0) * (b + x 2) := by
  change (a + ∑ i : Fin 3, x i * vtxU j2aPq i ^ 2) * (b + ∑ i : Fin 3, x i * vtxV j2aPq i ^ 2) -
    (∑ i : Fin 3, x i * (vtxU j2aPq i * vtxV j2aPq i)) ^ 2 = _
  simp [Fin.sum_univ_three, vtxU, vtxV, j2aPq]
  ring

theorem loopU_rainbow (a b : ℝ) (x : Fin 2 → ℝ) : loopU (vtxU j2bPq) (vtxV j2bPq) a b x =
    (b + x 1) * x 0 + (a * b + (a + b) * x 1) := by
  change (a + ∑ i : Fin 2, x i * vtxU j2bPq i ^ 2) * (b + ∑ i : Fin 2, x i * vtxV j2bPq i ^ 2) -
    (∑ i : Fin 2, x i * (vtxU j2bPq i * vtxV j2bPq i)) ^ 2 = _
  simp [Fin.sum_univ_two, vtxU, vtxV, j2bPq]
  ring

private theorem rpow_neg_two {U : ℝ} (hU : 0 < U) : U ^ (-2 : ℝ) = (U ^ 2)⁻¹ := by
  rw [Real.rpow_neg hU.le]
  norm_cast

private theorem integrableOn_crossed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => loopU (vtxU j2aPq) (vtxV j2aPq) a b x ^ (-2 : ℝ)) (orth (Fin 3)) := by
  set m := min a b
  have hm : 0 < m := lt_min ha hb
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  refine (integrableOn_prod_rpow 3 (r := -(4 / 3)) (by norm_num) hm).mono'
    ((continuousOn_loopU.rpow_const fun x hx => .inl
      (loopU_pos ha hb (mem_orth.1 hx)).ne').aestronglyMeasurable measurableSet_orth)
    ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun x hx => ?_))
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have h2 := mem_orth.1 hx 2
  have hU : 0 < loopU (vtxU j2aPq) (vtxV j2aPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  have e := loopU_crossed a b x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hU.le _), Fin.prod_univ_three]
  have hU : 0 < loopU (vtxU j2aPq) (vtxV j2aPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  generalize loopU (vtxU j2aPq) (vtxV j2aPq) a b x = U at hU e ⊢
  have p0 : 0 < x 0 + m := by positivity
  have p1 : 0 < x 1 + m := by positivity
  have p2 : 0 < x 2 + m := by positivity
  have b02 : (x 0 + m) * (x 2 + m) ≤ (a + x 0) * (b + x 2) :=
    mul_le_mul (by linarith) (by linarith) p2.le (by linarith)
  have k0 : (x 0 + m) * (x 1 + m) ≤ (a + x 0) * (x 1 + (b + x 2)) :=
    mul_le_mul (by linarith) (by linarith) p1.le (by linarith)
  have k2 : (x 1 + m) * (x 2 + m) ≤ (x 1 + (a + x 0)) * (b + x 2) :=
    mul_le_mul (by linarith) (by linarith) p2.le (by linarith)
  have u0 : 0 < (a + x 0) * x 1 := by positivity
  have u2 : 0 < (b + x 2) * x 1 := by positivity
  have l02 : (x 0 + m) * (x 2 + m) ≤ U := by rw [e]; linarith
  have l01 : (x 0 + m) * (x 1 + m) ≤ U := by rw [e]; linarith
  have l12 : (x 1 + m) * (x 2 + m) ≤ U := by rw [e]; linarith
  set Q := (x 0 + m) * (x 1 + m) * (x 2 + m) with hQ
  have hQ0 : 0 < Q := by positivity
  have h3 : Q ^ 2 ≤ U ^ 3 := by
    calc Q ^ 2 = ((x 0 + m) * (x 2 + m)) * ((x 0 + m) * (x 1 + m)) * ((x 1 + m) * (x 2 + m)) := by
          rw [hQ]; ring
      _ ≤ U * U * U := mul_le_mul (mul_le_mul l02 l01 (by positivity) hU.le) l12 (by positivity)
          (by positivity)
      _ = U ^ 3 := by ring
  rw [← Real.mul_rpow p0.le p1.le, ← Real.mul_rpow (by positivity) p2.le]
  have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (show -(2 / 3 : ℝ) ≤ 0 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hU.le, ← Real.rpow_mul hQ0.le]
    at h4
  norm_num at h4 ⊢
  exact h4

private theorem integrableOn_rainbow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => loopU (vtxU j2bPq) (vtxV j2bPq) a b x ^ (-2 : ℝ)) (orth (Fin 2)) := by
  set m := min a b
  have hm : 0 < m := lt_min ha hb
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  refine (integrableOn_prod_rpow 2 (r := -2) (by norm_num) hm).mono'
    ((continuousOn_loopU.rpow_const fun x hx => .inl
      (loopU_pos ha hb (mem_orth.1 hx)).ne').aestronglyMeasurable measurableSet_orth)
    ((ae_restrict_iff' measurableSet_orth).2 (.of_forall fun x hx => ?_))
  have h0 := mem_orth.1 hx 0
  have h1 := mem_orth.1 hx 1
  have hU : 0 < loopU (vtxU j2bPq) (vtxV j2bPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  have e := loopU_rainbow a b x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hU.le _), Fin.prod_univ_two]
  have hU : 0 < loopU (vtxU j2bPq) (vtxV j2bPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  generalize loopU (vtxU j2bPq) (vtxV j2bPq) a b x = U at hU e ⊢
  have p0 : 0 < x 0 + m := by positivity
  have p1 : 0 < x 1 + m := by positivity
  have k0 : (x 0 + m) * (x 1 + m) ≤ (a + x 0) * (b + x 1) :=
    mul_le_mul (by linarith) (by linarith) p1.le (by linarith)
  have u1 : 0 < b * x 1 := by positivity
  rw [← Real.mul_rpow p0.le p1.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [e]; linarith) (by norm_num)

/-! ### The rational functions -/

private theorem crossed_point {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ}
    (hx : x ∈ orth (Fin 3)) :
    1 / 2 * (crW.eval (fun i => vtxAtom j2aPq a b (4 / 2) i x) *
        loopU (vtxU j2aPq) (vtxV j2aPq) a b x ^ (-(4 / 2) : ℝ)) +
      2 * (crM.eval (fun i => vtxAtom j2aPq a b (4 / 2) i x) *
        loopU (vtxU j2aPq) (vtxV j2aPq) a b x ^ (-(4 / 2) : ℝ)) =
      crossedRat a b (a + x 0) (b + x 2) (x 1) := by
  have hU : 0 < loopU (vtxU j2aPq) (vtxV j2aPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  have e := loopU_crossed a b x
  rw [show (-(4 / 2) : ℝ) = -2 by norm_num, rpow_neg_two hU, crossedRat, ← e]
  have hv : ∃ v, v = (fun i => vtxAtom j2aPq a b (4 / 2) i x) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hv
  set U := loopU (vtxU j2aPq) (vtxV j2aPq) a b x with hUd
  have a0 : v 0 = 2 := by rw [hv]; norm_num [vtxAtom]
  have a1 : v 1 = (b + x 1 + x 2) / U := by
    rw [hv, hUd]; simp [vtxAtom, loopR, j2aPq, cr_loop11]
  have a2 : v 2 = -x 1 / U := by
    rw [hv, hUd]; simp [vtxAtom, loopR, j2aPq, cr_loop01]
  have a3 : v 3 = (a + x 0 + x 1) / U := by
    rw [hv, hUd]; simp [vtxAtom, loopR, j2aPq, cr_loop00]
  have a4 : v 4 = x 0 * ((b + x 1 + x 2) / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop01, cr_loop11]
  have a5 : v 5 = x 0 * (-x 1 / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop01]
  have a6 : v 6 = x 1 * ((b + x 1 + x 2) / U + -x 1 / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop01, cr_loop11]
  have a7 : v 7 = x 1 * (-x 1 / U + (a + x 0 + x 1) / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop00, cr_loop01]
  have a8 : v 8 = x 2 * (-x 1 / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop01]
  have a9 : v 9 = x 2 * ((a + x 0 + x 1) / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2aPq, cr_loop00, cr_loop01]
  rw [← hv]
  simp only [crW, crW_0, crW_1, crM, CPoly.eval_norm, CPoly.eval_append, CPoly.eval_cons,
    CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, zero_add, a0, a1, a2, a3, a4, a5, a6, a7, a8,
    a9, Nat.reduceAdd]
  clear_value U
  clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hv
  push_cast
  field_simp
  rw [e]
  ring

private theorem rainbow_point {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Fin 2 → ℝ}
    (hx : x ∈ orth (Fin 2)) :
    1 / 2 * (rbW.eval (fun i => vtxAtom j2bPq a b (4 / 2) i x) *
        loopU (vtxU j2bPq) (vtxV j2bPq) a b x ^ (-(4 / 2) : ℝ)) +
      2 * (rbM.eval (fun i => vtxAtom j2bPq a b (4 / 2) i x) *
        loopU (vtxU j2bPq) (vtxV j2bPq) a b x ^ (-(4 / 2) : ℝ)) =
      rainbowRat a b (x 0) (x 1) := by
  have hU : 0 < loopU (vtxU j2bPq) (vtxV j2bPq) a b x := loopU_pos ha hb (mem_orth.1 hx)
  have e := loopU_rainbow a b x
  rw [show (-(4 / 2) : ℝ) = -2 by norm_num, rpow_neg_two hU, rainbowRat, ← e]
  have hv : ∃ v, v = (fun i => vtxAtom j2bPq a b (4 / 2) i x) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hv
  set U := loopU (vtxU j2bPq) (vtxV j2bPq) a b x with hUd
  have a0 : v 0 = 2 := by rw [hv]; norm_num [vtxAtom]
  have a4 : v 4 = x 0 * ((b + x 1) / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2bPq, rb_loop01', rb_loop11']
  have a5 : v 5 = x 0 * (-x 1 / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2bPq, rb_loop01']
  have a6 : v 6 = x 1 * ((b + x 1) / U + -x 1 / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2bPq, rb_loop01', rb_loop11']
  have a7 : v 7 = x 1 * (-x 1 / U + (a + x 0 + x 1) / U) := by
    rw [hv, hUd]
    simp [vtxAtom, loopR, loopRq, vtxU, vtxV, j2bPq, rb_loop00', rb_loop01']
  rw [← hv]
  simp only [rbW, rbM, CPoly.eval_norm, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons,
    Mono.eval_nil, zero_add, a0, a4, a5, a6, a7, Nat.reduceAdd, pow_zero, one_mul]
  clear_value U
  clear a0 a4 a5 a6 a7 hv
  push_cast
  field_simp
  rw [e]
  ring

/-! ### The limits of the two terms -/

private theorem tendsto_term {q : List (ℤ × ℤ)} {W M : CPoly} {a b r : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hI : IntegrableOn (fun x => loopU (vtxU q) (vtxV q) a b x ^ (-2 : ℝ))
      (orth (Fin q.length))) {f : (Fin q.length → ℝ) → ℝ}
    (hf : ∀ x ∈ orth (Fin q.length),
      1 / 2 * (W.eval (fun i => vtxAtom q a b (4 / 2) i x) *
          loopU (vtxU q) (vtxV q) a b x ^ (-(4 / 2) : ℝ)) +
        2 * (M.eval (fun i => vtxAtom q a b (4 / 2) i x) *
          loopU (vtxU q) (vtxV q) a b x ^ (-(4 / 2) : ℝ)) = f x)
    (hr : IntegrableOn f (orth (Fin q.length)) → ∫ x in orth (Fin q.length), f x = r)
    {g : ℝ → ℂ} (hg : ∀ d : ℝ, 4 < d →
      g d = 2 / d * (vtxDamp q W d a b + d * vtxDamp q M d a b)) :
    Tendsto g (𝓝[>] 4) (𝓝 ((Real.exp (-(a + b)) * r : ℝ) : ℂ)) := by
  have iW := (integrableOn_vtx hI ha hb W).const_mul (1 / 2)
  have iM := (integrableOn_vtx hI ha hb M).const_mul 2
  have e : 1 / 2 * vtxVal q W 4 a b + 2 * vtxVal q M 4 a b = r := by
    rw [vtxVal, vtxVal, ← integral_const_mul, ← integral_const_mul, ← integral_add iW iM,
      setIntegral_congr_fun measurableSet_orth hf]
    exact hr (IntegrableOn.congr_fun (Integrable.add iW iM) hf measurableSet_orth)
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 4) (𝓝 4) := nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).div hd four_ne_zero).mul
    ((tendsto_vtxVal hI ha hb W).add (hd.mul (tendsto_vtxVal hI ha hb M)))
  have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul (Real.exp (-(a + b))))
  rw [show 2 / 4 * (vtxVal q W 4 a b + 4 * vtxVal q M 4 a b) = r by rw [← e]; ring] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [hg d hd, vtxDamp_ofReal, vtxDamp_ofReal]
  simp only [Function.comp_apply, Pi.div_apply]
  push_cast
  ring

/-- **The limit of the subtraction term of the crossed photons.** -/
theorem tendsto_crossed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun d : ℝ => lowInt 3 ThmR.Y2a.data 3 d ![a, b]) (𝓝[>] 4)
      (𝓝 ((Real.exp (-(a + b)) * crossedValue a b : ℝ) : ℂ)) :=
  tendsto_term (q := j2aPq) ha hb (integrableOn_crossed ha hb)
    (fun _ hx => crossed_point ha hb hx) (crossed_integral ha hb)
    fun _ h4 => lowInt_y2a h4 ha hb

/-- **The limit of the subtraction term of the nested photons.** -/
theorem tendsto_rainbow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun d : ℝ => lowInt 2 ThmR.Y2b.data 3 d ![a, b]) (𝓝[>] 4)
      (𝓝 ((Real.exp (-(a + b)) * rainbowValue a b : ℝ) : ℂ)) :=
  tendsto_term (q := j2bPq) ha hb (integrableOn_rainbow ha hb)
    (fun _ hx => rainbow_point ha hb hx) (rainbow_integral ha hb)
    fun _ h4 => lowInt_y2b h4 ha hb

/-! ### The function of the ratio -/

/-- **The two integrals give `massRatio`**, summed over the two orders of the photons. -/
theorem massRatio_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    crossedValue a b + crossedValue b a + rainbowValue a b + rainbowValue b a =
      8 * (12 - 16 * massRatio (a / b)) / (a * b) := by
  have e : Real.log (1 + a / b) = Real.log (a + b) - Real.log b := by
    rw [← Real.log_div (by positivity) hb.ne']
    congr 1
    field_simp
    ring
  rw [massRatio, e, Real.log_div ha.ne' hb.ne', crossedValue, crossedValue, rainbowValue,
    rainbowValue, add_comm b a]
  generalize Real.log (a + b) = L
  field_simp
  ring

end QED.FourLoop.QuenchedLoop.Electron

end
