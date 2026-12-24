/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESelfE
import QED.ThreeLoopE.SetEGaussLetter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Ward relations of the two self-energy blocks

For the crossed and the rainbow self-energy block the coefficient `W` of `p̸` and the sum `V` of
the zero-momentum vertex insertions satisfy `V = -2 W` and `V = -4 x₀ W` after the integral over
the electron parameters, for each pair of photon parameters.

The primitive on the line `k` is the trace with the line `k` replaced by `γ_μ`; it contains only
the covariance of the two other lines.

* `rbWardCert`, `rbWard_value`: the rainbow block, over `vtxTable j2bPq`.
* `crWardTab`: the table of the crossed block with four relations between its atoms;
  `crWardRels_zero` proves them. Two are identities of products, the other two are
  `R₀₁ + x₁ (R₀₀ R₁₁ - R₀₁²) = 0`.
* `crWardCert`, `crWard_value`: the crossed block.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

open CPoly

/-! ### The rainbow block -/

/-- The certificate of `V = -4 x₀ W` for the rainbow block. -/
def rbWardCert : LetterCert where
  data := j2bPCert.value
  kNum := [([], -4)]
  kDen := [([], 1)]
  value := rbW
  prim := [
    (0, norm [([2, 0, 0, 0, 1], 64), ([3, 0, 0, 0, 1], -128), ([4, 0, 0, 0, 1], 64),
      ([2, 0, 0, 0, 0, 1], 64), ([3, 0, 0, 0, 0, 1], -128), ([4, 0, 0, 0, 0, 1], 64)]),
    (1, norm [([1, 0, 0, 0, 1], 64), ([2, 0, 0, 0, 1], -192), ([3, 0, 0, 0, 1], 192),
      ([4, 0, 0, 0, 1], -64)])]
  mult := []

theorem rbWardCert_check : rbWardCert.check (vtxTable j2bPq) = true := by decide +kernel

/-- **The Ward relation of the rainbow block**: the vertex sum is `-4` times `x₀ W`. -/
theorem rbWard_value : VtxValue j2bPq rbWardCert (-4) :=
  vtxValue_of j2bPq_conv rbWardCert_check rfl rfl

/-! ### The crossed block -/

/-- The relations between the atoms of the crossed block, with `Yₖₛ = xₖ (R qₖ)ₛ`:
`R₀₀ (Y₀₁ + Y₁₁) + R₀₁ (1 - Y₀₀ - Y₁₀)`, `R₀₁ (1 - Y₁₁ - Y₂₁) + R₁₁ (Y₁₀ + Y₂₀)`,
`R₀₁ Y₀₀ - R₀₀ Y₀₁` and `(R₀₁ + R₁₁) Y₁₀ - (R₀₀ + R₀₁) Y₁₁`. -/
def crWardRels : List CPoly := [
  norm [([0, 1, 0, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 1], 1),
    ([0, 0, 1, 0, 1], -1), ([0, 0, 1, 0, 0, 0, 1], -1)],
  norm [([0, 0, 1], 1), ([0, 0, 1, 0, 0, 0, 0, 1], -1), ([0, 0, 1, 0, 0, 0, 0, 0, 0, 1], -1),
    ([0, 0, 0, 1, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 1], 1)],
  norm [([0, 0, 1, 0, 1], 1), ([0, 1, 0, 0, 0, 1], -1)],
  norm [([0, 0, 1, 0, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 0, 1], -1),
    ([0, 0, 1, 0, 0, 0, 0, 1], -1)]]

/-- The table of the crossed block with the relations. -/
def crWardTab : Table := { vtxTable j2aPq with rels := crWardRels }

/-- The certificate of `V = -2 W` for the crossed block. -/
def crWardCert : LetterCert where
  data := j2aPCert.value
  kNum := [([], -2)]
  kDen := [([], 1)]
  value := crW
  prim := [
    (0, norm [([1, 0, 1], 32), ([2, 0, 1], -96), ([3, 0, 1], 96), ([4, 0, 1], -32),
      ([1, 0, 0, 1], 32), ([2, 0, 0, 1], -96), ([3, 0, 0, 1], 96), ([4, 0, 0, 1], -32)]),
    (1, norm [([1, 0, 1], -64), ([2, 0, 1], 224), ([3, 0, 1], -192), ([4, 0, 1], 32)]),
    (2, norm [([1, 1], 32), ([2, 1], -96), ([3, 1], 96), ([4, 1], -32),
      ([1, 0, 1], 32), ([2, 0, 1], -96), ([3, 0, 1], 96), ([4, 0, 1], -32)])]
  mult := [
    norm [([1], 64), ([2], -224), ([3], 192), ([4], -32)],
    norm [([1], -64), ([2], 224), ([3], -192), ([4], 32)],
    norm [([1], 32), ([2], -64), ([3], -64), ([4], 128), ([5], -32)],
    norm [([1], 96), ([2], -320), ([3], 288), ([4], -64)]]

/-- **The kernel check** of the crossed block. -/
theorem crWardCert_check : crWardCert.check crWardTab = true := by decide +kernel

/-- Control: without the relations the check fails. -/
theorem crWardCert_control : crWardCert.check (vtxTable j2aPq) = false := by decide +kernel

/-- The relation behind the first two: `R₀₁ + x₁ (R₀₀ R₁₁ - R₀₁²) = 0`. -/
theorem crWard_det {a b : ℝ} {x : Fin 3 → ℝ}
    (h : loopU (vtxU j2aPq) (vtxV j2aPq) a b x ≠ 0) :
    loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 + x 1 * (loopR (vtxU j2aPq) (vtxV j2aPq) a b x 0 *
      loopR (vtxU j2aPq) (vtxV j2aPq) a b x 2 -
        loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 ^ 2) = 0 := by
  have e : loop01 (vtxU j2aPq) (vtxV j2aPq) x = x 1 := by
    change ∑ i : Fin 3, _ = _
    simp [vtxU, vtxV, j2aPq, Fin.sum_univ_three]
  simp only [loopR]
  field_simp
  have hU : loopU (vtxU j2aPq) (vtxV j2aPq) a b x = loop00 (vtxU j2aPq) a x *
      loop11 (vtxV j2aPq) b x - loop01 (vtxU j2aPq) (vtxV j2aPq) x ^ 2 := rfl
  linear_combination -loopU (vtxU j2aPq) (vtxV j2aPq) a b x * e - x 1 * hU

/-- **The relations hold** at every point with a nonzero determinant. -/
theorem crWardRels_zero {a b s : ℝ} {x : Fin 3 → ℝ}
    (h : loopU (vtxU j2aPq) (vtxV j2aPq) a b x ≠ 0) :
    ∀ r ∈ crWardRels, (r.eval fun i => vtxAtom j2aPq a b s i x) = 0 := by
  have hd := crWard_det h
  have y0 : vtxAtom j2aPq a b s 4 x = x 0 * loopR (vtxU j2aPq) (vtxV j2aPq) a b x 0 := by
    refine (vtxAtom_Y j2aPq a b s x (0 : Fin 3) (i := 0) two_pos).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have y1 : vtxAtom j2aPq a b s 5 x = x 0 * loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 := by
    refine (vtxAtom_Y j2aPq a b s x (0 : Fin 3) (i := 1) one_lt_two).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have y2 : vtxAtom j2aPq a b s 6 x = x 1 * (loopR (vtxU j2aPq) (vtxV j2aPq) a b x 0 +
      loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1) := by
    refine (vtxAtom_Y j2aPq a b s x (1 : Fin 3) (i := 0) two_pos).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have y3 : vtxAtom j2aPq a b s 7 x = x 1 * (loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 +
      loopR (vtxU j2aPq) (vtxV j2aPq) a b x 2) := by
    refine (vtxAtom_Y j2aPq a b s x (1 : Fin 3) (i := 1) one_lt_two).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have y4 : vtxAtom j2aPq a b s 8 x = x 2 * loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 := by
    refine (vtxAtom_Y j2aPq a b s x (2 : Fin 3) (i := 0) two_pos).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have y5 : vtxAtom j2aPq a b s 9 x = x 2 * loopR (vtxU j2aPq) (vtxV j2aPq) a b x 2 := by
    refine (vtxAtom_Y j2aPq a b s x (2 : Fin 3) (i := 1) one_lt_two).trans ?_
    simp [loopRq, vtxU, vtxV, j2aPq]
  have r0 : vtxAtom j2aPq a b s 1 x = loopR (vtxU j2aPq) (vtxV j2aPq) a b x 0 := rfl
  have r1 : vtxAtom j2aPq a b s 2 x = loopR (vtxU j2aPq) (vtxV j2aPq) a b x 1 := rfl
  have r2 : vtxAtom j2aPq a b s 3 x = loopR (vtxU j2aPq) (vtxV j2aPq) a b x 2 := rfl
  intro r hr
  simp only [crWardRels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [GaussLetter.eval_norm', CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons,
      Mono.eval_nil, pow_zero, pow_one, one_mul, mul_one, Nat.reduceAdd, y0, y1, y2, y3, y4, y5,
      r0, r1, r2, Int.cast_one, Int.cast_neg]
  · linear_combination hd
  · linear_combination hd
  · ring
  · ring

/-- The crossed block over the table with the relations. -/
noncomputable def crWardBlock (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 2 < s) :
    Block crWardTab :=
  let S := vtxBlock j2aPq a b s ha hb (j2aPq_conv a b s ha hb hs)
  { atom := S.atom
    w := S.w
    deriv_atom := S.deriv_atom
    deriv_w := S.deriv_w
    integrable := S.integrable
    rels_zero := fun _ hx => crWardRels_zero (loopU_pos ha hb (mem_orth.1 hx)).ne'
    atom_const := S.atom_const }

/-- **The Ward relation of the crossed block**: the vertex sum is `-2 W`. -/
theorem crWard_value : VtxValue j2aPq crWardCert (-2) := by
  intro a b s ha hb hs
  have hS := LetterCert.sound crWardTab crWardCert (crWardBlock a b s ha hb hs) crWardCert_check
    (fun _ => 1) (mem_orth.2 fun _ => one_pos) (by simp [crWardCert, Mono.eval_nil])
  refine ⟨hS.1, ?_⟩
  have h2 := hS.2
  rw [show crWardCert.kNum = [([], -2)] from rfl, show crWardCert.kDen = [([], 1)] from rfl] at h2
  simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_nil, Int.cast_one, mul_one, add_zero,
    div_one] at h2
  exact h2

end QED.ThreeLoopE.Engine
