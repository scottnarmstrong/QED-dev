/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundPhoton
public import QED.FourLoop.SetFourA.Num.TailTriangle
public import QED.TotalProof.LblMaster

/-!
# The twelve loop integrands for complex squares of the lengths

`loopIntC` is `Lbl.loopInt` with complex arguments. The complex denominators are compared with real
ones (`LoopSides`), in which the squares are replaced by nonnegative weights of which at most one is
smaller than `U²` (`LoopWeights`). On the triangle each integrand is then bounded by a multiple of
the inverse squares of two real denominators (`norm_loopPC_le`, `norm_loopQC_le`, `norm_loopRC_le`,
`norm_loopSC_le`, `norm_loopTC_le`, `norm_loopUC_le`).
-/

@[expose] public section

open Complex MeasureTheory
open QED.TotalProof.Lbl (denA denB loopP loopQ loopR loopS loopT loopU loopInt feynTri)

namespace QED.FourLoop.SetFourA.Num.Bound

/-! ### Definitions -/

/-- `Lbl.denA` with complex arguments. -/
noncomputable def denAC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  1 + s₁ * (x * y) + s₂ * (x * (1 - x - y)) + s₃ * (y * (1 - x - y))

/-- `Lbl.denB` with complex arguments. -/
noncomputable def denBC (s₁ s₂ x y : ℂ) : ℂ := 1 + s₁ * (x * (1 - x)) + s₂ * (y * (1 - y))

/-- `Lbl.loopP` with complex arguments. -/
noncomputable def loopPC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  -16 * x * (1 - x - y) / denAC s₁ s₃ s₂ x y ^ 2 -
    16 * x * y * (1 - 2 * x) * (1 - 2 * y) / (denAC s₁ s₃ s₂ x y * denBC s₃ s₂ x y)

/-- `Lbl.loopQ` with complex arguments. -/
noncomputable def loopQC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  -32 * x * y * (1 - 2 * x) * (x + y) * (1 - x - y) ^ 2 * (s₁ - s₂ + s₃) /
      denAC s₃ s₁ s₂ x y ^ 3 -
    32 * (1 - x) * x * (x + y) * (1 - x - y) / denAC s₃ s₁ s₂ x y ^ 2 -
    32 * x * y * (1 - 2 * x) * (1 - 2 * y) / (denAC s₃ s₁ s₂ x y * denBC s₁ s₂ x y)

/-- `Lbl.loopR` with complex arguments. -/
noncomputable def loopRC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  -64 * x * y ^ 2 * (1 - x - y) * (1 - 2 * x) * (1 - y) / denAC s₁ s₃ s₂ x y ^ 3

/-- `Lbl.loopS` with complex arguments. -/
noncomputable def loopSC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  -32 * x ^ 2 * y ^ 2 * (1 - 2 * x) * (1 - 2 * y) / (denAC s₃ s₁ s₂ x y ^ 2 * denBC s₁ s₂ x y)

/-- `Lbl.loopT` with complex arguments. -/
noncomputable def loopTC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  64 * x * y * (1 - x - y) *
    ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y) / denAC s₁ s₃ s₂ x y ^ 3

/-- `Lbl.loopU` with complex arguments. -/
noncomputable def loopUC (s₁ s₂ s₃ x y : ℂ) : ℂ :=
  -16 * x * y * (1 - x - y) * (1 - 2 * x) * (1 - 2 * y) * (x - y) /
      (denAC s₃ s₁ s₂ x y * denBC s₁ s₂ x y) * (1 / denAC s₃ s₁ s₂ x y + 1 / denBC s₁ s₂ x y)

/-- `Lbl.loopInt` with complex arguments. -/
noncomputable def loopIntC (s₁ s₂ s₃ x y : ℂ) : Fin 12 → ℂ :=
  ![loopPC s₁ s₂ s₃ x y, loopPC s₁ s₃ s₂ x y, loopQC s₁ s₂ s₃ x y, loopQC s₁ s₃ s₂ x y,
    loopRC s₁ s₂ s₃ x y, loopRC s₃ s₁ s₂ x y, loopRC s₁ s₃ s₂ x y, loopSC s₃ s₂ s₁ x y,
    loopSC s₁ s₂ s₃ x y, loopTC s₁ s₂ s₃ x y, -loopUC s₁ s₃ s₂ x y, loopUC s₁ s₂ s₃ x y]

theorem loopIntC_ofReal (s₁ s₂ s₃ x y : ℝ) (i : Fin 12) :
    loopIntC s₁ s₂ s₃ x y i = (loopInt s₁ s₂ s₃ x y i : ℂ) := by
  fin_cases i <;>
  simp [loopIntC, loopInt, loopPC, loopQC, loopRC, loopSC, loopTC, loopUC, denAC, denBC,
    loopP, loopQ, loopR, loopS, loopT, loopU, denA, denB]

/-! ### Comparison with real denominators -/

/-- Real weights for the squares of the lengths: nonnegative, and two of them sum to at least
`U²`. -/
structure LoopWeights (U : ℝ) (u₁ u₂ u₃ : ℝ) : Prop where
  /-- The first weight. -/
  nonneg₁ : 0 ≤ u₁
  /-- The second weight. -/
  nonneg₂ : 0 ≤ u₂
  /-- The third weight. -/
  nonneg₃ : 0 ≤ u₃
  /-- The first pair. -/
  pair₁₂ : U ^ 2 ≤ u₁ + u₂
  /-- The second pair. -/
  pair₁₃ : U ^ 2 ≤ u₁ + u₃
  /-- The third pair. -/
  pair₂₃ : U ^ 2 ≤ u₂ + u₃

/-- The complex denominators are at least `κ` times the real ones. -/
structure LoopSides (κ : ℝ) (u₁ u₂ u₃ : ℝ) (s₁ s₂ s₃ : ℂ) : Prop where
  /-- The lower bound for all coefficients in `[0, 1/4]`. -/
  lower : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) (1 / 4) → b ∈ Set.Icc (0 : ℝ) (1 / 4) →
    c ∈ Set.Icc (0 : ℝ) (1 / 4) →
    κ * (1 + u₁ * a + u₂ * b + u₃ * c) ≤ ‖1 + s₁ * a + s₂ * b + s₃ * c‖

variable {κ U u₁ u₂ u₃ : ℝ} {s₁ s₂ s₃ : ℂ}

theorem LoopWeights.swap (h : LoopWeights U u₁ u₂ u₃) : LoopWeights U u₁ u₃ u₂ :=
  ⟨h.nonneg₁, h.nonneg₃, h.nonneg₂, h.pair₁₃, h.pair₁₂, by linarith [h.pair₂₃]⟩

theorem LoopWeights.rotate (h : LoopWeights U u₁ u₂ u₃) : LoopWeights U u₃ u₁ u₂ :=
  ⟨h.nonneg₃, h.nonneg₁, h.nonneg₂, by linarith [h.pair₁₃], by linarith [h.pair₂₃], h.pair₁₂⟩

theorem LoopSides.swap (h : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃) : LoopSides κ u₁ u₃ u₂ s₁ s₃ s₂ := by
  refine ⟨fun a b c ha hb hc ↦ ?_⟩
  have := h.lower a c b ha hc hb
  rwa [add_right_comm _ (u₂ * c), add_right_comm _ (s₂ * c)] at this

theorem LoopSides.rotate (h : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃) : LoopSides κ u₃ u₁ u₂ s₃ s₁ s₂ := by
  refine ⟨fun a b c ha hb hc ↦ ?_⟩
  have := h.lower b c a hb hc ha
  have e₁ : 1 + u₃ * a + u₁ * b + u₂ * c = 1 + u₁ * b + u₂ * c + u₃ * a := by ring
  have e₂ : 1 + s₃ * a + s₁ * b + s₂ * c = 1 + s₁ * b + s₂ * c + s₃ * a := by ring
  rwa [e₁, e₂]

/-! ### The triangle -/

/-- Elementary bounds on the open triangle. -/
structure TriangleFacts (x y : ℝ) : Prop where
  /-- `x > 0`. -/
  hx : 0 < x
  /-- `y > 0`. -/
  hy : 0 < y
  /-- `x + y < 1`. -/
  hz : 0 < 1 - x - y
  /-- Bound of `x y`. -/
  xy : x * y ≤ 1 / 4
  /-- Bound of `x z`. -/
  xz : x * (1 - x - y) ≤ 1 / 4
  /-- Bound of `y z`. -/
  yz : y * (1 - x - y) ≤ 1 / 4
  /-- Bound of `x (1 - x)`. -/
  xx : x * (1 - x) ≤ 1 / 4
  /-- Bound of `y (1 - y)`. -/
  yy : y * (1 - y) ≤ 1 / 4
  /-- Bound of `(x + y) z`. -/
  sz : (x + y) * (1 - x - y) ≤ 1 / 4
  /-- Bound of `1 - 2 x`. -/
  ax : |1 - 2 * x| ≤ 1
  /-- Bound of `1 - 2 y`. -/
  ay : |1 - 2 * y| ≤ 1
  /-- Bound of `x - y`. -/
  ad : |x - y| ≤ 1

theorem triangleFacts {p : ℝ × ℝ} (hp : p ∈ feynTri) : TriangleFacts p.1 p.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h₁, h₂, h₃⟩ : 0 < x ∧ 0 < y ∧ x + y < 1 := hp
  have k : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → a * b ≤ 1 / 4 := by
    intro a b ha hb hab
    have : (a + b) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hab
    linarith [sq_nonneg (a - b)]
  refine ⟨h₁, h₂, by linarith, k _ _ ?_ ?_ ?_, k _ _ ?_ ?_ ?_, k _ _ ?_ ?_ ?_, k _ _ ?_ ?_ ?_,
    k _ _ ?_ ?_ ?_, k _ _ ?_ ?_ ?_, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  dsimp only <;> linarith

section pointwise

variable {x y : ℝ} (T : TriangleFacts x y) (hu : LoopWeights U u₁ u₂ u₃)
include T hu

theorem one_le_denA : 1 ≤ denA u₁ u₂ u₃ x y := by
  have := T.hx; have := T.hy; have := T.hz
  have := hu.nonneg₁; have := hu.nonneg₂; have := hu.nonneg₃
  have : 0 ≤ u₁ * (x * y) := by positivity
  have : 0 ≤ u₂ * (x * (1 - x - y)) := by positivity
  have : 0 ≤ u₃ * (y * (1 - x - y)) := by positivity
  rw [denA]
  linarith

theorem one_le_denB : 1 ≤ denB u₁ u₂ x y := by
  have := T.hx; have := T.hy; have := T.hz
  have : 0 ≤ u₁ * (x * (1 - x)) := mul_nonneg hu.nonneg₁ (mul_nonneg T.hx.le (by linarith))
  have : 0 ≤ u₂ * (y * (1 - y)) := mul_nonneg hu.nonneg₂ (mul_nonneg T.hy.le (by linarith))
  rw [denB]
  linarith

/-- The product of the three coordinates is absorbed into the first denominator. -/
theorem absorb_denA : x * y * (1 - x - y) * U ^ 2 ≤ denA u₁ u₂ u₃ x y := by
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have h1 := hu.nonneg₁; have h2 := hu.nonneg₂; have h3 := hu.nonneg₃
  have a1 := mul_le_mul_of_nonneg_left hu.pair₁₂ (show 0 ≤ x * y * (1 - x - y) by positivity)
  have a2 : u₁ * (x * y) * (1 - x - y) ≤ u₁ * (x * y) :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have a3 : u₂ * (x * (1 - x - y)) * y ≤ u₂ * (x * (1 - x - y)) :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have a4 : 0 ≤ u₃ * (y * (1 - x - y)) := by positivity
  rw [denA]
  linarith

/-- The product of two coordinates is absorbed into the second denominator. -/
theorem absorb_denB : x * y * U ^ 2 ≤ denB u₁ u₂ x y := by
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have h1 := hu.nonneg₁; have h2 := hu.nonneg₂
  have a1 := mul_le_mul_of_nonneg_left hu.pair₁₂ (show 0 ≤ x * y by positivity)
  have a2 : 0 ≤ u₁ * (x * (1 - x - y)) := by positivity
  have a3 : 0 ≤ u₂ * (y * (1 - x - y)) := by positivity
  rw [denB]
  linarith

omit hu in
theorem norm_inv_denAC_le (hκ : 0 < κ) (hs : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃)
    (h₁ : 1 ≤ denA u₁ u₂ u₃ x y) :
    ‖(denAC s₁ s₂ s₃ x y)⁻¹‖ ≤ κ⁻¹ * (denA u₁ u₂ u₃ x y)⁻¹ := by
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have := hs.lower (x * y) (x * (1 - x - y)) (y * (1 - x - y)) ⟨by positivity, T.xy⟩
    ⟨by positivity, T.xz⟩ ⟨by positivity, T.yz⟩
  rw [norm_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) (this.trans_eq ?_)
  rw [denAC]
  push_cast
  rfl

omit hu in
theorem norm_inv_denBC_le (hκ : 0 < κ) (hs : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃)
    (h₁ : 1 ≤ denB u₁ u₂ x y) :
    ‖(denBC s₁ s₂ x y)⁻¹‖ ≤ κ⁻¹ * (denB u₁ u₂ x y)⁻¹ := by
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have := hs.lower (x * (1 - x)) (y * (1 - y)) 0 ⟨mul_nonneg hx.le (by linarith), T.xx⟩
    ⟨mul_nonneg hy.le (by linarith), T.yy⟩ ⟨le_rfl, by norm_num⟩
  rw [norm_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  simp only [mul_zero, add_zero, ofReal_zero] at this
  refine this.trans_eq ?_
  rw [denBC]
  push_cast
  rfl

end pointwise

/-! ### Bounds of the terms -/

/-- A real coefficient times two factors. -/
theorem norm_two_factors {c C K α β : ℝ} {X Y : ℂ} (hK : 1 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : ‖X‖ ≤ K * α) (hY : ‖Y‖ ≤ K * β) (hc : |c| ≤ C) :
    ‖(c : ℂ) * (X * Y)‖ ≤ K ^ 3 * (C / 2 * α ^ 2 + C / 2 * β ^ 2) := by
  have hC := (abs_nonneg c).trans hc
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have h1 : α * β ≤ α ^ 2 / 2 + β ^ 2 / 2 := by linarith [sq_nonneg (α - β)]
  calc _ ≤ C * (K * α * (K * β)) := by gcongr
    _ = K ^ 2 * (C * (α * β)) := by ring
    _ ≤ K ^ 3 * (C * (α ^ 2 / 2 + β ^ 2 / 2)) := by
        gcongr
        norm_num
    _ = _ := by ring

/-- A real coefficient times three factors, of which the last one absorbs the coefficient. -/
theorem norm_three_factors {c C K α β γ : ℝ} {X Y Z : ℂ} (hK : 1 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hX : ‖X‖ ≤ K * α) (hY : ‖Y‖ ≤ K * β) (hZ : ‖Z‖ ≤ K * γ) (hc : |c| * γ ≤ C) :
    ‖(c : ℂ) * (X * Y * Z)‖ ≤ K ^ 3 * (C / 2 * α ^ 2 + C / 2 * β ^ 2) := by
  have hC := (mul_nonneg (abs_nonneg c) hγ).trans hc
  rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have h1 : α * β ≤ α ^ 2 / 2 + β ^ 2 / 2 := by linarith [sq_nonneg (α - β)]
  calc _ ≤ |c| * (K * α * (K * β) * (K * γ)) := by gcongr
    _ = K ^ 3 * ((|c| * γ) * (α * β)) := by ring
    _ ≤ K ^ 3 * (C * (α ^ 2 / 2 + β ^ 2 / 2)) := by gcongr
    _ = _ := by ring

/-- A product of numbers in `[-1, 1]`. -/
theorem abs_mul_le_left {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ 1) : |a * b| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg a) hb).trans ha

section rows

variable {x y S : ℝ} (T : TriangleFacts x y) (hu : LoopWeights U u₁ u₂ u₃) (hκ : 0 < κ)
  (hκ₁ : κ ≤ 1) (hU : 0 < U) (hs : LoopSides κ u₁ u₂ u₃ s₁ s₂ s₃)
include T hu hκ hκ₁ hs

theorem norm_loopPC_le : ‖loopPC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * (6 * (denA u₁ u₃ u₂ x y)⁻¹ ^ 2 + 2 * (denB u₃ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.swap
  have b₁ := one_le_denB T hu.rotate.swap
  have hA := norm_inv_denAC_le T hκ hs.swap a₁
  have hB := norm_inv_denBC_le T hκ hs.rotate.swap b₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have α₀ : 0 ≤ (denA u₁ u₃ u₂ x y)⁻¹ := by positivity
  have β₀ : 0 ≤ (denB u₃ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have c₁ : |-16 * (x * (1 - x - y))| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x * (1 - x - y) by positivity)]
    norm_num
    linarith [T.xz]
  have c₂ : |-16 * (x * y) * (1 - 2 * x) * (1 - 2 * y)| ≤ 4 := by
    refine abs_mul_le_left (abs_mul_le_left ?_ T.ax) T.ay
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x * y by positivity)]
    norm_num
    linarith [T.xy]
  have t₁ := norm_two_factors hK α₀ α₀ hA hA c₁
  have t₂ := norm_two_factors hK α₀ β₀ hA hB c₂
  have e : loopPC s₁ s₂ s₃ x y =
      ((-16 * (x * (1 - x - y)) : ℝ) : ℂ) * ((denAC s₁ s₃ s₂ x y)⁻¹ * (denAC s₁ s₃ s₂ x y)⁻¹) +
      ((-16 * (x * y) * (1 - 2 * x) * (1 - 2 * y) : ℝ) : ℂ) *
        ((denAC s₁ s₃ s₂ x y)⁻¹ * (denBC s₃ s₂ x y)⁻¹) := by
    rw [loopPC, div_eq_mul_inv, div_eq_mul_inv, mul_inv, pow_two, mul_inv]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add t₁ t₂).trans_eq ?_)
  ring

include hU in
theorem norm_loopQC_le (hS : ‖s₁‖ + ‖s₂‖ + ‖s₃‖ ≤ S * U ^ 2) : ‖loopQC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * ((8 * S + 6) * (denA u₃ u₁ u₂ x y)⁻¹ ^ 2 + 4 * (denB u₁ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.rotate
  have b₁ := one_le_denB T hu
  have hA := norm_inv_denAC_le T hκ hs.rotate a₁
  have hB := norm_inv_denBC_le T hκ hs b₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have ab := absorb_denA T hu.rotate
  have α₀ : 0 ≤ (denA u₃ u₁ u₂ x y)⁻¹ := by positivity
  have β₀ : 0 ≤ (denB u₁ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have hS₀ : 0 ≤ S := by
    have : 0 ≤ S * U ^ 2 := le_trans (by positivity) hS
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have c₁ : |-32 * (x * y * (1 - x - y)) * ((x + y) * (1 - x - y)) * (1 - 2 * x) * (S * U ^ 2)| *
      (denA u₃ u₁ u₂ x y)⁻¹ ≤ 8 * S := by
    have h1 : |-32 * (x * y * (1 - x - y)) * ((x + y) * (1 - x - y)) * (1 - 2 * x)| ≤
        8 * (x * y * (1 - x - y)) := by
      refine abs_mul_le_left ?_ T.ax
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x * y * (1 - x - y) by positivity),
        abs_of_nonneg (show 0 ≤ (x + y) * (1 - x - y) by positivity)]
      norm_num
      have := mul_le_mul_of_nonneg_left T.sz (show 0 ≤ x * y * (1 - x - y) by positivity)
      linarith
    rw [abs_mul, abs_of_nonneg (show 0 ≤ S * U ^ 2 by positivity), ← div_eq_mul_inv,
      div_le_iff₀ (by linarith)]
    calc _ ≤ 8 * (x * y * (1 - x - y)) * (S * U ^ 2) := by gcongr
      _ = 8 * S * (x * y * (1 - x - y) * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have c₂ : |-32 * (x * (1 - x)) * ((x + y) * (1 - x - y))| ≤ 2 := by
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg h1,
      abs_of_nonneg (show 0 ≤ (x + y) * (1 - x - y) by positivity)]
    norm_num
    have := mul_le_mul T.xx T.sz (by positivity) (by norm_num)
    linarith
  have c₃ : |-32 * (x * y) * (1 - 2 * x) * (1 - 2 * y)| ≤ 8 := by
    refine abs_mul_le_left (abs_mul_le_left ?_ T.ax) T.ay
    rw [abs_mul, abs_of_nonneg (show 0 ≤ x * y by positivity)]
    norm_num
    linarith [T.xy]
  have hw : ‖(s₁ - s₂ + s₃) / ((S * U ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    refine le_trans ((norm_add_le _ _).trans ?_) hS
    gcongr
    exact norm_sub_le _ _
  have hA' : ‖(s₁ - s₂ + s₃) / ((S * U ^ 2 : ℝ) : ℂ) * (denAC s₃ s₁ s₂ x y)⁻¹‖ ≤
      κ⁻¹ * (denA u₃ u₁ u₂ x y)⁻¹ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hA
  have t₁ := norm_three_factors hK α₀ α₀ α₀ hA' hA hA c₁
  have t₂ := norm_two_factors hK α₀ α₀ hA hA c₂
  have t₃ := norm_two_factors hK α₀ β₀ hA hB c₃
  have e₀ : ((S * U ^ 2 : ℝ) : ℂ) * ((s₁ - s₂ + s₃) / ((S * U ^ 2 : ℝ) : ℂ)) = s₁ - s₂ + s₃ := by
    by_cases h : S = 0
    · have : ‖s₁‖ + ‖s₂‖ + ‖s₃‖ ≤ 0 := by simpa [h] using hS
      have n₁ := norm_nonneg s₁; have n₂ := norm_nonneg s₂; have n₃ := norm_nonneg s₃
      rw [norm_eq_zero.1 (show ‖s₁‖ = 0 by linarith), norm_eq_zero.1 (show ‖s₂‖ = 0 by linarith),
        norm_eq_zero.1 (show ‖s₃‖ = 0 by linarith)]
      simp
    · refine mul_div_cancel₀ _ ?_
      exact ofReal_ne_zero.2 (mul_ne_zero h (pow_ne_zero 2 hU.ne'))
  have e : loopQC s₁ s₂ s₃ x y =
      ((-32 * (x * y * (1 - x - y)) * ((x + y) * (1 - x - y)) * (1 - 2 * x) * (S * U ^ 2) : ℝ) : ℂ)
        * ((s₁ - s₂ + s₃) / ((S * U ^ 2 : ℝ) : ℂ) * (denAC s₃ s₁ s₂ x y)⁻¹ *
          (denAC s₃ s₁ s₂ x y)⁻¹ * (denAC s₃ s₁ s₂ x y)⁻¹) +
      ((-32 * (x * (1 - x)) * ((x + y) * (1 - x - y)) : ℝ) : ℂ) *
        ((denAC s₃ s₁ s₂ x y)⁻¹ * (denAC s₃ s₁ s₂ x y)⁻¹) +
      ((-32 * (x * y) * (1 - 2 * x) * (1 - 2 * y) : ℝ) : ℂ) *
        ((denAC s₃ s₁ s₂ x y)⁻¹ * (denBC s₁ s₂ x y)⁻¹) := by
    rw [loopQC, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    conv_lhs => rw [← e₀]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t₁ t₂))
    t₃).trans_eq ?_)
  ring

include hU in
theorem norm_loopRC_le : ‖loopRC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * (16 / U ^ 2 * (denA u₁ u₃ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.swap
  have hA := norm_inv_denAC_le T hκ hs.swap a₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have ab := absorb_denA T hu.swap
  have α₀ : 0 ≤ (denA u₁ u₃ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have c₁ : |-64 * (x * y * (1 - x - y)) * (y * (1 - y)) * (1 - 2 * x)| *
      (denA u₁ u₃ u₂ x y)⁻¹ ≤ 16 / U ^ 2 := by
    have h1 : |-64 * (x * y * (1 - x - y)) * (y * (1 - y)) * (1 - 2 * x)| ≤
        16 * (x * y * (1 - x - y)) := by
      refine abs_mul_le_left ?_ T.ax
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x * y * (1 - x - y) by positivity),
        abs_of_nonneg (show 0 ≤ y * (1 - y) from mul_nonneg hy.le (by linarith))]
      norm_num
      have := mul_le_mul_of_nonneg_left T.yy (show 0 ≤ x * y * (1 - x - y) by positivity)
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    calc _ ≤ 16 * (x * y * (1 - x - y)) * U ^ 2 := by gcongr
      _ = 16 * (x * y * (1 - x - y) * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t₁ := norm_three_factors hK α₀ α₀ α₀ hA hA hA c₁
  have e : loopRC s₁ s₂ s₃ x y =
      ((-64 * (x * y * (1 - x - y)) * (y * (1 - y)) * (1 - 2 * x) : ℝ) : ℂ) *
        ((denAC s₁ s₃ s₂ x y)⁻¹ * (denAC s₁ s₃ s₂ x y)⁻¹ * (denAC s₁ s₃ s₂ x y)⁻¹) := by
    rw [loopRC, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring
  rw [e]
  refine t₁.trans_eq ?_
  ring

include hU in
theorem norm_loopSC_le : ‖loopSC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * (8 / U ^ 2 * (denA u₃ u₁ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.rotate
  have b₁ := one_le_denB T hu
  have hA := norm_inv_denAC_le T hκ hs.rotate a₁
  have hB := norm_inv_denBC_le T hκ hs b₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have ab := absorb_denB T hu
  have α₀ : 0 ≤ (denA u₃ u₁ u₂ x y)⁻¹ := by positivity
  have β₀ : 0 ≤ (denB u₁ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have c₁ : |-32 * (x * y) * (x * y) * (1 - 2 * x) * (1 - 2 * y)| *
      (denB u₁ u₂ x y)⁻¹ ≤ 8 / U ^ 2 := by
    have h1 : |-32 * (x * y) * (x * y) * (1 - 2 * x) * (1 - 2 * y)| ≤ 8 * (x * y) := by
      refine abs_mul_le_left (abs_mul_le_left ?_ T.ax) T.ay
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x * y by positivity)]
      norm_num
      have := mul_le_mul_of_nonneg_left T.xy (show 0 ≤ x * y by positivity)
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    calc _ ≤ 8 * (x * y) * U ^ 2 := by gcongr
      _ = 8 * (x * y * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t₁ := norm_three_factors hK α₀ α₀ β₀ hA hA hB c₁
  have e : loopSC s₁ s₂ s₃ x y =
      ((-32 * (x * y) * (x * y) * (1 - 2 * x) * (1 - 2 * y) : ℝ) : ℂ) *
        ((denAC s₃ s₁ s₂ x y)⁻¹ * (denAC s₃ s₁ s₂ x y)⁻¹ * (denBC s₁ s₂ x y)⁻¹) := by
    rw [loopSC, div_eq_mul_inv, mul_inv, ← inv_pow]
    push_cast
    ring
  rw [e]
  refine t₁.trans_eq ?_
  ring

include hU in
theorem norm_loopTC_le : ‖loopTC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * (160 / U ^ 2 * (denA u₁ u₃ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.swap
  have hA := norm_inv_denAC_le T hκ hs.swap a₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have ab := absorb_denA T hu.swap
  have α₀ : 0 ≤ (denA u₁ u₃ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have h2 : |(2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y| ≤ 5 / 2 := by
    have k₁ : |(2 * x - 1) * y ^ 2| ≤ y ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y), abs_sub_comm]
      exact mul_le_of_le_one_left (sq_nonneg y) T.ax
    have k₂ : |x * y * (2 * x - 3)| ≤ 3 * (x * y) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ x * y by positivity), mul_comm]
      have : |2 * x - 3| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
      gcongr
    have k₃ : 0 ≤ x * (1 - x) := mul_nonneg hx.le (by linarith)
    have k₄ : (x + y) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    obtain ⟨l₁, l₂⟩ := abs_le.1 k₁
    obtain ⟨l₃, l₄⟩ := abs_le.1 k₂
    have := T.xx; have := T.xy
    have := sq_nonneg x
    refine abs_le.2 ⟨by linarith, by linarith⟩
  have c₁ : |64 * (x * y * (1 - x - y)) *
      ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y)| *
      (denA u₁ u₃ u₂ x y)⁻¹ ≤ 160 / U ^ 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity), abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ x * y * (1 - x - y) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ 64 by norm_num)]
    calc _ ≤ 64 * (x * y * (1 - x - y)) * (5 / 2) * U ^ 2 := by gcongr
      _ = 160 * (x * y * (1 - x - y) * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t₁ := norm_three_factors hK α₀ α₀ α₀ hA hA hA c₁
  have e : loopTC s₁ s₂ s₃ x y = ((64 * (x * y * (1 - x - y)) *
      ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y) : ℝ) : ℂ) *
        ((denAC s₁ s₃ s₂ x y)⁻¹ * (denAC s₁ s₃ s₂ x y)⁻¹ * (denAC s₁ s₃ s₂ x y)⁻¹) := by
    rw [loopTC, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring
  rw [e]
  refine t₁.trans_eq ?_
  ring

include hU in
theorem norm_loopUC_le : ‖loopUC s₁ s₂ s₃ x y‖ ≤
    κ⁻¹ ^ 3 * (8 / U ^ 2 * (denA u₃ u₁ u₂ x y)⁻¹ ^ 2 + 24 / U ^ 2 * (denB u₁ u₂ x y)⁻¹ ^ 2) := by
  have a₁ := one_le_denA T hu.rotate
  have b₁ := one_le_denB T hu
  have hA := norm_inv_denAC_le T hκ hs.rotate a₁
  have hB := norm_inv_denBC_le T hκ hs b₁
  have hK := (one_le_inv₀ hκ).2 hκ₁
  have ab := absorb_denA T hu.rotate
  have α₀ : 0 ≤ (denA u₃ u₁ u₂ x y)⁻¹ := by positivity
  have β₀ : 0 ≤ (denB u₁ u₂ x y)⁻¹ := by positivity
  have hx := T.hx; have hy := T.hy; have hz := T.hz
  have c₁ : |-16 * (x * y * (1 - x - y)) * (1 - 2 * x) * (1 - 2 * y) * (x - y)| *
      (denA u₃ u₁ u₂ x y)⁻¹ ≤ 16 / U ^ 2 := by
    have h1 : |-16 * (x * y * (1 - x - y)) * (1 - 2 * x) * (1 - 2 * y) * (x - y)| ≤
        16 * (x * y * (1 - x - y)) := by
      refine abs_mul_le_left (abs_mul_le_left (abs_mul_le_left ?_ T.ax) T.ay) T.ad
      rw [abs_mul, abs_of_nonneg (show 0 ≤ x * y * (1 - x - y) by positivity)]
      norm_num
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    calc _ ≤ 16 * (x * y * (1 - x - y)) * U ^ 2 := by gcongr
      _ = 16 * (x * y * (1 - x - y) * U ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t₁ := norm_three_factors hK α₀ β₀ α₀ hA hB hA c₁
  have t₂ := norm_three_factors hK β₀ β₀ α₀ hB hB hA c₁
  have e : loopUC s₁ s₂ s₃ x y =
      ((-16 * (x * y * (1 - x - y)) * (1 - 2 * x) * (1 - 2 * y) * (x - y) : ℝ) : ℂ) *
        ((denAC s₃ s₁ s₂ x y)⁻¹ * (denBC s₁ s₂ x y)⁻¹ * (denAC s₃ s₁ s₂ x y)⁻¹) +
      ((-16 * (x * y * (1 - x - y)) * (1 - 2 * x) * (1 - 2 * y) * (x - y) : ℝ) : ℂ) *
        ((denBC s₁ s₂ x y)⁻¹ * (denBC s₁ s₂ x y)⁻¹ * (denAC s₃ s₁ s₂ x y)⁻¹) := by
    rw [loopUC, div_eq_mul_inv, mul_inv, one_div, one_div]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add t₁ t₂).trans_eq ?_)
  ring

end rows

end QED.FourLoop.SetFourA.Num.Bound
