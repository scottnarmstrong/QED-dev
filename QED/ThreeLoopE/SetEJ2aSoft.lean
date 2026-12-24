/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEFixFubini
public import QED.ThreeLoopE.SetEOneFix
public import QED.ThreeLoopE.SetEThmRJ2aData
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp

/-!
# A one-soft letter of the density `J2a.data` at fixed photon parameters

`trmC`: the letter `C`, in which photon `0` is soft, is the product of the eikonal factor of photon
`0` and the one-loop form factor of photon `1`, for every real `d > 0`.
-/

public section

open MeasureTheory Set Real Filter
open QED.DimReg.DilVal QED.ThreeLoopE.ThmR QED.ThreeLoopE.OneFix QED.ThreeLoopE.FixFubini

namespace QED.ThreeLoopE.J2aFix

/-- A letter of the density, with the powers of the parameters. -/
@[expose] noncomputable def trm (X : Term) (d : ℂ) (α : Fin 5 → ℝ) : ℂ :=
  (α 2 : ℂ) * α 3 * α 4 * J2a.data.tval X d (ThmR.ext α)

/-- The numerator of the one-loop form factor, in `w = 1/V` and `x = s/V`: the labels of
`f1aV0tTarget`, lifted to the powers `(1, 2)`. -/
@[expose] noncomputable def v0Num (d w x : ℝ) : ℝ :=
  -d ^ 3 * w ^ 2 + 4 * d ^ 2 * w * x ^ 2 - 8 * d ^ 2 * w * x + 4 * d ^ 2 * w + 4 * d * w ^ 2 -
    8 * d * w - 4 * d * x ^ 4 + 16 * d * x ^ 3 - 8 * d * x ^ 2 - 16 * w * x ^ 2 + 32 * w * x +
    8 * x ^ 4 - 32 * x ^ 3 + 16 * x ^ 2 + 32 * x - 32

/-- The one-loop form factor with the normalization and the sign of `f1aV0tTarget`, at the fixed
photon parameter `b`. The second summand comes from the scaleless labels. -/
@[expose] noncomputable def v0Fix (d b : ℝ) : ℝ :=
  (∫ s in Ioi 0, s * v0Num d (b + s)⁻¹ (s / (b + s)) * oneW d b s) + 4 * (d - 2) * b ^ (-(d / 2))

/-- The numerator of the letter `C`. -/
@[expose] noncomputable def cNum (d w x : ℝ) : ℝ :=
  (64 * d - 128) * x ^ 6 + (896 - 384 * d - 32 * d ^ 2) * w * x ^ 4 +
    (-1280 + 448 * d + 128 * d ^ 2 - 16 * d ^ 3) * w ^ 2 * x ^ 2 +
    (256 - 64 * d - 96 * d ^ 2 + 16 * d ^ 3 + 8 * d ^ 4) * w ^ 3 + (768 - 256 * d) * x ^ 5 +
    (2560 - 640 * d - 64 * d ^ 2 + 64 * d ^ 3) * w ^ 2 * x + (-3584 + 1024 * d) * w * x ^ 3 +
    (-1792 + 256 * d) * x ^ 4 + (4864 - 384 * d + 128 * d ^ 2) * w * x ^ 2 +
    (-1024 - 128 * d ^ 2) * w ^ 2 + 2048 * x ^ 3 + (-2560 - 512 * d) * w * x - 1024 * x ^ 2 +
    512 * w

/-- The function whose derivative relates the two numerators. -/
@[expose] noncomputable def cPrim (d s x : ℝ) : ℝ :=
  8 / 3 * (24 - 12 * d + (12 * d - 6 * d ^ 2) * x + (24 - 6 * d ^ 2) * (s * x) +
    (16 * d + 2 * d ^ 2 - d ^ 3 - 32) * (s * x ^ 2) + 48 * s ^ 2 +
    (8 * d - 32) * (s ^ 2 * x) + (4 * d - 4 * d ^ 2 - 24) * (s ^ 2 * x ^ 2) +
    (24 - 12 * d) * (s ^ 2 * x ^ 3) + 32 * (s ^ 3 * x) - 48 * (s ^ 3 * x ^ 2) +
    (32 - 8 * d) * (s ^ 3 * x ^ 3) + (4 * d - 8) * (s ^ 3 * x ^ 4))

/-- Polynomials in `f`, `1/(a+f)`, `f/(a+f)` are tame. -/
local macro "tame" h:term : tactic => `(tactic| repeat' first
  | exact Tame.inv $h | exact Tame.div $h | exact Tame.id | exact Tame.const _
  | apply Tame.pow | apply Tame.mul | apply Tame.sub | apply Tame.add)

/-- The derivative of a polynomial in `f` and `f/(a+f)`. -/
local macro "deriv" h:term : tactic => `(tactic| repeat' first
  | exact $h | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  | apply HasDerivAt.fun_pow | apply HasDerivAt.fun_mul | apply HasDerivAt.fun_sub
  | apply HasDerivAt.fun_add)

variable {d a b : ℝ}

/-- **The numerator of `C`**: up to a total derivative it is the density of the form factor. -/
theorem integral_cNum (hd : 0 < d) (hb : 0 < b) :
    IntegrableOn (fun s => s ^ 3 * (cNum d (b + s)⁻¹ (s / (b + s)) * oneW d b s)) (Ioi 0) ∧
      (∫ s in Ioi 0, s ^ 3 * (cNum d (b + s)⁻¹ (s / (b + s)) * oneW d b s)) / 6 =
        8 * v0Fix d b := by
  have tP : Tame fun s => cPrim d s (s / (b + s)) := by unfold cPrim; tame hb
  have tN : Tame fun s => s ^ 3 * cNum d (b + s)⁻¹ (s / (b + s)) := by unfold cNum; tame hb
  have tV : Tame fun s => s * v0Num d (b + s)⁻¹ (s / (b + s)) := by unfold v0Num; tame hb
  have iN := tN.integrableOn hd hb
  have iV := tV.integrableOn hd hb
  have iS : IntegrableOn (fun s => s ^ 3 * cNum d (b + s)⁻¹ (s / (b + s)) * oneW d b s / 6 -
      8 * (s * v0Num d (b + s)⁻¹ (s / (b + s)) * oneW d b s)) (Ioi 0) :=
    Integrable.congr ((iN.div_const 6).sub (iV.const_mul 8)) (.of_forall fun s => rfl)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun s => cPrim d s (s / (b + s)) * oneW d b s)
    ((tP.1.mul (continuousOn_oneW d hb)) 0 self_mem_Ici) (fun s hs => ?_)
    iS (tP.tendsto hd hb)
  · rw [integral_sub (iN.div_const 6) (iV.const_mul 8), integral_div, integral_const_mul] at h
    simp only [← mul_assoc]
    refine ⟨iN, ?_⟩
    rw [v0Fix, eq_add_of_sub_eq h]
    simp [cPrim, oneW]
    ring
  · have h0 : 0 < b + s := add_pos hb hs
    have hx : HasDerivAt (fun s => s / (b + s)) ((b + s)⁻¹ * (1 - s / (b + s))) s := by
      refine ((hasDerivAt_id' s).fun_div ((hasDerivAt_id' s).const_add b) h0.ne').congr_deriv ?_
      field_simp
    obtain ⟨c, h1, h2⟩ : ∃ c, HasDerivAt (fun s => cPrim d s (s / (b + s))) c s ∧
        c + cPrim d s (s / (b + s)) * (-(d / 2) * (b + s)⁻¹ - (2 * (s / (b + s)) -
          (s / (b + s)) ^ 2)) = s ^ 3 * cNum d (b + s)⁻¹ (s / (b + s)) / 6 -
            8 * (s * v0Num d (b + s)⁻¹ (s / (b + s))) := by
      refine ⟨_, by unfold cPrim; deriv hx, ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, w = (b + s)⁻¹ := ⟨_, rfl⟩
      simp only [div_eq_mul_inv s, ← hw, cPrim, cNum, v0Num]
      ring
    refine (h1.fun_mul (hasDerivAt_oneW d h0)).congr_deriv ?_
    linear_combination oneW d b s * h2

/-- The eikonal factor of a soft photon: the label `(1, 2)` of the one-loop family. -/
@[expose] noncomputable def eikFix (d a : ℝ) : ℝ := ∫ f in Ioi 0, f * oneW d a f

/-- **The one-soft letter `C`** is a product of one-loop densities. -/
theorem trmC (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y => trm J2a.letC d ![a, b, y 0, y 1, y 2]) (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), trm J2a.letC d ![a, b, y 0, y 1, y 2] =
        (8 * eikFix d a * v0Fix d b : ℝ) := by
  obtain ⟨i, e⟩ := integral_cNum hd hb
  have hc : ContinuousOn (fun s => cNum d (b + s)⁻¹ (s / (b + s)) * oneW d b s) (Ioi 0) := by
    have h : Tame fun s => cNum d (b + s)⁻¹ (s / (b + s)) := by unfold cNum; tame hb
    exact (h.1.mul (continuousOn_oneW d hb)).mono Ioi_subset_Ici_self
  have h := integral_split3 (Tame.id.integrableOn hd ha) hc i
    (G := fun y => trm J2a.letC d ![a, b, y 0, y 1, y 2]) fun y hy => ?_
  · refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
    rw [e, eikFix]; ring
  · have hy := mem_orth.1 hy
    have h0 : 0 < a + y 0 := add_pos ha (hy 0)
    have h1 : 0 < b + (y 1 + y 2) := add_pos hb (add_pos (hy 1) (hy 2))
    have hU : ev (J2a.data.p J2a.letC.u) (ThmR.ext ![a, b, y 0, y 1, y 2]) =
        ((a + y 0) * (b + (y 1 + y 2)) : ℝ) := by
      simp [ev, evM, Data.p, J2a.data, J2a.polys, J2a.letC, ThmR.ext]; ring
    rw [trm, Data.tval, hU, show (-(d : ℂ) / 2) = ((-(d / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (mul_pos h0 h1).le, mul_rpow h0.le h1.le]
    have hE : (J2a.letC.ex.map fun e => ev (J2a.data.p e.1) (ThmR.ext ![a, b, y 0, y 1, y 2]) /
        ev (J2a.data.p e.2) (ThmR.ext ![a, b, y 0, y 1, y 2])).sum =
        (y 0 ^ 2 / (a + y 0) + (y 1 + y 2) ^ 2 / (b + (y 1 + y 2)) : ℝ) := by
      simp [ev, evM, Data.p, J2a.data, J2a.polys, J2a.letC, ThmR.ext]
      congr 2 <;> ring
    have hN : (J2a.letC.num.map fun m => evC m.1 (d : ℂ) *
        J2a.data.evA m.2 (ThmR.ext ![a, b, y 0, y 1, y 2])).sum =
        (cNum d (b + (y 1 + y 2))⁻¹ ((y 1 + y 2) / (b + (y 1 + y 2))) : ℝ) := by
      have a1 : ev (J2a.data.at 6).1 (ThmR.ext ![a, b, y 0, y 1, y 2]) / ev (J2a.data.p
          (J2a.data.at 6).2) (ThmR.ext ![a, b, y 0, y 1, y 2]) = ((b + (y 1 + y 2))⁻¹ : ℝ) := by
        simp [ev, evM, Data.at, Data.p, J2a.data, J2a.polys, J2a.atms, ThmR.ext]; ring
      have a2 : ev (J2a.data.at 11).1 (ThmR.ext ![a, b, y 0, y 1, y 2]) / ev (J2a.data.p
          (J2a.data.at 11).2) (ThmR.ext ![a, b, y 0, y 1, y 2]) =
          ((y 1 + y 2) / (b + (y 1 + y 2)) : ℝ) := by
        simp [ev, evM, Data.at, Data.p, J2a.data, J2a.polys, J2a.atms, ThmR.ext]; ring
      simp only [J2a.letC, Data.evA, List.map_cons, List.map_nil, a1, a2, cNum]
      simp [evC]
      ring
    rw [hN, hE, ← Complex.ofReal_neg, ← Complex.ofReal_exp, neg_add, exp_add, oneW, oneW]
    simp
    ring

end QED.ThreeLoopE.J2aFix
