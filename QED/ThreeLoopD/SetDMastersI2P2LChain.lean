/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P1FAsm

/-!
# Set (d), master `I₂`: the `ℱ`-chain for a general function of `ℱ / 𝒰`

The reduction of the `ℱ`-part of `P'(0)` (`QED.ThreeLoopD.i2P1FAsm_main`) never uses the
logarithm except in the last `ξ`-integral. Here we run it for `(1 - w) g(ℱ / 𝒰) / 𝒰²` with an
arbitrary measurable `g`. With `ℱ / 𝒰 = 1 + y² / (q + y)` (`q = s + α₁ α₃`, `y = y₄`):

* (photon lines) `∫∫ dy₇ dy₈ = ∫_{s > 0} len(s) g(1 + y² / (s + c)) / (s + c)²`;
* (`y₄ = q t`) `∫_{y > 0} g(1 + y² / (q + y)) / (q + y)² = M_g(q) / q`,
  `M_g(q) = ∫_{t > 0} g(1 + q t² / (1 + t)) / (1 + t)²` (`QED.ThreeLoopD.i2P2Mg`);
* (simplex) the lower integral over the domain of `I₂` is `∫_{q > 0} M_g(q) / q · W(q)`;
* (substitutions) `∫_{ρ > 0} H(ρ) ∫₀¹ M_g(ρ k) / (ρ k) dξ
  = ∫₀¹ ds 2 (1 + s²) / (s (1 - s²)) D_g((1 - s²)² / s²) ∫₀¹ dz 2 z H(r(s, z)²)`, with
  `D_g(μ) = ∫₀¹ g(1 + μ k) / k dξ` (`QED.ThreeLoopD.i2P2Dg`), `k = ξ (1 - ξ)`;
* (assembly) `V_g + R_g(h) = R_g(g_r)` (`QED.ThreeLoopD.i2P2L_main`), with the weights `h`, `g_r`
  of the simplex step `QED.ThreeLoopD.i2P1FWS_main`.

For `g = log` this is the chain of `QED.ThreeLoopD.SetDMastersI2P1FAsm`, where
`D_log((1 - s²)² / s²) = 4 log² s` (`QED.ThreeLoopD.i2P1FXi_lint`); the moment `T_ℓℓ` takes
`g = log²`.

## Main definitions

* `QED.ThreeLoopD.i2P2Mg`, `QED.ThreeLoopD.i2P2Dg`.

## Main results

* `QED.ThreeLoopD.i2P2L_y78`, `QED.ThreeLoopD.i2P2L_y`, `QED.ThreeLoopD.i2P2L_V`.
* `QED.ThreeLoopD.i2P2L_sub`, `QED.ThreeLoopD.i2P2L_main`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Function
open scoped ENNReal

namespace QED.ThreeLoopD

/-- `M_g(q) = ∫_{t > 0} g(1 + q t² / (1 + t)) / (1 + t)² dt`. -/
noncomputable def i2P2Mg (g : ℝ → ℝ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g (1 + q * t ^ 2 / (1 + t)) / (1 + t) ^ 2)

/-- `D_g(μ) = ∫₀¹ g(1 + μ k) / k dξ`, `k = ξ (1 - ξ)`, as a lower integral. -/
noncomputable def i2P2Dg (g : ℝ → ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (g (1 + μ * (ξ * (1 - ξ))) / (ξ * (1 - ξ)))

variable {g : ℝ → ℝ}

theorem measurable_i2P2Mg (hg : Measurable g) : Measurable (i2P2Mg g) := by
  have : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (g (1 + p.1 * p.2 ^ 2 / (1 + p.2)) / (1 + p.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hg.comp (by fun_prop)).div (by fun_prop))
  exact this.lintegral_prod_right'

theorem measurable_i2P2Dg (hg : Measurable g) : Measurable (i2P2Dg g) := by
  have : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (g (1 + p.1 * (p.2 * (1 - p.2))) / (p.2 * (1 - p.2))) :=
    ENNReal.measurable_ofReal.comp ((hg.comp (by fun_prop)).div (by fun_prop))
  exact this.lintegral_prod_right'

/-- **The photon lines**: for fixed `x, w, y₄ = y`,
`∫∫ (1 - w) g(ℱ / 𝒰) / 𝒰² dy₇ dy₈ = ∫_{s > 0} len(s) (1 - w) g(1 + y² / (s + c)) / (s + c)²`. -/
theorem i2P2L_y78 (hg : Measurable g) {x w y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hy : 0 < y) :
    ∫⁻ y₇ in Ioi 0, ∫⁻ y₈ in Ioi 0, ENNReal.ofReal ((1 - w) *
        g (i2F x w y y₇ y₈ / i2U x w y y₇ y₈) / i2U x w y y₇ y₈ ^ 2) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (i2P1FLen (w * (1 - w) * x) (w * (1 - w) * (1 - x)) s) *
        ENNReal.ofReal ((1 - w) * g (1 + y ^ 2 / (s + i2LineC x w y)) /
          (s + i2LineC x w y) ^ 2) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hw0, hw1⟩ := hw
  have hA : 0 < w * (1 - w) * x := by
    have : 0 < 1 - w := by linarith
    positivity
  have hB : 0 < w * (1 - w) * (1 - x) := by
    have : 0 < 1 - w := by linarith
    have : 0 < 1 - x := by linarith
    positivity
  have hc : 0 < i2LineC x w y := by
    have : 0 < 1 - x := by linarith
    simp only [i2LineC]
    positivity
  have hgm : Measurable fun s => ENNReal.ofReal ((1 - w) * g (1 + y ^ 2 / (s + i2LineC x w y)) /
      (s + i2LineC x w y) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((hg.comp (by fun_prop)).const_mul _).div (by fun_prop))
  rw [← i2P1FRect_lint hA hB hgm, ← i2P1FRect_shift (w * (1 - w) * x)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₇ (h7 : 0 < y₇) => ?_
  rw [← i2P1FRect_shift (w * (1 - w) * (1 - x))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₈ (h8 : 0 < y₈) => ?_
  set a := y₇ + w * (1 - w) * x with ha
  set b := y₈ + w * (1 - w) * (1 - x) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hU : i2U x w y y₇ y₈ = (a + b) * (a * b / (a + b) + i2LineC x w y) := by
    simp only [i2U, i2LineA, i2LineB, ha, hb]
    field_simp
    ring
  have hF : i2F x w y y₇ y₈ = (a + b) * (a * b / (a + b) + i2LineC x w y + y ^ 2) := by
    simp only [i2F, hU, i2LineA, i2LineB, ha, hb]
    ring
  have hs : 0 < a * b / (a + b) + i2LineC x w y := by positivity
  have hFU : i2F x w y y₇ y₈ / i2U x w y y₇ y₈ =
      1 + y ^ 2 / (a * b / (a + b) + i2LineC x w y) := by
    rw [hF, hU]
    field_simp
  rw [← ENNReal.ofReal_mul (by positivity), hFU, hU]
  congr 1
  field_simp

/-- **The `y₄`-integral**: `∫_{y > 0} g(1 + y² / (q + y)) / (q + y)² dy = M_g(q) / q`. -/
theorem i2P2L_y {q : ℝ} (hq : 0 < q) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (g (1 + y ^ 2 / (q + y)) / (q + y) ^ 2) =
      ENNReal.ofReal (1 / q) * i2P2Mg g q := by
  rw [i2P1FSub_scale (one_div_pos.2 hq), i2P2Mg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show t / (1 / q) = t * q by field_simp, one_div_one_div,
    show (t * q) ^ 2 / (q + t * q) = q * t ^ 2 / (1 + t) by field_simp]
  field_simp

/-- **The integrand on the triangle**: at fixed `(α₁, α₃) = (u, v)`, the `y₄` and `s`
integrals give `∫_{q > 0} 1[u v < q] len(q - u v) M_g(q) / q`. -/
theorem i2P2L_q (hg : Measurable g) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) s) *
          ENNReal.ofReal (g (1 + y ^ 2 / (s + u * v + y)) / (s + u * v + y) ^ 2) =
      ∫⁻ q in Ioi (0 : ℝ), (if u * v < q then
        ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v)) else 0) *
          (ENNReal.ofReal (1 / q) * i2P2Mg g q) := by
  have hm : Measurable (uncurry fun y s : ℝ =>
      ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) s) *
        ENNReal.ofReal (g (1 + y ^ 2 / (s + u * v + y)) / (s + u * v + y) ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (by unfold i2P1FLen; fun_prop)).mul
      (ENNReal.measurable_ofReal.comp ((hg.comp (by fun_prop)).div (by fun_prop)))
  rw [lintegral_lintegral_swap hm.aemeasurable,
    i2P1FAsm_shift (mul_pos hu hv).le]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) => ?_
  split_ifs with h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sub_add_cancel, i2P2L_y hq]
  · simp

/-- **`q = k ρ`**: `∫_{q > 0} M_g(q) / q ∫₀¹ F(q / k) / k dξ
= ∫_{ρ > 0} F(ρ) ∫₀¹ M_g(ρ k) / (ρ k) dξ`. -/
theorem i2P2L_rho (hg : Measurable g) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / q) * i2P2Mg g q *
        ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ))) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (F ρ) * ∫⁻ ξ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ))) := by
  have hMt := measurable_i2P2Mg hg
  have m1 : Measurable (uncurry fun q ξ : ℝ => ENNReal.ofReal (1 / q) * i2P2Mg g q *
      ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ)))) :=
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hMt.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp ((hF.comp (by fun_prop)).div (by fun_prop)))
  have m2 : Measurable (uncurry fun ξ ρ : ℝ => ENNReal.ofReal (F ρ) *
      (ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ))))) :=
    (ENNReal.measurable_ofReal.comp (hF.comp measurable_snd)).mul
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hMt.comp (by fun_prop)))
  calc ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / q) * i2P2Mg g q *
        ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ)))
      = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / q) * i2P2Mg g q *
          ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
        exact (lintegral_const_mul _ (show Measurable fun ξ : ℝ =>
          ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ))) from
            ENNReal.measurable_ofReal.comp ((hF.comp (by fun_prop)).div (by fun_prop)))).symm
    _ = ∫⁻ ξ in Ioo (0 : ℝ) 1, ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / q) * i2P2Mg g q *
          ENNReal.ofReal (F (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ))) :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ ξ in Ioo (0 : ℝ) 1, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (F ρ) *
          (ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_
        have hk : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (by linarith [hξ.2])
        have hξ0 : ξ ≠ 0 := hξ.1.ne'
        have hξ1 : 1 - ξ ≠ 0 := by linarith [hξ.2]
        rw [i2P1FSub_scale (one_div_pos.2 hk)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        rw [show ρ / (1 / (ξ * (1 - ξ))) = ρ * (ξ * (1 - ξ)) by field_simp,
          show ρ * (ξ * (1 - ξ)) / (ξ * (1 - ξ)) = ρ by field_simp]
        calc ENNReal.ofReal (1 / (1 / (ξ * (1 - ξ)))) *
              (ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ))) *
                ENNReal.ofReal (F ρ / (ξ * (1 - ξ))))
            = (ENNReal.ofReal (1 / (1 / (ξ * (1 - ξ)))) *
                ENNReal.ofReal (F ρ / (ξ * (1 - ξ)))) *
                (ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ)))) := by
              ring
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity),
                show 1 / (1 / (ξ * (1 - ξ))) * (F ρ / (ξ * (1 - ξ))) = F ρ by field_simp]
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (F ρ) *
          (ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ)))) :=
        lintegral_lintegral_swap m2.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        exact lintegral_const_mul _ (show Measurable fun ξ : ℝ =>
          ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ))) from
            (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hMt.comp (by fun_prop)))

/-- **The `g`-part as an integral over `q`**: the lower integral of `(1 - w) g(ℱ / 𝒰) / 𝒰²`
over the domain of `I₂` is `∫_{q > 0} M_g(q) / q · W(q)`. -/
theorem i2P2L_V (hg : Measurable g) :
    ∫⁻ z in i2Dom, ENNReal.ofReal ((1 - z.2.1) *
        g (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
          i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) /
          i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2) =
      ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (1 / q) * i2P2Mg g q *
        ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u), (if u * v < q then
          ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v)) else 0) := by
  have hmΦ : Measurable fun z : ℝ × ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal ((1 - z.2.1) *
      g (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 / i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) /
        i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2) := by
    have h1 : Measurable fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
        i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 / i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
      unfold i2F i2U i2LineA i2LineB i2LineC; fun_prop
    have h2 : Measurable fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
        i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2 := by
      unfold i2U i2LineA i2LineB i2LineC; fun_prop
    exact ENNReal.measurable_ofReal.comp (((by fun_prop : Measurable fun z :
      ℝ × ℝ × ℝ × ℝ × ℝ => 1 - z.2.1).mul (hg.comp h1)).div h2)
  have h4 : Measurable fun r : ((ℝ × ℝ) × ℝ) × ℝ =>
      ENNReal.ofReal (i2P1FLen (r.1.1.1 * (1 - r.1.1.1 - r.1.1.2))
        (r.1.1.2 * (1 - r.1.1.1 - r.1.1.2)) r.2) *
      ENNReal.ofReal (g (1 + r.1.2 ^ 2 / (r.2 + r.1.1.1 * r.1.1.2 + r.1.2)) /
        (r.2 + r.1.1.1 * r.1.1.2 + r.1.2) ^ 2) :=
    (ENNReal.measurable_ofReal.comp (by unfold i2P1FLen; fun_prop)).mul
      (ENNReal.measurable_ofReal.comp ((hg.comp (by fun_prop)).div (by fun_prop)))
  have hgm := (h4.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).lintegral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have hK : Measurable fun p : ℝ × ℝ × ℝ => (if p.1 * p.2.1 < p.2.2 then
      ENNReal.ofReal (i2P1FLen (p.1 * (1 - p.1 - p.2.1)) (p.2.1 * (1 - p.1 - p.2.1))
        (p.2.2 - p.1 * p.2.1)) else 0) * (ENNReal.ofReal (1 / p.2.2) * i2P2Mg g p.2.2) :=
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (ENNReal.measurable_ofReal.comp (by unfold i2P1FLen; fun_prop)) measurable_const).mul
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        ((measurable_i2P2Mg hg).comp (by fun_prop)))
  rw [i2P1U_lint_dom hmΦ]
  calc _ = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - w) *
          ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (i2P1FLen ((1 - w) * x * (1 - (1 - w) * x - (1 - w) * (1 - x)))
              ((1 - w) * (1 - x) * (1 - (1 - w) * x - (1 - w) * (1 - x))) s) *
            ENNReal.ofReal (g (1 + y ^ 2 / (s + (1 - w) * x * ((1 - w) * (1 - x)) + y)) /
              (s + (1 - w) * x * ((1 - w) * (1 - x)) + y) ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
        rw [i2P2L_y78 hg hx hw hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
        have hw1 : (0 : ℝ) ≤ 1 - w := by linarith [hw.2]
        rw [show 1 - (1 - w) * x - (1 - w) * (1 - x) = w by ring,
          show s + i2LineC x w y = s + (1 - w) * x * ((1 - w) * (1 - x)) + y by
            simp only [i2LineC]; ring,
          show w * (1 - w) * x = (1 - w) * x * w by ring,
          show w * (1 - w) * (1 - x) = (1 - w) * (1 - x) * w by ring, mul_div_assoc,
          ENNReal.ofReal_mul hw1]
        ring
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u),
          ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) s) *
            ENNReal.ofReal (g (1 + y ^ 2 / (s + u * v + y)) / (s + u * v + y) ^ 2) :=
        i2P1US_xw_C (g := fun u v => ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) s) *
            ENNReal.ofReal (g (1 + y ^ 2 / (s + u * v + y)) / (s + u * v + y) ^ 2)) hgm
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u), ∫⁻ q in Ioi (0 : ℝ),
          (if u * v < q then
            ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v)) else 0) *
          (ENNReal.ofReal (1 / q) * i2P2Mg g q) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
        exact i2P2L_q hg hu.1 hv.1
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ q in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) (1 - u),
          (if u * v < q then
            ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v)) else 0) *
          (ENNReal.ofReal (1 / q) * i2P2Mg g q) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        exact lintegral_lintegral_swap ((hK.comp (by fun_prop :
          Measurable fun p : ℝ × ℝ => (u, p.1, p.2))).aemeasurable)
    _ = ∫⁻ q in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u),
          (if u * v < q then
            ENNReal.ofReal (i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v)) else 0) *
          (ENNReal.ofReal (1 / q) * i2P2Mg g q) :=
        lintegral_lintegral_swap (i2P1FAsm_meas_tri hK).aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun q _ => ?_
        have m1 := i2P1FWS_meas_ite (q := q)
          (f := fun u v => i2P1FLen (u * (1 - u - v)) (v * (1 - u - v)) (q - u * v))
          (by unfold i2P1FLen; fun_prop)
        rw [mul_comm (ENNReal.ofReal (1 / q) * i2P2Mg g q),
          ← lintegral_mul_const _ (i2P1FWS_meas_tri m1)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
        exact lintegral_mul_const _ (m1.comp measurable_prodMk_left)

/-- **The `ξ`-integral first**:
`∫₀¹ M_g(ρ k) / (ρ k) dξ = ∫_{t > 0} D_g(ρ t² / (1 + t)) / (ρ (1 + t)²)`. -/
theorem i2P2L_xi (hg : Measurable g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) *
        i2P2Mg g (ρ * (ξ * (1 - ξ))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / ρ) * ENNReal.ofReal (1 / (1 + t) ^ 2) *
        i2P2Dg g (ρ * (t ^ 2 / (1 + t))) := by
  have hm : Measurable (Function.uncurry fun ξ t : ℝ =>
      ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) *
        ENNReal.ofReal (g (1 + ρ * (ξ * (1 - ξ)) * t ^ 2 / (1 + t)) / (1 + t) ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp ((hg.comp (by fun_prop)).div (by fun_prop)))
  calc ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) *
        i2P2Mg g (ρ * (ξ * (1 - ξ)))
      = ∫⁻ ξ in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) *
          ENNReal.ofReal (g (1 + ρ * (ξ * (1 - ξ)) * t ^ 2 / (1 + t)) / (1 + t) ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_
        rw [i2P2Mg, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) *
          ENNReal.ofReal (g (1 + ρ * (ξ * (1 - ξ)) * t ^ 2 / (1 + t)) / (1 + t) ^ 2) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [i2P2Dg, ← lintegral_const_mul' _ _ (by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_
        have hk : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (by linarith [hξ.2])
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          show ρ * (ξ * (1 - ξ)) * t ^ 2 / (1 + t) = ρ * (t ^ 2 / (1 + t)) * (ξ * (1 - ξ)) by
            ring]
        congr 1
        field_simp

/-- **The substitutions**: for measurable `H ≥ 0`,
`∫_{ρ > 0} H(ρ) ∫₀¹ M_g(ρ k) / (ρ k) dξ
= ∫₀¹ ds 2 (1 + s²) / (s (1 - s²)) D_g((1 - s²)² / s²) ∫₀¹ dz 2 z H(r(s, z)²)`. -/
theorem i2P2L_sub (hg : Measurable g) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ρ in Ioi (0 : ℝ), H ρ * ∫⁻ ξ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ))) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
        (i2P2Dg g ((1 - s ^ 2) ^ 2 / s ^ 2) * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
          H (((1 - s ^ 2) * z / (s * (1 - z ^ 2))) ^ 2)) := by
  have hD := measurable_i2P2Dg hg
  have m1 : Measurable (Function.uncurry fun ρ t : ℝ => H ρ * (ENNReal.ofReal (1 / ρ) *
      ENNReal.ofReal (1 / (1 + t) ^ 2) * i2P2Dg g (ρ * (t ^ 2 / (1 + t))))) :=
    (hH.comp measurable_fst).mul (((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (by fun_prop))).mul (hD.comp (by fun_prop)))
  have m2 : Measurable (Function.uncurry fun t μ : ℝ => ENNReal.ofReal (1 / (1 + t) ^ 2) *
      (ENNReal.ofReal (1 / μ) * i2P2Dg g μ * H (μ * (1 + t) / t ^ 2))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (((ENNReal.measurable_ofReal.comp
      (by fun_prop)).mul (hD.comp measurable_snd)).mul (hH.comp (by fun_prop)))
  calc ∫⁻ ρ in Ioi (0 : ℝ), H ρ * ∫⁻ ξ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (ρ * (ξ * (1 - ξ)))) * i2P2Mg g (ρ * (ξ * (1 - ξ)))
      = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), H ρ * (ENNReal.ofReal (1 / ρ) *
          ENNReal.ofReal (1 / (1 + t) ^ 2) * i2P2Dg g (ρ * (t ^ 2 / (1 + t)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
        rw [i2P2L_xi hg hρ, ← lintegral_const_mul _ (show Measurable fun t : ℝ =>
          ENNReal.ofReal (1 / ρ) * ENNReal.ofReal (1 / (1 + t) ^ 2) *
            i2P2Dg g (ρ * (t ^ 2 / (1 + t))) from ((ENNReal.measurable_ofReal.comp
              (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))).mul
                (hD.comp (by fun_prop)))]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ρ in Ioi (0 : ℝ), H ρ * (ENNReal.ofReal (1 / ρ) *
          ENNReal.ofReal (1 / (1 + t) ^ 2) * i2P2Dg g (ρ * (t ^ 2 / (1 + t)))) :=
        lintegral_lintegral_swap m1.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t) ^ 2) *
          (ENNReal.ofReal (1 / μ) * i2P2Dg g μ * H (μ * (1 + t) / t ^ 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hc : 0 < t ^ 2 / (1 + t) := by positivity
        rw [i2P1FSub_scale hc]
        refine setLIntegral_congr_fun measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_
        rw [show μ / (t ^ 2 / (1 + t)) * (t ^ 2 / (1 + t)) = μ by field_simp,
          show μ / (t ^ 2 / (1 + t)) = μ * (1 + t) / t ^ 2 by field_simp]
        have e : ENNReal.ofReal (1 / (t ^ 2 / (1 + t))) *
            ENNReal.ofReal (1 / (μ * (1 + t) / t ^ 2)) *
            ENNReal.ofReal (1 / (1 + t) ^ 2) = ENNReal.ofReal (1 / (1 + t) ^ 2) *
              ENNReal.ofReal (1 / μ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        calc ENNReal.ofReal (1 / (t ^ 2 / (1 + t))) * (H (μ * (1 + t) / t ^ 2) *
              (ENNReal.ofReal (1 / (μ * (1 + t) / t ^ 2)) * ENNReal.ofReal (1 / (1 + t) ^ 2) *
                i2P2Dg g μ))
            = (ENNReal.ofReal (1 / (t ^ 2 / (1 + t))) *
                ENNReal.ofReal (1 / (μ * (1 + t) / t ^ 2)) * ENNReal.ofReal (1 / (1 + t) ^ 2)) *
                (i2P2Dg g μ * H (μ * (1 + t) / t ^ 2)) := by ring
          _ = _ := by rw [e]; ring
    _ = ∫⁻ μ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t) ^ 2) *
          (ENNReal.ofReal (1 / μ) * i2P2Dg g μ * H (μ * (1 + t) / t ^ 2)) :=
        lintegral_lintegral_swap m2.aemeasurable
    _ = ∫⁻ μ in Ioi (0 : ℝ), ENNReal.ofReal (1 / μ) * (i2P2Dg g μ *
          ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) * H (μ * z ^ 2 / (1 - z ^ 2) ^ 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_
        have e : ∀ t, ENNReal.ofReal (1 / (1 + t) ^ 2) *
            (ENNReal.ofReal (1 / μ) * i2P2Dg g μ * H (μ * (1 + t) / t ^ 2)) =
            ENNReal.ofReal (1 / μ) * i2P2Dg g μ *
              (ENNReal.ofReal (1 / (1 + t) ^ 2) * H (μ * (1 + t) / t ^ 2)) := fun t => by ring
        simp_rw [e]
        rw [lintegral_const_mul _ (show Measurable fun t : ℝ =>
          ENNReal.ofReal (1 / (1 + t) ^ 2) * H (μ * (1 + t) / t ^ 2) from
            (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hH.comp (by fun_prop))),
          i2P1FSub_t, mul_assoc]
        congr 2
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        have h0 : z ≠ 0 := hz.1.ne'
        have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
        congr 2
        field_simp
        ring
    _ = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
          (i2P2Dg g ((1 - s ^ 2) ^ 2 / s ^ 2) * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
            H ((1 - s ^ 2) ^ 2 / s ^ 2 * z ^ 2 / (1 - z ^ 2) ^ 2)) := i2P1FSub_s _
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have h0 : 0 < s := hs.1
        congr 2
        refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        have hz1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
        congr 2
        field_simp

/-- **`V_g + R_g(h) = R_g(g_r)`**: the lower integral `V_g` of `(1 - w) g(ℱ / 𝒰) / 𝒰²` over the
domain of `I₂`, with
`R_g(f) = ∫₀¹ ds 2 (1 + s²) / (s (1 - s²)) D_g((1 - s²)² / s²) ∫₀¹ dz 2 z f(r(s, z)²)`. -/
theorem i2P2L_main (hg : Measurable g) :
    (∫⁻ z in i2Dom, ENNReal.ofReal ((1 - z.2.1) *
        g (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
          i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) /
          i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2)) +
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
        (i2P2Dg g ((1 - s ^ 2) ^ 2 / s ^ 2) * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
          ENNReal.ofReal (i2P1Fhr (((1 - s ^ 2) * z / (s * (1 - z ^ 2))) ^ 2))) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
        (i2P2Dg g ((1 - s ^ 2) ^ 2 / s ^ 2) * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
          ENNReal.ofReal (i2P1Fgr (((1 - s ^ 2) * z / (s * (1 - z ^ 2))) ^ 2))) := by
  have hh := i2P2L_sub hg (H := fun ρ => ENNReal.ofReal (i2P1Fhr ρ))
    (ENNReal.measurable_ofReal.comp measurable_i2P1Fhr)
  have hgg := i2P2L_sub hg (H := fun ρ => ENNReal.ofReal (i2P1Fgr ρ))
    (ENNReal.measurable_ofReal.comp measurable_i2P1Fgr)
  have hW3 : Measurable fun q : ℝ => ENNReal.ofReal (1 / q) * i2P2Mg g q *
      ∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (i2P1Fhr (q / (ξ * (1 - ξ))) / (ξ * (1 - ξ))) := by
    have : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (i2P1Fhr (p.1 / (p.2 * (1 - p.2))) / (p.2 * (1 - p.2))) :=
      ENNReal.measurable_ofReal.comp ((measurable_i2P1Fhr.comp (by fun_prop)).div (by fun_prop))
    exact ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (measurable_i2P2Mg hg)).mul
      this.lintegral_prod_right'
  rw [← hh, ← hgg, ← i2P2L_rho hg measurable_i2P1Fhr, ← i2P2L_rho hg measurable_i2P1Fgr,
    i2P2L_V hg, ← lintegral_add_right _ hW3]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) => ?_
  rw [← mul_add, i2P1FWS_main hq]

end QED.ThreeLoopD
