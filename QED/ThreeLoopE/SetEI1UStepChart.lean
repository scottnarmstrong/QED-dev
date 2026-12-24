/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVFinitePart
public import QED.ThreeLoopE.SetEI1J3Def
public import QED.ThreeLoopE.SetEI1UStepPrim
import Mathlib.Tactic.FieldSimp
import QED.Polylog.PVClass

/-!
# The principal value of group zero in the chart

In the chart `y = (u t, p (1 + t), 1, t, q (1 + t))` the density of group `0` of `J₃` with respect
to `dlog u dlog p dlog q dlog t` has a pole at `u = p / q` and a removable singularity at
`u = q (p t + p + 1) / t`. The principal value in `dlog u`, as a finite part, is a combination of
the five numbers `M 0`, `valLa`, `valL`, `valY`, `valMc + valN` of `I1UData`.
-/

@[expose] public section

open Set Filter Real Topology
open QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The chart. -/
noncomputable def i1UChart (p q t u : ℝ) : Fin 8 → ℝ :=
  ![u * t, p * (1 + t), 1, t, q * (1 + t), 0, 0, 0]

/-- Group `0` as a density with respect to `dlog u dlog p dlog q dlog t`. -/
noncomputable def i1UDensity (p q t u : ℝ) : ℝ :=
  i1J3GroupZero (i1UChart p q t u) * (t * (1 + t) ^ 2 * (u * t) * p * q)

/-- The denominator `p q t + p q + p t + q`. -/
def i1UDen (p q t : ℝ) : ℝ := p * q * t + p * q + p * t + q

/-- The constants of the `u` integration in the chart. -/
@[simps]
noncomputable def i1UData {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) : I1UData where
  c₂ := p * (1 + t) / t
  c₃ := (p * t + p + 1) / t
  c₄ := (p * q * t ^ 2 + 2 * p * q * t + p * t ^ 2 + p * q + 2 * p * t + q * t + p + q + t) /
    (t * (1 + t) * (1 + q))
  c₅ := (p * t + p + 1) / (1 + t)
  a := p / q
  x := q / (t * (1 + q))
  k := (p * q * t + p * q + p * t + p + q) / ((p * t + p + 1) * (1 + q))
  b := q * (p * t + p + 1) / t
  l := log (p * q * t ^ 2 + 2 * p * q * t + p * t ^ 2 + p * q + 2 * p * t + q * t + p + q + t)
  c₂_pos := by positivity
  c₃_pos := by positivity
  c₄_pos := by positivity
  c₅_pos := by positivity
  a_pos := by positivity
  x_pos := by positivity
  k_pos := by positivity
  b_pos := by positivity
  k_lt := by rw [div_lt_one (by positivity)]; nlinarith
  c₂_lt := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < t * (q * t + q + t) := by positivity
    nlinarith
  rel_x := by field_simp; ring
  rel_k := by field_simp; ring
  rel_b := by field_simp; ring

variable {p q t : ℝ}

/-- The part of the density with the pole at `p / q`, divided by `u`. -/
noncomputable def i1UF₁ (d : I1UData) (p q t u : ℝ) : ℝ :=
  p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * ((u + p)⁻¹ * d.M u) +
    p * q / (2 * (t + 1) * i1UDen p q t) * (((u + p) ^ 2)⁻¹ * d.M u - (u + p)⁻¹ * d.dM u) -
      q * t / (2 * (t + 1) * i1UDen p q t) * ((u - d.a)⁻¹ * d.L u - (u + d.c₂)⁻¹ * d.L u) -
        p * q / (2 * i1UDen p q t) * ((u + d.c₅)⁻¹ * d.Y u) -
          p * (q * t + q + t) / (2 * i1UDen p q t) * ((u - d.a)⁻¹ * d.L u)

/-- The part with the removable singularity. -/
noncomputable def i1UF₂ (d : I1UData) (p q t u : ℝ) : ℝ :=
  p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * ((u - d.b)⁻¹ * d.N u)

theorem i1U_L (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    log (i1LastAffine (i1UChart p q t u) 0).1 = (i1UData hp hq ht).L u := by
  have h4 := (i1UData hp hq ht).c₄_pos
  rw [(i1UData hp hq ht).L_eq hu, ← log_div (by linarith) h4.ne']
  simp only [i1UData_l, i1UData_c₄]
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  simp only [i1LastAffine, i1UChart, Matrix.cons_val]
  field_simp
  ring

theorem i1U_ratio0 (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    i1J3Ratio (i1UChart p q t u) 0 = (1 + t) * (1 + q) * (u + (i1UData hp hq ht).c₄) /
      (u + (i1UData hp hq ht).c₃) := by
  simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val, i1UData_c₄, i1UData_c₃]
  field_simp
  ring

theorem i1U_ratio8 (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    i1J3Ratio (i1UChart p q t u) 8 = (1 + t) * (1 + q) * ((i1UData hp hq ht).x *
      ((i1UData hp hq ht).a - u)) / (u + (i1UData hp hq ht).c₃) := by
  simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val, i1UData_c₃, i1UData_x, i1UData_a]
  field_simp
  ring

theorem i1U_ratio10 (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (u : ℝ) :
    i1J3Ratio (i1UChart p q t u) 10 = (1 + t) * (1 + q) * (i1UData hp hq ht).k := by
  simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val, i1UData_k]
  field_simp
  ring

theorem i1U_ratio11 (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    i1J3Ratio (i1UChart p q t u) 11 = (1 + t) * (1 + q) * (u + (i1UData hp hq ht).c₂) /
      (u + (i1UData hp hq ht).c₃) := by
  simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val, i1UData_c₂, i1UData_c₃]
  field_simp
  ring

/-- **The density in terms of `L`, `Y`, `M`, `N`.** -/
theorem i1UDensity_eq (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) {u : ℝ} (hu : 0 < u)
    (ha : u ≠ (i1UData hp hq ht).a) (hb : u ≠ (i1UData hp hq ht).b) :
    i1UDensity p q t u =
      u * (i1UF₁ (i1UData hp hq ht) p q t u + i1UF₂ (i1UData hp hq ht) p q t u) := by
  set d := i1UData hp hq ht with hd
  have h2 : 0 < u + d.c₂ := by linarith [d.c₂_pos]
  have h3 : 0 < u + d.c₃ := by linarith [d.c₃_pos]
  have h4 : 0 < u + d.c₄ := by linarith [d.c₄_pos]
  have h5 : 0 < u + d.c₅ := by linarith [d.c₅_pos]
  have hx := d.x_pos
  have hk := d.k_pos
  have ha' : d.a - u ≠ 0 := sub_ne_zero.2 ha.symm
  have hc : (0 : ℝ) < (1 + t) * (1 + q) := by positivity
  -- the ratios
  have e1 : i1J3Ratio (i1UChart p q t u) 8 / i1J3Ratio (i1UChart p q t u) 0 =
      d.x * (d.a - u) / (u + d.c₄) := by
    rw [i1U_ratio8 hp hq ht hu, i1U_ratio0 hp hq ht hu, ← hd]; field_simp
  have e2 : i1J3Ratio (i1UChart p q t u) 11 / i1J3Ratio (i1UChart p q t u) 0 =
      (u + d.c₂) / (u + d.c₄) := by
    rw [i1U_ratio11 hp hq ht hu, i1U_ratio0 hp hq ht hu, ← hd]; field_simp
  have e3 : i1J3Ratio (i1UChart p q t u) 10 / i1J3Ratio (i1UChart p q t u) 0 =
      d.k * (u + d.c₃) / (u + d.c₄) := by
    rw [i1U_ratio10 hp hq ht u, i1U_ratio0 hp hq ht hu, ← hd]; field_simp
  have e4 : log (i1J3Ratio (i1UChart p q t u) 8 / i1J3Ratio (i1UChart p q t u) 10) =
      log (d.x * (d.a - u) / (u + d.c₂)) + log ((u + d.c₂) / (d.k * (u + d.c₃))) := by
    rw [← log_mul (by positivity) (by positivity), i1U_ratio8 hp hq ht hu,
      i1U_ratio10 hp hq ht u, ← hd]
    congr 1
    field_simp
  have e5 : log (i1J3Ratio (i1UChart p q t u) 11 / i1J3Ratio (i1UChart p q t u) 8) =
      -log (d.x * (d.a - u) / (u + d.c₂)) := by
    rw [← log_inv, i1U_ratio8 hp hq ht hu, i1U_ratio11 hp hq ht hu, ← hd]
    congr 1
    field_simp
  have T1 : i1J3T (i1UChart p q t u) 10 8 0 = d.M u + d.N u := by
    rw [i1J3T, e4, e3, e1, i1U_L hp hq ht hu, ← hd, I1UData.M, I1UData.N, I1UData.D, I1UData.D,
      I1UData.D]
    ring
  have T2 : i1J3T (i1UChart p q t u) 8 11 0 = -d.M u := by
    rw [i1J3T, e5, e2, e1, i1U_L hp hq ht hu, ← hd, I1UData.M, I1UData.D, I1UData.D]
    ring
  have N1 : i1J3N (i1UChart p q t u) 8 0 =
      d.L u / i1J3Ratio (i1UChart p q t u) 8 +
        d.Y u / (i1J3Ratio (i1UChart p q t u) 8 - i1J3Ratio (i1UChart p q t u) 0) := by
    rw [i1J3N, e1, i1U_L hp hq ht hu, ← hd, d.Y_eq hu ha]
  have hα : i1J3Alpha (i1UChart p q t u) = t * (1 + t) * (u + p) := by
    simp only [i1J3Alpha, i1UChart, Matrix.cons_val]; ring
  have hβ : i1J3Beta (i1UChart p q t u) = (1 + t) * i1UDen p q t := by
    simp only [i1J3Beta, i1UChart, i1UDen, Matrix.cons_val]; ring
  have hD0 : i1J3D (i1UChart p q t u) 0 = (t + q * (1 + t)) * (t * (1 + t) * (u + p) + t) /
      (2 * t ^ 2 * (u * t + p * (1 + t) + 1) * (t * (1 + t) * (u + p)) *
        ((1 + t) * i1UDen p q t)) := by
    rw [← hα, ← hβ]
    simp [i1J3D, i1UChart]
  have r8 : i1J3Ratio (i1UChart p q t u) 8 = (1 + t) * (p - q * u) / (u * t + p * t + p + 1) := by
    simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val]
    field_simp
    ring
  have r80 : i1J3Ratio (i1UChart p q t u) 8 - i1J3Ratio (i1UChart p q t u) 0 =
      -((q * t + q + t) * (u * t + u + p * t + p + 1) / (u * t + p * t + p + 1)) := by
    simp only [i1J3Ratio, i1LastAffine, i1UChart, Matrix.cons_val]
    field_simp
    ring
  have hab : t * (1 + t) * (u + p) - (1 + t) * i1UDen p q t =
      (1 + t) * (t * u - q * (p * t + p + 1)) := by rw [i1UDen]; ring
  have hDen : 0 < i1UDen p q t := by unfold i1UDen; positivity
  have hua : p - q * u ≠ 0 := by
    intro h
    refine ha ?_
    rw [hd, i1UData_a, eq_div_iff hq.ne']; linarith
  have hub : t * u - q * (p * t + p + 1) ≠ 0 := by
    intro h
    refine hb ?_
    rw [hd, i1UData_b, eq_div_iff ht.ne']; linarith
  have ia : (u - d.a)⁻¹ = -q / (p - q * u) := by
    have : u - d.a = -(p - q * u) / q := by rw [hd, i1UData_a]; field_simp; ring
    rw [this, inv_div, div_neg, neg_div]
  have ib : (u - d.b)⁻¹ = t / (t * u - q * (p * t + p + 1)) := by
    have : u - d.b = (t * u - q * (p * t + p + 1)) / t := by rw [hd, i1UData_b]; field_simp
    rw [this, inv_div]
  have i2 : (u + d.c₂)⁻¹ = t / (u * t + p * t + p) := by
    have : u + d.c₂ = (u * t + p * t + p) / t := by rw [hd, i1UData_c₂]; field_simp; ring
    rw [this, inv_div]
  have i5 : (u + d.c₅)⁻¹ = (1 + t) / (u * t + u + p * t + p + 1) := by
    have : u + d.c₅ = (u * t + u + p * t + p + 1) / (1 + t) := by
      rw [hd, i1UData_c₅]; field_simp; ring
    rw [this, inv_div]
  rw [i1UDensity, i1J3GroupZero, T1, T2, N1, hα, hβ, hD0, r80, r8, hab, i1UF₁, i1UF₂, I1UData.dM,
    ia, ib, i2, i5]
  have y2 : i1UChart p q t u 2 = 1 := rfl
  rw [y2]
  generalize d.L u = L
  generalize d.M u = M
  generalize d.N u = N
  generalize d.Y u = Y
  have n1 : u * t + p * t + p + 1 ≠ 0 := by positivity
  have n2 : u * t + u + p * t + p + 1 ≠ 0 := by positivity
  have n3 : u * t + p * t + p ≠ 0 := by positivity
  have n4 : u + p ≠ 0 := by positivity
  have n5 : q * t + q + t ≠ 0 := by positivity
  have n6 : u * t + p * (1 + t) + 1 ≠ 0 := by positivity
  have n7 : t + 1 ≠ 0 := by positivity
  have n8 : 1 + t ≠ 0 := by positivity
  have hDen' : i1UDen p q t ≠ 0 := hDen.ne'
  -- compare the coefficients of `M`, `N`, `L`, `Y`
  have cM : 1 / (2 * ((1 + t) * (t * u - q * (p * t + p + 1)))) *
      (1 / ((1 + t) * i1UDen p q t) ^ 2 - 1 / (t * (1 + t) * (u + p)) ^ 2) *
        (t * (1 + t) ^ 2 * (u * t) * p * q) =
      u * (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) * (u + p)⁻¹ +
        p * q / (2 * (t + 1) * i1UDen p q t) * ((u + p) ^ 2)⁻¹) := by
    have e : t * u - q * (p * t + p + 1) = t * (u + p) - i1UDen p q t := by rw [i1UDen]; ring
    rw [e] at hub ⊢
    field_simp
    ring
  have cL : (t + q * (1 + t)) * (t * (1 + t) * (u + p) + t) /
      (2 * t ^ 2 * (u * t + p * (1 + t) + 1) * (t * (1 + t) * (u + p)) *
        ((1 + t) * i1UDen p q t)) / ((1 + t) * (p - q * u) / (u * t + p * t + p + 1)) *
          (t * (1 + t) ^ 2 * (u * t) * p * q) =
      u * (-(p * q / (2 * (t + 1) * i1UDen p q t)) * (u + p)⁻¹ *
          (-q / (p - q * u) - t / (u * t + p * t + p)) -
        q * t / (2 * (t + 1) * i1UDen p q t) *
          (-q / (p - q * u) - t / (u * t + p * t + p)) -
        p * (q * t + q + t) / (2 * i1UDen p q t) * (-q / (p - q * u))) := by
    rw [show u * t + p * (1 + t) + 1 = u * t + p * t + p + 1 by ring]
    field_simp
    ring
  have cY : (t + q * (1 + t)) * (t * (1 + t) * (u + p) + t) /
      (2 * t ^ 2 * (u * t + p * (1 + t) + 1) * (t * (1 + t) * (u + p)) *
        ((1 + t) * i1UDen p q t)) /
          -((q * t + q + t) * (u * t + u + p * t + p + 1) / (u * t + p * t + p + 1)) *
          (t * (1 + t) ^ 2 * (u * t) * p * q) =
      u * (-(p * q / (2 * (t + 1) * i1UDen p q t)) * (u + p)⁻¹ *
          ((1 + t) / (u * t + u + p * t + p + 1)) -
        p * q / (2 * i1UDen p q t) * ((1 + t) / (u * t + u + p * t + p + 1))) := by
    rw [show u * t + p * (1 + t) + 1 = u * t + p * t + p + 1 by ring]
    field_simp
    ring
  have cN : 1 / (2 * ((1 + t) * (t * u - q * (p * t + p + 1)))) *
      (1 / ((1 + t) * i1UDen p q t) ^ 2) * (t * (1 + t) ^ 2 * (u * t) * p * q) =
      u * (p * q * t / (2 * (t + 1) * i1UDen p q t ^ 2) *
        (t / (t * u - q * (p * t + p + 1)))) := by
    field_simp
    ring
  linear_combination M * cM + N * cN + L * cL + Y * cY

end QED.ThreeLoopE
