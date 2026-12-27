/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two integrals of rational functions of the line parameters

The two-loop self-energy at zero momentum, without its exponential, is an integral of a rational
function of the electron parameters. `a` and `b` are the photon parameters.

* `rainbow_integral`: the integral of `rainbowRat` (two electron parameters);
* `crossed_integral`: the integral of `crossedRat` (three electron parameters).

Both are elementary functions with the logarithm of `1 + b / a`. The absolute convergence is a
hypothesis here; it is proved in ElectronMassSharp.lean.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.DimReg.DilVal (orth measurableSet_orth mem_orth)

namespace QED.FourLoop.QuenchedLoop.Electron

/-! ### The functions -/

/-- The rational function of the graph with nested photons. -/
noncomputable def rainbowRat (a b x y : ℝ) : ℝ :=
  16 * (x * (3 * a * b ^ 2 + 11 * a * b * y + 8 * a * y ^ 2 + 8 * b * y ^ 2) +
    x ^ 2 * (8 * b * y + 8 * y ^ 2)) / ((b + y) * x + (a * b + (a + b) * y)) ^ 4

/-- The rational function of the graph with crossed photons, with `u`, `v` the sums of the
photon and the electron parameter on the two outer lines and `y` the parameter of the middle
line. -/
noncomputable def crossedRat (a b u v y : ℝ) : ℝ :=
  -16 * (u * v * (a + b - 2 * u - 2 * v) +
      (a * u - 5 * a * v - 5 * b * u + b * v - 2 * u ^ 2 + 4 * u * v - 2 * v ^ 2) * y +
        2 * (u + v) * y ^ 2) / ((u + v) * y + u * v) ^ 4

/-! ### One parameter -/

section Quartic
variable {S P : ℝ}

private theorem hasDerivAt_ratio (hS : 0 < S) (hP : 0 < P) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun y => y / (S * y + P)) (P / (S * y + P) ^ 2) y := by
  have h : S * y + P ≠ 0 := by positivity
  refine ((hasDerivAt_id' y).div (((hasDerivAt_id' y).const_mul S).add_const P) h).congr_deriv ?_
  field_simp
  ring

private theorem tendsto_ratio (hS : 0 < S) (hP : 0 < P) :
    Tendsto (fun y => y / (S * y + P)) atTop (𝓝 (1 / S)) := by
  have h1 : Tendsto (fun y : ℝ => S + P * y⁻¹) atTop (𝓝 S) := by
    simpa using (tendsto_inv_atTop_zero.const_mul P).const_add S
  refine (tendsto_const_nhds.div h1 hS.ne' : Tendsto (fun y => 1 / (S + P * y⁻¹)) _ _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  change 1 / (S + P * y⁻¹) = _
  field_simp

private theorem quartic (hS : 0 < S) (hP : 0 < P) {F f : ℝ → ℝ} {m : ℝ}
    (hd : ∀ w, HasDerivAt F (f w) w) (h0 : F 0 = 0) (hm : F (1 / S) = m) {g : ℝ → ℝ}
    (hg : ∀ y, 0 ≤ y → f (y / (S * y + P)) * (P / (S * y + P) ^ 2) = g y)
    (hn : ∀ y, 0 < y → 0 ≤ g y) :
    IntegrableOn g (Ioi 0) ∧ ∫ y in Ioi 0, g y = m := by
  have h1 : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => F (y / (S * y + P))) (g y) y :=
    fun y hy => ((hd _).comp y (hasDerivAt_ratio hS hP hy)).congr_deriv (hg y hy)
  have h2 : Tendsto (fun y => F (y / (S * y + P))) atTop (𝓝 m) :=
    hm ▸ (hd _).continuousAt.tendsto.comp (tendsto_ratio hS hP)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h1 hn h2, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h1 hn h2]
  simp [h0]

/-- The integral of a polynomial of degree two over the fourth power of a linear function. -/
theorem quartic_integral (hS : 0 < S) (hP : 0 < P) (n₀ n₁ n₂ : ℝ) :
    IntegrableOn (fun y => (n₀ + n₁ * y + n₂ * y ^ 2) / (S * y + P) ^ 4) (Ioi 0) ∧
      ∫ y in Ioi 0, (n₀ + n₁ * y + n₂ * y ^ 2) / (S * y + P) ^ 4 =
        n₀ / (3 * S * P ^ 3) + n₁ / (6 * S ^ 2 * P ^ 2) + n₂ / (3 * S ^ 3 * P) := by
  have i0 := quartic (F := fun w => (w - S * w ^ 2 + S ^ 2 * w ^ 3 / 3) / P ^ 3)
    (f := fun w => (1 - S * w) ^ 2 / P ^ 3) (m := 1 / (3 * S * P ^ 3))
    (g := fun y => 1 / (S * y + P) ^ 4) hS hP
    (fun w => by
      refine ((((hasDerivAt_id' w).sub ((hasDerivAt_pow 2 w).const_mul S)).add
        (((hasDerivAt_pow 3 w).const_mul (S ^ 2)).div_const 3)).div_const (P ^ 3)).congr_deriv ?_
      norm_num; ring)
    (by simp) (by field_simp; ring)
    (fun y hy => by
      have h : S * y + P ≠ 0 := by positivity
      field_simp; ring)
    (fun y hy => by positivity)
  have i1 := quartic (F := fun w => (w ^ 2 / 2 - S * w ^ 3 / 3) / P ^ 2)
    (f := fun w => (w - S * w ^ 2) / P ^ 2) (m := 1 / (6 * S ^ 2 * P ^ 2))
    (g := fun y => y / (S * y + P) ^ 4) hS hP
    (fun w => by
      refine ((((hasDerivAt_pow 2 w).div_const 2).sub
        (((hasDerivAt_pow 3 w).const_mul S).div_const 3)).div_const (P ^ 2)).congr_deriv ?_
      norm_num; ring)
    (by simp) (by field_simp; ring)
    (fun y hy => by
      have h : S * y + P ≠ 0 := by positivity
      field_simp; ring)
    (fun y hy => by positivity)
  have i2 := quartic (F := fun w => w ^ 3 / 3 / P)
    (f := fun w => w ^ 2 / P) (m := 1 / (3 * S ^ 3 * P))
    (g := fun y => y ^ 2 / (S * y + P) ^ 4) hS hP
    (fun w => by
      refine (((hasDerivAt_pow 3 w).div_const 3).div_const P).congr_deriv ?_
      norm_num)
    (by simp) (by field_simp)
    (fun y hy => by
      have h : S * y + P ≠ 0 := by positivity
      field_simp)
    (fun y hy => by positivity)
  have e : (fun y => (n₀ + n₁ * y + n₂ * y ^ 2) / (S * y + P) ^ 4) = fun y =>
      n₀ * (1 / (S * y + P) ^ 4) + n₁ * (y / (S * y + P) ^ 4) +
        n₂ * (y ^ 2 / (S * y + P) ^ 4) := by
    funext y; ring
  have j0 := i0.1.const_mul n₀
  have j1 := i1.1.const_mul n₁
  have j2 := i2.1.const_mul n₂
  have j3 : IntegrableOn (fun y => n₀ * (1 / (S * y + P) ^ 4) + n₁ * (y / (S * y + P) ^ 4))
      (Ioi 0) := j0.add j1
  rw [e]
  refine ⟨j3.add j2, ?_⟩
  rw [integral_add j3 j2, integral_add j0 j1, integral_const_mul, integral_const_mul,
    integral_const_mul, i0.2, i1.2, i2.2]
  ring

end Quartic

/-! ### Primitives with a logarithm -/

private theorem tendsto_inv_pow {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun u : ℝ => (u ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop hk).inv_tendsto_atTop

private theorem tendsto_log_ratio (b : ℝ) :
    Tendsto (fun u : ℝ => Real.log (u + b) - Real.log u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 1 + b * u⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul b).const_add 1
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-b)] with u hu hb
  rw [Function.comp_apply, ← Real.log_div (by linarith) hu.ne']
  congr 1
  field_simp

private theorem tendsto_log_div (b : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun u : ℝ => Real.log (u + b) * (u ^ k)⁻¹) atTop (𝓝 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h1 : Tendsto (fun u : ℝ => Real.log u * u⁻¹) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun u : ℝ => Real.log (u + b) * u⁻¹) atTop (𝓝 0) := by
    simpa [sub_mul] using ((tendsto_log_ratio b).mul tendsto_inv_atTop_zero).add h1
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using h2
  · simpa [pow_succ, mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      h2.mul (tendsto_inv_pow hj)

private theorem hasDerivAt_inv_pow (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => (u ^ k)⁻¹) (-(k * u ^ (k - 1)) / (u ^ k) ^ 2) u :=
  (hasDerivAt_pow k u).inv (by positivity)

private theorem hasDerivAt_log_add {b u : ℝ} (h : 0 < u + b) :
    HasDerivAt (fun u : ℝ => Real.log (u + b)) (1 / (u + b)) u :=
  ((hasDerivAt_id' u).add_const b).log h.ne'

/-- The integral over a half-line of an integrable function with an explicit primitive. -/
private theorem integral_shift {a l : ℝ} (ha : 0 < a) {F f : ℝ → ℝ}
    (hd : ∀ u, 0 < u → HasDerivAt F (f u) u) (hl : Tendsto F atTop (𝓝 l))
    (hi : IntegrableOn (fun x => f (a + x)) (Ioi 0)) :
    ∫ x in Ioi 0, f (a + x) = l - F a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := fun x => F (a + x))
    (fun x (hx : 0 ≤ x) => (hd (a + x) (by linarith)).comp_const_add a x) hi
    (hl.comp (tendsto_atTop_add_const_left _ a tendsto_id))
  simpa using h

/-! ### The nested photons -/

/-- The integral of `rainbowRat` over the parameter of the outer line. -/
noncomputable def rainbowOne (a b y : ℝ) : ℝ :=
  8 * (a * b ^ 2 + 9 * a * b * y + 8 * (a + b) * y ^ 2) /
    ((b + y) ^ 2 * (a * b + (a + b) * y) ^ 2)

theorem rainbowRat_integral {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    ∫ x in Ioi 0, rainbowRat a b x y = rainbowOne a b y := by
  have h := (quartic_integral (S := b + y) (P := a * b + (a + b) * y) (by positivity)
    (by positivity) 0 (16 * (3 * a * b ^ 2 + 11 * a * b * y + 8 * a * y ^ 2 + 8 * b * y ^ 2))
      (16 * (8 * b * y + 8 * y ^ 2))).2
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h.trans ?_)
  · simp only [rainbowRat]; ring
  · have h1 : a * b + (a + b) * y ≠ 0 := by positivity
    unfold rainbowOne
    field_simp
    ring

/-- The value of the integral of `rainbowRat`. -/
noncomputable def rainbowValue (a b : ℝ) : ℝ :=
  72 / b ^ 2 - 72 * a / b ^ 3 * (Real.log (a + b) - Real.log a)

theorem rainbowOne_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn (rainbowOne a b) (Ioi 0)) :
    ∫ y in Ioi 0, rainbowOne a b y = rainbowValue a b := by
  have hs : 0 < a + b := add_pos ha hb
  have hc : 0 < a * b / (a + b) := by positivity
  set c := a * b / (a + b) with hcdef
  have ec : c * (a + b) = a * b := by rw [hcdef]; field_simp
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => -(8 * a / (b * (a + b))) * (y + c)⁻¹ -
      64 / b * (y + b)⁻¹ + 72 * a / b ^ 3 * (Real.log (y + b) - Real.log (y + c)))
        (rainbowOne a b y) y := by
    intro y (hy : 0 ≤ y)
    have h1 : 0 < y + c := by positivity
    have h2 : 0 < y + b := by positivity
    refine ((((((hasDerivAt_id' y).add_const c).inv h1.ne').const_mul _).sub
      ((((hasDerivAt_id' y).add_const b).inv h2.ne').const_mul _)).add
        (((hasDerivAt_log_add h2).sub (hasDerivAt_log_add h1)).const_mul _)).congr_deriv ?_
    have e : a * b + (a + b) * y = (a + b) * (y + c) := by rw [← ec]; ring
    have h3 : a * b + (a + b) * y ≠ 0 := by positivity
    have e2 : y + c = (a * b + (a + b) * y) / (a + b) := by rw [e]; field_simp
    rw [e2, rainbowOne]
    field_simp
    ring
  have hl : Tendsto (fun y => -(8 * a / (b * (a + b))) * (y + c)⁻¹ -
      64 / b * (y + b)⁻¹ + 72 * a / b ^ 3 * (Real.log (y + b) - Real.log (y + c))) atTop
        (𝓝 0) := by
    have t (e : ℝ) : Tendsto (fun y : ℝ => (y + e)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ e tendsto_id)
    have h := (((t c).const_mul (-(8 * a / (b * (a + b))))).sub ((t b).const_mul (64 / b))).add
      (((tendsto_log_ratio b).sub (tendsto_log_ratio c)).const_mul (72 * a / b ^ 3))
    simpa using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]
  have e : Real.log c = Real.log a + Real.log b - Real.log (a + b) := by
    rw [hcdef, Real.log_div (by positivity) hs.ne', Real.log_mul ha.ne' hb.ne']
  simp only [zero_add, e, rainbowValue]
  rw [hcdef]
  field_simp
  ring

/-! ### The crossed photons -/

/-- The integral of `crossedRat` over the parameter of the middle line. -/
noncomputable def crossedOne (a b u v : ℝ) : ℝ :=
  8 * ((b - a) * (u - v) + 2 * u ^ 2 + 2 * v ^ 2) / (u ^ 2 * v ^ 2 * (u + v) ^ 2)

theorem crossedRat_integral (a b : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ y in Ioi 0, crossedRat a b u v y = crossedOne a b u v := by
  have h := (quartic_integral (S := u + v) (P := u * v) (by positivity) (by positivity)
    (-16 * (u * v * (a + b - 2 * u - 2 * v)))
    (-16 * (a * u - 5 * a * v - 5 * b * u + b * v - 2 * u ^ 2 + 4 * u * v - 2 * v ^ 2))
    (-16 * (2 * (u + v)))).2
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h.trans ?_)
  · simp only [crossedRat]; ring
  · unfold crossedOne
    field_simp
    ring

/-- The integral of `crossedOne a b u` from `b` to infinity. -/
noncomputable def crossedTwo (a b u : ℝ) : ℝ :=
  16 * (b - a + 2 * u) / (u ^ 3 * (u + b)) + 8 * (b - a + 2 * u) / (u ^ 3 * b) -
    8 * (3 * (b - a) + 4 * u) / u ^ 4 * (Real.log (u + b) - Real.log b)

theorem crossedOne_integral {a b u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hi : IntegrableOn (fun z => crossedOne a b u (b + z)) (Ioi 0)) :
    ∫ z in Ioi 0, crossedOne a b u (b + z) = crossedTwo a b u := by
  have hd : ∀ v, 0 < v → HasDerivAt (fun v => -(16 * (b - a + 2 * u) / u ^ 3) * (v + u)⁻¹ -
      8 * (b - a + 2 * u) / u ^ 3 * v⁻¹ +
        8 * (3 * (b - a) + 4 * u) / u ^ 4 * (Real.log (v + u) - Real.log v))
          (crossedOne a b u v) v := by
    intro v hv
    have h1 : 0 < v + u := by positivity
    refine ((((((hasDerivAt_id' v).add_const u).inv h1.ne').const_mul _).sub
      (((hasDerivAt_id' v).inv hv.ne').const_mul _)).add
        (((hasDerivAt_log_add h1).sub ((hasDerivAt_id' v).log hv.ne')).const_mul _)).congr_deriv ?_
    have h2 : u + v ≠ 0 := by positivity
    rw [add_comm v u, crossedOne]
    field_simp
    ring
  have hl : Tendsto (fun v => -(16 * (b - a + 2 * u) / u ^ 3) * (v + u)⁻¹ -
      8 * (b - a + 2 * u) / u ^ 3 * v⁻¹ +
        8 * (3 * (b - a) + 4 * u) / u ^ 4 * (Real.log (v + u) - Real.log v)) atTop (𝓝 0) := by
    have t : Tendsto (fun y : ℝ => (y + u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ u tendsto_id)
    simpa using ((t.const_mul (-(16 * (b - a + 2 * u) / u ^ 3))).sub
      (tendsto_inv_atTop_zero.const_mul (8 * (b - a + 2 * u) / u ^ 3))).add
        ((tendsto_log_ratio u).const_mul (8 * (3 * (b - a) + 4 * u) / u ^ 4))
  rw [integral_shift hb hd hl hi, crossedTwo, add_comm b u]
  field_simp
  ring

/-- The value of the integral of `crossedRat`. -/
noncomputable def crossedValue (a b : ℝ) : ℝ :=
  -(8 * (b + a) / a ^ 3 * (Real.log (a + b) - Real.log b)) -
    8 * (-(b - a) / (2 * b * a ^ 2) - (b + a) / (b ^ 2 * a) +
      (b + a) / b ^ 3 * (Real.log (a + b) - Real.log a)) +
    4 * (b - a) / (b * a ^ 2) + 16 / (b * a)

theorem crossedTwo_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn (fun x => crossedTwo a b (a + x)) (Ioi 0)) :
    ∫ x in Ioi 0, crossedTwo a b (a + x) = crossedValue a b := by
  set F : ℝ → ℝ := fun u =>
    (8 * (b - a) * (u ^ 3)⁻¹ + 16 * (u ^ 2)⁻¹) * (Real.log (u + b) - Real.log b) -
      8 * (b - a) / b * (u ^ 2)⁻¹ - (8 * (b + a) / b ^ 2 + 16 / b) * (u ^ 1)⁻¹ +
        8 * (b + a) / b ^ 3 * (Real.log (u + b) - Real.log u) with hF
  have hd : ∀ u, 0 < u → HasDerivAt F (crossedTwo a b u) u := by
    intro u hu
    have h1 : 0 < u + b := by positivity
    refine ((((((hasDerivAt_inv_pow 3 hu).const_mul _).add
      ((hasDerivAt_inv_pow 2 hu).const_mul _)).mul ((hasDerivAt_log_add h1).sub_const _)).sub
        ((hasDerivAt_inv_pow 2 hu).const_mul _)).sub
          ((hasDerivAt_inv_pow 1 hu).const_mul _)).add
            (((hasDerivAt_log_add h1).sub ((hasDerivAt_id' u).log hu.ne')).const_mul _)
              |>.congr_deriv ?_
    rw [crossedTwo]
    generalize Real.log (u + b) - Real.log b = L
    norm_num
    field_simp
    ring
  have hl : Tendsto F atTop (𝓝 0) := by
    have p (k : ℕ) (hk : k ≠ 0) (c : ℝ) :
        Tendsto (fun u : ℝ => c * (u ^ k)⁻¹ * (Real.log (u + b) - Real.log b)) atTop (𝓝 0) := by
      have h := ((tendsto_log_div b hk).sub ((tendsto_inv_pow hk).mul_const (Real.log b))).const_mul
        c
      simp only [zero_mul, sub_zero, mul_zero] at h
      exact h.congr fun u => by ring
    have h := ((((p 3 (by decide) (8 * (b - a))).add (p 2 (by decide) 16)).sub
      ((tendsto_inv_pow two_ne_zero).const_mul (8 * (b - a) / b))).sub
        ((tendsto_inv_pow one_ne_zero).const_mul (8 * (b + a) / b ^ 2 + 16 / b))).add
          ((tendsto_log_ratio b).const_mul (8 * (b + a) / b ^ 3))
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h.congr fun u => by rw [hF]; ring
  rw [integral_shift ha hd hl hi, hF, crossedValue]
  beta_reduce
  generalize Real.log (a + b) - Real.log b = L
  generalize Real.log (a + b) - Real.log a = L'
  field_simp
  ring

/-! ### Iterated integrals -/

private theorem orth_two : orth (Fin 2) =
    MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi 0) := by
  ext x; simp [mem_orth, Fin.forall_fin_two]

private theorem orth_middle : orth (Fin 3) =
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1 ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
  ext a
  simp only [mem_orth, mem_preimage, mem_prod, mem_Ioi]
  exact Fin.forall_iff_succAbove 1

/-- An absolutely convergent integral over two parameters as an iterated integral. -/
private theorem iterate_two {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun x : Fin 2 → ℝ => g (x 0) (x 1)) (orth (Fin 2))) :
    (∀ᵐ x ∂volume.restrict (Ioi 0), IntegrableOn (g x) (Ioi 0)) ∧
      IntegrableOn (fun x => ∫ y in Ioi 0, g x y) (Ioi 0) ∧
      IntegrableOn (fun y => ∫ x in Ioi 0, g x y) (Ioi 0) ∧
      ∫ x in orth (Fin 2), g (x 0) (x 1) = ∫ x in Ioi 0, ∫ y in Ioi 0, g x y ∧
      ∫ x in orth (Fin 2), g (x 0) (x 1) = ∫ y in Ioi 0, ∫ x in Ioi 0, g x y := by
  have hm := volume_preserving_finTwoArrow ℝ
  have he := (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
  have h1 : Integrable (Function.uncurry g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [orth_two] at hg
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hm.integrableOn_comp_preimage he).1 hg
  have h2 : ∫ x in orth (Fin 2), g (x 0) (x 1) = ∫ p, Function.uncurry g p
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [orth_two, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hm.setIntegral_preimage_emb he (Function.uncurry g) _
  exact ⟨h1.prod_right_ae, h1.integral_prod_left, h1.integral_prod_right,
    h2.trans (integral_prod _ h1), h2.trans (integral_prod_symm _ h1)⟩

/-- An absolutely convergent integral over three parameters, with the middle one integrated
first. -/
private theorem iterate_middle {g : ℝ → ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun x : Fin 3 → ℝ => g (x 0) (x 2) (x 1)) (orth (Fin 3))) :
    IntegrableOn (fun x : Fin 2 → ℝ => ∫ y in Ioi 0, g (x 0) (x 1) y) (orth (Fin 2)) ∧
      ∫ x in orth (Fin 3), g (x 0) (x 2) (x 1) =
        ∫ x in orth (Fin 2), ∫ y in Ioi 0, g (x 0) (x 1) y := by
  have hm := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have he := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).measurableEmbedding
  set G : ℝ × (Fin 2 → ℝ) → ℝ := fun p => g (p.2 0) (p.2 1) p.1
  have h1 : Integrable G ((volume.restrict (Ioi 0)).prod (volume.restrict (orth (Fin 2)))) := by
    rw [orth_middle] at hg
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hm.integrableOn_comp_preimage he).1 hg
  have h2 : ∫ x in orth (Fin 3), g (x 0) (x 2) (x 1) =
      ∫ p, G p ∂((volume.restrict (Ioi 0)).prod (volume.restrict (orth (Fin 2)))) := by
    rw [orth_middle, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hm.setIntegral_preimage_emb he G _
  exact ⟨h1.integral_prod_right, h2.trans (integral_prod_symm _ h1)⟩

/-- **The integral of the rational function of the nested photons.** -/
theorem rainbow_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn (fun x : Fin 2 → ℝ => rainbowRat a b (x 0) (x 1)) (orth (Fin 2))) :
    ∫ x in orth (Fin 2), rainbowRat a b (x 0) (x 1) = rainbowValue a b := by
  obtain ⟨-, -, h1, -, h2⟩ := iterate_two hi
  have e : EqOn (fun y => ∫ x in Ioi 0, rainbowRat a b x y) (rainbowOne a b) (Ioi 0) :=
    fun y hy => rainbowRat_integral ha hb hy
  rw [h2, setIntegral_congr_fun measurableSet_Ioi e]
  exact rainbowOne_integral ha hb (h1.congr_fun e measurableSet_Ioi)

/-- **The integral of the rational function of the crossed photons.** -/
theorem crossed_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn (fun x : Fin 3 → ℝ => crossedRat a b (a + x 0) (b + x 2) (x 1))
      (orth (Fin 3))) :
    ∫ x in orth (Fin 3), crossedRat a b (a + x 0) (b + x 2) (x 1) = crossedValue a b := by
  obtain ⟨h1, h2⟩ := iterate_middle (g := fun x z y => crossedRat a b (a + x) (b + z) y) hi
  have e1 : EqOn (fun x : Fin 2 → ℝ => ∫ y in Ioi 0, crossedRat a b (a + x 0) (b + x 1) y)
      (fun x => crossedOne a b (a + x 0) (b + x 1)) (orth (Fin 2)) := fun x hx =>
    crossedRat_integral a b (add_pos ha (mem_orth.1 hx 0)) (add_pos hb (mem_orth.1 hx 1))
  rw [h2, setIntegral_congr_fun measurableSet_orth e1]
  obtain ⟨h3, h4, -, h5, -⟩ := iterate_two (g := fun x z => crossedOne a b (a + x) (b + z))
    (h1.congr_fun e1 measurableSet_orth)
  have e2 : (fun x => ∫ z in Ioi 0, crossedOne a b (a + x) (b + z)) =ᵐ[volume.restrict (Ioi 0)]
      fun x => crossedTwo a b (a + x) := by
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioi] with x h hx
    exact crossedOne_integral hb (add_pos ha hx) h
  rw [h5, integral_congr_ae e2]
  exact crossedTwo_integral ha hb (h4.congr e2)

end QED.FourLoop.QuenchedLoop.Electron

end
