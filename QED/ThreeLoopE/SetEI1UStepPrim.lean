/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVPrimCalc
public import QED.ThreeLoopE.SetEI1J3Dilog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# The two dilogarithm functions of group zero and their principal values

After removal of common factors the group `0` of `J₃` depends on `u` through

* `L = l + log (1 + u / c₄)`,
* `Y = log |x (a - u) / (u + c₄)|`, which has the vanishing letter `u - a`,
* `M = L log |x (a - u) / (u + c₂)| - D (x (a - u) / (u + c₄)) + D ((u + c₂) / (u + c₄))`,
* `N = L log ((u + c₂) / (k (u + c₃))) - D ((u + c₂) / (u + c₄)) + D (k (u + c₃) / (u + c₄))`,

with `D z = Re Li₂ (1 - z)`. Their derivatives are words of lower weight. This file proves this for
constants `c₂, …, c₅, a, x, k` related by `I1UData`, and computes the principal values that occur.
-/

@[expose] public section

open Set Filter Real
open QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer)
open scoped Topology

namespace QED.ThreeLoopE

/-- The constants of the `u` integration. `a` is the pole, `b` the zero of `N`. -/
structure I1UData where
  /-- letters -/
  (c₂ c₃ c₄ c₅ : ℝ)
  /-- pole and scale of `Y` -/
  (a x : ℝ)
  /-- scale of `N` and its zero -/
  (k b : ℝ)
  /-- value of `L` at `u = 0` -/
  l : ℝ
  c₂_pos : 0 < c₂
  c₃_pos : 0 < c₃
  c₄_pos : 0 < c₄
  c₅_pos : 0 < c₅
  a_pos : 0 < a
  x_pos : 0 < x
  k_pos : 0 < k
  b_pos : 0 < b
  k_lt : k < 1
  c₂_lt : c₂ < c₄
  rel_x : (1 + x) * c₅ = c₄ - x * a
  rel_k : (1 - k) * c₅ = c₄ - k * c₃
  rel_b : b + c₂ = k * (b + c₃)

namespace I1UData

variable (d : I1UData)

/-- `D z = Re Li₂ (1 - z)`. -/
noncomputable def D (z : ℝ) : ℝ := dilogI (1 - z)

theorem D_hasDerivAt {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    HasDerivAt D (log z / (1 - z)) z := by
  have h : (1 : ℝ) - z ≠ 1 := by simpa using h0
  refine ((i1J3_hasDerivAt_dilogI h).comp z ((hasDerivAt_id z).const_sub 1)).congr_deriv ?_
  have h2 : (1 : ℝ) - z ≠ 0 := sub_ne_zero.2 h1.symm
  simp [dilogKer, h2]

/-- The logarithm `L`. -/
noncomputable def L (u : ℝ) : ℝ := d.l + mword [d.c₄] u

/-- The logarithm `Y`, with the vanishing letter `u - a`. -/
noncomputable def Y (u : ℝ) : ℝ := log (d.x * d.a / d.c₄) + log (1 - u / d.a) - mword [d.c₄] u

/-- The function `M`. -/
noncomputable def M (u : ℝ) : ℝ :=
  d.L u * log (d.x * (d.a - u) / (u + d.c₂)) - D (d.x * (d.a - u) / (u + d.c₄)) +
    D ((u + d.c₂) / (u + d.c₄))

/-- The function `N`. -/
noncomputable def N (u : ℝ) : ℝ :=
  d.L u * log ((u + d.c₂) / (d.k * (u + d.c₃))) - D ((u + d.c₂) / (u + d.c₄)) +
    D (d.k * (u + d.c₃) / (u + d.c₄))

/-- The derivative of `M`. -/
noncomputable def dM (u : ℝ) : ℝ :=
  (u - d.a)⁻¹ * d.L u - (u + d.c₂)⁻¹ * d.L u + (u + d.c₅)⁻¹ * d.Y u

/-- The derivative of `N`. -/
noncomputable def dN (u : ℝ) : ℝ :=
  (u + d.c₂)⁻¹ * d.L u - (u + d.c₃)⁻¹ * d.L u -
    (u + d.c₅)⁻¹ * (log (d.k * d.c₃ / d.c₄) + mword [d.c₃] u - mword [d.c₄] u)

theorem L_hasDerivAt {u : ℝ} (hu : 0 < u) : HasDerivAt d.L (u + d.c₄)⁻¹ u := by
  have h := mword_hasDerivAt (a := d.c₄) (w := []) (by simpa using d.c₄_pos.le) hu
  refine (h.const_add d.l).congr_deriv ?_
  simp [mword]

theorem Y_eq {u : ℝ} (hu : 0 < u) (hne : u ≠ d.a) :
    d.Y u = log (d.x * (d.a - u) / (u + d.c₄)) := by
  have h1 := d.a_pos
  have h2 := d.x_pos
  have h3 := d.c₄_pos
  have h4 : d.a - u ≠ 0 := sub_ne_zero.2 hne.symm
  have h5 : u + d.c₄ ≠ 0 := by linarith
  rw [Y, mword_singleton h3 hu, show 1 - u / d.a = (d.a - u) / d.a by field_simp,
    log_div (by positivity) h3.ne', log_mul h2.ne' h1.ne', log_div h4 h1.ne',
    log_div (mul_ne_zero h2.ne' h4) h5, log_mul h2.ne' h4]
  ring

theorem M_hasDerivAt {u : ℝ} (hu : 0 < u) (hne : u ≠ d.a) : HasDerivAt d.M (d.dM u) u := by
  have h2 := d.c₂_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have hx := d.x_pos
  have ha : d.a - u ≠ 0 := sub_ne_zero.2 hne.symm
  have ha' : u - d.a ≠ 0 := sub_ne_zero.2 hne
  have n2 : u + d.c₂ ≠ 0 := by linarith
  have n4 : u + d.c₄ ≠ 0 := by linarith
  have n5 : u + d.c₅ ≠ 0 := by linarith
  have n1x : 1 + d.x ≠ 0 := by linarith
  have n24 : d.c₄ - d.c₂ ≠ 0 := by linarith [d.c₂_lt]
  have hs (c : ℝ) : HasDerivAt (fun u => u + c) 1 u := (hasDerivAt_id u).add_const c
  have ht : HasDerivAt (fun u => d.x * (d.a - u)) (-d.x) u :=
    (((hasDerivAt_id u).const_sub d.a).const_mul d.x).congr_deriv (by ring)
  have e1 : 1 - d.x * (d.a - u) / (u + d.c₄) = (1 + d.x) * (u + d.c₅) / (u + d.c₄) := by
    field_simp
    linear_combination -d.rel_x
  have e2 : 1 - (u + d.c₂) / (u + d.c₄) = (d.c₄ - d.c₂) / (u + d.c₄) := by field_simp; ring
  have g1 := ((ht.div (hs d.c₂) n2).log (div_ne_zero (mul_ne_zero hx.ne' ha) n2))
  have g2 := (D_hasDerivAt (z := d.x * (d.a - u) / (u + d.c₄))
    (div_ne_zero (mul_ne_zero hx.ne' ha) n4) (fun h => by
      rw [h, sub_self] at e1
      exact (div_ne_zero (mul_ne_zero n1x n5) n4) e1.symm)).comp u (ht.div (hs d.c₄) n4)
  have g3 := (D_hasDerivAt (z := (u + d.c₂) / (u + d.c₄)) (div_ne_zero n2 n4) (fun h => by
      rw [h, sub_self] at e2
      exact (div_ne_zero n24 n4) e2.symm)).comp u ((hs d.c₂).div (hs d.c₄) n4)
  refine ((((d.L_hasDerivAt hu).mul g1).sub g2).add g3).congr_deriv ?_
  have l1 : log (d.x * (d.a - u) / (u + d.c₂)) =
      log (d.x * (d.a - u) / (u + d.c₄)) - log ((u + d.c₂) / (u + d.c₄)) := by
    rw [log_div (mul_ne_zero hx.ne' ha) n2, log_div (mul_ne_zero hx.ne' ha) n4, log_div n2 n4]
    ring
  simp only [Pi.div_apply]
  rw [dM, d.Y_eq hu hne, e1, e2, l1]
  generalize log (d.x * (d.a - u) / (u + d.c₄)) = A
  generalize log ((u + d.c₂) / (u + d.c₄)) = B
  generalize d.L u = L
  have r1 : -d.x * (u + d.c₄) - d.x * (d.a - u) * 1 = -((1 + d.x) * (d.c₄ - d.c₅)) := by
    linear_combination -d.rel_x
  have r2 : (1 : ℝ) * (u + d.c₄) - (u + d.c₂) * 1 = d.c₄ - d.c₂ := by ring
  rw [r1, r2]
  field_simp
  ring

theorem N_hasDerivAt {u : ℝ} (hu : 0 < u) : HasDerivAt d.N (d.dN u) u := by
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have hk := d.k_pos
  have n2 : u + d.c₂ ≠ 0 := by linarith
  have n3 : u + d.c₃ ≠ 0 := by linarith
  have n4 : u + d.c₄ ≠ 0 := by linarith
  have n5 : u + d.c₅ ≠ 0 := by linarith
  have n1k : 1 - d.k ≠ 0 := by linarith [d.k_lt]
  have n24 : d.c₄ - d.c₂ ≠ 0 := by linarith [d.c₂_lt]
  have hs (c : ℝ) : HasDerivAt (fun u => u + c) 1 u := (hasDerivAt_id u).add_const c
  have ht : HasDerivAt (fun u => d.k * (u + d.c₃)) d.k u :=
    ((hs d.c₃).const_mul d.k).congr_deriv (mul_one _)
  have e1 : 1 - d.k * (u + d.c₃) / (u + d.c₄) = (1 - d.k) * (u + d.c₅) / (u + d.c₄) := by
    field_simp
    linear_combination -d.rel_k
  have e2 : 1 - (u + d.c₂) / (u + d.c₄) = (d.c₄ - d.c₂) / (u + d.c₄) := by field_simp; ring
  have g1 := (((hs d.c₂).div ht (mul_ne_zero hk.ne' n3)).log
    (div_ne_zero n2 (mul_ne_zero hk.ne' n3)))
  have g2 := (D_hasDerivAt (z := (u + d.c₂) / (u + d.c₄)) (div_ne_zero n2 n4) (fun h => by
      rw [h, sub_self] at e2
      exact (div_ne_zero n24 n4) e2.symm)).comp u ((hs d.c₂).div (hs d.c₄) n4)
  have g3 := (D_hasDerivAt (z := d.k * (u + d.c₃) / (u + d.c₄))
    (div_ne_zero (mul_ne_zero hk.ne' n3) n4) (fun h => by
      rw [h, sub_self] at e1
      exact (div_ne_zero (mul_ne_zero n1k n5) n4) e1.symm)).comp u (ht.div (hs d.c₄) n4)
  refine ((((d.L_hasDerivAt hu).mul g1).sub g2).add g3).congr_deriv ?_
  have l1 : log ((u + d.c₂) / (d.k * (u + d.c₃))) =
      log ((u + d.c₂) / (u + d.c₄)) - log (d.k * (u + d.c₃) / (u + d.c₄)) := by
    rw [log_div n2 (mul_ne_zero hk.ne' n3), log_div (mul_ne_zero hk.ne' n3) n4, log_div n2 n4]
    ring
  have l2 : log (d.k * d.c₃ / d.c₄) + mword [d.c₃] u - mword [d.c₄] u =
      log (d.k * (u + d.c₃) / (u + d.c₄)) := by
    rw [mword_singleton h3 hu, mword_singleton h4 hu, log_div (by positivity) h4.ne',
      log_mul hk.ne' h3.ne', log_div (mul_ne_zero hk.ne' n3) n4, log_mul hk.ne' n3]
    ring
  simp only [Pi.div_apply]
  rw [dN, l2, e1, e2, l1]
  generalize log (d.k * (u + d.c₃) / (u + d.c₄)) = A
  generalize log ((u + d.c₂) / (u + d.c₄)) = B
  generalize d.L u = L
  have r1 : d.k * (u + d.c₄) - d.k * (u + d.c₃) * 1 = (1 - d.k) * (d.c₅ - d.c₄) := by
    linear_combination -d.rel_k
  have r2 : (1 : ℝ) * (u + d.c₄) - (u + d.c₂) * 1 = d.c₄ - d.c₂ := by ring
  rw [r1, r2]
  field_simp
  ring

/-- **`N` vanishes at `b`.** -/
theorem N_b : d.N d.b = 0 := by
  have h2 := d.c₂_pos
  have hb := d.b_pos
  have h : d.b + d.c₂ ≠ 0 := by linarith
  rw [N, ← d.rel_b, div_self h, log_one]
  ring

/-! ### Principal values -/

/-- `∫ L / (u + c)`, for a letter `c > 0`. -/
noncomputable def valL (c : ℝ) : ℝ := d.l * mwordInf [c] + mwordInf [c, d.c₄]

/-- The principal value of `∫ L / (u - a)`. -/
noncomputable def valLa : ℝ := d.l * pvWord d.a [] + pvWord d.a [d.c₄]

/-- `∫ Y / (u + c)`. -/
noncomputable def valY (c : ℝ) : ℝ :=
  log (d.x * d.a / d.c₄) * mwordInf [c] + (mwordInf [c] * -log d.a - pvWord d.a [c]) -
    mwordInf [c, d.c₄]

/-- The regularised value of `M` at infinity. -/
noncomputable def valM : ℝ := d.M 0 + (d.valLa - d.valL d.c₂ + d.valY d.c₅)

/-- The principal value of `∫ log (1 + u / c) dM`. -/
noncomputable def valP (c : ℝ) : ℝ :=
  (d.l * pvWord d.a [c] + (pvWord d.a [c, d.c₄] + pvWord d.a [d.c₄, c])) -
    (d.l * mwordInf [d.c₂, c] + (mwordInf [d.c₂, c, d.c₄] + mwordInf [d.c₂, d.c₄, c])) +
    (log (d.x * d.a / d.c₄) * mwordInf [d.c₅, c] +
      (mwordInf [d.c₅, c] * -log d.a - pvWord d.a [d.c₅, c]) -
        (mwordInf [d.c₅, c, d.c₄] + mwordInf [d.c₅, d.c₄, c]))

/-- `∫ M / (u + c)`. -/
noncomputable def valMc (c : ℝ) : ℝ := mwordInf [c] * d.valM - d.valP c

/-- `∫ N / (u - b)`. -/
noncomputable def valN : ℝ :=
  d.N 0 * pvWord d.b [] + d.l * (pvWord d.b [d.c₂] - pvWord d.b [d.c₃]) +
    pvWord d.b [d.c₂, d.c₄] - pvWord d.b [d.c₃, d.c₄] -
      log (d.k * d.c₃ / d.c₄) * pvWord d.b [d.c₅] - pvWord d.b [d.c₅, d.c₃] +
        pvWord d.b [d.c₅, d.c₄]

theorem mword_nil (u : ℝ) : mword [] u = 1 := by simp [mword]

theorem pvPrim_La : PVPrim d.a (fun u => (u - d.a)⁻¹ * d.L u) (d.L d.a) d.valLa := by
  have h1 := (pvPrim_word (w := []) d.a_pos (by simp)).const_mul d.l
  have h2 := pvPrim_word (w := [d.c₄]) d.a_pos (by simpa using d.c₄_pos)
  have h := (h1.add h2).congr (g := fun u => (u - d.a)⁻¹ * d.L u) fun u _ _ => by
    rw [L, mword_nil]; ring
  simpa [L, valLa, mword_nil] using h

theorem pvPrim_L {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    PVPrim a (fun u => (u + c)⁻¹ * d.L u) 0 (d.valL c) := by
  have h1 := (pvPrim_pos (w := []) ha hc (by simp)).const_mul d.l
  have h2 := pvPrim_pos (w := [d.c₄]) ha hc (by simpa using d.c₄_pos.le)
  have h := (h1.add h2).congr (g := fun u => (u + c)⁻¹ * d.L u) fun u _ _ => by
    rw [L, mword_nil]; ring
  simpa [valL] using h

theorem pvPrim_Y {c : ℝ} (hc : 0 < c) :
    PVPrim d.a (fun u => (u + c)⁻¹ * d.Y u) 0 (d.valY c) := by
  have h1 := (pvPrim_pos (w := []) d.a_pos hc (by simp)).const_mul (log (d.x * d.a / d.c₄))
  have h2 := pvPrim_log (w := []) d.a_pos hc (by simp)
  have h3 := pvPrim_pos (w := [d.c₄]) d.a_pos hc (by simpa using d.c₄_pos.le)
  have h := ((h1.add h2).sub h3).congr (g := fun u => (u + c)⁻¹ * d.Y u) fun u _ _ => by
    rw [Y, mword_nil]; ring
  simpa [valY] using h

theorem pvPrim_dM : PVPrim d.a d.dM (d.L d.a) (d.valLa - d.valL d.c₂ + d.valY d.c₅) := by
  have h := (d.pvPrim_La.sub (d.pvPrim_L d.c₂_pos d.a_pos)).add (d.pvPrim_Y d.c₅_pos)
  simpa only [sub_zero, add_zero] using h.congr (g := d.dM) fun u _ _ => rfl

/-- `M` is `L(a) log |u - a|` plus a function with a limit at `a`. -/
theorem M_tendsto : ∃ ℓ, Tendsto (fun u => d.M u - d.L d.a * log |u - d.a|) (𝓝[≠] d.a) (𝓝 ℓ) := by
  have ha := d.a_pos
  have hx := d.x_pos
  have n2 : d.a + d.c₂ ≠ 0 := by linarith [d.c₂_pos]
  have n4 : d.a + d.c₄ ≠ 0 := by linarith [d.c₄_pos]
  have h1 := pv_sub_mul_log_tendsto (d.L_hasDerivAt ha)
  have hc : ContinuousAt (fun u => d.L u * (log d.x - log (u + d.c₂)) -
      D (d.x * (d.a - u) / (u + d.c₄)) + D ((u + d.c₂) / (u + d.c₄))) d.a := by
    have hD : Continuous D := i1J3_continuous_dilogI.comp (continuous_const.sub continuous_id)
    have hL := (d.L_hasDerivAt ha).continuousAt
    have c2 : ContinuousAt (fun u => log (u + d.c₂)) d.a :=
      (continuousAt_id.add continuousAt_const).log n2
    have c3 : ContinuousAt (fun u => d.x * (d.a - u) / (u + d.c₄)) d.a := by
      fun_prop (disch := exact n4)
    have c4 : ContinuousAt (fun u => (u + d.c₂) / (u + d.c₄)) d.a := by
      fun_prop (disch := exact n4)
    exact ((hL.mul (continuousAt_const.sub c2)).sub
      (ContinuousAt.comp (g := D) hD.continuousAt c3)).add
        (ContinuousAt.comp (g := D) hD.continuousAt c4)
  refine ⟨_, ((hc.tendsto.mono_left nhdsWithin_le_nhds).add h1).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with u hu hu0
  have h2 : d.a - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have h3 : u + d.c₂ ≠ 0 := by linarith [d.c₂_pos, mem_Ioi.1 hu0]
  rw [M, log_div (mul_ne_zero hx.ne' h2) h3, log_mul hx.ne' h2, abs_sub_comm, log_abs]
  ring

theorem L_reg_zero : HasDerivAt (fun u => d.l + (log (u + d.c₄) - log d.c₄)) d.c₄⁻¹ 0 := by
  have h : (0 : ℝ) + d.c₄ ≠ 0 := by linarith [d.c₄_pos]
  have := ((((hasDerivAt_id (0 : ℝ)).add_const d.c₄).log h).sub_const (log d.c₄)).const_add d.l
  simpa using this

theorem L_eq {u : ℝ} (hu : 0 < u) : d.L u = d.l + (log (u + d.c₄) - log d.c₄) := by
  rw [L, mword_singleton d.c₄_pos hu]

/-- Regularised value at `0` of a combination of the shape of `M` and `N`. -/
theorem reg_zero_shape {f g h : ℝ → ℝ} {f' g' h' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hg1 : g 0 ≠ 1) (hh0 : h 0 ≠ 0) (hh1 : h 0 ≠ 1) :
    MwordReg (𝓝[>] 0) (fun u => d.L u * log (f u) - D (g u) + D (h u))
      (d.l * log (f 0) - D (g 0) + D (h 0)) := by
  have h1 := ((d.L_reg_zero.mul (hf.log hf0)).sub
    ((D_hasDerivAt hg0 hg1).comp 0 hg)).add ((D_hasDerivAt hh0 hh1).comp 0 hh)
  have h2 := mwordReg_of_hasDerivAt h1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, zero_add, sub_self,
    add_zero] at h2
  refine h2.congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [d.L_eq hu]
  rfl

theorem M_zero : d.M 0 = d.l * log (d.x * d.a / d.c₂) - D (d.x * d.a / d.c₄) +
    D (d.c₂ / d.c₄) := by
  have h : ¬MwordZeros (0 : ℝ) [d.c₄] := by simp [MwordZeros, d.c₄_pos.ne']
  simp [M, L, mword, mwordK_cons h]

theorem N_zero : d.N 0 = d.l * log (d.c₂ / (d.k * d.c₃)) - D (d.c₂ / d.c₄) +
    D (d.k * d.c₃ / d.c₄) := by
  have h : ¬MwordZeros (0 : ℝ) [d.c₄] := by simp [MwordZeros, d.c₄_pos.ne']
  simp [N, L, mword, mwordK_cons h]

theorem frac_hasDerivAt {α β c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun u : ℝ => (α * u + β) / (u + c)) ((α * c - β) / c ^ 2) 0 := by
  have h : (0 : ℝ) + c ≠ 0 := by linarith
  refine ((((hasDerivAt_id (0 : ℝ)).const_mul α).add_const β).div
    ((hasDerivAt_id (0 : ℝ)).add_const c) h).congr_deriv ?_
  simp

theorem M_reg_zero : MwordReg (𝓝[>] 0) d.M (d.M 0) := by
  have hx := d.x_pos
  have ha := d.a_pos
  have h2 := d.c₂_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have h := d.reg_zero_shape (frac_hasDerivAt (α := -d.x) (β := d.x * d.a) h2)
    (frac_hasDerivAt (α := -d.x) (β := d.x * d.a) h4)
    (frac_hasDerivAt (α := 1) (β := d.c₂) h4) (by simp; exact ⟨⟨hx.ne', ha.ne'⟩, h2.ne'⟩)
    (by simp; exact ⟨⟨hx.ne', ha.ne'⟩, h4.ne'⟩)
    (by
      simp only [mul_zero, zero_add]
      rw [ne_eq, div_eq_one_iff_eq h4.ne']
      nlinarith [d.rel_x, mul_pos hx h5])
    (by simp; exact ⟨h2.ne', h4.ne'⟩)
    (by
      simp only [mul_zero, zero_add]
      rw [ne_eq, div_eq_one_iff_eq h4.ne']
      exact d.c₂_lt.ne)
  simp only [mul_zero, zero_add] at h
  rw [← M_zero] at h
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [M]
  rw [show -d.x * u + d.x * d.a = d.x * (d.a - u) by ring, one_mul]

theorem M_reg_atTop : MwordReg atTop d.M d.valM := by
  obtain ⟨ℓ, hℓ⟩ := d.M_tendsto
  exact d.pvPrim_dM.reg_atTop d.a_pos (fun u hu hne => d.M_hasDerivAt hu hne) d.M_reg_zero hℓ

/-- **The principal value of `∫ M / (u + c)`.** -/
theorem pvPrim_M {c : ℝ} (hc : 0 < c) :
    PVPrim d.a (fun u => (u + c)⁻¹ * d.M u) 0 (d.valMc c) := by
  have h4 := d.c₄_pos
  have ha := d.a_pos
  have wc : ∀ r ∈ [c], 0 ≤ r := by simpa using hc.le
  have w4 : ∀ r ∈ [d.c₄], 0 ≤ r := by simpa using h4.le
  have wa : ∀ r ∈ [c, d.c₄], 0 < r := by simp [hc, h4]
  have wb : ∀ r ∈ [d.c₄, c], 0 < r := by simp [hc, h4]
  have sh {u : ℝ} (hu : 0 < u) : mword [c] u * mword [d.c₄] u =
      mword [c, d.c₄] u + mword [d.c₄, c] u := by
    rw [mword_mul _ _ wc w4 hu]; simp [HPL.shuffle, HPL.shuffleAux]
  have pos {e : ℝ} (he : 0 < e) := ((pvPrim_pos (w := [c]) ha he wc).const_mul d.l).add
    ((pvPrim_pos (w := [c, d.c₄]) ha he fun r hr => (wa r hr).le).add
      (pvPrim_pos (w := [d.c₄, c]) ha he fun r hr => (wb r hr).le))
  have h1 := ((pvPrim_word (w := [c]) ha (by simpa using hc)).const_mul d.l).add
    ((pvPrim_word (w := [c, d.c₄]) ha wa).add (pvPrim_word (w := [d.c₄, c]) ha wb))
  have h3 := (((pvPrim_pos (w := [c]) ha d.c₅_pos wc).const_mul (log (d.x * d.a / d.c₄))).add
    (pvPrim_log (w := [c]) ha d.c₅_pos (by simpa using hc))).sub
      ((pvPrim_pos (w := [c, d.c₄]) ha d.c₅_pos fun r hr => (wa r hr).le).add
        (pvPrim_pos (w := [d.c₄, c]) ha d.c₅_pos fun r hr => (wb r hr).le))
  have h := ((h1.sub (pos d.c₂_pos)).add h3).congr (g := fun u => mword [c] u * d.dM u)
    fun u hu _ => by
      have := sh hu
      simp only [dM, L, Y]
      linear_combination ((u - d.a)⁻¹ - (u + d.c₂)⁻¹ - (u + d.c₅)⁻¹) * this
  obtain ⟨ℓ, hℓ⟩ := d.M_tendsto
  have hr0 := mword_reg_zero wc
  simp only [List.cons_ne_nil, ite_false] at hr0
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (mword [c]) (u + c)⁻¹ u := by
    simpa [mword_nil] using mword_hasDerivAt wc hu
  have key := PVPrim.parts ha hd hr0 (mword_reg_atTop wc)
    (fun u hu hne => d.M_hasDerivAt hu hne) d.M_reg_zero d.M_reg_atTop hℓ h
  have e : mword [c] d.a * d.L d.a - (d.l * mword [c] d.a +
      (mword [c, d.c₄] d.a + mword [d.c₄, c] d.a) - (d.l * 0 + (0 + 0)) +
        (log (d.x * d.a / d.c₄) * 0 + 0 - (0 + 0))) = 0 := by
    rw [← sh ha, L]; ring
  rw [e] at key
  exact key

theorem N_reg_zero : MwordReg (𝓝[>] 0) d.N (d.N 0) := by
  have hk := d.k_pos
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have h := d.reg_zero_shape (frac_hasDerivAt (α := d.k⁻¹) (β := d.k⁻¹ * d.c₂) h3)
    (frac_hasDerivAt (α := 1) (β := d.c₂) h4)
    (frac_hasDerivAt (α := d.k) (β := d.k * d.c₃) h4)
    (by simp; exact ⟨⟨hk.ne', h2.ne'⟩, h3.ne'⟩) (by simp; exact ⟨h2.ne', h4.ne'⟩)
    (by
      simp only [mul_zero, zero_add]
      rw [ne_eq, div_eq_one_iff_eq h4.ne']
      exact d.c₂_lt.ne)
    (by simp; exact ⟨⟨hk.ne', h3.ne'⟩, h4.ne'⟩)
    (by
      simp only [mul_zero, zero_add]
      rw [ne_eq, div_eq_one_iff_eq h4.ne']
      nlinarith [d.rel_k, mul_pos (sub_pos.2 d.k_lt) h5])
  have e (u : ℝ) : (d.k⁻¹ * u + d.k⁻¹ * d.c₂) / (u + d.c₃) =
      (u + d.c₂) / (d.k * (u + d.c₃)) := by
    rw [← mul_add, inv_mul_eq_div, div_div]
  simp only [e] at h
  simp only [mul_zero, zero_add] at h
  rw [← N_zero] at h
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [N]
  rw [mul_add d.k, one_mul]

/-- `N` in terms of words. -/
theorem N_eq {u : ℝ} (hu : 0 < u) : d.N u = d.N 0 + d.l * (mword [d.c₂] u - mword [d.c₃] u) +
    mword [d.c₂, d.c₄] u - mword [d.c₃, d.c₄] u - log (d.k * d.c₃ / d.c₄) * mword [d.c₅] u -
      mword [d.c₅, d.c₃] u + mword [d.c₅, d.c₄] u := by
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have hr {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) (hne : w ≠ []) : MwordReg (𝓝[>] 0) (mword w) 0 := by
    simpa [hne] using mword_reg_zero hw
  have w2 : ∀ r ∈ [d.c₂], 0 ≤ r := by simpa using h2.le
  have w3 : ∀ r ∈ [d.c₃], 0 ≤ r := by simpa using h3.le
  have w5 : ∀ r ∈ [d.c₅], 0 ≤ r := by simpa using h5.le
  have w24 : ∀ r ∈ [d.c₂, d.c₄], 0 ≤ r := by simp [h2.le, h4.le]
  have w34 : ∀ r ∈ [d.c₃, d.c₄], 0 ≤ r := by simp [h3.le, h4.le]
  have w53 : ∀ r ∈ [d.c₅, d.c₃], 0 ≤ r := by simp [h5.le, h3.le]
  have w54 : ∀ r ∈ [d.c₅, d.c₄], 0 ≤ r := by simp [h5.le, h4.le]
  refine mword_eq_of_deriv (B := u + 1) (c := d.N 0) (fun y hy => d.N_hasDerivAt hy.1)
    (g := fun u => d.N 0 + d.l * (mword [d.c₂] u - mword [d.c₃] u) +
      mword [d.c₂, d.c₄] u - mword [d.c₃, d.c₄] u - log (d.k * d.c₃ / d.c₄) * mword [d.c₅] u -
        mword [d.c₅, d.c₃] u + mword [d.c₅, d.c₄] u) (fun y hy => ?_) d.N_reg_zero ?_
    ⟨hu, by linarith⟩
  · have hy := hy.1
    refine ((((((((mword_hasDerivAt w2 hy).sub (mword_hasDerivAt w3 hy)).const_mul d.l).const_add
      (d.N 0)).add (mword_hasDerivAt w24 hy)).sub (mword_hasDerivAt w34 hy)).sub
        ((mword_hasDerivAt w5 hy).const_mul (log (d.k * d.c₃ / d.c₄)))).sub
          (mword_hasDerivAt w53 hy)).add (mword_hasDerivAt w54 hy) |>.congr_deriv ?_
    simp only [dN, L, mword_nil]
    ring
  · have h := ((((((mwordReg_const _ (d.N 0)).add (((hr w2 (by simp)).sub
      (hr w3 (by simp))).const_mul d.l)).add (hr w24 (by simp))).sub (hr w34 (by simp))).sub
        ((hr w5 (by simp)).const_mul (log (d.k * d.c₃ / d.c₄)))).sub (hr w53 (by simp))).add
          (hr w54 (by simp))
    simpa using h

/-- **The integral of `N / (u - b)`.** The residue is `N(b) = 0`. -/
theorem pvPrim_N : PVPrim d.b (fun u => (u - d.b)⁻¹ * d.N u) 0 d.valN := by
  have hb := d.b_pos
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have p1 {r : ℝ} (hr : 0 < r) := pvPrim_word (w := [r]) hb (by simpa using hr)
  have p2 {r s : ℝ} (hr : 0 < r) (hs : 0 < s) := pvPrim_word (w := [r, s]) hb (by simp [hr, hs])
  have h := (((((((pvPrim_word (w := []) hb (by simp)).const_mul (d.N 0)).add
    (((p1 h2).sub (p1 h3)).const_mul d.l)).add (p2 h2 h4)).sub (p2 h3 h4)).sub
      ((p1 h5).const_mul (log (d.k * d.c₃ / d.c₄)))).sub (p2 h5 h3)).add (p2 h5 h4)
  have e := d.N_eq hb
  rw [N_b] at e
  rw [mword_nil, mul_one, ← e] at h
  refine h.congr fun u hu _ => ?_
  rw [d.N_eq hu, mword_nil]
  ring

end I1UData

end QED.ThreeLoopE
