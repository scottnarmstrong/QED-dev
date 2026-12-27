/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeRoot
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From a Feynman parameter to the squared Euclidean photon momentum

At fixed weights of the electron lines, the integrand of a two-loop polarization graph in the
electron fraction `r` of the inner loop becomes, in the variable `L` of
`QED.FourLoop.SetOneC.BridgeRoot`, the sum of a term `k(L) / (L + u)²` and a term
`f(q) q'(L) / (L + u)`, where `q(L)` is the root and `u` the squared photon mass (`NodeAt`). An
integration by parts turns the second one into `V(q(L)) / (L + u)²`, `V` the primitive of `f` with
`V(0) = 0`. So the integral over `r` is `∫ (k(L) + V(q(L))) / (L + u)² dL` (`NodeAt.integral_eq`).

`exchange` integrates this over the remaining parameters and exchanges the integrals.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The integral of the bound for the density in `L`. -/
def rootMass (u : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), √L / (L + u) ^ 2

theorem integrableOn_rootMass {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun L : ℝ => √L / (L + u) ^ 2) (Ioi 0) := by
  have h1 : IntegrableOn (fun L : ℝ => (L + u) ^ (-(3 / 2) : ℝ)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have hL0 : 0 < L := hL
  have h2 : 0 < L + u := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_add h2]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (by linarith)

theorem rootMass_nonneg (u : ℝ) : 0 ≤ rootMass u :=
  setIntegral_nonneg measurableSet_Ioi fun L _ => by positivity

namespace Admissible

variable {N G Y : ℝ} (h : Admissible N G Y)
include h

omit h in
theorem root_zero : root N G Y 0 = 0 := by simp [root]

theorem continuousOn_root' : ContinuousOn (root N G Y) (Ici 0) := by
  unfold root gap
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun L hL => ?_
  have := h.den_ge hL
  have := h.gap_pos hL
  unfold gap at this
  linarith

theorem root_le_sqrt {L : ℝ} (hL : 0 ≤ L) : root N G Y L ≤ √L / √G := by
  refine (h.root_le hL).trans ?_
  have hG := Real.sqrt_pos.2 h.pos
  have e1 := Real.sq_sqrt hL
  have e2 := Real.sq_sqrt h.pos.le
  have h1 := mul_nonneg h.pos.le hL
  rw [div_le_div_iff₀ (by linarith) hG]
  have h2 : 0 ≤ √L * (1 - √G * √L) ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have h3 : √L * (1 + G * L) - 2 * L * √G = √L * (1 - √G * √L) ^ 2 := by
    linear_combination (2 * √G) * e1 - √L * L * e2 - √L * √G ^ 2 * e1
  linarith

theorem slope_nonneg {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ (1 - G * root N G Y L) / gap N G Y L :=
  div_nonneg (by linarith [h.mul_root_lt hL]) (h.gap_pos hL).le

theorem continuousOn_slope :
    ContinuousOn (fun L => (1 - G * root N G Y L) / gap N G Y L) (Ici 0) := by
  refine (continuousOn_const.sub (continuousOn_const.mul h.continuousOn_root')).div ?_
    fun L hL => (h.gap_pos hL).ne'
  unfold gap
  fun_prop

end Admissible

/-- The integration by parts in `L`, for a function with a bounded derivative in the root. -/
theorem Admissible.by_parts {N G Y C u : ℝ} (A : Admissible N G Y) (hC : 0 ≤ C) (hu : 0 < u)
    {f V : ℝ → ℝ} (hd : ∀ y, HasDerivAt V (f y) y) (h0 : V 0 = 0)
    (hc : Continuous f) (hb : ∀ y, 0 ≤ y → G * y ≤ 1 → |f y| ≤ C)
    (hV : ∀ y, 0 ≤ y → G * y ≤ 1 → |V y| ≤ C * y) :
    IntegrableOn (fun L => f (root N G Y L) *
      ((1 - G * root N G Y L) / gap N G Y L) / (L + u))
      (Ioi 0) ∧
    IntegrableOn (fun L => V (root N G Y L) / (L + u) ^ 2) (Ioi 0) ∧
    ∫ L in Ioi (0 : ℝ), f (root N G Y L) *
      ((1 - G * root N G Y L) / gap N G Y L) / (L + u) =
      ∫ L in Ioi (0 : ℝ), V (root N G Y L) / (L + u) ^ 2 := by
  have cq := A.continuousOn_root'
  have cV : Continuous V := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  -- the three functions are continuous
  have pos : ∀ L ∈ Ici (0 : ℝ), L + u ≠ 0 := fun L hL => by
    have : (0 : ℝ) ≤ L := hL
    linarith
  have c1 : ContinuousOn (fun L => f (root N G Y L) *
      ((1 - G * root N G Y L) / gap N G Y L) / (L + u)) (Ici 0) :=
    ((hc.comp_continuousOn cq).mul A.continuousOn_slope).div (by fun_prop) pos
  have c2 : ContinuousOn (fun L => V (root N G Y L) / (L + u) ^ 2) (Ici 0) :=
    (cV.comp_continuousOn cq).div (by fun_prop) fun L hL => pow_ne_zero 2 (pos L hL)
  have i2 : IntegrableOn (fun L => V (root N G Y L) / (L + u) ^ 2) (Ioi 0) := by
    refine ((integrableOn_rootMass hu).const_mul (C / √G)).mono'
      ((c2.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL0 : 0 < L := hL
    have hp : 0 < L + u := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp 2), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (hV _ (A.root_nonneg hL0.le) (A.mul_root_lt hL0.le).le).trans ?_
    refine (mul_le_mul_of_nonneg_left (A.root_le_sqrt hL0.le) hC).trans (le_of_eq ?_)
    ring
  have lim : ∀ {W : ℝ → ℝ} {B : ℝ}, (∀ L, 0 < L → |W L| ≤ B) →
      Tendsto (fun L => W L / (L + u)) atTop (𝓝 0) := by
    intro W B hW
    have h1 : Tendsto (fun L : ℝ => B / (L + u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hp : 0 < L + u := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hW L hL) hp.le
  have der : ∀ {f V : ℝ → ℝ}, (∀ y, HasDerivAt V (f y) y) → ∀ L ∈ Ioi (0 : ℝ),
      HasDerivAt (fun L => V (root N G Y L) / (L + u)) (f (root N G Y L) *
        ((1 - G * root N G Y L) / gap N G Y L) / (L + u) - V (root N G Y L) / (L + u) ^ 2) L := by
    intro f V hd L hL
    have h1 := (hd (root N G Y L)).comp L (A.hasDerivAt_root hL)
    have h2 : HasDerivAt (fun L => L + u) 1 L := (hasDerivAt_id L).add_const u
    have h3 := pos L (Ioi_subset_Ici_self hL)
    refine (h1.div h2 h3).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
  -- integrability of the slope part from the monotone function `q / (L + u) + ∫ ...`
  have i1 : IntegrableOn (fun L => (1 - G * root N G Y L) / gap N G Y L / (L + u)) (Ioi 0) := by
    have hq : Tendsto (root N G Y) atTop (𝓝 (⨆ L : Ici (0 : ℝ), root N G Y L)) := by
      have hm : MonotoneOn (root N G Y) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) cq ?_ ?_
        · rw [interior_Ici]
          exact fun L hL => (A.hasDerivAt_root hL).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro L hL
          rw [(A.hasDerivAt_root hL).deriv]
          exact A.slope_nonneg (le_of_lt hL)
      have hb : BddAbove (range fun L : Ici (0 : ℝ) => root N G Y L) := by
        refine ⟨1 / G, ?_⟩
        rintro _ ⟨L, rfl⟩
        rw [le_div_iff₀ A.pos, mul_comm]
        exact (A.mul_root_lt L.2).le
      have h := tendsto_atTop_ciSup (f := fun L : Ici (0 : ℝ) => root N G Y L)
        (fun x y hxy => hm x.2 y.2 hxy) hb
      exact (tendsto_comp_val_Ici_atTop (f := root N G Y)).1 h
    have h1 : IntegrableOn (fun L => (1 - G * root N G Y L) / gap N G Y L) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (cq 0 self_mem_Ici)
        (fun L hL => A.hasDerivAt_root hL) (fun L hL => A.slope_nonneg (le_of_lt hL)) hq
    refine (h1.mul_const u⁻¹).mono' ((((A.continuousOn_slope).div (by fun_prop) pos).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL0 : 0 < L := hL
    have hs := A.slope_nonneg hL0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs (by linarith)), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hu (by linarith)) hs
  have i3 : IntegrableOn (fun L => f (root N G Y L) *
      ((1 - G * root N G Y L) / gap N G Y L) / (L + u)) (Ioi 0) := by
    refine (i1.const_mul C).mono' ((c1.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL0 : 0 < L := hL
    have hp : 0 < L + u := by linarith
    have hs := div_nonneg (A.slope_nonneg hL0.le) hp.le
    rw [mul_div_assoc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right
      (hb _ (A.root_nonneg hL0.le) (A.mul_root_lt hL0.le).le) hs
  refine ⟨i3, i2, ?_⟩
  have hV1 : ∀ L, 0 < L → |V (root N G Y L)| ≤ C * (1 / G) := fun L hL => by
    refine (hV _ (A.root_nonneg hL.le) (A.mul_root_lt hL.le).le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [le_div_iff₀ A.pos, mul_comm]
    exact (A.mul_root_lt hL.le).le
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun L => V (root N G Y L) / (L + u))
    (((cV.comp_continuousOn cq).div (by fun_prop) pos) 0 self_mem_Ici) (der hd) (i3.sub i2)
    (lim hV1)
  rw [integral_sub i3 i2, Admissible.root_zero, h0, zero_div, sub_zero] at key
  linarith

/-- The data of an integrand at fixed weights of the electron lines: the coefficients `a`, `N`, `Y`
of the root, the two parts `k` and `f`, the primitive `V` of `f` and the bound `C`. -/
structure NodeAt (a N Y : ℝ) (k f V : ℝ → ℝ) (C u : ℝ) (g : ℝ → ℝ) : Prop where
  mem : a ∈ Ioo (0 : ℝ) 1
  adm : Admissible N (a * (1 - a)) Y
  eq : ∀ L, 0 < L → shiftDeriv a N Y L * g (shiftParam a N Y L) =
    k L / (L + u) ^ 2 + f (root N (a * (1 - a)) Y L) *
      ((1 - a * (1 - a) * root N (a * (1 - a)) Y L) / gap N (a * (1 - a)) Y L) / (L + u)
  deriv : ∀ y, HasDerivAt V (f y) y
  zero : V 0 = 0
  cont : Continuous f
  bound : ∀ y, 0 ≤ y → a * (1 - a) * y ≤ 1 → |f y| ≤ C
  kcont : ContinuousOn k (Ioi 0)
  kbound : ∀ L, 0 < L → |k L| ≤ C * root N (a * (1 - a)) Y L

namespace NodeAt

variable {a N Y C u : ℝ} {k f V g : ℝ → ℝ} (n : NodeAt a N Y k f V C u g)

/-- The density in the squared photon momentum. -/
def dens (a N Y : ℝ) (k V : ℝ → ℝ) (L : ℝ) : ℝ := k L + V (root N (a * (1 - a)) Y L)

include n

theorem C_nonneg : 0 ≤ C := (abs_nonneg _).trans (n.bound 0 le_rfl (by simp))

theorem V_bound {y : ℝ} (hy : 0 ≤ y) (hG : a * (1 - a) * y ≤ 1) : |V y| ≤ C * y := by
  have hG0 := n.adm.pos
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := V) (f' := f)
    (s := Icc 0 y) (C := C) (x := 0) (y := y)
    (fun x _ => (n.deriv x).hasDerivWithinAt)
    (fun x hx => n.bound x hx.1 ((mul_le_mul_of_nonneg_left hx.2 hG0.le).trans hG))
    (convex_Icc 0 y) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩
  simpa [n.zero, abs_of_nonneg hy] using h

theorem continuous_V : Continuous V :=
  continuous_iff_continuousAt.2 fun y => (n.deriv y).continuousAt

theorem dens_bound {L : ℝ} (hL : 0 < L) :
    |dens a N Y k V L| ≤ 2 * C * root N (a * (1 - a)) Y L := by
  have h1 := n.V_bound (n.adm.root_nonneg hL.le) (n.adm.mul_root_lt hL.le).le
  have h2 := n.kbound L hL
  refine (abs_add_le _ _).trans ?_
  linarith

theorem dens_bound' {L : ℝ} (hL : 0 < L) :
    |dens a N Y k V L| ≤ 2 * C / √(a * (1 - a)) * √L := by
  refine (n.dens_bound hL).trans ?_
  have := mul_le_mul_of_nonneg_left (n.adm.root_le_sqrt hL.le)
    (mul_nonneg zero_le_two n.C_nonneg)
  refine this.trans (le_of_eq ?_)
  ring

theorem continuousOn_dens : ContinuousOn (dens a N Y k V) (Ioi 0) :=
  n.kcont.add (n.continuous_V.comp_continuousOn n.adm.continuousOn_root)

/-- **The integral over the electron fraction as an integral over the squared photon momentum.** -/
theorem integral_eq (hu : 0 < u) :
    IntegrableOn g (Ioo 0 1) ∧
      ∫ r in Ioo (0 : ℝ) 1, g r = ∫ L in Ioi (0 : ℝ), dens a N Y k V L / (L + u) ^ 2 ∧
      ∫ r in Ioo (0 : ℝ) 1, |g r| ≤ 2 * C / √(a * (1 - a)) * rootMass u := by
  have hC := n.C_nonneg
  have A := n.adm
  obtain ⟨i1, i2, e⟩ := A.by_parts hC hu n.deriv n.zero n.cont n.bound fun y => n.V_bound
  obtain ⟨j1, j2, e'⟩ := A.by_parts hC hu (f := fun _ => C) (V := fun y => C * y)
    (fun y => by simpa using (hasDerivAt_id y).const_mul C) (by simp) continuous_const
    (fun _ _ _ => by rw [abs_of_nonneg hC])
    (fun y hy _ => by rw [abs_of_nonneg (mul_nonneg hC hy)])
  have ik : IntegrableOn (fun L => k L / (L + u) ^ 2) (Ioi 0) := by
    refine j2.mono' ((n.kcont.div (by fun_prop) fun L hL => ?_).aestronglyMeasurable
      measurableSet_Ioi) ?_
    · have : (0 : ℝ) < L := hL
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      have hL0 : 0 < L := hL
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (L + u) ^ 2)]
      exact div_le_div_of_nonneg_right (n.kbound L hL0) (by positivity)
  have iK : IntegrableOn (fun L => k L / (L + u) ^ 2 + f (root N (a * (1 - a)) Y L) *
      ((1 - a * (1 - a) * root N (a * (1 - a)) Y L) / gap N (a * (1 - a)) Y L) / (L + u))
      (Ioi 0) := ik.add i1
  have hg : IntegrableOn g (Ioo 0 1) := by
    rw [integrable_shift n.mem A]
    exact iK.congr_fun (fun L hL => (n.eq L hL).symm) measurableSet_Ioi
  refine ⟨hg, ?_, ?_⟩
  · rw [integral_shift n.mem A, setIntegral_congr_fun measurableSet_Ioi n.eq,
      integral_add ik i1, e, ← integral_add ik i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun L _ => ?_
    simp only [dens, add_div]
  · rw [integral_shift n.mem A]
    have h1 : ∫ L in Ioi (0 : ℝ), shiftDeriv a N Y L * |g (shiftParam a N Y L)| ≤
        ∫ L in Ioi (0 : ℝ), (C * root N (a * (1 - a)) Y L / (L + u) ^ 2 +
          C * ((1 - a * (1 - a) * root N (a * (1 - a)) Y L) / gap N (a * (1 - a)) Y L) /
            (L + u)) := by
      refine integral_mono_ae (((integrable_shift n.mem A _).1 hg.abs)) (j2.add j1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      have hL0 : 0 < L := hL
      have hp : 0 < L + u := by linarith
      have hs := A.slope_nonneg hL0.le
      rw [← abs_of_pos (shiftDeriv_pos n.mem A hL), ← abs_mul, n.eq L hL]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (pow_pos hp 2)]
        exact div_le_div_of_nonneg_right (n.kbound L hL0) (by positivity)
      · rw [abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg hs]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (n.bound _ (A.root_nonneg hL0.le) (A.mul_root_lt hL0.le).le) hs) hp.le
    refine h1.trans ?_
    rw [integral_add j2 j1, e', ← two_mul, rootMass, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (j2.const_mul 2) ((integrableOn_rootMass hu).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    have hL0 : 0 < L := hL
    have h2 := mul_le_mul_of_nonneg_left (A.root_le_sqrt hL0.le) (mul_nonneg zero_le_two hC)
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 2 * (C * root N (a * (1 - a)) Y L) = 2 * C * root N (a * (1 - a)) Y L := by ring
      _ ≤ _ := h2
      _ = _ := by ring

end NodeAt

/-! ### Integration over the weights of the electron lines -/

section Exchange

variable {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν] {a N Y C : P → ℝ}
  {k f V : P → ℝ → ℝ} {u : ℝ} {g : P → ℝ → ℝ}

/-- **The exchange of the integrals.** -/
theorem exchange (hu : 0 < u)
    (hn : ∀ᵐ p ∂ν, NodeAt (a p) (N p) (Y p) (k p) (f p) (V p) (C p) u (g p))
    (hC : Integrable (fun p => 2 * C p / √(a p * (1 - a p))) ν)
    (hg : AEStronglyMeasurable (fun z : ℝ × P => g z.2 z.1) ((volume.restrict (Ioo 0 1)).prod ν))
    (hm : AEStronglyMeasurable (fun z : ℝ × P =>
      NodeAt.dens (a z.2) (N z.2) (Y z.2) (k z.2) (V z.2) z.1) ((volume.restrict (Ioi 0)).prod ν)) :
    Integrable (fun z : ℝ × P => g z.2 z.1) ((volume.restrict (Ioo 0 1)).prod ν) ∧
    Integrable (fun z : ℝ × P => NodeAt.dens (a z.2) (N z.2) (Y z.2) (k z.2) (V z.2) z.1 /
      (z.1 + u) ^ 2) ((volume.restrict (Ioi 0)).prod ν) ∧
    ∫ z : ℝ × P, g z.2 z.1 ∂((volume.restrict (Ioo 0 1)).prod ν) =
      ∫ L in Ioi (0 : ℝ), (∫ p, NodeAt.dens (a p) (N p) (Y p) (k p) (V p) L ∂ν) / (L + u) ^ 2 := by
  have i1 : Integrable (fun z : ℝ × P => g z.2 z.1) ((volume.restrict (Ioo 0 1)).prod ν) := by
    rw [integrable_prod_iff' hg]
    refine ⟨hn.mono fun p n => (n.integral_eq hu).1, ?_⟩
    refine (hC.mul_const (rootMass u)).mono' hg.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hn] with p n
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (n.integral_eq hu).2.2
  have i2 : Integrable (fun z : ℝ × P => NodeAt.dens (a z.2) (N z.2) (Y z.2) (k z.2) (V z.2) z.1 /
      (z.1 + u) ^ 2) ((volume.restrict (Ioi 0)).prod ν) := by
    have hb := (integrableOn_rootMass hu).integrable.mul_prod hC
    refine hb.mono' (hm.div₀ (g := fun z : ℝ × P => (z.1 + u) ^ 2)
      (Measurable.aestronglyMeasurable (by fun_prop))) ?_
    have h1 : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod ν), NodeAt (a z.2) (N z.2) (Y z.2)
        (k z.2) (f z.2) (V z.2) (C z.2) u (g z.2) := Measure.quasiMeasurePreserving_snd.ae hn
    have h2 : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod ν), z.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1, h2] with z n hz
    have hz0 : 0 < z.1 := hz
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (z.1 + u) ^ 2),
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_comm]
    exact n.dens_bound' hz0
  refine ⟨i1, i2, ?_⟩
  rw [integral_prod_symm _ i1]
  calc ∫ p, (∫ r in Ioo (0 : ℝ) 1, g p r) ∂ν
      = ∫ p, (∫ L in Ioi (0 : ℝ), NodeAt.dens (a p) (N p) (Y p) (k p) (V p) L / (L + u) ^ 2) ∂ν :=
        integral_congr_ae (hn.mono fun p n => (n.integral_eq hu).2.1)
    _ = ∫ L in Ioi (0 : ℝ),
        (∫ p, NodeAt.dens (a p) (N p) (Y p) (k p) (V p) L / (L + u) ^ 2 ∂ν) := by
        rw [← integral_prod_symm (fun z : ℝ × P => NodeAt.dens (a z.2) (N z.2) (Y z.2) (k z.2)
          (V z.2) z.1 / (z.1 + u) ^ 2) i2, integral_prod _ i2]
    _ = _ := by simp only [integral_div]

end Exchange

end

end QED.FourLoop.DressedLoop.Bridge

end
