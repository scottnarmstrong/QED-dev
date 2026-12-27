/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceInnerBase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The derivative of the inner integral in the outer momentum

The inner integral runs over `t > s`. With `t = s + d` it becomes an integral over `d > 0` of a
family `f s d`. Its derivative in `s` is the integral of the derivative of the family. When this
derivative is a combination of other members plus a total derivative in `d`, the result is a linear
relation between the integrals, with boundary terms at `d → 0` and `d → ∞`.

The integrals may diverge at both ends; they are then finite parts. The counterterms of a family
are collected in `Counter`, and there are constructors for the usual cases. All bounds are needed
only for `s` in a neighbourhood of the point of differentiation.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Inner

/-- A counterterm `val s d` which depends on a parameter `s`, with its derivatives `ds` in `s`
and `dd` in `d`, and the mixed derivative. -/
structure Counter (U : Set ℝ) where
  /-- The counterterm. -/
  val : ℝ → ℝ → ℝ
  /-- The derivative in the parameter. -/
  ds : ℝ → ℝ → ℝ
  /-- The derivative in the variable of integration. -/
  dd : ℝ → ℝ → ℝ
  /-- The mixed derivative. -/
  mix : ℝ → ℝ → ℝ
  val_s : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (fun s => val s d) (ds s d) s
  val_d : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (val s) (dd s d) d
  dd_s : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (fun s => dd s d) (mix s d) s
  ds_d : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (ds s) (mix s d) d
  dd_cont : ∀ s ∈ U, ContinuousOn (dd s) (Ioi 0)
  mix_cont : ∀ s ∈ U, ContinuousOn (mix s) (Ioi 0)

namespace Counter
variable {U : Set ℝ}

/-- No counterterm. -/
def zero (U : Set ℝ) : Counter U where
  val _ := 0
  ds _ := 0
  dd _ := 0
  mix _ := 0
  val_s s _ _ _ := hasDerivAt_const s 0
  val_d _ _ d _ := hasDerivAt_const d 0
  dd_s s _ _ _ := hasDerivAt_const s 0
  ds_d _ _ d _ := hasDerivAt_const d 0
  dd_cont _ _ := continuousOn_const
  mix_cont _ _ := continuousOn_const

/-- The sum of two counterterms. -/
def add (P Q : Counter U) : Counter U where
  val s d := P.val s d + Q.val s d
  ds s d := P.ds s d + Q.ds s d
  dd s d := P.dd s d + Q.dd s d
  mix s d := P.mix s d + Q.mix s d
  val_s s hs d hd := (P.val_s s hs d hd).add (Q.val_s s hs d hd)
  val_d s hs d hd := (P.val_d s hs d hd).add (Q.val_d s hs d hd)
  dd_s s hs d hd := (P.dd_s s hs d hd).add (Q.dd_s s hs d hd)
  ds_d s hs d hd := (P.ds_d s hs d hd).add (Q.ds_d s hs d hd)
  dd_cont s hs := (P.dd_cont s hs).add (Q.dd_cont s hs)
  mix_cont s hs := (P.mix_cont s hs).add (Q.mix_cont s hs)

/-- The counterterm `r s * e d`, where `e'` is the derivative of `e`. -/
def sep (r r' e e' : ℝ → ℝ) (hr : ∀ s ∈ U, HasDerivAt r (r' s) s)
    (he : ∀ d, 0 < d → HasDerivAt e (e' d) d) (hc : ContinuousOn e' (Ioi 0)) : Counter U where
  val s d := r s * e d
  ds s d := r' s * e d
  dd s d := r s * e' d
  mix s d := r' s * e' d
  val_s s hs d _ := (hr s hs).mul_const (e d)
  val_d s _ d hd := (he d hd).const_mul (r s)
  dd_s s hs d _ := (hr s hs).mul_const (e' d)
  ds_d s _ d hd := (he d hd).const_mul (r' s)
  dd_cont _ _ := continuousOn_const.mul hc
  mix_cont _ _ := continuousOn_const.mul hc

/-- The counterterm `r s * log d` of a simple pole with residue `r s` at `d = 0`. -/
def pole (r r' : ℝ → ℝ) (hr : ∀ s ∈ U, HasDerivAt r (r' s) s) : Counter U :=
  sep r r' log (fun d => d⁻¹) hr (fun _ hd => hasDerivAt_log hd.ne')
    (continuousOn_inv₀.mono fun _ hd => ne_of_gt (mem_Ioi.mp hd))

/-- The counterterm `r s * e (s + d)`, a function of the inner momentum `t = s + d`, where `e'`
and `e''` are the derivatives of `e`. -/
def shift (r r' e e' e'' : ℝ → ℝ) (hU : ∀ s ∈ U, 0 < s) (hr : ∀ s ∈ U, HasDerivAt r (r' s) s)
    (he : ∀ t, 0 < t → HasDerivAt e (e' t) t) (he' : ∀ t, 0 < t → HasDerivAt e' (e'' t) t)
    (hc : ContinuousOn e'' (Ioi 0)) : Counter U where
  val s d := r s * e (s + d)
  ds s d := r' s * e (s + d) + r s * e' (s + d)
  dd s d := r s * e' (s + d)
  mix s d := r' s * e' (s + d) + r s * e'' (s + d)
  val_s s hs d hd :=
    (hr s hs).mul ((he (s + d) (add_pos (hU s hs) hd)).comp_add_const s d)
  val_d s hs d hd :=
    ((he (s + d) (add_pos (hU s hs) hd)).comp_const_add s d).const_mul (r s)
  dd_s s hs d hd :=
    (hr s hs).mul ((he' (s + d) (add_pos (hU s hs) hd)).comp_add_const s d)
  ds_d s hs d hd :=
    (((he (s + d) (add_pos (hU s hs) hd)).comp_const_add s d).const_mul (r' s)).add
      (((he' (s + d) (add_pos (hU s hs) hd)).comp_const_add s d).const_mul (r s))
  dd_cont s hs d hd := ((((he' (s + d) (add_pos (hU s hs) hd)).comp_const_add s
    d).const_mul (r s)).continuousAt).continuousWithinAt
  mix_cont s hs := by
    have h : ContinuousOn (fun d => e'' (s + d)) (Ioi 0) :=
      hc.comp (by fun_prop) fun d hd => add_pos (hU s hs) hd
    have h' : ContinuousOn (fun d => e' (s + d)) (Ioi 0) := fun d hd =>
      ((he' (s + d) (add_pos (hU s hs) hd)).comp_const_add s d).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul h').add (continuousOn_const.mul h)

end Counter

/-- The derivative of a family in a parameter is measurable in the other variable. -/
theorem deriv_measurable {T : Set ℝ} (hT : MeasurableSet T) {f f' : ℝ → ℝ → ℝ} {s₀ : ℝ}
    (hf : ∀ᶠ s in 𝓝 s₀, ContinuousOn (f s) T)
    (hd : ∀ d ∈ T, HasDerivAt (fun s => f s d) (f' s₀ d) s₀) :
    AEStronglyMeasurable (f' s₀) (volume.restrict T) := by
  classical
  have h₀ : ContinuousOn (f s₀) T := hf.self_of_nhds
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] s₀)
    (f := fun s d => if ContinuousOn (f s) T then (s - s₀)⁻¹ * (f s d - f s₀ d) else 0)
    (fun s => ?_) ((ae_restrict_iff' hT).mpr (.of_forall fun d hdT => ?_))
  · by_cases h : ContinuousOn (f s) T
    · simp only [h, ite_true]
      exact (continuousOn_const.mul (h.sub h₀)).aestronglyMeasurable hT
    · simp only [h, ite_false]
      exact aestronglyMeasurable_const
  · refine (hasDerivAt_iff_tendsto_slope.mp (hd d hdT)).congr' ?_
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with s hs
    simp only [hs, ite_true, slope_def_module, smul_eq_mul]

/-- Differentiation under the integral, with a bound near the point of differentiation only. -/
theorem deriv_dominated {T U : Set ℝ} (hT : MeasurableSet T) {f f' : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    {s₀ : ℝ} (hU : U ∈ 𝓝 s₀) (hf : ∀ s ∈ U, ContinuousOn (f s) T)
    (hd : ∀ s ∈ U, ∀ d ∈ T, HasDerivAt (fun s => f s d) (f' s d) s)
    (hb : ∀ s ∈ U, ∀ d ∈ T, |f' s d| ≤ B d) (hB : IntegrableOn B T)
    (hi : IntegrableOn (f s₀) T) :
    (∀ᶠ s in 𝓝 s₀, IntegrableOn (f s) T) ∧ IntegrableOn (f' s₀) T ∧
      HasDerivAt (fun s => ∫ d in T, f s d) (∫ d in T, f' s₀ d) s₀ := by
  have hs₀ := mem_of_mem_nhds hU
  have hm := deriv_measurable hT (mem_of_superset hU hf) (hd s₀ hs₀)
  refine ⟨?_, hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (mem_of_superset hU fun s hs => (hf s hs).aestronglyMeasurable hT) hi hm
    ((ae_restrict_iff' hT).mpr (.of_forall fun d hdT s hs => hb s hs d hdT)) hB
    ((ae_restrict_iff' hT).mpr (.of_forall fun d hdT s hs => hd s hs d hdT))⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
  have hdiff : IntegrableOn (fun d => f s d - f s₀ d) T := by
    refine Integrable.mono' (hB.mul_const |s - s₀|)
      (((hf s (hεU hs)).sub (hf s₀ hs₀)).aestronglyMeasurable hT)
      ((ae_restrict_iff' hT).mpr (.of_forall fun d hdT => ?_))
    exact (convex_ball s₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x (hεU hx) d hdT).hasDerivWithinAt) (fun x hx => hb x (hεU hx) d hdT)
      (Metric.mem_ball_self hε) hs
  exact (hdiff.add hi).congr (.of_forall fun d => by simp)

variable {U : Set ℝ} {s₀ : ℝ} {f f' : ℝ → ℝ → ℝ} {B : ℝ → ℝ}

/-- The conditions on a family `f s d` with derivative `f' s d` in `s`, for `s` in `U`. The
counterterm `P` describes the behaviour at `d = 0` and `Q` the behaviour at infinity. The bound `B`
is one integrable function for all `s` in `U`. -/
structure Family (U : Set ℝ) (f f' : ℝ → ℝ → ℝ) (P Q : Counter U) (B : ℝ → ℝ) : Prop where
  cont : ∀ s ∈ U, ContinuousOn (f s) (Ioi 0)
  deriv : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (fun s => f s d) (f' s d) s
  near : ∀ s ∈ U, ∀ d, 0 < d → d ≤ 1 → |f s d - P.dd s d| ≤ B d
  far : ∀ s ∈ U, ∀ d, 1 < d → |f s d - Q.dd s d| ≤ B d
  near' : ∀ s ∈ U, ∀ d, 0 < d → d ≤ 1 → |f' s d - P.mix s d| ≤ B d
  far' : ∀ s ∈ U, ∀ d, 1 < d → |f' s d - Q.mix s d| ≤ B d
  bound : IntegrableOn B (Ioi 0)

namespace Family
variable {P Q : Counter U}

theorem isLocal (h : Family U f f' P Q B) {s : ℝ} (hs : s ∈ U) : Local (f s) :=
  .of_continuousOn (h.cont s hs)

/-- The finite parts of a family exist. -/
theorem exists_part (h : Family U f f' P Q B) {s : ℝ} (hs : s ∈ U) :
    Part (f s) (P.val s) (Q.val s) (P.val s 1 - Q.val s 1 +
      (∫ d in Ioc 0 1, (f s d - P.dd s d)) + ∫ d in Ioi 1, (f s d - Q.dd s d)) := by
  have hl : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hr : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  refine (part_of (P.val_d s hs) (Q.val_d s hs) (P.dd_cont s hs) (Q.dd_cont s hs) ?_ ?_).2
  · exact Integrable.mono' (h.bound.mono_set hl)
      ((((h.cont s hs).sub (P.dd_cont s hs)).mono hl).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun d hd => h.near s hs d hd.1 hd.2))
  · exact Integrable.mono' (h.bound.mono_set hr)
      ((((h.cont s hs).sub (Q.dd_cont s hs)).mono hr).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun d hd => h.far s hs d hd))

/-- **Differentiation of a finite part.** The derivative is the finite part of the derivative, with
the differentiated counterterms. -/
theorem deriv_part (h : Family U f f' P Q B) (hU : U ∈ 𝓝 s₀) {F : ℝ → ℝ}
    (hF : ∀ s ∈ U, Part (f s) (P.val s) (Q.val s) (F s)) :
    Local (f' s₀) ∧ ∃ I, Part (f' s₀) (P.ds s₀) (Q.ds s₀) I ∧ HasDerivAt F I s₀ := by
  have hs₀ := mem_of_mem_nhds hU
  have hl : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hr : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have c₀ (s : ℝ) (hs : s ∈ U) : ContinuousOn (fun d => f s d - P.dd s d) (Ioc 0 1) :=
    ((h.cont s hs).sub (P.dd_cont s hs)).mono hl
  have c₁ (s : ℝ) (hs : s ∈ U) : ContinuousOn (fun d => f s d - Q.dd s d) (Ioi 1) :=
    ((h.cont s hs).sub (Q.dd_cont s hs)).mono hr
  obtain ⟨-, i₀, e₀⟩ := deriv_dominated measurableSet_Ioc
    (f' := fun s d => f' s d - P.mix s d) hU c₀
    (fun s hs d hd => (h.deriv s hs d hd.1).sub (P.dd_s s hs d hd.1))
    (fun s hs d hd => h.near' s hs d hd.1 hd.2) (h.bound.mono_set hl)
    (Integrable.mono' (h.bound.mono_set hl) ((c₀ s₀ hs₀).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun d hd => h.near s₀ hs₀ d hd.1 hd.2)))
  obtain ⟨-, i₁, e₁⟩ := deriv_dominated measurableSet_Ioi
    (f' := fun s d => f' s d - Q.mix s d) hU c₁
    (fun s hs d hd => (h.deriv s hs d (hr hd)).sub (Q.dd_s s hs d (hr hd)))
    (fun s hs d hd => h.far' s hs d hd) (h.bound.mono_set hr)
    (Integrable.mono' (h.bound.mono_set hr) ((c₁ s₀ hs₀).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun d hd => h.far s₀ hs₀ d hd)))
  obtain ⟨hL, hp⟩ := part_of (P.ds_d s₀ hs₀) (Q.ds_d s₀ hs₀) (P.mix_cont s₀ hs₀)
    (Q.mix_cont s₀ hs₀) i₀ i₁
  refine ⟨hL, _, hp, ?_⟩
  refine ((((P.val_s s₀ hs₀ 1 one_pos).sub (Q.val_s s₀ hs₀ 1 one_pos)).add e₀).add
    e₁).congr_of_eventuallyEq ?_
  filter_upwards [hU] with s hs
  exact (hF s hs).unique (h.exists_part hs)

/-- **The linear system for finite parts.** At the point `s₀` let the derivative of the family be
the sum of `c j * φ j` and of the derivative of `g` in `d`. Then the derivative of the finite part
`F` is the sum of `c j * I j`, plus the boundary term at infinity, minus the boundary term at zero.
Nothing is assumed on `c`, `φ` and `g` at other points. -/
theorem deriv_split {ι : Type*} [Fintype ι] (h : Family U f f' P Q B) (hU : U ∈ 𝓝 s₀)
    {F : ℝ → ℝ} (hF : ∀ s ∈ U, Part (f s) (P.val s) (Q.val s) (F s))
    {φ ζ κ : ι → ℝ → ℝ} {c I : ι → ℝ} {g : ℝ → ℝ} {g₀ g₁ : ℝ} (hφ : ∀ j, Local (φ j))
    (hI : ∀ j, Part (φ j) (ζ j) (κ j) (I j))
    (hg : ∀ d, 0 < d → HasDerivAt g (f' s₀ d - ∑ j, c j * φ j d) d)
    (h₀ : Tendsto (fun d => g d - P.ds s₀ d + ∑ j, c j * ζ j d) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (fun d => g d - Q.ds s₀ d + ∑ j, c j * κ j d) atTop (𝓝 g₁)) :
    HasDerivAt F (∑ j, c j * I j + g₁ - g₀) s₀ := by
  obtain ⟨hL, I', hI', hd⟩ := h.deriv_part hU hF
  rwa [hI'.unique (part_split hL hφ hI hg h₀ h₁)] at hd

end Family

/-- **Differentiation of a convergent inner integral.** At `s₀` let the derivative of `f s d` in
`s` be the sum of `c j * φ j` and of the derivative of `g` in `d`, where `g` tends to `g₀` at zero
and to `g₁` at infinity. -/
theorem deriv_integral {ι : Type*} [Fintype ι] (hU : U ∈ 𝓝 s₀)
    (hc : ∀ s ∈ U, ContinuousOn (f s) (Ioi 0)) (hi : IntegrableOn (f s₀) (Ioi 0))
    (hd : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (fun s => f s d) (f' s d) s)
    (hb : ∀ s ∈ U, ∀ d, 0 < d → |f' s d| ≤ B d) (hB : IntegrableOn B (Ioi 0))
    {φ : ι → ℝ → ℝ} {c : ι → ℝ} {g : ℝ → ℝ} {g₀ g₁ : ℝ}
    (hφ : ∀ j, IntegrableOn (φ j) (Ioi 0))
    (hg : ∀ d, 0 < d → HasDerivAt g (f' s₀ d - ∑ j, c j * φ j d) d)
    (h₀ : Tendsto g (𝓝[>] 0) (𝓝 g₀)) (h₁ : Tendsto g atTop (𝓝 g₁)) :
    HasDerivAt (fun s => ∫ d in Ioi 0, f s d)
      (∑ j, c j * (∫ d in Ioi 0, φ j d) + g₁ - g₀) s₀ := by
  obtain ⟨-, hi', h⟩ := deriv_dominated measurableSet_Ioi hU hc hd hb hB hi
  obtain ⟨hL, hp⟩ := part_integral hi'
  rwa [hp.unique (part_split hL (fun j => (part_integral (hφ j)).1)
    (fun j => (part_integral (hφ j)).2) hg (by simpa using h₀) (by simpa using h₁))] at h

/-- **The finite part at a simple pole.** The family `f s d` has a pole `r s / d` at `d = 0`, and
the members `φ j` have poles with residues `ρ j`. All finite parts are written as convergent
integrals, in which `r / (d * (d + 1))` has been subtracted. The bound is on the derivative after
the subtraction. In the boundary term at zero the logarithm of `g` cancels. -/
theorem deriv_pole {ι : Type*} [Fintype ι] (hU : U ∈ 𝓝 s₀) {r r' : ℝ → ℝ}
    (hr : ∀ s ∈ U, HasDerivAt r (r' s) s) (hc : ∀ s ∈ U, ContinuousOn (f s) (Ioi 0))
    (hi : IntegrableOn (fun d => f s₀ d - r s₀ / (d * (d + 1))) (Ioi 0))
    (hd : ∀ s ∈ U, ∀ d, 0 < d → HasDerivAt (fun s => f s d) (f' s d) s)
    (hb : ∀ s ∈ U, ∀ d, 0 < d → |f' s d - r' s / (d * (d + 1))| ≤ B d)
    (hB : IntegrableOn B (Ioi 0)) {φ : ι → ℝ → ℝ} {c ρ : ι → ℝ} {g : ℝ → ℝ} {g₀ g₁ : ℝ}
    (hφ : ∀ j, IntegrableOn (fun d => φ j d - ρ j / (d * (d + 1))) (Ioi 0))
    (hg : ∀ d, 0 < d → HasDerivAt g (f' s₀ d - ∑ j, c j * φ j d) d)
    (h₀ : Tendsto (fun d => g d - (r' s₀ - ∑ j, c j * ρ j) * log d) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto g atTop (𝓝 g₁)) :
    HasDerivAt (fun s => ∫ d in Ioi 0, (f s d - r s / (d * (d + 1))))
      (∑ j, c j * (∫ d in Ioi 0, (φ j d - ρ j / (d * (d + 1)))) + g₁ - g₀) s₀ := by
  have hm (a : ℝ) : ContinuousOn (fun d : ℝ => a / (d * (d + 1))) (Ioi 0) := by
    refine continuousOn_const.div (by fun_prop) fun d hd => ?_
    have : 0 < d := hd
    positivity
  obtain ⟨-, hi', h⟩ := deriv_dominated measurableSet_Ioi
    (f' := fun s d => f' s d - r' s / (d * (d + 1))) hU (fun s hs => (hc s hs).sub (hm (r s)))
    (fun s hs d hdT => (hd s hs d hdT).sub ((hr s hs).div_const _)) hb hB hi
  obtain ⟨hL, hp⟩ := part_pole hi'
  refine h.congr_deriv (hp.unique (part_split hL (fun j => (part_pole (hφ j)).1)
    (fun j => (part_pole (hφ j)).2) hg (h₀.congr fun d => ?_) (by simpa using h₁)))
  rw [sub_mul, Finset.sum_mul]
  simp only [mul_assoc]
  ring

/-- The inner integral over `t > s` as an integral over `d > 0`. -/
theorem inner_shift (h : ℝ → ℝ) (s : ℝ) : ∫ t in Ioi s, h t = ∫ d in Ioi 0, h (s + d) := by
  have e := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (measurableEmbedding_addLeft s) h (Ioi s)
  rw [← e]
  congr 2
  ext d
  simp

end Inner
end
end QED.ChainPilot.Twin.Space
