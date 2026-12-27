/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOne.DispSpectrum
public import QED.ChainProof.RepsIntBBFactors

/-!
# Spectral scalars at complex invariants

At fixed `ε` with `0 < ε ≤ 1` a spectral scalar extends from real invariants to a holomorphic
function on the half-plane `Im S < ε`, with the same polynomial growth. The two scalars of a
spectral pair give the extension of its tensor to complex momenta.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainPilot.Spectral QED.ChainPilot.Dispersion
open QED.ChainProof.RepsIntBB

namespace QED.FourLoop.DressedLoop.Nest

noncomputable section

/-- The half-plane of invariants on which the spectral denominators at `ε` do not vanish. -/
def below (ε : ℝ) : Set ℂ := {S | S.im < ε}

theorem isOpen_below (ε : ℝ) : IsOpen (below ε) := isOpen_lt continuous_im continuous_const

/-- A holomorphic extension of the scalar `f` to the half-plane, with growth of degree `n`. -/
structure Extends (ε : ℝ) (n : ℕ) (f : ℝ → ℂ) (g : ℂ → ℂ) : Prop where
  real : ∀ s : ℝ, g s = f s
  diff : DifferentiableOn ℂ g (below ε)
  bound : ∃ C, 0 ≤ C ∧ ∀ S ∈ below ε, ‖g S‖ ≤ C * (1 + ‖S‖) ^ n

/-! ### One spectral denominator -/

/-- The spectral denominator at a complex invariant. -/
def denS (M x ε : ℝ) (S : ℂ) : ℂ := (M : ℂ) ^ 2 + (x * (1 - x) : ℝ) * S - (ε : ℂ) * I

theorem denS_real (M x ε s : ℝ) : denS M x ε s = den M x ε s := by
  unfold denS den WickModel.vacuumPolarizationFeynmanMass
  push_cast
  ring

theorem denS_lower {M x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) {S : ℂ} (hS : S ∈ below ε) :
    ε / 2 ≤ ‖denS M x ε S‖ := by
  have h1 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  have h2 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have h3 := neg_im_le_norm (denS M x ε S)
  have h4 : (denS M x ε S).im = x * (1 - x) * S.im - ε := by
    simp only [denS, ← ofReal_pow, sub_im, add_im, ofReal_im, im_ofReal_mul, I_im]
    ring
  have h5 : S.im < ε := hS
  have h6 : x * (1 - x) * S.im ≤ x * (1 - x) * ε := mul_le_mul_of_nonneg_left h5.le h1.le
  nlinarith

theorem denS_ne {M x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) {S : ℂ} (hS : S ∈ below ε) :
    denS M x ε S ≠ 0 :=
  norm_pos_iff.1 ((half_pos hε).trans_le (denS_lower hx hε hS))

theorem inv_denS {M x ε : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) {S : ℂ} (hS : S ∈ below ε)
    (r : ℕ) : ‖(denS M x ε S ^ r)⁻¹‖ ≤ (2 / ε) ^ r := by
  rw [← inv_pow, norm_pow, norm_inv]
  refine pow_le_pow_left₀ (by positivity) ?_ r
  rw [← inv_div]
  exact inv_anti₀ (by positivity) (denS_lower hx hε hS)

theorem hasDerivAt_denS (M x ε : ℝ) (S : ℂ) :
    HasDerivAt (denS M x ε) (x * (1 - x) : ℝ) S := by
  have h := (((hasDerivAt_id S).const_mul ((x * (1 - x) : ℝ) : ℂ)).const_add
    ((M : ℂ) ^ 2)).sub_const ((ε : ℂ) * I)
  rw [mul_one] at h
  exact h

/-! ### One spectral integral -/

section Atom
variable {m : ℝ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (d : Density m ν) (r : ℕ)

/-- The spectral integrand at a complex invariant. -/
def lineS (ε : ℝ) (S : ℂ) (t : Ω) : ℂ := d.w ε t * (denS (d.M t) (d.x t) ε S ^ r)⁻¹

/-- Its derivative in the invariant. -/
def slopeS (ε : ℝ) (S : ℂ) (t : Ω) : ℂ :=
  d.w ε t * (-(r * denS (d.M t) (d.x t) ε S ^ (r - 1) * (d.x t * (1 - d.x t) : ℝ)) /
    (denS (d.M t) (d.x t) ε S ^ r) ^ 2)

theorem measurable_denS (ε : ℝ) (S : ℂ) : Measurable fun t => denS (d.M t) (d.x t) ε S := by
  have := d.mass
  have := d.arg
  unfold denS
  fun_prop

theorem norm_slopeS {ε : ℝ} (hε : 0 < ε) {S : ℂ} (hS : S ∈ below ε) {t : Ω}
    (hx : d.x t ∈ Ioo (0 : ℝ) 1) :
    ‖slopeS d r ε S t‖ ≤ ‖d.w ε t‖ * (r * (2 / ε) ^ (r + 1)) := by
  rw [slopeS, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases r with _ | r
  · simp
  have hne := denS_ne (M := d.M t) hx hε hS
  have e : -(((r + 1 : ℕ) : ℂ) * denS (d.M t) (d.x t) ε S ^ (r + 1 - 1) *
      (d.x t * (1 - d.x t) : ℝ)) / (denS (d.M t) (d.x t) ε S ^ (r + 1)) ^ 2 =
      -(((r + 1 : ℕ) : ℂ) * (d.x t * (1 - d.x t) : ℝ) *
        (denS (d.M t) (d.x t) ε S ^ (r + 2))⁻¹) := by
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_natCast, norm_real, Real.norm_eq_abs]
  have h1 : 0 < d.x t * (1 - d.x t) := mul_pos hx.1 (by linarith [hx.2])
  have h2 : |d.x t * (1 - d.x t)| ≤ 1 := by
    rw [abs_of_pos h1]
    nlinarith [sq_nonneg (d.x t - 1 / 2)]
  calc _ ≤ ((r + 1 : ℕ) : ℝ) * 1 * (2 / ε) ^ (r + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (inv_denS hx hε hS _)
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_one]

theorem hasDerivAt_lineS {ε : ℝ} (hε : 0 < ε) {S : ℂ} (hS : S ∈ below ε) {t : Ω}
    (hx : d.x t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun S => lineS d r ε S t) (slopeS d r ε S t) S :=
  (((hasDerivAt_denS (d.M t) (d.x t) ε S).pow r).inv
    (pow_ne_zero _ (denS_ne hx hε hS))).const_mul _

theorem integrable_lineS {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) {S : ℂ} (hS : S ∈ below ε) :
    Integrable (lineS d r ε S) ν := by
  have hw := d.weight_integrable hε h1
  refine (hw.norm.mul_const ((2 / ε) ^ r)).mono' (hw.aestronglyMeasurable.mul
    ((measurable_denS d ε S).pow_const r).inv.aestronglyMeasurable) ?_
  filter_upwards [d.mem] with t hx
  rw [lineS, norm_mul]
  exact mul_le_mul_of_nonneg_left (inv_denS hx hε hS r) (norm_nonneg _)

theorem extends_atom {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    Extends ε 0 (d.val r ε) fun S => ∫ t, lineS d r ε S t ∂ν := by
  have hw := d.weight_integrable hε h1
  refine ⟨fun s => ?_, fun S hS => ?_, ∫ t, ‖d.w ε t‖ * (2 / ε) ^ r ∂ν, ?_, fun S hS => ?_⟩
  · simp only [Density.val, Density.line, lineS, denS_real]
  · have hm : AEStronglyMeasurable (slopeS d r ε S) ν := by
      have h2 := measurable_denS d ε S
      have h3 := d.arg
      refine hw.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
      fun_prop
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := lineS d r ε)
      (F' := slopeS d r ε) (x₀ := S) (s := below ε)
      (bound := fun t => ‖d.w ε t‖ * (r * (2 / ε) ^ (r + 1)))
      ((isOpen_below ε).mem_nhds hS) ?_ (integrable_lineS d r hε h1 hS) hm ?_
      (hw.norm.mul_const _) ?_).2
    · exact h.differentiableAt.differentiableWithinAt
    · filter_upwards [(isOpen_below ε).mem_nhds hS] with W hW
      exact (integrable_lineS d r hε h1 hW).aestronglyMeasurable
    · filter_upwards [d.mem] with t hx W hW using norm_slopeS d r hε hW hx
    · filter_upwards [d.mem] with t hx W hW using hasDerivAt_lineS d r hε hW hx
  · exact integral_nonneg fun t => by positivity
  · rw [pow_zero, mul_one]
    refine norm_integral_le_of_norm_le (hw.norm.mul_const _) ?_
    filter_upwards [d.mem] with t hx
    rw [lineS, norm_mul]
    exact mul_le_mul_of_nonneg_left (inv_denS hx hε hS r) (norm_nonneg _)

end Atom

/-! ### Sums of spectral integrals -/

theorem Extends.mono {ε : ℝ} {n k : ℕ} {f : ℝ → ℂ} {g : ℂ → ℂ} (h : Extends ε n f g)
    (hk : n ≤ k) : Extends ε k f g := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨h.real, h.diff, C, hC, fun S hS => (hb S hS).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg S]) hk) hC

/-- **A spectral scalar extends to complex invariants** with the growth of its degree. -/
theorem exists_extends {m : ℝ} {n : ℕ} {F : Scalar} (h : Series m n F) {ε : ℝ} (hε : 0 < ε)
    (h1 : ε ≤ 1) : ∃ g, Extends ε n (F ε) g := by
  induction h with
  | @atom Ω _ ν _ d r j hj =>
    have h := extends_atom d r hε h1
    obtain ⟨C, hC, hb⟩ := h.bound
    refine ⟨fun S => S ^ j * ∫ t, lineS d r ε S t ∂ν, Extends.mono ⟨fun s => ?_, ?_, C, hC, ?_⟩ hj⟩
    · rw [h.real, power]
    · exact (differentiable_id.pow j).differentiableOn.mul h.diff
    · intro S hS
      have h2 := hb S hS
      rw [pow_zero, mul_one] at h2
      rw [norm_mul, norm_pow, mul_comm C]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j) h2 (norm_nonneg _)
        (by positivity)
  | add _ _ i k =>
    obtain ⟨f, hf⟩ := i
    obtain ⟨g, hg⟩ := k
    obtain ⟨A, hA, ha⟩ := hf.bound
    obtain ⟨B, hB, hb⟩ := hg.bound
    refine ⟨fun S => f S + g S, fun s => by rw [hf.real, hg.real], hf.diff.add hg.diff, A + B,
      by positivity, fun S hS => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (ha S hS) (hb S hS)
  | @scale F c _ _ i =>
    obtain ⟨f, hf⟩ := i
    obtain ⟨A, hA, ha⟩ := hf.bound
    refine ⟨fun S => c ε * f S, fun s => by rw [hf.real], hf.diff.const_mul _, ‖c ε‖ * A,
      by positivity, fun S hS => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha S hS) (norm_nonneg _)
  | congr _ he i =>
    obtain ⟨f, hf⟩ := i
    exact ⟨f, fun s => by rw [hf.real, he.1 ε hε h1], hf.diff, hf.bound⟩

end

end QED.FourLoop.DressedLoop.Nest

end
