/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyGrowth
public import QED.FourLoop.SetOneD.CopySplit
public import QED.FourLoop.SetOneD.Reduced
public import QED.FourLoop.SetOneD.ShiftValue
public import QED.FourLoop.SetOneD.ValueLimit

/-!
# The photon-parameter form and the flavours from the bounds at electron mass one

Under the bounds `Remainders`, the photon-parameter form of the polarization holds with one
integrable majorant (`parameterGoal`), and the polarization without photon regulators is the
function of the electron plus the two copies, with powers of the logarithm of the squared mass
(`flavourGoal`).
-/

@[expose] public section

open MeasureTheory Set Filter QED.WickModel QED.OrderNine QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop.Copies

noncomputable section

variable {φ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x s : ℝ} {X : Params}

/-! ### The majorant of a copy -/

theorem ae_fst {P : ℝ → Prop} (h : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), P a) :
    ∀ᵐ t ∂volume.restrict quadrant, P t.1 := by
  rw [quadrant_measure]
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem ae_snd {P : ℝ → Prop} (h : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), P a) :
    ∀ᵐ t ∂volume.restrict quadrant, P t.2 := by
  rw [quadrant_measure]
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem ae_scale {P : ℝ × ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict quadrant, P t) (hx : 0 < x) :
    ∀ᵐ t ∂volume.restrict quadrant, P (x * t.1, x * t.2) := by
  rw [ae_restrict_iff' quadrant_measurable] at h ⊢
  have hq : QuasiMeasurePreserving (fun t : ℝ × ℝ => x • t) volume volume :=
    ⟨measurable_const_smul x, by
      rw [Measure.map_addHaar_smul _ hx.ne']
      exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [hq.ae h] with t ht hm
  exact ht ⟨mul_pos hx hm.1, mul_pos hx hm.2⟩

theorem parts_le {R q q' u v B A m R' p p' B' A' : ℝ} (h1 : |R| ≤ R') (h2 : |q| ≤ p)
    (h3 : |q'| ≤ p') (h4 : |B| ≤ B') (h5 : |A| ≤ A') :
    |R - 1 / 2 * (u * q' + q * v) + B * (u * v) + A * m| ≤
      R' + 1 / 2 * (|u| * p' + p * |v|) + B' * (|u| * |v|) + A' * |m| := by
  have k1 : |u * q'| ≤ |u| * p' := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have k2 : |q * v| ≤ p * |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have k3 : |B * (u * v)| ≤ B' * (|u| * |v|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have k4 : |A * m| ≤ A' * |m| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, h1.1, h1.2]

/-- **One integrable majorant for the density of a copy.** -/
theorem copy_major (h : Remainders φ G g) (hx : 0 < x) :
    ∃ H : ℝ × ℝ → ℝ, IntegrableOn H quadrant ∧ ∀ᵐ t ∂volume.restrict quadrant,
      ContinuousOn (copyDensity x t) (Ioi 0) ∧
      ∀ s, 0 < s → |copyDensity x t s| ≤ √s * H t := by
  obtain ⟨C₁, h1⟩ := noneStatement 1 (Or.inl rfl)
  obtain ⟨C₂, h2⟩ := noneStatement 2 (Or.inr rfl)
  have d := (shiftDiff_integral h hx).1
  have da : IntegrableOn (fun a => |shiftDiff x a|) (Ioi 0) := d.abs
  have m := (shiftTwoDiff_integral h hx).1
  have hg : IntegrableOn g (Ioi 0) := h.one.major
  have i1 := Integrable.add (quadrant_mul da hg).1 (quadrant_mul hg da).1
  refine ⟨fun t => G t + 1 / 2 * (|shiftDiff x t.1| * g t.2 + g t.1 * |shiftDiff x t.2|) +
    C₂ * (|shiftDiff x t.1| * |shiftDiff x t.2|) + C₁ * |shiftTwoDiff φ x t|,
    ((h.two.major.add (i1.const_mul (1 / 2))).add ((quadrant_mul da da).1.const_mul C₂)).add
      (m.abs.const_mul C₁), ?_⟩
  filter_upwards [h.two.bound, ae_fst h.one.bound, ae_snd h.one.bound,
    ae_restrict_mem quadrant_measurable] with t b1 b2 b3 ht
  have e : copyDensity x t = fun s => restTwo φ t s -
      1 / 2 * (shiftDiff x t.1 * restOne t.2 s + restOne t.1 s * shiftDiff x t.2) +
      nonePart 2 s * (shiftDiff x t.1 * shiftDiff x t.2) + nonePart 1 s * shiftTwoDiff φ x t :=
    funext fun s => copyDensity_eq φ hx ht s
  rw [e]
  constructor
  · have c1 : ContinuousOn (restTwo φ t) (Ioi 0) := fun s hs =>
      (b1 s hs).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn (restOne t.1) (Ioi 0) := fun s hs =>
      (b2 s hs).1.continuousAt.continuousWithinAt
    have c3 : ContinuousOn (restOne t.2) (Ioi 0) := fun s hs =>
      (b3 s hs).1.continuousAt.continuousWithinAt
    have c4 : ContinuousOn (nonePart 1) (Ioi 0) := fun s hs =>
      (h1 s hs).1.continuousAt.continuousWithinAt
    have c5 : ContinuousOn (nonePart 2) (Ioi 0) := fun s hs =>
      (h2 s hs).1.continuousAt.continuousWithinAt
    exact ((c1.sub (((c3.const_mul _).add (c2.mul_const _)).const_mul _)).add
      (c5.mul_const _)).add (c4.mul_const _)
  · intro s hs
    obtain ⟨-, b1, -⟩ := b1 s hs
    obtain ⟨-, b2, -⟩ := b2 s hs
    obtain ⟨-, b3, -⟩ := b3 s hs
    obtain ⟨-, h1, -⟩ := h1 s hs
    obtain ⟨-, h2, -⟩ := h2 s hs
    exact (parts_le b1 b2 b3 h2 h1).trans_eq (by ring)

/-! ### The density with all flavours -/

/-- The polarization without photon regulators, as an integral over the photon parameters. -/
def decoupled (X : Params) (s : ℝ) : ℝ := ∫ t in quadrant, loopDensity X t s

/-- **The photon-parameter form** with one integrable majorant. -/
theorem parameterForm (h : Remainders φ G g)
    (hX : Regulated X) : ParameterForm regulatedPol decoupled X := by
  have hM (f : Fields) : 0 < relMass X f ^ 2 := pow_pos (mass_pos hX f) 2
  have hM1 (f : Fields) : 1 ≤ relMass X f ^ 2 := one_le_pow₀ (relMass_ge hX f)
  choose H hH hb using fun f => copy_major h (hM f)
  have split := splitFlavours X hX
  let W (f : Fields) (s : ℝ) (t : ℝ × ℝ) : ℝ := (relMass X f ^ 2) ^ 2 *
    copyDensity (relMass X f ^ 2) (relMass X f ^ 2 * t.1, relMass X f ^ 2 * t.2)
      (s / relMass X f ^ 2)
  have hW (f : Fields) (s : ℝ) (hs : 0 < s) : IntegrableOn (W f s) quadrant :=
    (scale_two (copy_value h (hM f) (div_pos hs (hM f))).1 (hM f)).1
  refine ⟨loopDensity X, fun t => ∑ f, |(flavors X).coeff f| * ((relMass X f ^ 2) ^ 2 *
    H f (relMass X f ^ 2 * t.1, relMass X f ^ 2 * t.2)), 1, 1 / 2, by norm_num,
    integrable_finsetSum _ fun f _ => (scale_two (hH f) (hM f)).1.const_mul _, fun s hs => ?_, ?_,
    fun a b h0 h1 h2 s hs => (Euclid.euclideanForm X hX a b h0 h1 h2 s hs).2, fun s _ => rfl⟩
  · have hi : IntegrableOn (fun t => ∑ f, (flavors X).coeff f * W f s t) quadrant :=
      integrable_finsetSum _ fun f _ => (hW f s hs).const_mul _
    exact (hi.congr ((ae_restrict_mem quadrant_measurable).mono fun t ht =>
      (split t ht s hs).symm)).aestronglyMeasurable
  · filter_upwards [ae_all_iff.mpr fun f => ae_scale (hb f) (hM f),
      ae_restrict_mem quadrant_measurable] with t b ht
    constructor
    · refine ContinuousOn.congr (f := fun s => ∑ f, (flavors X).coeff f * W f s t) ?_
        fun s hs => split t ht s hs
      refine continuousOn_finsetSum _ fun f _ => ContinuousOn.const_mul (ContinuousOn.const_mul
        ?_ _) _
      exact (b f).1.comp (continuousOn_id.div_const _) fun s hs => div_pos hs (hM f)
    · intro s hs
      rw [split t ht s hs, one_mul, ← Real.sqrt_eq_rpow, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
      have b1 := (b f).2 _ (div_pos hs (hM f))
      have hp : 0 < √(s / relMass X f ^ 2) := Real.sqrt_pos.mpr (div_pos hs (hM f))
      have b2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans b1) hp
      have b3 : √(s / relMass X f ^ 2) ≤ √(1 + s) :=
        Real.sqrt_le_sqrt ((div_le_self hs.le (hM1 f)).trans (by linarith))
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos (hM f) 2)]
      calc _ ≤ |(flavors X).coeff f| * ((relMass X f ^ 2) ^ 2 * (√(1 + s) *
            H f (relMass X f ^ 2 * t.1, relMass X f ^ 2 * t.2))) := by
            gcongr
            exact b1.trans (mul_le_mul_of_nonneg_right b3 b2)
        _ = _ := by ring

theorem decoupledPol_value (h : Remainders φ G g)
    (hX : Regulated X) (hs : 0 < s) : decoupledPol X s = decoupled X s :=
  decoupledPol_eq valueStatement
    (photonLimit_of_parameterForm fun _ hX => parameterForm h hX) hX hs

/-- **The photon-parameter form from the bounds at electron mass one.** -/
theorem parameterGoal : ParameterGoal := by
  intro φ G g h X hX
  obtain ⟨B, m, C, r, h1, h2, h3, h4, h5, h6⟩ := parameterForm h hX
  exact ⟨B, m, C, r, h1, h2, h3, h4, h5, fun s hs =>
    (decoupledPol_value h hX hs).trans (h6 s hs)⟩

/-- **The flavours from the bounds at electron mass one.** -/
theorem flavourGoal : FlavourGoal := by
  intro φ G g h
  refine ⟨fun X hX s hs => ?_, powerBound h⟩
  have hM (f : Fields) : 0 < relMass X f ^ 2 := pow_pos (mass_pos hX f) 2
  have hv (f : Fields) := scale_two (copy_value h (hM f) (div_pos hs (hM f))).1 (hM f)
  have key : decoupled X s = ∑ f, (flavors X).coeff f *
      copy (parts φ) (relMass X f ^ 2) s := by
    rw [decoupled, setIntegral_congr_fun quadrant_measurable fun t ht =>
      splitFlavours X hX t ht s hs, integral_finsetSum _ fun f _ => (hv f).1.const_mul _]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_const_mul, (hv f).2, (copyIntegral φ G g h _ (hM f) _ (div_pos hs (hM f))).2]
    rfl
  obtain ⟨c0, c1, c2⟩ := DressedLoop.Flavour.coeffs X
  obtain ⟨m0, m1, m2⟩ := DressedLoop.Flavour.masses X
  rw [decoupledPol_value h hX hs, key, DressedLoop.Flavour.sum_flavors, c0, c1, c2]
  simp only [relMass, m0, m1, m2, div_pow]
  rw [div_self (pow_ne_zero 2 hX.hm.ne'), one_mul]
  simp only [copy, Real.log_one, div_one, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]

end

end QED.FourLoop.QuenchedLoop.Copies
end
