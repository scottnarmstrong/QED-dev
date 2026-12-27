/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Infinitesimal rotations have vanishing average

At fixed second momentum the rotations of the first momentum are vector fields in its polar angle
and in the relative azimuth. Multiplied by the density of the angles they are smooth and vanish on
the boundary, so the average of the corresponding divergence is zero. The rotations of the second
momentum follow by exchanging the two momenta.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace RotMean

/-! ### Integrals of derivatives over the box of angles -/

theorem angles_integral {D : ℝ × ℝ × ℝ → ℂ} (hD : Continuous D) :
    ∫ w in angles, D w = ∫ a in Icc 0 π, ∫ v in Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π, D (a, v) := by
  have h : IntegrableOn D angles := hD.continuousOn.integrableOn_compact angles_compact
  rw [angles, Measure.volume_eq_prod] at *
  exact setIntegral_prod _ h

/-- The integral of a derivative in the first angle. -/
theorem int_first {G D : ℝ × ℝ × ℝ → ℂ} (hD : Continuous D)
    (hd : ∀ a b c, HasDerivAt (fun a => G (a, b, c)) (D (a, b, c)) a)
    (h₀ : ∀ b c, G (0, b, c) = 0) (h₁ : ∀ b c, G (π, b, c) = 0) :
    ∫ w in angles, D w = 0 := by
  have h : IntegrableOn D angles := hD.continuousOn.integrableOn_compact angles_compact
  rw [angles, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [angles, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  obtain ⟨b, c⟩ := v
  have hc : Continuous fun a => D (a, b, c) := by fun_prop
  simp only [Pi.zero_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a b c)
      (hc.intervalIntegrable _ _), h₀, h₁, sub_zero]

/-- The integral of a derivative in the azimuth. -/
theorem int_last {G D : ℝ × ℝ × ℝ → ℂ} (hD : Continuous D)
    (hd : ∀ a b c, HasDerivAt (fun c => G (a, b, c)) (D (a, b, c)) c)
    (h₀ : ∀ a b, G (a, b, 0) = 0) (h₁ : ∀ a b, G (a, b, π) = 0) :
    ∫ w in angles, D w = 0 := by
  rw [angles_integral hD]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
  have hc : Continuous fun v : ℝ × ℝ => D (a, v) := by fun_prop
  have h : IntegrableOn (fun v : ℝ × ℝ => D (a, v)) (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [Pi.zero_apply]
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
  have hb : Continuous fun c => D (a, b, c) := by fun_prop
  simp only [Pi.zero_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hd a b c)
      (hb.intervalIntegrable _ _), h₀, h₁, sub_zero]

/-! ### Differentiation of functions of the letters -/

/-- Derivative of `2 k.l` in the first angle. -/
def slope (s t : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  2 * (√s * √t) * (-sin w.1 * cos w.2.1 + cos w.1 * sin w.2.1 * cos w.2.2)

/-- Derivative of `2 k.l` in the azimuth. -/
def turn (s t : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  2 * (√s * √t) * (-(sin w.1 * sin w.2.1 * sin w.2.2))

/-- `F` is differentiable in the first angle and the azimuth, with the partial derivatives `P` in
the letter `2 i k.n` and `Q` in the letter `2 k.l`. -/
structure Chain (s t : ℝ) (F P Q : Letters → ℂ) : Prop where
  cont : Continuous fun w => F (point s t w)
  contP : Continuous fun w => P (point s t w)
  contQ : Continuous fun w => Q (point s t w)
  first : ∀ a b c, HasDerivAt (fun a => F (point s t (a, b, c)))
    (P (point s t (a, b, c)) * (2 * Complex.I * ((√s * -sin a : ℝ) : ℂ)) +
      Q (point s t (a, b, c)) * (slope s t (a, b, c) : ℂ)) a
  last : ∀ a b c, HasDerivAt (fun c => F (point s t (a, b, c)))
    (Q (point s t (a, b, c)) * (turn s t (a, b, c) : ℂ)) c

theorem slope_cont (s t : ℝ) : Continuous (slope s t) := by unfold slope; fun_prop
theorem turn_cont (s t : ℝ) : Continuous (turn s t) := by unfold turn; fun_prop

/-- The integral of the divergence of a field times a function. -/
theorem flow {s t : ℝ} {F P Q : Letters → ℂ} (h : Chain s t F P Q) (k : ℂ)
    {u v du dv : ℝ × ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (hdu : Continuous du)
    (hdv : Continuous dv) (hu' : ∀ a b c, HasDerivAt (fun a => u (a, b, c)) (du (a, b, c)) a)
    (hv' : ∀ a b c, HasDerivAt (fun c => v (a, b, c)) (dv (a, b, c)) c)
    (u₀ : ∀ b c, u (0, b, c) = 0) (u₁ : ∀ b c, u (π, b, c) = 0)
    (v₀ : ∀ a b, v (a, b, 0) = 0) (v₁ : ∀ a b, v (a, b, π) = 0) {R : Letters → ℂ}
    (hR : ∀ w, (jacobian w : ℂ) * R (point s t w) =
      k * (((du w : ℂ) + (dv w : ℂ)) * F (point s t w) +
        (u w : ℂ) * (2 * Complex.I * ((√s * -sin w.1 : ℝ) : ℂ)) * P (point s t w) +
        ((u w : ℂ) * (slope s t w : ℂ) + (v w : ℂ) * (turn s t w : ℂ)) * Q (point s t w))) :
    mean R s t = 0 := by
  have hs := slope_cont s t
  have ht := turn_cont s t
  have c₁ : Continuous fun w : ℝ × ℝ × ℝ => (du w : ℂ) * F (point s t w) + (u w : ℂ) *
      (P (point s t w) * (2 * Complex.I * ((√s * -sin w.1 : ℝ) : ℂ)) +
        Q (point s t w) * (slope s t w : ℂ)) :=
    ((Complex.continuous_ofReal.comp hdu).mul h.cont).add ((Complex.continuous_ofReal.comp hu).mul
      ((h.contP.mul (by fun_prop)).add (h.contQ.mul (Complex.continuous_ofReal.comp hs))))
  have c₂ : Continuous fun w : ℝ × ℝ × ℝ => (dv w : ℂ) * F (point s t w) + (v w : ℂ) *
      (Q (point s t w) * (turn s t w : ℂ)) :=
    ((Complex.continuous_ofReal.comp hdv).mul h.cont).add ((Complex.continuous_ofReal.comp hv).mul
      (h.contQ.mul (Complex.continuous_ofReal.comp ht)))
  have i₁ := int_first (G := fun w => (u w : ℂ) * F (point s t w)) c₁
    (fun a b c => (hu' a b c).ofReal_comp.mul (h.first a b c)) (by simp [u₀]) (by simp [u₁])
  have i₂ := int_last (G := fun w => (v w : ℂ) * F (point s t w)) c₂
    (fun a b c => (hv' a b c).ofReal_comp.mul (h.last a b c)) (by simp [v₀]) (by simp [v₁])
  have hs := integral_add (c₁.continuousOn.integrableOn_compact (μ := volume) angles_compact)
    (c₂.continuousOn.integrableOn_compact (μ := volume) angles_compact)
  rw [i₁, i₂, add_zero] at hs
  rw [mean, integral_congr_ae (Eventually.of_forall hR), integral_const_mul]
  have he : ∫ w in angles, (((du w : ℂ) + (dv w : ℂ)) * F (point s t w) +
        (u w : ℂ) * (2 * Complex.I * ((√s * -sin w.1 : ℝ) : ℂ)) * P (point s t w) +
        ((u w : ℂ) * (slope s t w : ℂ) + (v w : ℂ) * (turn s t w : ℂ)) * Q (point s t w)) = 0 := by
    rw [← hs]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  rw [he, mul_zero, mul_zero]

/-! ### The three rotations of the first momentum -/

variable {s t : ℝ} {F P Q : Letters → ℂ}

theorem root {s : ℝ} (hs : 0 < s) : (s : ℂ) = (√s : ℂ) ^ 2 := by
  exact_mod_cast (sq_sqrt hs.le).symm

theorem unit (a : ℝ) : ((sin a : ℝ) : ℂ) ^ 2 + ((cos a : ℝ) : ℂ) ^ 2 = 1 := by
  exact_mod_cast sin_sq_add_cos_sq a

/-- The rotation in the plane of the fixed direction and the second momentum. -/
theorem plane₀ (ht : 0 < t) (h : Chain s t F P Q) :
    mean (fun x => (2 * x 2 + x 3 * x 4) * P x - (x 4 * x 2 - 2 * x 1 * x 3) * Q x) s t = 0 := by
  refine flow h (2 * Complex.I * (√t : ℂ))
    (u := fun w => sin w.1 ^ 2 * (sin w.2.1 ^ 3 * sin w.2.2 * cos w.2.2))
    (v := fun w => -(sin w.1 * cos w.1 * sin w.2.1 ^ 3) * sin w.2.2 ^ 2)
    (du := fun w => 2 * sin w.1 * cos w.1 * (sin w.2.1 ^ 3 * sin w.2.2 * cos w.2.2))
    (dv := fun w => -(sin w.1 * cos w.1 * sin w.2.1 ^ 3) * (2 * sin w.2.2 * cos w.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a b c => by simpa using ((hasDerivAt_sin a).pow 2).mul_const _)
    (fun a b c => by
      simpa using ((hasDerivAt_sin c).pow 2).const_mul (-(sin a * cos a * sin b ^ 3)))
    (by simp) (by simp) (by simp) (by simp) fun w => ?_
  have ha := unit w.1
  have hb := unit w.2.1
  have hc := unit w.2.2
  have hI := Complex.I_sq
  simp only [jacobian, point, slope, turn, Fin.isValue, Matrix.cons_val, root ht,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  generalize ((sin w.1 : ℝ) : ℂ) = A₁ at *
  generalize ((cos w.1 : ℝ) : ℂ) = A₂ at *
  generalize ((sin w.2.1 : ℝ) : ℂ) = B₁ at *
  generalize ((cos w.2.1 : ℝ) : ℂ) = B₂ at *
  generalize ((sin w.2.2 : ℝ) : ℂ) = C₁ at *
  generalize ((cos w.2.2 : ℝ) : ℂ) = C₂ at *
  generalize (√s : ℂ) = p
  generalize (√t : ℂ) = q
  generalize P _ = P'
  generalize Q _ = Q'
  linear_combination (A₁ ^ 2 * B₁ ^ 2 * C₁ * 4 * p * q * (A₂ * B₂ + A₁ * B₁ * C₂) * P') * hI -
    (4 * Complex.I * p * q ^ 2 * A₁ ^ 2 * B₁ ^ 2 * C₁ * A₂ * Q') * hb -
    (4 * Complex.I * p * q ^ 2 * A₁ ^ 2 * B₁ ^ 4 * C₁ * A₂ * Q') * hc

/-- The rotation in the plane of the fixed direction and the first momentum. -/
theorem plane₁ (hs : 0 < s) (h : Chain s t F P Q) :
    mean (fun x => (4 * x 0 + x 3 ^ 2) * P x - (2 * x 0 * x 4 - x 3 * x 2) * Q x +
      3 * x 3 * F x) s t = 0 := by
  refine flow h (2 * Complex.I * (√s : ℂ))
    (u := fun w => sin w.1 ^ 3 * (sin w.2.1 ^ 2 * sin w.2.2)) (v := fun _ => 0)
    (du := fun w => 3 * sin w.1 ^ 2 * cos w.1 * (sin w.2.1 ^ 2 * sin w.2.2)) (dv := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a b c => by simpa using ((hasDerivAt_sin a).pow 3).mul_const _)
    (fun a b c => hasDerivAt_const _ _)
    (by simp) (by simp) (by simp) (by simp) fun w => ?_
  have ha := unit w.1
  have hI := Complex.I_sq
  simp only [jacobian, point, slope, turn, Fin.isValue, Matrix.cons_val, root hs,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_zero]
  generalize ((sin w.1 : ℝ) : ℂ) = A₁ at *
  generalize ((cos w.1 : ℝ) : ℂ) = A₂ at *
  generalize ((sin w.2.1 : ℝ) : ℂ) = B₁ at *
  generalize ((cos w.2.1 : ℝ) : ℂ) = B₂ at *
  generalize ((sin w.2.2 : ℝ) : ℂ) = C₁ at *
  generalize ((cos w.2.2 : ℝ) : ℂ) = C₂ at *
  generalize (√s : ℂ) = p
  generalize (√t : ℂ) = q
  generalize P _ = P'
  generalize Q _ = Q'
  linear_combination (4 * p ^ 2 * A₁ ^ 2 * B₁ ^ 2 * C₁ * P') * hI +
    (4 * p ^ 2 * A₁ ^ 2 * B₁ ^ 2 * C₁ * Complex.I ^ 2 * P' +
      4 * Complex.I * p ^ 2 * q * A₁ ^ 2 * B₁ ^ 2 * C₁ * B₂ * Q') * ha

/-- The rotation in the plane of the two momenta. -/
theorem plane₂ (hs : 0 < s) (ht : 0 < t) (h : Chain s t F P Q) :
    mean (fun x => (2 * x 0 * x 4 - x 3 * x 2) * P x + (4 * x 0 * x 1 - x 2 ^ 2) * Q x -
      3 * x 2 * F x) s t = 0 := by
  refine flow h (2 * ((√s : ℂ) * (√t : ℂ)))
    (u := fun w => sin w.1 ^ 2 * (-sin w.1 * cos w.2.1 + cos w.1 * (sin w.2.1 * cos w.2.2)) *
      (sin w.2.1 ^ 2 * sin w.2.2))
    (v := fun w => -(sin w.1 * sin w.2.1 ^ 3) * sin w.2.2 ^ 2)
    (du := fun w => (2 * sin w.1 * cos w.1 *
        (-sin w.1 * cos w.2.1 + cos w.1 * (sin w.2.1 * cos w.2.2)) + sin w.1 ^ 2 *
        (-cos w.1 * cos w.2.1 + -sin w.1 * (sin w.2.1 * cos w.2.2))) *
      (sin w.2.1 ^ 2 * sin w.2.2))
    (dv := fun w => -(sin w.1 * sin w.2.1 ^ 3) * (2 * sin w.2.2 * cos w.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun a b c => by simpa using (((hasDerivAt_sin a).pow 2).mul
      (((hasDerivAt_sin a).neg.mul_const (cos b)).add
        ((hasDerivAt_cos a).mul_const (sin b * cos c)))).mul_const (sin b ^ 2 * sin c))
    (fun a b c => by
      simpa using ((hasDerivAt_sin c).pow 2).const_mul (-(sin a * sin b ^ 3)))
    (by simp) (by simp) (by simp) (by simp) fun w => ?_
  have ha := unit w.1
  have hb := unit w.2.1
  have hc := unit w.2.2
  simp only [jacobian, point, slope, turn, Fin.isValue, Matrix.cons_val, root hs, root ht,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  generalize ((sin w.1 : ℝ) : ℂ) = A₁ at *
  generalize ((cos w.1 : ℝ) : ℂ) = A₂ at *
  generalize ((sin w.2.1 : ℝ) : ℂ) = B₁ at *
  generalize ((cos w.2.1 : ℝ) : ℂ) = B₂ at *
  generalize ((sin w.2.2 : ℝ) : ℂ) = C₁ at *
  generalize ((cos w.2.2 : ℝ) : ℂ) = C₂ at *
  generalize (√s : ℂ) = p
  generalize (√t : ℂ) = q
  generalize P _ = P'
  generalize Q _ = Q'
  generalize F _ = F'
  linear_combination (-(4 * Complex.I * p ^ 2 * q * A₁ ^ 2 * B₁ ^ 2 * C₁ * B₂ * P') -
      4 * p ^ 2 * q ^ 2 * A₁ ^ 2 * B₁ ^ 2 * C₁ * (B₂ ^ 2 + B₁ ^ 2 * C₂ ^ 2) * Q' -
      4 * p * q * A₁ * B₁ ^ 3 * C₁ * C₂ * F') * ha -
    (4 * p ^ 2 * q ^ 2 * A₁ ^ 2 * B₁ ^ 2 * C₁ * Q') * hb -
    (4 * p ^ 2 * q ^ 2 * A₁ ^ 2 * B₁ ^ 4 * C₁ * Q') * hc

/-! ### Powers of the lines -/

theorem letter_first (s t a b c : ℝ) : HasDerivAt (fun a => point s t (a, b, c) 3)
    (2 * Complex.I * ((√s * -sin a : ℝ) : ℂ)) a := by
  simpa only [point, Fin.isValue, Matrix.cons_val] using
    (((hasDerivAt_cos a).const_mul (√s)).ofReal_comp.const_mul (2 * Complex.I))

theorem inner_first (s t a b c : ℝ) : HasDerivAt (fun a => point s t (a, b, c) 2)
    (slope s t (a, b, c) : ℂ) a := by
  simpa only [point, slope, Fin.isValue, Matrix.cons_val, mul_assoc] using
    ((((hasDerivAt_cos a).mul_const (cos b)).fun_add
      ((hasDerivAt_sin a).mul_const (sin b * cos c))).const_mul (2 * (√s * √t))).ofReal_comp

theorem inner_last (s t a b c : ℝ) : HasDerivAt (fun c => point s t (a, b, c) 2)
    (turn s t (a, b, c) : ℂ) c := by
  have h := ((((hasDerivAt_cos c).const_mul (sin a * sin b)).const_add
      (cos a * cos b)).const_mul (2 * (√s * √t))).ofReal_comp
  simpa only [point, turn, Fin.isValue, Matrix.cons_val, mul_neg] using h

theorem lineC_first (s t a b c : ℝ) : HasDerivAt (fun a => lineC (point s t (a, b, c)))
    ((slope s t (a, b, c) : ℂ) + 2 * Complex.I * ((√s * -sin a : ℝ) : ℂ)) a := by
  have h := (((inner_first s t a b c).const_add ((s : ℂ) + t)).add
    (letter_first s t a b c)).add_const (point s t (a, b, c) 4)
  exact h

theorem lineC_last (s t a b c : ℝ) : HasDerivAt (fun c => lineC (point s t (a, b, c)))
    (turn s t (a, b, c) : ℂ) c := by
  have h := (((inner_last s t a b c).const_add ((s : ℂ) + t)).add_const
    (point s t (a, b, c) 3)).add_const (point s t (a, b, c) 4)
  exact h

theorem zpow_neg_deriv {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (h : f x ≠ 0)
    (n : ℤ) : HasDerivAt (fun y => f y ^ (-n)) (-(n : ℂ) * f x ^ (-(n + 1)) * f') x := by
  have := (hasDerivAt_zpow (-n) _ (.inl h)).comp x hf
  rwa [Int.cast_neg, ← neg_add'] at this

/-- The derivatives of the products of powers of the lines. -/
theorem power_chain (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (i j k : ℤ) :
    Chain s t (power i j k)
      (fun x => -(i : ℂ) * power (i + 1) j k x + -(k : ℂ) * power i j (k + 1) x)
      (fun x => -(k : ℂ) * power i j (k + 1) x) := by
  have p₀ := power_cont hs ht h i j k
  have p₁ := power_cont hs ht h (i + 1) j k
  have p₂ := power_cont hs ht h i j (k + 1)
  refine ⟨p₀, by fun_prop, by fun_prop, fun a b c => ?_, fun a b c => ?_⟩
  · have hA := zpow_neg_deriv (f := fun a => lineA (point s t (a, b, c)))
      ((letter_first s t a b c).const_add (s : ℂ)) (lineA_ne hs t _) i
    have hC := zpow_neg_deriv (lineC_first s t a b c) (lineC_ne hs ht h _) k
    refine ((hA.mul_const (lineB (point s t (a, b, c)) ^ (-j))).fun_mul hC).congr_deriv ?_
    simp only [power]
    ring
  · have hC := zpow_neg_deriv (lineC_last s t a b c) (lineC_ne hs ht h _) k
    refine (hC.const_mul (lineA (point s t (a, b, c)) ^ (-i) *
      lineB (point s t (a, b, c)) ^ (-j))).congr_deriv ?_
    simp only [power]
    ring

/-! ### Exchange of the two momenta -/

/-- The letters with the two momenta exchanged. -/
def flip (x : Letters) : Letters := ![x 1, x 0, x 2, x 4, x 3]

/-- Exchange of the two polar angles. -/
def turnover : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ))).trans MeasurableEquiv.prodAssoc

theorem turnover_apply (a b c : ℝ) : turnover (a, b, c) = (b, a, c) := rfl

theorem turnover_measure : MeasurePreserving turnover :=
  ((MeasurePreserving.symm _ (measurePreserving_prodAssoc volume volume volume)).trans
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))).trans
      (measurePreserving_prodAssoc volume volume volume)

theorem mean_flip (F : Letters → ℂ) (s t : ℝ) : mean F s t = mean (fun x => F (flip x)) t s := by
  have hp : turnover ⁻¹' angles = angles := by
    ext ⟨a, b, c⟩
    simp only [mem_preimage, turnover_apply, angles, mem_prod]
    tauto
  have h := turnover_measure.setIntegral_preimage_emb turnover.measurableEmbedding
    (fun w => (jacobian w : ℂ) * F (point s t w)) angles
  rw [hp] at h
  rw [mean, mean, ← h]
  congr 2
  refine funext fun w => ?_
  obtain ⟨a, b, c⟩ := w
  rw [turnover_apply]
  have hj : jacobian (b, a, c) = jacobian (a, b, c) := by simp only [jacobian]; ring
  have hx : point s t (b, a, c) = flip (point t s (a, b, c)) := by
    ext n
    fin_cases n <;> simp only [point, flip, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val]
    congr 1
    ring
  rw [hj, hx]

theorem power_flip (i j k : ℤ) (x : Letters) : power i j k (flip x) = power j i k x := by
  have hC : lineC (flip x) = lineC x := by
    simp only [lineC, flip, Fin.isValue, Matrix.cons_val]; ring
  have hA : lineA (flip x) = lineB x := rfl
  have hB : lineB (flip x) = lineA x := rfl
  rw [power, power, hA, hB, hC, mul_comm (lineB x ^ _)]

end RotMean

open RotMean in
/-- Every infinitesimal rotation of one of the two momenta has vanishing average. -/
theorem rotations : Rotations := by
  intro o i j k s t hs ht h
  have h₁ := power_chain hs ht h i j k
  have h₂ := power_chain ht hs h.symm j i k
  fin_cases o
  · exact plane₀ ht h₁
  · exact plane₁ hs h₁
  · exact plane₂ hs ht h₁
  · rw [mean_flip, ← plane₀ hs h₂]
    refine mean_congr fun w => ?_
    simp only [rot, power_flip, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
  · rw [mean_flip, ← plane₁ ht h₂]
    refine mean_congr fun w => ?_
    simp only [rot, power_flip, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
  · rw [mean_flip, ← plane₂ ht hs h₂]
    refine mean_congr fun w => ?_
    simp only [rot, power_flip, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
end
end QED.ChainPilot.Twin.Space
end
