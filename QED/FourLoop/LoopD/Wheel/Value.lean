/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ExplicitBounds
public import QED.FourLoop.LoopD.Wheel.Cert
public import QED.FourLoop.LoopD.Wheel.Mass
public import QED.FourLoop.LoopD.Wheel.Period
import Mathlib.Tactic.FinCases

/-!
# The wheel at four dimensions

The certificate of the wheel gives the function of the dimension whose value at `d = 4` is an
integral over eight parameters. Here this value is computed.

* `det_wheel`: the determinant of the matrix of the loop momenta;
* `den_eq`: **the integrand** at `d = 4`;
* `lintegral_den`: the integral is `1 / (4 t)` times the integral over the half plane;
* `fn_eq`: **the value at `d = 4`** is `5 * zeta5 / t`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg QED.DimReg.DilVal QED.DimReg.GaussCert QED.DimReg.LineCone
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.LoopD.Wheel

open QED.FourLoop.LoopB.Families

/-! ### The integrand -/

/-- The integrand of the certificate at `d = 4`. -/
noncomputable def den (t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  dens 4 8 (cert.on.map fun i => ((prob.sec 0).var i).u)
    (cert.on.map fun i => ((prob.sec 0).var i).bk 4)
    (fun i => 2 * (dgt cert.key (cert.on.getD i 0) - 6)) (1 / (1 : ℕ))
    (((2 * 1000 : ℕ) : ℝ) / (1000 : ℕ) + 0 / 2) t x

/-- The momenta of the lines of the certificate. -/
theorem cert_lines : (cert.on.map fun i => ((prob.sec 0).var i).u) =
    [[1, 0, 0, 0, 0], [-1, 1, 0, 0, 0], [0, -1, 1, 0, 0], [0, 0, -1, 0, 0], [0, 0, 0, 1, 0],
      [-1, 0, 0, 1, 0], [0, -1, 0, 1, 0], [0, 0, -1, 1, 0]] := by decide +kernel

/-- The first four lines have no mass, the last four have the mass square `t`. -/
theorem cert_kinds :
    (cert.on.map fun i => ((prob.sec 0).var i).bk 4) = [1, 1, 1, 1, 0, 0, 0, 0] := by
  decide +kernel

/-- One spoke has the power two, the other lines have the power one. -/
theorem cert_powers : ∀ i : Fin 8, 2 * (dgt cert.key (cert.on.getD i 0) - 6) =
    if i = 4 then 4 else 2 := by decide +kernel

/-- The momenta of the eight lines. -/
def lineV : List (List ℤ) :=
  [[1, 0, 0, 0, 0], [-1, 1, 0, 0, 0], [0, -1, 1, 0, 0], [0, 0, -1, 0, 0], [0, 0, 0, 1, 0],
      [-1, 0, 0, 1, 0], [0, -1, 0, 1, 0], [0, 0, -1, 1, 0]]

/-- The matrix of the loop momenta. -/
theorem loopBlock_wheel (x : Fin 8 → ℝ) :
    loopBlock (∑ i, x i • Matrix.vecMulVec (lineVec 4 8 lineV i) (lineVec 4 8 lineV i)) =
      !![x 0 + x 1 + x 5, -x 1, 0, -x 5; -x 1, x 1 + x 2 + x 6, -x 2, -x 6;
        0, -x 2, x 2 + x 3 + x 7, -x 7; -x 5, -x 6, -x 7, x 4 + x 5 + x 6 + x 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loopBlock, Fin.sum_univ_eight, Matrix.vecMulVec_apply, lineVec, lineV]

/-- The determinant of the matrix of the loop momenta. -/
theorem det_wheel (x : Fin 8 → ℝ) :
    (loopBlock (∑ i, x i • Matrix.vecMulVec (lineVec 4 8 lineV i) (lineVec 4 8 lineV i))).det =
      wheelDet (x 4) (x 5) (x 6) (x 7) (x 0) (x 1) (x 2) (x 3) := by
  rw [loopBlock_wheel, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove, wheelDet]
  ring

/-- There is no external momentum. -/
theorem shellExp_wheel (x : Fin 8 → ℝ) :
    shellExp (∑ i, x i • Matrix.vecMulVec (lineVec 4 8 lineV i) (lineVec 4 8 lineV i)) = 0 := by
  have h (i : Fin 5) : (∑ i, x i • Matrix.vecMulVec (lineVec 4 8 lineV i) (lineVec 4 8 lineV i))
      i (Fin.last 4) = 0 := by
    fin_cases i <;>
      simp [Matrix.sum_apply, Fin.sum_univ_eight, Matrix.vecMulVec_apply, lineVec, lineV, Fin.last]
  simp only [shellExp, schur, h]
  simp [dotProduct]

/-- **The integrand** at `d = 4`. -/
theorem den_eq (t : ℝ) (x : Fin 8 → ℝ) : den t x =
    x 4 * (wheelDet (x 4) (x 5) (x 6) (x 7) (x 0) (x 1) (x 2) (x 3) ^ 2)⁻¹ *
      Real.exp (-(t * (x 4 + x 5 + x 6 + x 7))) := by
  have he : elec 8 [1, 1, 1, 1, 0, 0, 0, 0] = ∅ := by decide +kernel
  have hd : -(((2 * 1000 : ℕ) : ℝ) / (1000 : ℕ) + 0 / 2) = ((-2 : ℤ) : ℝ) := by norm_num
  have hz (y : ℝ) : y ^ (-2 : ℤ) = (y ^ 2)⁻¹ := by rw [zpow_neg]; rfl
  unfold den dens
  rw [cert_lines, cert_kinds, he, hd, Real.rpow_intCast, hz]
  rw [show [[1, 0, 0, 0, 0], [-1, 1, 0, 0, 0], [0, -1, 1, 0, 0], [0, 0, -1, 0, 0], [0, 0, 0, 1, 0],
      [-1, 0, 0, 1, 0], [0, -1, 0, 1, 0], [0, 0, -1, 1, 0]] = lineV from rfl, det_wheel,
    shellExp_wheel]
  simp only [cert_powers]
  congr 2
  · simp [Fin.prod_univ_eight]
    norm_num
  · simp [Fin.sum_univ_eight]
    ring

/-- The order of the variables: the spokes `0, 2, 1`, then the others as in `lintegral_wheel`. -/
def order : Fin 8 ≃ Fin 8 :=
  ⟨![4, 6, 5, 0, 1, 7, 3, 2], ![3, 4, 7, 6, 0, 2, 1, 5], by decide, by decide⟩

/-- **The integral of the integrand** as an integral over the half plane. -/
theorem lintegral_den {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in orth (Fin 8), ENNReal.ofReal (den t x) = ENNReal.ofReal (1 / (4 * t)) *
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 Real.pi,
      ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
        tri (r ^ 2) (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 := by
  rw [← lintegral_wheel ht, ← lintegral_orth_perm order fun z =>
    ENNReal.ofReal (z 0 * Real.exp (-(t * spokes z))) * detSq z]
  refine setLIntegral_congr_fun measurableSet_orth fun x hx => ?_
  have h4 : 0 < x 4 := mem_orth.1 hx 4
  have h0 : (x ∘ order) 0 = x 4 := rfl
  have h1 : detZ (x ∘ order) = wheelDet (x 4) (x 5) (x 6) (x 7) (x 0) (x 1) (x 2) (x 3) := rfl
  have h2 : spokes (x ∘ order) = x 4 + x 5 + x 6 + x 7 := by
    change x 4 + x 6 + x 5 + x 7 = _
    ring
  rw [den_eq, h0, h2, detSq, h1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The value -/

theorem cert_good : cert.lab.Good prob 14 0 1 1000 := FastLab.good (by norm_num) cert_ok

/-- **The value at `d = 4`** of the function of the certificate. -/
theorem fn_eq {t : ℝ} (ht : 1 ≤ t) :
    cert.lab.fn prob 0 1000 t 0 = 5 * Polylog.zeta5 / t ^ 1 := by
  have ht0 : 0 < t := by linarith
  have hz : 0 ≤ Polylog.zeta5 := tsum_nonneg fun n => by positivity
  have h1 := lintegral_den ht0
  rw [lintegral_period, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 : cert.lab.fn prob 0 1000 t 0 = (1 : ℝ)⁻¹ * ∫ x in orth (Fin 8), den t x := by
    have h0 : facProd cert.lab = 1 := by decide +kernel
    have h6 : cert.lab.fn prob 0 1000 t 0 =
        (facProd cert.lab : ℝ)⁻¹ * ∫ x in orth (Fin 8), den t x := rfl
    rw [h6, h0, Nat.cast_one]
  have h3 := (shell 0).serLe_fn (e := cert.lab) (K := 14) (q := 1) (Dd := 1000) (by norm_num)
    (card_eq 0) (by norm_num) (by norm_num) cert_good ht
  have h4 : IntegrableOn (den t) (orth (Fin 8)) := h3.2.1 0 (by norm_num)
  have h5 : ∀ x ∈ orth (Fin 8), 0 ≤ den t x := fun x hx =>
    dens_nonneg_of_base cert_good.base _ _ _ _ hx
  rw [h2, inv_one, one_mul, integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_orth h5) h4.aestronglyMeasurable, h1,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

end QED.FourLoop.LoopD.Wheel

end
