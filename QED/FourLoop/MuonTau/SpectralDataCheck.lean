module

public import QED.FourLoop.MuonTau.SpectralVertexGrid
public import QED.FourLoop.MuonTau.PackedSound
import Mathlib.Tactic.Linarith

/-! # Certification of the integer spectral input table -/

@[expose] public section

open QED.Numerics Set

namespace QED.FourLoop.MuonTau

/-- Exponential at an integer multiple of the inner step. -/
def gridExpInner (j : ℤ) : GridInterval :=
  if j < 0 then (gridPow expStep7 j.natAbs)⁻¹ else gridPow expStep7 j.natAbs

theorem gridExpInner_mem (j : ℤ) : Real.exp ((j : ℝ) / 7) ∈ gridExpInner j := by
  unfold gridExpInner
  split_ifs with hj
  · have he : (j : ℝ) / 7 = -((j.natAbs : ℝ) * (1 / 7)) := by
      have h : j = -(j.natAbs : ℤ) := by omega
      rw [show (j : ℝ) = -(j.natAbs : ℝ) by exact_mod_cast h]
      ring
    rw [he, Real.exp_neg, Real.exp_nat_mul]
    exact Interval.mem_inv (gridPow_mem expStep7_mem _)
  · have he : (j : ℝ) / 7 = (j.natAbs : ℝ) * (1 / 7) := by
      have h : j = (j.natAbs : ℤ) := by omega
      rw [show (j : ℝ) = (j.natAbs : ℝ) by
        simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℝ)) h]
      ring
    rw [he, Real.exp_nat_mul]
    exact gridPow_mem expStep7_mem _

/-- Logistic velocity at an inner trapezoid node. -/
def gridInnerV (j : ℤ) : GridInterval := let e := gridExpInner j; 1 - (1+e)⁻¹

theorem gridInnerV_mem (j : ℤ) : logistic ((j : ℝ) / 7) ∈ gridInnerV j := by
  have h := gridExpInner_mem j
  rw [← sub_sub_cancel 1 (logistic ((j:ℝ)/7)), logistic_one_sub, one_div]
  exact Interval.mem_sub Interval.mem_one (Interval.mem_inv (Interval.mem_add Interval.mem_one h))

/-- The allowed absolute error in each scaled datum. -/
def spectralEps : ℚ := 1 / 2 ^ 200

/-- Conversion from the spectral scale to the finer grid scale. -/
def spectralLiftScale : ℕ := 340282366920938463463374607431768211456

/-- The error at the finer grid scale. -/
def spectralErrorScale : ℕ := 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652096

/-- Integer comparisons on the finer grid scale, avoiding rational normalization. -/
def checkDatum (I : GridInterval) (a : ℕ) : Bool :=
  I.ok && decide ((a : ℤ) * spectralLiftScale - spectralErrorScale ≤ I.lo) &&
    decide (I.hi ≤ (a : ℤ) * spectralLiftScale + spectralErrorScale)

private theorem ratio_cancel {a b : ℝ} (hb : 0 < b) : b / (a*b) = 1/a := by
  rw [mul_comm, div_mul_eq_div_div, div_self hb.ne']

private theorem liftScale_ratio : (spectralLiftScale : ℝ) / gridScale = 1 / packedScale := by
  have e : gridScale = packedScale * spectralLiftScale := by decide +kernel
  have e' := congrArg (fun n : ℕ => (n : ℝ)) e
  simp only [Nat.cast_mul] at e'
  rw [e']
  exact ratio_cancel (by unfold spectralLiftScale; positivity)

private theorem errorScale_ratio : (spectralErrorScale : ℝ) / gridScale = (spectralEps : ℝ) := by
  have e : gridScale = spectralErrorScale * 2^200 := by decide +kernel
  have e' := congrArg (fun n : ℕ => (n : ℝ)) e
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e'
  rw [e',mul_comm]
  have he : (spectralEps : ℝ) = 1 / 2^200 := by norm_num [spectralEps]
  rw [he]
  exact ratio_cancel (by unfold spectralErrorScale; positivity)

private theorem cast_le_sub {l a k e : ℤ} (h : a*k-e ≤ l) :
    (a:ℝ)*(k:ℝ)-(e:ℝ) ≤ (l:ℝ) := by exact_mod_cast h

private theorem cast_le_add {r a k e : ℤ} (h : r ≤ a*k+e) :
    (r:ℝ) ≤ (a:ℝ)*(k:ℝ)+(e:ℝ) := by exact_mod_cast h

theorem checkDatum_sound {I : GridInterval} {a : ℕ} {x : ℝ} (hx : x ∈ I) (h : checkDatum I a = true) :
    |x - (a : ℝ) / packedScale| ≤ (spectralEps : ℝ) := by
  unfold checkDatum at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  have hL : (a : ℝ) * spectralLiftScale - spectralErrorScale ≤ (I.lo : ℝ) := by simpa only [Int.cast_natCast] using cast_le_sub h.1.2
  have hU : (I.hi : ℝ) ≤ (a : ℝ) * spectralLiftScale + spectralErrorScale := by simpa only [Int.cast_natCast] using cast_le_add h.2
  have hs : 0 < (gridScale : ℝ) := Interval.scale_pos
  have hl := div_le_div_of_nonneg_right hL hs.le
  have hu := div_le_div_of_nonneg_right hU hs.le
  rw [sub_div, mul_div_assoc, liftScale_ratio, errorScale_ratio] at hl
  rw [add_div, mul_div_assoc, liftScale_ratio, errorScale_ratio] at hu
  obtain ⟨hl',hu'⟩ := hx h.1.1
  simp only [div_eq_mul_inv, one_mul] at hl hu hl' hu' ⊢
  rw [abs_le]
  constructor <;> linarith

/-- Check the three input numbers at one spectral node against the real-function extensions. -/
def checkSpectralNode (j : ℤ) (a b c : ℕ) : Bool :=
  let I := gridSpectralWeights (gridInnerV j)
  checkDatum I.1 a && checkDatum I.2.1 b && checkDatum I.2.2 c

/-- The check bounds the three real spectral quantities at this grid point. -/
theorem checkSpectralNode_sound {j : ℤ} {a b c : ℕ} (h : checkSpectralNode j a b c = true) :
    let v := logistic ((j : ℝ) / 7)
    |4 / ((1-v)*(1+v)) - (a : ℝ) / packedScale| ≤ (spectralEps : ℝ) ∧
    |2*v^2/(7*(1+v))*v*(3-v^2)/6 - (b : ℝ) / packedScale| ≤ (spectralEps : ℝ) ∧
    |2*v^2/(7*(1+v))*ThreeLoop.ksRhoFour v - (c : ℝ) / packedScale| ≤ (spectralEps : ℝ) := by
  unfold checkSpectralNode at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨ha,hb,hc⟩ := gridSpectralWeights_mem (gridInnerV_mem j) (logistic_mem _)
  exact ⟨checkDatum_sound ha h.1.1, checkDatum_sound hb h.1.2, checkDatum_sound hc h.2⟩

namespace SpectralTree

/-- Check all leaf inputs of a balanced spectral table. -/
def check : SpectralTree → Bool
  | .leaf j a p q => checkSpectralNode j a p q
  | .branch l r => check l && check r

/-- Check the lane size and positivity constraints using integer comparisons. -/
def validCheck : SpectralTree → Bool
  | .leaf _ a p q => decide (packedScale ≤ a) && decide (p ≤ packedScale) && decide (q ≤ packedScale)
  | .branch l r => validCheck l && validCheck r

theorem validCheck_sound {t : SpectralTree} (h : t.validCheck = true) : t.Valid := by
  induction t with
  | leaf j a p q =>
    simp only [validCheck, Bool.and_eq_true, decide_eq_true_iff] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  | branch l r hl hr =>
    simp only [validCheck, Bool.and_eq_true] at h
    exact ⟨hl h.1,hr h.2⟩

end SpectralTree

end QED.FourLoop.MuonTau
end
