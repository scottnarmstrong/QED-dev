/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegXEngine.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadder
public import QED.ChainProof.SetCKRegX
public import QED.ChainProof.SetCRegXEngine
import all QED.ChainProof.SetCRegXEngine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common monomial majorant on the crossed simplex
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit

/-- A mass-independent spectral majorant for either spectator endpoint. -/
theorem cross_bound {lam Lam T μ : ℝ}
    (hl : 0 < lam) (hreg : lam < Lam) (hT : 0 < T) (hμ : 0 ≤ μ)
    {z : Fin 5 → ℝ}
    (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1) :
    Real.sqrt T * |crossAt (line3 1 lam Lam T) μ z| ≤
      ((15 * absSum domTerms₁ + 5 * absSum domTerms₂) / 2) *
        mono z (fun _ => -(9 / 10 : ℝ)) := by
  obtain ⟨A, M, c, a, b, rfl⟩ : ∃ A M c a b, z = gz A M c a b :=
    ⟨z 0, z 1, z 2, z 3, z 4, (gz_eq z).symm⟩
  let z := gz A M c a b
  have hA : 0 < A := hz 0
  have hM : 0 < M := hz 1
  have hc : 0 < c := hz 2
  have ha : 0 < a := hz 3
  have hb : 0 < b := hz 4
  have hz1 (i : Fin 5) : z i ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun j _ => (hz j).le) (Finset.mem_univ i)
  let U := gXU A M c a b
  let E := gXE A M c a b
  let En := gXEn A M c a b
  let K := E + μ * a
  let F := M * gPsi1 A (M / 2) M c a b / (2 * U ^ 6)
  let G := M * gPsi2 A (M / 2) M c a b / (2 * U ^ 5)
  let s := K / b
  let R := line3 1 lam Lam T
  have hU : 0 < U := gXU_pos hA hM hc ha hb
  have hE : 0 < E := gXE_pos hA hM hc ha hb
  have hK : E ≤ K := le_add_of_nonneg_right (mul_nonneg hμ ha.le)
  have hK0 := hE.trans_le hK
  have hs : 0 < s := div_pos hK0 hb
  change Real.sqrt T * |-(F / b ^ 2) * deriv R s - (G / b) * R s| ≤ _
  have hr := line3_le_single one_pos hl hreg.le hT hs.le
  have hd := mul_abs_deriv_line3_le one_pos hl hreg.le hT hs
  simp only [one_pow, mul_one] at hr hd
  have hd' : |deriv R s| ≤ 3 / (s * (s + T)) := by
    rwa [mul_comm s, ← le_div_iff₀ hs, div_div, mul_comm (s + T)] at hd
  have hr' : |R s| ≤ 1 / (s + T) := by
    rw [abs_of_nonneg (line3_nonneg hl (hl.trans hreg) hT one_pos hs.le)]
    exact hr
  have hv : b * (s + T) = K + T * b := by dsimp only [s]; field_simp
  have hv' : b ^ 2 * (s * (s + T)) = K * (K + T * b) := by
    rw [← hv]
    dsimp only [s]
    field_simp
  have hw : Real.sqrt T / (K + T * b) ≤ 1 / Real.sqrt (E * b) := by
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (mul_pos hE hb)),
      one_mul, ← Real.sqrt_mul hT.le, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ E + T * b)
      (add_le_add_left hK (T * b)) 2
    have h : T * (E * b) ≤ (E + T * b) ^ 2 := by
      nlinarith only [sq_nonneg E, sq_nonneg (T * b), mul_nonneg hE.le (mul_nonneg hT.le hb.le)]
    exact h.trans he
  have hF : |F| / b ^ 2 * (3 / (s * (s + T))) = 3 * |F| / (K * (K + T * b)) := by
    rw [div_mul_div_comm, hv', mul_comm |F|]
  have hG : |G| / b * (1 / (s + T)) = |G| / (K + T * b) := by
    rw [div_mul_div_comm, hv, mul_one]
  have hmono₂ := spectralListBound hA hM hc ha hb hz1 hsum (by decide)
    (by decide +kernel) spectralDom₁
  have hmono₁ := spectralListBound hA hM hc ha hb hz1 hsum (by decide)
    (by decide +kernel) spectralDom₂
  have hN : En = U * E := by change En = U * (En / U); field_simp
  have hEn : 0 < En := by rw [hN]; exact mul_pos hU hE
  have hS : Real.sqrt (U * En * b) = U * Real.sqrt (E * b) := by
    rw [hN, show U * (U * E) * b = U ^ 2 * (E * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hU.le]
  have hf : |F| / (E * Real.sqrt (E * b)) ≤
      5 * absSum domTerms₁ * mono z (fun _ => -(9 / 10 : ℝ)) / 2 := by
    dsimp only [F]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * U ^ 6), mul_gPsi1_eq]
    have he : (2 * U ^ 6) * (E * Real.sqrt (E * b)) =
        spectralDen 2 U En b * 2 := by
      rw [spectralDen, hS, hN]
      norm_num only [Nat.reduceSub, pow_one]
      ring
    rw [div_div, he, ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (abs_evalTerms_le (fun j => (hz j).le) _)
        (by unfold spectralDen; positivity))
        |>.trans hmono₂) (by norm_num)
  have hg : |G| / Real.sqrt (E * b) ≤
      5 * absSum domTerms₂ * mono z (fun _ => -(9 / 10 : ℝ)) / 2 := by
    dsimp only [G]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * U ^ 5), mul_gPsi2_eq]
    have he : (2 * U ^ 5) * Real.sqrt (E * b) = spectralDen 1 U En b * 2 := by
      simp only [spectralDen, Nat.sub_self, pow_zero, mul_one, hS]
      ring
    rw [div_div, he, ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (abs_evalTerms_le (fun j => (hz j).le) _)
        (by unfold spectralDen; positivity))
        |>.trans hmono₁) (by norm_num)
  calc
    _ ≤ Real.sqrt T * (|F| / b ^ 2 * (3 / (s * (s + T))) + |G| / b * (1 / (s + T))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hb)]
        exact mul_le_mul_of_nonneg_left hd' (by positivity)
      · rw [abs_mul, abs_div, abs_of_pos hb]
        exact mul_le_mul_of_nonneg_left hr' (by positivity)
    _ = (3 * |F| / K + |G|) * (Real.sqrt T / (K + T * b)) := by
      rw [hF, hG]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (3 * |F| / E + |G|) * (1 / Real.sqrt (E * b)) :=
      mul_le_mul (add_le_add_left (div_le_div_of_nonneg_left (by positivity) hE hK) _)
        hw (by positivity) (by positivity)
    _ = 3 * (|F| / (E * Real.sqrt (E * b))) + |G| / Real.sqrt (E * b) := by ring
    _ ≤ _ := by linarith only [hf, hg]

end
end QED.ChainPilot.Cubic
end
