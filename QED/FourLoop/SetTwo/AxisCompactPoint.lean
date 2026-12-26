/-
Adapted from QED.GradedProof.RPi4DecPoint.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwo.AxisCompactBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A second-difference majorant at fixed Feynman parameters
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

open Polynomial QED.TwoLoop.PauliZeroLimit QED.Integration.TwoLoop QED.TwoLoop.ClassLimit
open QED.TwoLoop.LimitCovariance
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.TwoLoop.Bridge (IsLoopPoly)
open QED.TwoLoop.PauliZeroExplicit (numQuartic eval_numQuartic)

/-- The interpolation nodes of the tilted segment `lineK (tiltBase c S₀ S) (tiltDir c S₀ S)`. -/
noncomputable def gridMomentum (c S₀ S : ℝ) (D : ℕ) (l : Fin (D + 1)) : Fin 4 → ℝ :=
  lineK (tiltBase c S₀ S) (tiltDir c S₀ S) (small D l)

/-- **The node majorant**: the sum over the interpolation nodes of the absolute-term majorant. -/
noncomputable def gridMajorant {m : ℕ} (n : ℕ) (N : (Fin 4 → ℝ) → (Fin 2 → Fin 4 → ℝ) → ℂ)
    (α : Fin (m + 1) → Fin 2 → ℝ) (cs : Fin (m + 1) → ℝ) (M : Fin (m + 1) → ℝ)
    (γ : Fin (m + 1)) (c S₀ S : ℝ) (D : ℕ) (t : ℝ) (z : Fin (m + 1) → ℝ) : ℝ :=
  ∑ l : Fin (D + 1), decMajF n (numQuartic (N (gridMomentum c S₀ S D l))) α
    (fun i => cs i • gridMomentum c S₀ S D l) M γ t z

/-- **Second differences of the collapsed integrand at one Feynman point.** For a numerator
`N k` polynomial of degree `d` in `k`, at a point `z` with `U ≠ 0` where `V ≥ 0` at the tilted
momentum `S₀ < -δ`, and every photon mass `t ≥ 0` with `V + z_γ t > 0` at `-δ`, the integrand
`s ↦ z_γ paramAtV(V(s) + z_γ t)` at the tilted momenta is of class `DecTwoReg` on `[-δ, S]` with
all constants `Λ · gridMajorant`, where `Λ` does not depend on `z` or `t`. The interpolation nodes
are those of the tilted segment over `[Sl, S] ⊇ [-δ, S]`; their squares lie in `(S₀, S]`. -/
theorem point_control {m n : ℕ} (hn : 5 ≤ n) (α : Fin (m + 1) → Fin 2 → ℝ) (γ : Fin (m + 1))
    (cs : Fin (m + 1) → ℝ) (M : Fin (m + 1) → ℝ)
    (N : (Fin 4 → ℝ) → (Fin 2 → Fin 4 → ℝ) → ℂ) {d : ℕ}
    (hk : ∀ ℓ, IsLoopPoly 1 d fun y => N (y 0) ℓ) (hQ : ∀ k, ∃ Q : LoopQuartic, Q.eval = N k)
    {c S₀ Sl S δ : ℝ} (hδ : 0 < δ) (hS₀ : S₀ < -δ) (hSl : Sl ≤ -δ) (hS : 0 < S)
    (hSc : S < 2 * c ^ 2)
    (hnode : ∀ l, S₀ < Minkowski.dot (gridMomentum c Sl S (2 * d + 8) l)
        (gridMomentum c Sl S (2 * d + 8) l) ∧
      Minkowski.dot (gridMomentum c Sl S (2 * d + 8) l) (gridMomentum c Sl S (2 * d + 8) l) ≤ S) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 ≤ z i) → symanzikU α z ≠ 0 →
      0 ≤ symanzikV α (fun i => cs i • tiltVec c S₀) M z → ∀ t : ℝ, 0 ≤ t →
      0 < symanzikV α (fun i => cs i • tiltVec c (-δ)) M z + z γ * t →
      DecTwoReg (-δ) S (fun s => (z γ : ℂ) * paramAtV n (numQuartic (N (tiltVec c s))) α
          (fun i => cs i • tiltVec c s) z
          (symanzikV α (fun i => cs i • tiltVec c s) M z + z γ * t))
        (Λ * gridMajorant n N α cs M γ c Sl S (2 * d + 8) t z)
        (Λ * gridMajorant n N α cs M γ c Sl S (2 * d + 8) t z)
        (Λ * gridMajorant n N α cs M γ c Sl S (2 * d + 8) t z) := by
  classical
  set D := 2 * d + 8 with hD
  set base := tiltBase c Sl S
  set dir := tiltDir c Sl S
  obtain ⟨Λ₁, hΛ₁, hdiv⟩ := grid_control (ι := Fin (m + 1) → ℝ) D (d + 4)
  obtain ⟨Lu, Ku, hLu, hKu, htilt⟩ := dec_twoReg_tilt_lin (c := c) (by linarith : Sl < S) hSc
  set F : ℝ → (Fin 2 → Fin 4 → ℝ) → ℂ := fun u ℓ => N (lineK base dir u) ℓ
  have hF : IsUPoly (2 * d) fun ℓ u => wt u ^ d * F u ℓ := fun ℓ => by
    have h := isUPoly_eval_of_isLoopPoly (hk ℓ) (ι := Unit)
      (ℓ := fun _ u _ => lineK base dir u) fun _ ν => by
        simpa using isUPoly_lineK (ι := Unit) 1 base dir ν
    exact h ()
  set Qk : Fin (2 * d + 1) → LoopQuartic := fun k =>
    numQuartic (N (lineK base dir (node (2 * d) k)))
  have hQk : ∀ k, (Qk k).eval = F (node (2 * d) k) := fun k => eval_numQuartic (hQ _)
  set J : ℝ → LoopQuartic := fun u => jointQuartic (2 * d) d Qk u
  have hJ : ∀ u ∈ Ioo (-1 : ℝ) 1, (J u).eval = (numQuartic (N (lineK base dir u))).eval :=
    fun u hu => (eval_jointQuartic hF hQk hu).trans (eval_numQuartic (hQ _)).symm
  obtain ⟨hP1, hP2, hP3⟩ := dec_isUPoly_jointCoeff (m := m) n d α cs base dir Qk
  set κ := (-δ - S₀)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := inv_nonneg.mpr (by linarith)
  set ρ := 1 + (S + δ) / (-δ - S₀) with hρ
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ (S + δ) / (-δ - S₀) := div_nonneg (by linarith) (by linarith)
    linarith
  set Λ₂ := Λ₁ * (1 + Lu + Lu ^ 2 + Ku) with hΛ₂
  have hΛ₂0 : 0 ≤ Λ₂ := by positivity
  set Λ₃ := 2 * (1 + n * κ + n * (n + 1) * κ ^ 2) with hΛ₃
  have hΛ₃0 : 0 ≤ Λ₃ := by positivity
  refine ⟨Λ₃ * Λ₂ * ρ ^ n, by positivity, fun z hz hU h0 t ht hW => ?_⟩
  set τ := z γ * t with hτdef
  have hτ : 0 ≤ τ := mul_nonneg (hz γ) ht
  set W := symanzikV α (fun i => cs i • tiltVec c (-δ)) M z + τ with hWdef
  -- the numerator factors along the tilt
  have step : ∀ (G : (Fin 4 → ℝ) → ℂ) (f : (Fin (m + 1) → ℝ) → ℝ → ℂ), IsUPoly D f →
      (∀ u ∈ Ioo (-1 : ℝ) 1, f z u / wt u ^ (d + 4) = G (lineK base dir u)) →
      ∀ B : ℝ, 0 ≤ B → (∀ l, ‖f z (small D l)‖ ≤ B) →
      DecTwoReg (-δ) S (fun s => G (tiltVec c s)) (Λ₂ * B) (Λ₂ * B) (Λ₂ * B) := by
    intro G f hf hfG B hB hfn
    have h1 := (hdiv f hf z B hB hfn).congr fun u hu => hfG u (dec_Icc_half_mem_Ioo hu)
    have h2 := (htilt G _ _ _ h1).subinterval hSl le_rfl
    have hB1 : 0 ≤ Λ₁ * B := mul_nonneg hΛ₁ hB
    refine h2.mono ?_ ?_ ?_
    · have : Λ₁ * B ≤ Λ₁ * B * (1 + Lu + Lu ^ 2 + Ku) := le_mul_of_one_le_right hB1
        (by nlinarith)
      linarith
    · have : Λ₁ * B * Lu ≤ Λ₁ * B * (1 + Lu + Lu ^ 2 + Ku) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hB1
      linarith
    · have : Λ₁ * B * Lu ^ 2 + Λ₁ * B * Ku ≤ Λ₁ * B * (1 + Lu + Lu ^ 2 + Ku) := by
        nlinarith
      linarith
  -- the inverse powers of `W`
  have hinv : ∀ Nj : ℕ, DecTwoReg (-δ) S (fun s => ((symanzikV α (fun i => cs i • tiltVec c s)
      M z + τ : ℝ) : ℂ)⁻¹ ^ Nj) (W⁻¹ ^ Nj) (Nj * κ * W⁻¹ ^ Nj)
      (Nj * (Nj + 1) * κ ^ 2 * W⁻¹ ^ Nj) := fun Nj =>
    dec_twoReg_inv_pow_tilt Nj α M z cs hz hU (by linarith) (by linarith) hS₀ h0 hτ hW
  -- the nodes
  set kn : Fin (D + 1) → Fin 4 → ℝ := fun l => gridMomentum c Sl S D l with hkn
  set Qn : Fin (D + 1) → LoopQuartic := fun l => numQuartic (N (kn l)) with hQn
  have hzγ := hz γ
  have hJn : ∀ l, (J (small D l)).eval = (Qn l).eval := fun l => hJ _ (small_mem D l)
  have hwn : ∀ l, ‖wt (small D l) ^ (d + 4)‖ ≤ 1 := fun l => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (dec_norm_wt_le_one' (small_mem D l))
  -- one coefficient
  have term : ∀ (cf : LoopQuartic → (Fin 4 → ℝ) → (Fin (m + 1) → ℝ) → ℂ),
      (∀ Q Q' k, Q.eval = Q'.eval → cf Q k z = cf Q' k z) →
      IsUPoly D (fun z' u => wt u ^ (d + 4) * cf (J u) (lineK base dir u) z') →
      ∀ Nj : ℕ, Nj ≤ n →
      DecTwoReg (-δ) S (fun s => (z γ : ℂ) * cf (numQuartic (N (tiltVec c s))) (tiltVec c s) z *
          ((symanzikV α (fun i => cs i • tiltVec c s) M z + τ : ℝ) : ℂ)⁻¹ ^ Nj)
        (Λ₃ * (Λ₂ * (∑ l, z γ * ‖cf (Qn l) (kn l) z‖) * W⁻¹ ^ Nj))
        (Λ₃ * (Λ₂ * (∑ l, z γ * ‖cf (Qn l) (kn l) z‖) * W⁻¹ ^ Nj))
        (Λ₃ * (Λ₂ * (∑ l, z γ * ‖cf (Qn l) (kn l) z‖) * W⁻¹ ^ Nj)) := by
    intro cf hcf hPf Nj hNj
    set Bf := ∑ l, z γ * ‖cf (Qn l) (kn l) z‖
    have hBf : 0 ≤ Bf := Finset.sum_nonneg fun l _ => by positivity
    have hG := step (fun k => (z γ : ℂ) * cf (numQuartic (N k)) k z)
      (fun z' u => (z' γ : ℂ) * (wt u ^ (d + 4) * cf (J u) (lineK base dir u) z'))
      (hPf.const_mul fun z' => (z' γ : ℂ))
      (fun u hu => by
        rw [hcf _ _ _ (hJ u hu), mul_div_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ (wt_ne_zero hu))])
      Bf hBf (fun l => by
        rw [hcf _ _ _ (hJn l), norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hzγ]
        calc z γ * (‖wt (small D l) ^ (d + 4)‖ * ‖cf (Qn l) (lineK base dir (small D l)) z‖)
            ≤ z γ * ‖cf (Qn l) (kn l) z‖ :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hwn l)) hzγ
          _ ≤ Bf := Finset.single_le_sum (f := fun l => z γ * ‖cf (Qn l) (kn l) z‖)
              (fun l _ => by positivity) (Finset.mem_univ l))
    exact dec_twoReg_mul_rel hG (hinv Nj) hNj hκ0
  have T1 := term (fun Q k z' => cOneAt n Q α (fun i => cs i • k) z')
    (fun Q Q' k h => dec_cOneAt_congr n α _ z h) hP1 (n - 3) (by omega)
  have T2 := term (fun Q k z' => cTwoAt n Q α (fun i => cs i • k) z')
    (fun Q Q' k h => dec_cTwoAt_congr n α _ z h) hP2 (n - 4) (by omega)
  have T3 := term (fun Q _ z' => cThreeAt n Q α z')
    (fun Q Q' k h => dec_cThreeAt_congr n α z h) hP3 (n - 5) (by omega)
  -- the comparison with the node majorant
  set m₂ := ∑ i, z i * M i ^ 2
  set R := remainder α z cs
  have hR : 0 ≤ R := remainder_nonneg α hz hU cs
  have h0' : 0 ≤ m₂ + S₀ * R := by
    rw [dec_symanzikV_tilt α M z cs (by linarith)] at h0; exact h0
  have hWe : W = m₂ + -δ * R + τ := by
    rw [hWdef, dec_symanzikV_tilt α M z cs (by linarith)]
  have hW' : 0 < m₂ + -δ * R + τ := hWe ▸ hW
  have key : ∀ l, z γ * ‖cOneAt n (Qn l) α (fun i => cs i • kn l) z‖ * W⁻¹ ^ (n - 3) +
      z γ * ‖cTwoAt n (Qn l) α (fun i => cs i • kn l) z‖ * W⁻¹ ^ (n - 4) +
      z γ * ‖cThreeAt n (Qn l) α z‖ * W⁻¹ ^ (n - 5) ≤
      ρ ^ n * decMajF n (Qn l) α (fun i => cs i • kn l) M γ t z := fun l => by
    obtain ⟨hv, hvW⟩ := dec_node_le_rel hR h0' hS₀ hτ hW' (hnode l).1 (hnode l).2
      (by linarith)
    rw [← hWe] at hvW
    have eV : symanzikV α (fun i => cs i • kn l) M z =
        m₂ + Minkowski.dot (kn l) (kn l) * R := dec_symanzikV_smul α M z cs (kn l)
    rw [← eV] at hv hvW
    have e1 := dec_inv_pow_le_rel hv hvW hρ1 (N := n - 3) (n := n) (by omega)
    have e2 := dec_inv_pow_le_rel hv hvW hρ1 (N := n - 4) (n := n) (by omega)
    have e3 := dec_inv_pow_le_rel hv hvW hρ1 (N := n - 5) (n := n) (by omega)
    have a1 := mul_le_mul_of_nonneg_left e1
      (by positivity : 0 ≤ z γ * ‖cOneAt n (Qn l) α (fun i => cs i • kn l) z‖)
    have a2 := mul_le_mul_of_nonneg_left e2
      (by positivity : 0 ≤ z γ * ‖cTwoAt n (Qn l) α (fun i => cs i • kn l) z‖)
    have a3 := mul_le_mul_of_nonneg_left e3
      (by positivity : 0 ≤ z γ * ‖cThreeAt n (Qn l) α z‖)
    simp only [decMajF, decMajP]
    rw [← hτdef]
    linarith only [a1, a2, a3]
  have hfin : (∑ l, z γ * ‖cOneAt n (Qn l) α (fun i => cs i • kn l) z‖) * W⁻¹ ^ (n - 3) +
      (∑ l, z γ * ‖cTwoAt n (Qn l) α (fun i => cs i • kn l) z‖) * W⁻¹ ^ (n - 4) +
      (∑ l, z γ * ‖cThreeAt n (Qn l) α z‖) * W⁻¹ ^ (n - 5) ≤
      ρ ^ n * gridMajorant n N α cs M γ c Sl S D t z := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, gridMajorant, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => key l
  have hfin' := mul_le_mul_of_nonneg_left hfin (mul_nonneg hΛ₃0 hΛ₂0)
  refine (((T1.add T2).add T3).congr fun s _ => ?_).mono ?_ ?_ ?_
  · rw [paramAtV_eq, inv_pow, inv_pow, inv_pow]
    push_cast
    ring
  all_goals exact le_trans (le_of_eq (by ring)) (hfin'.trans_eq (by ring))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end
