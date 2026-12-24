/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjSelf
public import QED.GradedProof.SE2LimC
public import QED.GradedProof.SE2ClassF
public import QED.ThreeLoopE.SetECtNumS1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The one-loop self-energy graphs on the shell as contour values

A one-loop self-energy chain with `n + 1` equal electron lines, whose electron numerator is a
matrix function `X` of `m - k̸` of degree `2 n + 1`, converges as `ε → 0⁺` at the rest momentum, and
the trace of the limit with `1 + γ⁰` is a contour value (`exists_contourValue_selfOne`).

* `contourValue_selfOne_zero`: the one-loop self-energy, with the integrand `seCtSelfOne 0`.
* `contourValue_selfOne_ct`: the graph `repF` with one electron counterterm, with the integrand
  `-δ₂ seCtSelfOne 0 - (δ_m - δ₂) seCtSelfOne 1`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel QED.GradedProof.SE2 QED.TwoLoop.Enumeration
open QED.TwoLoop.Insertion QED.TwoLoop.CountertermLimit QED.TwoLoop.Bridge
open QED.TwoLoop.LimitCovariance
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ThreeLoopD.SetDTrace (sdTraceMetricSign sdUnitNumerator sdUnitRestMomentum)
open QED.ThreeLoopE.SetETrace QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

/-! ### The lines -/

/-- `n + 1` electron lines and the photon lines of mass `m_γ`, `Λ`, in the photon momentum. -/
noncomputable def oneSelfS (Q : Params) (n : ℕ) : ProjLines 1 (Fin (n + 1) ⊕ Fin 2) where
  row _ _ := 1
  q := Sum.elim (fun _ => restMomentum Q.m) fun _ => 0
  c := 0
  M := Sum.elim (fun _ => Q.m) ![Q.mγ, Q.Λ]

/-- The electron numerator `m - k̸`. -/
noncomputable def oneSelfE (Q : Params) (n : ℕ) (t : ℂ) (w : Fin 1 → Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 : ℂ) • slashV ((oneSelfS Q n).qx 0 t w (.inl 0)) + (Q.m : ℂ) • 1

/-- The entries of the numerator. -/
noncomputable def oneSelfP (Q : Params) (n : ℕ)
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 4) (t : ℂ)
    (w : Fin 1 → Fin 4 → ℂ) : ℂ :=
  kappaSE Q.e * seChain (X (oneSelfE Q n t w)) (pvPhotonNum Q.mγ Q.Λ) α β

/-- The degrees of the numerator. -/
def oneSelfDeg (n : ℕ) : Fin (n + 1) ⊕ Fin 2 → ℕ := Pi.single (.inl 0) (2 * n + 1)

theorem numer_oneSelf {Q : Params} {n : ℕ}
    {X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hX : (oneSelfS Q n).NumerM 0 (fun t w => X (oneSelfE Q n t w)) (oneSelfDeg n))
    (α β : Fin 4) : (oneSelfS Q n).Numer 0 (oneSelfP Q n X α β) (oneSelfDeg n) := by
  refine ProjLines.Numer.const_mul _ ?_
  simp only [seChain, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ProjLines.Numer.sum _ fun ν => ProjLines.Numer.sum _ fun ρ =>
    ProjLines.Numer.const_mul _ ?_
  exact (((ProjLines.NumerM.const (Dirac.gamma ρ)).mul hX).mul
    (ProjLines.NumerM.const (Dirac.gamma ν)) α β).mono (by simp)

theorem powerCount_oneSelf (Q : Params) (n : ℕ) :
    (oneSelfS Q n).PowerCount (oneSelfDeg n) := by
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
      [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure],
      Module.finrank ℝ E < 5 → Integrable ((oneSelfS Q n).maj (oneSelfDeg n) (E := E)) := by
    intro E _ _ _ _ _ _ hE
    have h1 : Integrable fun x : E => ((1 + ‖x‖) ^ 5)⁻¹ := by
      refine (integrable_one_add_norm (μ := (volume : Measure E)) (r := 5)
        (by exact_mod_cast hE)).congr (.of_forall fun x => ?_)
      simp only
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      norm_num
    have h2 : Integrable fun k : Fin 1 → E => ∏ c, ((1 + ‖k c‖) ^ 5)⁻¹ :=
      Integrable.fintype_prod fun _ => h1
    refine h2.congr (.of_forall fun ℓ => ?_)
    have hr : ∀ i, rowv ((oneSelfS Q n).row i) ℓ = ℓ 0 := fun i => by simp [rowv, oneSelfS]
    have ha : (0 : ℝ) < 1 + ‖ℓ 0‖ := by positivity
    simp only [ProjLines.maj, hr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, oneSelfDeg,
      Finset.sum_pi_single', Finset.mem_univ, ite_true, Fin.prod_univ_one]
    generalize 1 + ‖ℓ 0‖ = a at ha
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, eq_div_iff (by positivity),
      show 2 * (n + 1 + 2) = 2 * n + 1 + 5 by ring, pow_add]
    field_simp
  exact ⟨key ℝ (by simp), key (Fin 4 → ℝ) (by simp)⟩

theorem gap_oneSelf {Q : Params} {σ : ℝ} (h : Shift Q σ) (n : ℕ) :
    (oneSelfS Q n).Gap fun _ => -Q.m * σ := by
  have h0 := mul_pos h.hm h.pos
  have hm := h.hm
  rintro (i | i)
  · have he : (Q.m * (1 - σ)) ^ 2 < Q.m ^ 2 := by
      rw [mul_pow]
      exact mul_lt_of_lt_one_right (by positivity) (by nlinarith [h.lt_one, h.pos])
    simp only [ProjLines.off, oneSelfS, Sum.elim_inl, Fin.sum_univ_one, restMomentum,
      Matrix.cons_val_zero, Int.cast_one]
    convert he using 2
    ring
  · fin_cases i
    · simpa [ProjLines.off, oneSelfS] using (by nlinarith [h.lt_mγ] : (Q.m * σ) ^ 2 < Q.mγ ^ 2)
    · simpa [ProjLines.off, oneSelfS] using (by nlinarith [h.lt_Λ] : (Q.m * σ) ^ 2 < Q.Λ ^ 2)

/-! ### The integrand -/

theorem qx_oneSelf (Q : Params) (n : ℕ) (q : Fin 1 → Fin 4 → ℝ) (i : Fin (n + 1) ⊕ Fin 2) :
    (oneSelfS Q n).qx 0 0 (fun s μ => (q s μ : ℂ)) i =
      cx (Sum.elim (fun _ => restMomentum Q.m + q 0) (fun _ => q 0) i) := by
  funext μ
  rcases i with i | i <;> simp [ProjLines.qx, oneSelfS, cx, add_comm]

/-- The rational integrand at real momenta and `ε`. -/
theorem ratF_oneSelf (Q : Params) (n : ℕ)
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (ε : ℝ) (α β : Fin 4)
    (q : Fin 1 → Fin 4 → ℝ) :
    (oneSelfS Q n).ratF 0 (oneSelfP Q n X α β) ε 0 (fun s μ => (q s μ : ℂ)) =
      kappaSE Q.e * ((propDenom Q.m ε (restMomentum Q.m + q 0))⁻¹ ^ (n + 1) *
        ((propDenom Q.mγ ε (q 0))⁻¹ * (propDenom Q.Λ ε (q 0))⁻¹) *
          seChain (X (electronNumerator Q.m (restMomentum Q.m + q 0)))
            (pvPhotonNum Q.mγ Q.Λ) α β) := by
  have hd : ∀ i, (oneSelfS Q n).den 0 ε 0 (fun s μ => (q s μ : ℂ)) i =
      propDenom ((oneSelfS Q n).M i) ε
        (Sum.elim (fun _ => restMomentum Q.m + q 0) (fun _ => q 0) i) := fun i => by
    rw [ProjLines.den, qx_oneSelf, ← dot_eq, propDenom]
    push_cast
    rfl
  rw [ProjLines.ratF, oneSelfP, oneSelfE, qx_oneSelf, Fintype.prod_sum_type]
  simp only [hd, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, ← electronNumerator_eq]
  change _ * ((∏ _ : Fin (n + 1), (propDenom Q.m ε _)⁻¹) * ((propDenom Q.mγ ε _)⁻¹ *
    (propDenom Q.Λ ε _)⁻¹)) = _
  rw [Fin.prod_const]
  ring

/-- The factor of the one-loop self-energy graphs. -/
noncomputable def linkSelfOneK (Q : Params) (k : Fin 4 → ℝ) : ℂ :=
  (Q.e : ℂ) ^ 2 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ))⁻¹ * linkPhot Q k

/-- The integrand of the trace with `1 + γ⁰`. -/
noncomputable def oneSelfF (Q : Params) (n : ℕ)
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 1 → Fin 4 → ℂ) : ℂ :=
  ∑ α, ∑ β, ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Dirac.gamma 0) α β *
    (oneSelfS Q n).ratF 0 (oneSelfP Q n X β α) 0 0 w

/-- The photon contraction of a one-loop chain. -/
noncomputable def oneChain (Y : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ r : Fin 4, sdTraceMetricSign r • (Dirac.gamma r * Y * Dirac.gamma r)

theorem seChain_pv (Q : Params) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    seChain A (pvPhotonNum Q.mγ Q.Λ) = ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) • oneChain A := by
  rw [seChain, oneChain, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_eq_single ν]
  · rw [pvPhotonNum, smul_smul]
    push_cast
    rw [metric_eq, ite_eq_left rfl, mul_comm]
  · intro ρ _ hρ
    rw [pvPhotonNum]
    push_cast
    rw [metric_eq, ite_eq_right (Ne.symm hρ), zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem oneChain_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    oneChain (c • A) = c • oneChain A := by
  simp only [oneChain, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem oneChain_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    oneChain (A + B) = oneChain A + oneChain B := by
  simp only [oneChain, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

theorem oneSelfF_real (Q : Params) (n : ℕ)
    (X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) (q : Fin 1 → Fin 4 → ℝ) :
    oneSelfF Q n X (fun s μ => (q s μ : ℂ)) =
      kappaSE Q.e * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) *
        ((propDenom Q.mγ 0 (q 0))⁻¹ * (propDenom Q.Λ 0 (q 0))⁻¹) * ((1 + Dirac.gamma 0) *
          oneChain ((propDenom Q.m 0 (restMomentum Q.m + q 0))⁻¹ ^ (n + 1) •
            X (electronNumerator Q.m (restMomentum Q.m + q 0)))).trace := by
  simp only [oneSelfF, ratF_oneSelf, seChain_pv, oneChain_smul, Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem propDenom_smul {m : ℝ} (hm : m ≠ 0) (M : ℝ) (k : Fin 4 → ℝ) :
    propDenom M 0 ((-m) • k) =
      (m : ℂ) ^ 2 * (dotV (cx k) (cx k) + ((M / m : ℝ) : ℂ) ^ 2) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h : cx ((-m) • k) = (-m : ℂ) • cx k := by funext μ; simp [cx]
  have hd := dot_eq ((-m) • k) ((-m) • k)
  rw [h, Check.dotV_smul_left, Check.dotV_smul_right] at hd
  rw [propDenom, ofReal_add, hd]
  push_cast
  field_simp
  ring

theorem rest_sub (m : ℝ) (k : Fin 4 → ℝ) :
    cx (restMomentum m + (-m) • k) = (m : ℂ) • (sdUnitRestMomentum - cx k) := by
  funext μ
  simp only [cx, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ofReal_add, rest_eq]
  push_cast
  ring

/-- **The integrand at real photon momenta.** -/
theorem oneSelfF_unit {Q : Params} (hm : Q.m ≠ 0) (n : ℕ)
    {X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {Y : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hY : ∀ k, seCtDen1 k 1 ≠ 0 → ((Q.m : ℂ) ^ 2 * seCtDen1 k 1)⁻¹ ^ (n + 1) •
      X ((Q.m : ℂ) • sdUnitNumerator (sdUnitRestMomentum - k)) = (Q.m : ℂ)⁻¹ • Y k)
    (k : Fin 4 → ℝ) (hk : dotV (cx k) (cx k) ≠ 0)
    (hD : ∀ i, (oneSelfS Q n).den 0 0 0 (fun _ μ => (((-Q.m) • k) μ : ℂ)) i ≠ 0) :
    oneSelfF Q n X (fun _ μ => (((-Q.m) • k) μ : ℂ)) = linkSelfOneK Q k *
      ((dotV (cx k) (cx k))⁻¹ * ((1 + Dirac.gamma 0) * oneChain (Y (cx k))).trace) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hp : ∀ i, propDenom ((oneSelfS Q n).M i) 0
      (Sum.elim (fun _ => restMomentum Q.m + (-Q.m) • k) (fun _ => (-Q.m) • k) i) ≠ 0 := fun i => by
    have h := hD i
    rw [ProjLines.den, qx_oneSelf Q n (fun _ => (-Q.m) • k), ← dot_eq] at h
    rw [propDenom]
    push_cast at h ⊢
    exact h
  have h1 := hp (.inl 0)
  have h2 := hp (.inr 0)
  have h3 := hp (.inr 1)
  change propDenom Q.m 0 (restMomentum Q.m + (-Q.m) • k) ≠ 0 at h1
  change propDenom Q.mγ 0 ((-Q.m) • k) ≠ 0 at h2
  change propDenom Q.Λ 0 ((-Q.m) • k) ≠ 0 at h3
  have he : propDenom Q.m 0 (restMomentum Q.m + (-Q.m) • k) =
      (Q.m : ℂ) ^ 2 * seCtDen1 (cx k) 1 := by
    rw [propDenom, ofReal_add, dot_eq, rest_sub, Check.dotV_smul_left, Check.dotV_smul_right]
    simp only [seCtDen1, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring
  have hn : electronNumerator Q.m (restMomentum Q.m + (-Q.m) • k) =
      (Q.m : ℂ) • sdUnitNumerator (sdUnitRestMomentum - cx k) := by
    rw [electronNumerator_eq, rest_sub, Check.slashV_smul, sdUnitNumerator]
    module
  rw [he] at h1
  rw [propDenom_smul hm] at h2 h3
  rw [oneSelfF_real Q n X fun _ => (-Q.m) • k, he, hn, hY _ (right_ne_zero_of_mul h1),
    oneChain_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, propDenom_smul hm,
    propDenom_smul hm, linkSelfOneK,
    linkPhot_eq hm _ (right_ne_zero_of_mul h2) (right_ne_zero_of_mul h3)]
  have hI : kappaSE Q.e = (Q.e : ℂ) ^ 2 * ((2 * Real.pi) ^ 4 : ℂ)⁻¹ := by
    rw [kappaSE, one_div, inv_I, mul_pow]
    push_cast
    linear_combination ((Q.e : ℂ) ^ 2 * ((2 * Real.pi) ^ 4 : ℂ)⁻¹ * (I ^ 2 - 1)) * I_sq
  rw [hI]
  generalize ((1 + Dirac.gamma 0) * oneChain (Y (cx k))).trace = T
  simp only [mul_inv]
  generalize (dotV (cx k) (cx k) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ = a₁
  generalize (dotV (cx k) (cx k) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2)⁻¹ = a₂
  field_simp

/-! ### The contour value -/

theorem smul_shiftPt (m σ : ℝ) (a : ℂ) (k : Fin 1 → Fin 4 → ℝ) :
    (-m : ℂ) • shiftPt a (fun _ => σ) k = shiftPt a (fun _ => -m * σ) ((-m) • k) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [shiftPt, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp [shiftPt]

/-- **A one-loop self-energy chain on the shell**: the `ε → 0⁺` limit exists, and its trace with
`1 + γ⁰` is a contour value. -/
theorem exists_contourValue_selfOne {Q : Params} {σ : ℝ} (hσ : Shift Q σ) (n : ℕ)
    {X : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hX : (oneSelfS Q n).NumerM 0 (fun t w => X (oneSelfE Q n t w)) (oneSelfDeg n))
    {Y : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hY : ∀ k, seCtDen1 k 1 ≠ 0 → ((Q.m : ℂ) ^ 2 * seCtDen1 k 1)⁻¹ ^ (n + 1) •
      X ((Q.m : ℂ) • sdUnitNumerator (sdUnitRestMomentum - k)) = (Q.m : ℂ)⁻¹ • Y k)
    {V : ℝ → Fin 4 → Fin 4 → ℂ}
    (hV : ∀ ε, 0 < ε → ∀ α β, V ε α β = QED.OneLoop.energyFirstIntegral fun q =>
      kappaSE Q.e * ((propDenom Q.m ε (restMomentum Q.m + q))⁻¹ ^ (n + 1) *
        ((propDenom Q.mγ ε q)⁻¹ * (propDenom Q.Λ ε q)⁻¹) *
          seChain (X (electronNumerator Q.m (restMomentum Q.m + q)))
            (pvPhotonNum Q.mγ Q.Λ) α β)) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ α β, Tendsto (fun ε => V ε α β) (𝓝[>] 0) (𝓝 (A α β))) ∧
      ContourValue (L := 1) (fun _ => σ) (fun k => linkSelfOneK Q (k 0) *
        ((dotV (cx (k 0)) (cx (k 0)))⁻¹ *
          ((1 + Dirac.gamma 0) * oneChain (Y (cx (k 0)))).trace))
        (((Q.m : ℂ) ^ 4)⁻¹ * ((1 + Dirac.gamma 0) * A).trace) := by
  have hm := hσ.hm
  have hmne : -Q.m ≠ 0 := neg_ne_zero.2 hm.ne'
  have hb := gap_oneSelf hσ n
  have hN := numer_oneSelf hX
  have hder := fun α β => ProjLines.hasDerivAt_ratF (hN α β) (powerCount_oneSelf Q n) hb
  set b : Fin 1 → ℝ := fun _ => -Q.m * σ with hbdef
  set A : Matrix (Fin 4) (Fin 4) ℂ := .of fun α β =>
    I ^ 1 * ∫ ℓ, (oneSelfS Q n).ratF 0 (oneSelfP Q n X α β) 0 0 (shiftPt I b ℓ) with hA
  have hint : Integrable fun ℓ => oneSelfF Q n X (shiftPt I b ℓ) :=
    integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
      (hder β α).1.const_mul _
  have htr : ((1 + Dirac.gamma 0) * A).trace = I * ∫ ℓ, oneSelfF Q n X (shiftPt I b ℓ) := by
    have h : ∫ ℓ, oneSelfF Q n X (shiftPt I b ℓ) = ∑ α, ∑ β,
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Dirac.gamma 0) α β *
          ∫ ℓ, (oneSelfS Q n).ratF 0 (oneSelfP Q n X β α) 0 0 (shiftPt I b ℓ) :=
      (integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
        (hder β α).1.const_mul _).trans (Finset.sum_congr rfl fun α _ =>
          (integral_finsetSum _ fun β _ => (hder β α).1.const_mul _).trans
            (Finset.sum_congr rfl fun β _ => integral_const_mul _ _))
    rw [h, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hA, Matrix.of_apply]
    ring
  refine ⟨A, fun α β => ?_, fun w => oneSelfF Q n X ((-Q.m : ℂ) • w), fun ℓ => ?_,
    fun ℓ hℓ => ?_, ?_, ?_⟩
  · have h := (ProjLines.tendsto_ratF (hN α β) (powerCount_oneSelf Q n) hb).self_of_nhds
    rw [ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hV ε hε, ← QED.TwoLoop.jointEnergyFirstIntegral_one_eq]
    congr 1
    funext ℓ
    exact ratF_oneSelf Q n X ε α β ℓ
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb ((-Q.m) • ℓ)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h3 := hD a ha
    rw [← smul_shiftPt] at h3
    refine Finset.analyticAt_fun_sum _ fun α _ => Finset.analyticAt_fun_sum _ fun β _ =>
      analyticAt_const.mul ?_
    exact (ProjLines.analyticAt_ratF (hN β α) (ε := 0)
      (x := (0, (-Q.m : ℂ) • shiftPt a (fun _ => σ) ℓ))
        h3).comp (f := fun w : Fin 1 → Fin 4 → ℂ => ((0 : ℂ), (-Q.m : ℂ) • w))
          (analyticAt_const.prod ((((-Q.m : ℂ) •
            ContinuousLinearMap.id ℂ (Fin 1 → Fin 4 → ℂ))).analyticAt _))
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb ((-Q.m) • ℓ)
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [eventually_dotV_ne_zero (fun _ => hσ.pos.ne') hℓ, hev] with a h3 h4
    have h5 := hD a (by simpa using h4)
    have e : (-Q.m : ℂ) • shiftPt a (fun _ => σ) ℓ =
        fun _ μ => (((-Q.m) • realPt a (fun _ => σ) ℓ 0) μ : ℂ) := by
      rw [shiftPt_ofReal]
      funext s μ
      rw [Subsingleton.elim s 0]
      simp
    rw [← smul_shiftPt, e] at h5
    rw [e]
    exact oneSelfF_unit hm.ne' n hY _ (h3 0) h5
  · simp only [smul_shiftPt]
    exact (integrable_comp_smul_iff volume _ hmne).2 hint
  · simp only [smul_shiftPt]
    rw [htr, Measure.integral_comp_smul volume (fun ℓ => oneSelfF Q n X (shiftPt I b ℓ)) (-Q.m),
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Complex.real_smul]
    rw [show (-Q.m) ^ (1 * 4) = Q.m ^ 4 by ring, abs_of_pos (inv_pos.2 (pow_pos hm _))]
    push_cast
    ring

/-! ### The two graphs -/

theorem numerM_oneSelfE (Q : Params) (n : ℕ) :
    (oneSelfS Q n).NumerM 0 (oneSelfE Q n) (Pi.single (.inl 0) 1) :=
  ProjLines.NumerM.slash _ _ _

/-- **The one-loop self-energy on the shell.** -/
theorem contourValue_selfOne_zero {Q : Params} {σ : ℝ} (hσ : Shift Q σ) :
    ContourValue (L := 1) (fun _ => σ)
      (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 0 (cx (k 0)))
      (((Q.m : ℂ) ^ 4)⁻¹ *
        ((1 + Dirac.gamma 0) * seOneLoopLimit Q (restMomentum Q.m)).trace) := by
  have hm := hσ.hm
  have hγ : 0 < Q.mγ := (mul_pos hm hσ.pos).trans hσ.lt_mγ
  have hΛ : 0 < Q.Λ := (mul_pos hm hσ.pos).trans hσ.lt_Λ
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨A, hA, hc⟩ := exists_contourValue_selfOne hσ 0 (X := fun E => E)
    (Y := fun k => (seCtDen1 k 1)⁻¹ • sdUnitNumerator (sdUnitRestMomentum - k))
    (V := fun ε α β => QED.OneLoop.energyFirstIntegral fun q =>
      selfEnergyIntegrand Q ε (restMomentum Q.m) q α β)
    (by simpa [oneSelfDeg] using numerM_oneSelfE Q 0)
    (fun k hk => by
      rw [smul_smul, smul_smul, zero_add, pow_one]
      congr 1
      field_simp)
    (fun ε hε α β => by
      congr 1
      funext q
      rw [selfEnergyIntegrand_eq_seChain,
          QED.TwoLoop.Bridge.electronPropagator_eq_smul, seChain_smul_in,
        photonPropagator_eq_scalar _ _ hε.ne', seChain_smul_photon, smul_smul, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, kappaSE]
      ring)
  have hd : ∀ M : ℝ, 0 < M → -(Q.m + M) ^ 2 < Minkowski.dot (restMomentum Q.m)
      (restMomentum Q.m) := fun M hM => by
    rw [QED.TwoLoop.PauliZero.dot_restMomentum]
    nlinarith
  have hAe : A = seOneLoopLimit Q (restMomentum Q.m) := by
    ext α β
    exact tendsto_nhds_unique (hA α β)
      (tendsto_energyFirstIntegral_selfEnergyIntegrand hm hγ hΛ (hd _ hγ) (hd _ hΛ) α β)
  rw [← hAe]
  convert hc using 3 with k
  rw [oneChain_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, seCtSelfOne, zero_add,
    pow_one, mul_assoc, seCtSelfOneNum]
  simp only [zero_add, pow_one]
  rfl

/-- **The graph with one electron counterterm on the shell.** -/
theorem contourValue_selfOne_ct {Q : Params} {σ : ℝ} (hσ : Shift Q σ) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ α β, Tendsto (fun ε : ℝ => contractionValue₂ { Q with ε := ε } repF ![restMomentum Q.m]
        ![restMomentum Q.m] ![] ![α] ![β] ![]) (𝓝[>] 0) (𝓝 (A α β))) ∧
      ContourValue (L := 1) (fun _ => σ) (fun k => linkSelfOneK Q (k 0) *
        (-(Q.δ₂ : ℂ) * seCtSelfOne 0 (cx (k 0)) -
          ((Q.δm : ℂ) - Q.δ₂) * seCtSelfOne 1 (cx (k 0))))
        (((Q.m : ℂ) ^ 4)⁻¹ * ((1 + Dirac.gamma 0) * A).trace) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsq : ∀ v, sdUnitNumerator v * sdUnitNumerator v =
      (2 : ℂ) • sdUnitNumerator v - (dotV v v + 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := fun v => by
    rw [sdUnitNumerator, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Check.slashV_sq]
    module
  obtain ⟨A, hA, hc⟩ := exists_contourValue_selfOne hσ 1
    (X := fun E => -(E * ((Q.δ₂ : ℂ) • ((Q.m : ℂ) • 1 - E) +
      ((Q.δm * Q.m : ℝ) : ℂ) • 1) * E))
    (Y := fun k => (-(Q.δ₂ : ℂ) * (seCtDen1 k 1)⁻¹) •
        sdUnitNumerator (sdUnitRestMomentum - k) +
      (-((Q.δm : ℂ) - Q.δ₂) * (seCtDen1 k 1 ^ 2)⁻¹) •
        sdUnitNumerator (sdUnitRestMomentum - k) ^ 2)
    (V := fun ε α β => contractionValue₂ { Q with ε := ε } repF ![restMomentum Q.m]
        ![restMomentum Q.m] ![] ![α] ![β] ![])
    (by
      have hE := numerM_oneSelfE Q 1
      have hc : (oneSelfS Q 1).NumerM 0 (fun t w => (Q.δ₂ : ℂ) •
          ((Q.m : ℂ) • 1 - oneSelfE Q 1 t w) + ((Q.δm * Q.m : ℝ) : ℂ) • 1)
          (Pi.single (.inl 0) 1) := by
        convert ProjLines.NumerM.slash (S := oneSelfS Q 1) (a := 0) (Q.δ₂ : ℂ)
          ((Q.δm * Q.m : ℝ) : ℂ) (.inl 0) using 3 with t w
        rw [oneSelfE]
        module
      intro i j
      have h := (((hE.mul hc).mul hE) i j).const_mul (-1)
      simp only [neg_mul, one_mul] at h
      refine h.mono (le_of_eq ?_)
      rw [oneSelfDeg, ← Pi.single_add, ← Pi.single_add])
    (fun k hk => by
      set U := sdUnitNumerator (sdUnitRestMomentum - k) with hU
      have hD : dotV (sdUnitRestMomentum - k) (sdUnitRestMomentum - k) + 1 = seCtDen1 k 1 := rfl
      have h2 : U * U = (2 : ℂ) • U - seCtDen1 k 1 • 1 := by rw [hU, hsq, hD]
      generalize seCtDen1 k 1 = D at hk h2
      have h3 : U * U * U = (2 : ℂ) • (U * U) - D • U := by
        rw [h2, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, h2]
      have e : -((Q.m : ℂ) • U * ((Q.δ₂ : ℂ) • ((Q.m : ℂ) • 1 - (Q.m : ℂ) • U) +
          ((Q.δm * Q.m : ℝ) : ℂ) • 1) * ((Q.m : ℂ) • U)) =
          ((Q.m : ℂ) ^ 3 * -((Q.δm : ℂ) - Q.δ₂)) • (U * U) +
            ((Q.m : ℂ) ^ 3 * (-(Q.δ₂ : ℂ) * D)) • U := by
        have e1 : -((Q.m : ℂ) • U * ((Q.δ₂ : ℂ) • ((Q.m : ℂ) • 1 - (Q.m : ℂ) • U) +
            ((Q.δm * Q.m : ℝ) : ℂ) • 1) * ((Q.m : ℂ) • U)) =
            ((Q.m : ℂ) ^ 3 * Q.δ₂) • (U * U * U) -
              ((Q.m : ℂ) ^ 3 * ((Q.δ₂ : ℂ) + Q.δm)) • (U * U) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_sub, smul_smul]
          push_cast
          module
        rw [e1, h3]
        module
      rw [e, pow_two U, inv_pow, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul, add_comm]
      congr 2 <;> field_simp <;> ring)
    (fun ε hε α β => by
      refine contractionValue₂_of_one_chord _ f_isChord_iff (fMom (restMomentum Q.m))
        (f_isConserved _) (fun ℓ => (fMom_apply _ ℓ).1) ![α] ![β] ![] _ (restMomentum Q.m)
        fun ℓ => (f_integrand { Q with ε := ε } _ ℓ α β).trans ?_
      have hn : ∀ k, Dirac.slash k = (Q.m : ℂ) • 1 - electronNumerator Q.m k := fun k => by
        rw [electronNumerator, sub_sub_cancel]
      simp only
      rw [electronInsertion_eq_smul, seChain_smul_in, photonPropagator_eq_scalar _ _ hε.ne',
        seChain_smul_photon, smul_smul, Matrix.smul_apply, smul_eq_mul, fermionCtMatrix, hn]
      ring)
  refine ⟨A, hA, ?_⟩
  convert hc using 3 with k
  rw [oneChain_add, oneChain_smul, oneChain_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  have h0 : oneChain (sdUnitNumerator (sdUnitRestMomentum - cx (k 0))) =
      seCtSelfOneNum 0 (cx (k 0)) := by
    simp only [seCtSelfOneNum, oneChain, zero_add, pow_one]
  have h1 : oneChain (sdUnitNumerator (sdUnitRestMomentum - cx (k 0)) ^ 2) =
      seCtSelfOneNum 1 (cx (k 0)) := rfl
  rw [h0, h1, seCtSelfOne, seCtSelfOne]
  simp only [zero_add, pow_one, Nat.reduceAdd]
  ring

end QED.ChainProof.SetECtProj

end
