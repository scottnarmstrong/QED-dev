/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjTwoPv
public import QED.GradedProof.SE2FormRX
public import QED.ThreeLoopE.SetECtNumS0
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The two-loop self-energy graphs on the shell as contour values

`selfRep s` is the crossed (`s = 0`) or rainbow (`s = 1`) two-loop self-energy graph. At the rest
momentum `p = (m, 0, 0, 0)` its value for `ε > 0` is the joint energy-first integral of a rational
function with the seven lines `selfS Q s` (`contractionValue₂_self`). These satisfy the power
counting (`powerCount_self`) and, on the contour with photon energies `m σ`, the gap condition
(`gap_self`), so no threshold enters.

`contourValue_self`: if `A` is the `ε → 0⁺` limit of the graph, `m⁻⁸ tr ((1 + γ⁰) A)` is the contour
value of `linkSelfK Q k₁ k₂ * seCtSelf s k₁ k₂`, in the photon momenta at unit mass. By
`seCtSelf_eq` this is a combination of the labels `S0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel QED.GradedProof.SE2 QED.TwoLoop.Routing QED.TwoLoop.Enumeration
open QED.TwoLoop.Insertion QED.TwoLoop.Relabel QED.TwoLoop.Bridge QED.TwoLoop.LimitCovariance
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.JointIntegralInvariance
open QED.TwoLoop.PauliZero (restMomentum)
open QED.Integration.TwoLoop (lineDenom castLoopMatrix)
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ThreeLoopD.SetDTrace (sdTraceMetricSign sdUnitNumerator sdUnitRestMomentum)
open QED.ThreeLoopE.SetETrace QED.ChainProof.SetECtNumLink

namespace QED.ChainProof.SetECtProj

/-! ### The graphs and their lines -/

/-- The crossed and the rainbow two-loop self-energy graph. -/
def selfRep (s : Fin 2) : Contraction 1 0 k_gggg := ![repX, repR] s

/-- The seven lines of `selfRep s` at the rest momentum: three electron lines and, for each photon,
a line of mass `m_γ` and one of mass `Λ`. -/
noncomputable def selfS (Q : Params) (s : Fin 2) : ProjLines 2 (Fin 7) where
  row := ![aX, aR] s
  q := ![ppX, ppR] s (restMomentum Q.m)
  c := 0
  M := massesSE Q

/-- The photon weight of `selfRep s`. -/
noncomputable def selfW (Q : Params) (s : Fin 2) : (Fin 4 → Fin 4) → ℂ := ![wX Q, wR Q] s

/-- The constant of the numerator. -/
noncomputable def selfC (Q : Params) : ℂ :=
  (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ * ((I * Q.e) ^ 4 * (1 / I) ^ 3)

/-- The numerator matrix of `selfRep s` at complex loop momenta. -/
noncomputable def selfN (Q : Params) (s : Fin 2) (t : ℂ) (w : Fin 2 → Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let E := fun i : Fin 7 => (-1 : ℂ) • slashV ((selfS Q s).qx 0 t w i) + (Q.m : ℂ) • 1
  chain4 (selfW Q s) (E 2) (E 1) (E 0)

/-- The entries of the numerator. -/
noncomputable def selfP (Q : Params) (s : Fin 2) (α β : Fin 4) (t : ℂ) (w : Fin 2 → Fin 4 → ℂ) :
    ℂ := selfC Q * selfN Q s t w α β

/-- The degrees of the numerator. -/
def selfDeg : Fin 7 → ℕ := ![1, 1, 1, 0, 0, 0, 0]

theorem numer_self (Q : Params) (s : Fin 2) (α β : Fin 4) :
    (selfS Q s).Numer 0 (selfP Q s α β) selfDeg := by
  refine ProjLines.Numer.const_mul _ ?_
  have hE : ∀ i : Fin 7, (selfS Q s).NumerM 0
      (fun t w => (-1 : ℂ) • slashV ((selfS Q s).qx 0 t w i) + (Q.m : ℂ) • 1) (Pi.single i 1) :=
    fun i => ProjLines.NumerM.slash _ _ _
  have hc : ∀ M, (selfS Q s).NumerM 0 (fun _ _ => M) 0 := ProjLines.NumerM.const
  simp only [selfN, chain4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ProjLines.Numer.sum _ fun l => ProjLines.Numer.const_mul _ ?_
  have h := (((((hc (Dirac.gamma (l 3))).mul (hE 2)).mul (hc (Dirac.gamma (l 2)))).mul
    (hE 1)).mul (hc (Dirac.gamma (l 1)))).mul (hE 0) |>.mul (hc (Dirac.gamma (l 0)))
  refine (h α β).mono (le_of_eq ?_)
  funext i
  fin_cases i <;> simp [selfDeg]

/-! ### The value for `ε > 0` -/

theorem qx_self (Q : Params) (s : Fin 2) (i : Fin 7) (ℓ : Fin 2 → Fin 4 → ℝ) :
    (selfS Q s).qx 0 0 (fun s μ => (ℓ s μ : ℂ)) i =
      cx (QED.Integration.TwoLoop.lineMomentum (castLoopMatrix (![aX, aR] s))
        (![ppX, ppR] s (restMomentum Q.m)) i ℓ) := by
  funext μ
  simp [ProjLines.qx, selfS, cx, QED.Integration.TwoLoop.lineMomentum, castLoopMatrix]

theorem den_self (Q : Params) (s : Fin 2) (ε : ℝ) (i : Fin 7) (ℓ : Fin 2 → Fin 4 → ℝ) :
    (selfS Q s).den 0 ε 0 (fun s μ => (ℓ s μ : ℂ)) i =
      lineDenom (castLoopMatrix (![aX, aR] s)) (![ppX, ppR] s (restMomentum Q.m)) (massesSE Q) ε i
        ℓ := by
  rw [ProjLines.den, qx_self, lineDenom, ← dot_eq]
  push_cast
  rfl

theorem electronNumerator_eq (m : ℝ) (k : Fin 4 → ℝ) :
    electronNumerator m k = (-1 : ℂ) • slashV (cx k) + (m : ℂ) • 1 := by
  rw [electronNumerator, slash_eq]
  module

theorem numG_self (Q : Params) (s : Fin 2) (ℓ : Fin 2 → Fin 4 → ℝ) :
    numG Q (selfRep s) (restMomentum Q.m) ℓ =
      ((I * Q.e) ^ 4 * (1 / I) ^ 3) • selfN Q s 0 fun s μ => (ℓ s μ : ℂ) := by
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · obtain ⟨i1, i2, i3, -, -⟩ := idxX_apply
    refine (numG_repX Q _ ℓ).trans ?_
    simp only [selfN, qx_self, electronNumerator_eq, xMom, i1, i2, i3]
    rfl
  · obtain ⟨i1, i2, i3, -, -⟩ := idxR_apply
    refine (numG_repR Q _ ℓ).trans ?_
    simp only [selfN, qx_self, electronNumerator_eq, rMom, i1, i2, i3]
    rfl

/-- **The value of the graph for `ε > 0`** as the integral of a rational function. -/
theorem contractionValue₂_self (Q : Params) (s : Fin 2) {ε : ℝ} (hε : 0 < ε) (α β : Fin 4) :
    contractionValue₂ { Q with ε := ε } (selfRep s) ![restMomentum Q.m] ![restMomentum Q.m] ![]
        ![α] ![β] ![] =
      jointEnergyFirstIntegral 2 fun ℓ =>
        (selfS Q s).ratF 0 (selfP Q s α β) ε 0 fun s μ => (ℓ s μ : ℂ) := by
  have hL : loopCount (selfRep s) = 2 := by
    revert s; exact Fin.forall_fin_two.2 ⟨loopCount_repX, loopCount_repR⟩
  have hcyc : ∀ x, Equiv.Perm.SameCycle (selfRep s).1.1 x (.inl 0) := by
    have h0 : ∀ x, Equiv.Perm.SameCycle repX.1.1 x (.inl 0) :=
      sameCycle_of_pow (n := 5) (by decide +kernel)
    have h1 : ∀ x, Equiv.Perm.SameCycle repR.1.1 x (.inl 0) :=
      sameCycle_of_pow (n := 5) (by decide +kernel)
    clear hL
    revert s
    exact Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hden : ∀ ℓ, amplitudeDenominator { Q with ε := ε } (selfRep s) (zeroFlavoring k_gggg)
      (lineMomentum₂ (selfRep s) ![restMomentum Q.m] ![restMomentum Q.m] ![] ℓ) =
        ∏ i, ((selfS Q s).den 0 ε 0 (fun s μ => (ℓ s μ : ℂ)) i)⁻¹ := by
    intro ℓ
    simp only [den_self]
    clear hL hcyc
    revert s
    exact Fin.forall_fin_two.2 ⟨x_denominator { Q with ε := ε } _ ℓ,
      r_denominator { Q with ε := ε } _ ℓ⟩
  unfold contractionValue₂
  rw [hL]
  congr 1
  funext ℓ
  have hN := congrFun (congrFun (numG_self Q s ℓ) α) β
  rw [regulatedAmplitude₂_eq_zeroFlavoring _ hcyc,
    contractionAmplitude₂_eq { Q with ε := ε } hε.ne', hden, ProjLines.ratF, selfP, selfC,
    mul_assoc (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹, ← smul_eq_mul ((I * (Q.e : ℂ)) ^ 4 * _),
    ← Matrix.smul_apply, ← hN, ← mul_assoc]
  rfl

/-! ### Power counting and gap -/

/-- The photon rows. -/
def selfPh : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]

theorem powerCount_self (Q : Params) (s : Fin 2) : (selfS Q s).PowerCount selfDeg := by
  have hN : IsUnit selfPh.det := by simp [selfPh, Matrix.det_fin_two]
  have hle : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : Fin 2 → E),
      (selfS Q s).maj selfDeg ℓ ≤ ∏ c, ((1 + ‖matrixAct E selfPh ℓ c‖) ^ 5)⁻¹ := by
    intro E _ _ ℓ
    have e0 : matrixAct E selfPh ℓ 0 = ℓ 0 := by
      simp [matrixAct_apply, selfPh, Fin.sum_univ_two]
    have e1 : matrixAct E selfPh ℓ 1 = ℓ 0 - ℓ 1 := by
      simp [matrixAct_apply, selfPh, Fin.sum_univ_two, sub_eq_add_neg]
    have h0 := norm_nonneg (ℓ 0)
    have h1 := norm_nonneg (ℓ 1)
    have h2 := norm_nonneg (ℓ 0 - ℓ 1)
    have h3 := norm_sub_le (ℓ 0) (ℓ 1)
    have h4 : ‖-ℓ 0 + ℓ 1‖ = ‖ℓ 0 - ℓ 1‖ := by rw [neg_add_eq_sub, norm_sub_rev]
    rw [Fin.prod_univ_two, e0, e1, ProjLines.maj]
    obtain ⟨a, ha⟩ : ∃ a, ‖ℓ 0‖ = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, ‖ℓ 1‖ = b := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ‖ℓ 0 - ℓ 1‖ = c := ⟨_, rfl⟩
    rw [hc] at h2 h3 h4
    rw [ha] at h0 h3
    rw [hb] at h1 h3
    rw [ha, hc]
    revert s
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : (∏ i, ((1 + ‖rowv ((selfS Q 0).row i) ℓ‖) ^ selfDeg i *
          ((1 + ‖rowv ((selfS Q 0).row i) ℓ‖) ^ 2)⁻¹)) =
          (1 + b)⁻¹ * (((1 + a) ^ 5)⁻¹ * ((1 + c) ^ 5)⁻¹) := by
        simp [Fin.prod_univ_seven, selfS, aX, selfDeg, rowv, Fin.sum_univ_two, h4,
          ← sub_eq_add_neg, ha, hb, hc]
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    · have e : (∏ i, ((1 + ‖rowv ((selfS Q 1).row i) ℓ‖) ^ selfDeg i *
          ((1 + ‖rowv ((selfS Q 1).row i) ℓ‖) ^ 2)⁻¹)) =
          ((1 + a) * ((1 + a) * (1 + b)))⁻¹ * (((1 + a) ^ 4)⁻¹ * ((1 + c) ^ 4)⁻¹) := by
        simp [Fin.prod_univ_seven, selfS, aR, selfDeg, rowv, Fin.sum_univ_two,
          ← sub_eq_add_neg, ha, hb, hc]
        field_simp
      have h5 : (1 + a) * (1 + c) ≤ (1 + a) * ((1 + a) * (1 + b)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h0 h1]) (by positivity)
      rw [e]
      calc _ ≤ ((1 + a) * (1 + c))⁻¹ * (((1 + a) ^ 4)⁻¹ * ((1 + c) ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h5) (by positivity)
        _ = _ := by field_simp
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
      [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure],
      Module.finrank ℝ E < 5 → |LinearMap.det (matrixAct E selfPh)| = 1 →
      Integrable ((selfS Q s).maj selfDeg (E := E)) := by
    intro E _ _ _ _ _ _ hE hdet
    have h1 : Integrable fun x : E => ((1 + ‖x‖) ^ 5)⁻¹ := by
      refine (integrable_one_add_norm (μ := (volume : Measure E)) (r := 5)
        (by exact_mod_cast hE)).congr (.of_forall fun x => ?_)
      simp only
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      norm_num
    have h2 : Integrable fun k : Fin 2 → E => ∏ c, ((1 + ‖k c‖) ^ 5)⁻¹ :=
      Integrable.fintype_prod fun _ => h1
    refine ((measurePreserving_of_abs_det hdet).integrable_comp_of_integrable h2).mono' ?_
      (.of_forall fun ℓ => ?_)
    · refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ => ?_)
      have := continuous_rowv (E := E) ((selfS Q s).row i)
      exact ((continuous_const.add this.norm).pow _).mul
        (((continuous_const.add this.norm).pow 2).inv₀ fun ℓ =>
          pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')
    · rw [Real.norm_eq_abs, abs_of_nonneg (ProjLines.maj_nonneg _ _)]
      exact hle E ℓ
  exact ⟨key ℝ (by simp) (abs_det_matrixAct hN).1, key (Fin 4 → ℝ) (by simp)
    (abs_det_matrixAct hN).2⟩

/-- The loop momenta `p - m k₁`, `p - m (k₁ + k₂)` at the photon momenta `m k₁`, `m k₂`. -/
def selfLoop : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; -1, -1]

/-- The energies of the loop momenta at the photon energies `m σ`. -/
def selfB (Q : Params) (σ : ℝ) (s : Fin 2) : ℝ := Q.m + Q.m * ∑ r, selfLoop s r * σ

/-- **The contour meets no pole.** -/
theorem gap_self {Q : Params} {σ : ℝ} (h : Shift Q σ) (s : Fin 2) :
    (selfS Q s).Gap (selfB Q σ) := by
  have h0 := mul_pos h.hm h.pos
  have h1 := h.lt_one
  have h2 := h.pos
  have hm := h.hm
  have hg : (Q.m * σ) ^ 2 < Q.mγ ^ 2 := by nlinarith [h.lt_mγ]
  have hl : (Q.m * σ) ^ 2 < Q.Λ ^ 2 := by nlinarith [h.lt_Λ]
  have he1 : (Q.m * (1 - σ)) ^ 2 < Q.m ^ 2 := by
    rw [mul_pow]; exact mul_lt_of_lt_one_right (by positivity) (by nlinarith)
  have he2 : (Q.m * (1 - 2 * σ)) ^ 2 < Q.m ^ 2 := by
    rw [mul_pow]; exact mul_lt_of_lt_one_right (by positivity) (by nlinarith)
  intro i
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> fin_cases i <;>
    simp only [ProjLines.off, selfS, selfB, selfLoop, aX, aR, ppX, ppR, massesSE, restMomentum,
      Fin.sum_univ_two, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Pi.zero_apply, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
  all_goals first
    | (convert he1 using 2 <;> ring1) | (convert he2 using 2 <;> ring1)
    | (convert hg using 2 <;> ring1) | (convert hl using 2; ring1)

/-! ### The integrand in the photon momenta at unit mass -/

theorem metric_eq (x y : Fin 4) :
    (Minkowski.metric x y : ℂ) = if x = y then sdTraceMetricSign x else 0 := by
  fin_cases x <;> fin_cases y <;> simp [Minkowski.metric, sdTraceMetricSign]

/-- The photon contractions of the open line. -/
theorem chain4_self (Q : Params) (s : Fin 2) (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) :
    chain4 (selfW Q s) (E 2) (E 1) (E 0) = (((1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2)) ^ 2) •
      ∑ r : Fin 2 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
        (Dirac.gamma (r (seCtOrd2 s 3)) * E 2 * Dirac.gamma (r (seCtOrd2 s 2)) * E 1 *
          Dirac.gamma (r (seCtOrd2 s 1)) * E 0 * Dirac.gamma (r (seCtOrd2 s 0))) := by
  set z : ℂ := (1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2) with hz
  have hp : ∀ x y, pvEta Q x y = if x = y then z * sdTraceMetricSign x else 0 := by
    intro x y
    rw [pvEta]
    push_cast
    rw [metric_eq]
    split_ifs
    · rw [hz]; ring
    · ring
  rw [chain4, sum_fin4_fun, ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = z ^ 2 • ((∏ c, sdTraceMetricSign (![a, b] c)) •
    (Dirac.gamma (![a, b] (seCtOrd2 s 3)) * E 2 * Dirac.gamma (![a, b] (seCtOrd2 s 2)) * E 1 *
      Dirac.gamma (![a, b] (seCtOrd2 s 1)) * E 0 * Dirac.gamma (![a, b] (seCtOrd2 s 0))))
  have hR : ∀ l, wR Q l = pvEta Q (l 1) (l 2) * pvEta Q (l 0) (l 3) := fun l => mul_comm _ _
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [selfW, wX, hp, chainG, seCtOrd2, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.prod_univ_two, ite_mul, mul_ite, zero_mul, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
    congr 1
    ring
  · simp only [selfW, hR, hp, chainG, seCtOrd2, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.prod_univ_two, ite_mul, mul_ite, zero_mul, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
    congr 1
    ring

/-- The loop momenta as functions of the photon momenta at unit mass. -/
noncomputable def selfT (Q : Params) (w : Fin 2 → Fin 4 → ℂ) : Fin 2 → Fin 4 → ℂ :=
  fun s μ => (restMomentum Q.m μ : ℂ) + Q.m * ∑ r, (selfLoop s r : ℂ) * w r μ

/-- The momenta of the seven lines at unit mass. -/
noncomputable def selfU (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) : Fin 7 → Fin 4 → ℂ :=
  ![seCtMom2 s k₁ k₂ (seCtSeg2 s 0), seCtMom2 s k₁ k₂ (seCtSeg2 s 1),
    seCtMom2 s k₁ k₂ (seCtSeg2 s 2), k₁, k₁, k₂, k₂]

theorem rest_eq (m : ℝ) (μ : Fin 4) :
    (restMomentum m μ : ℂ) = (m : ℂ) * sdUnitRestMomentum μ := by
  fin_cases μ <;> simp [restMomentum, sdUnitRestMomentum]

theorem qx_selfT (Q : Params) (s : Fin 2) (w : Fin 2 → Fin 4 → ℂ) (i : Fin 7) :
    (selfS Q s).qx 0 0 (selfT Q w) i = (Q.m : ℂ) • selfU s (w 0) (w 1) i := by
  funext μ
  revert s
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> fin_cases i <;>
    simp [ProjLines.qx, selfS, selfT, selfU, selfLoop, aX, aR, ppX, ppR, Fin.sum_univ_two,
      seCtMom2, seCtSeg2, rest_eq] <;> ring

theorem den_selfT (Q : Params) (s : Fin 2) (w : Fin 2 → Fin 4 → ℂ) (i : Fin 7) :
    (selfS Q s).den 0 0 0 (selfT Q w) i = (Q.m : ℂ) ^ 2 *
      dotV (selfU s (w 0) (w 1) i) (selfU s (w 0) (w 1) i) + (massesSE Q i : ℂ) ^ 2 := by
  rw [ProjLines.den, qx_selfT, Check.dotV_smul_left, Check.dotV_smul_right]
  simp [selfS]
  ring

/-- The numerator at unit mass. -/
theorem selfN_selfT (Q : Params) (s : Fin 2) (w : Fin 2 → Fin 4 → ℂ) :
    selfN Q s 0 (selfT Q w) = ((((1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2)) ^ 2) *
      (Q.m : ℂ) ^ 3) • seCtSelfNum s (w 0) (w 1) := by
  have hE : ∀ i, (-1 : ℂ) • slashV ((selfS Q s).qx 0 0 (selfT Q w) i) + (Q.m : ℂ) • 1 =
      (Q.m : ℂ) • sdUnitNumerator (selfU s (w 0) (w 1) i) := fun i => by
    rw [qx_selfT, Check.slashV_smul, sdUnitNumerator]
    module
  simp only [selfN, hE]
  refine (chain4_self Q s fun i =>
    (Q.m : ℂ) • sdUnitNumerator (seCtMom2 s (w 0) (w 1) (seCtSeg2 s i))).trans ?_
  rw [mul_smul, seCtSelfNum]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-- The factor of the two-loop self-energy graphs. -/
noncomputable def linkSelfK (Q : Params) (k₁ k₂ : Fin 4 → ℝ) : ℂ :=
  -I * (Q.e : ℂ) ^ 4 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 3)⁻¹ * (linkPhot Q k₁ * linkPhot Q k₂)

/-- The integrand of the trace with `1 + γ⁰`. -/
noncomputable def selfF (Q : Params) (s : Fin 2) (w : Fin 2 → Fin 4 → ℂ) : ℂ :=
  ∑ α, ∑ β, ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Dirac.gamma 0) α β *
    (selfS Q s).ratF 0 (selfP Q s β α) 0 0 w

theorem selfF_eq (Q : Params) (s : Fin 2) (w : Fin 2 → Fin 4 → ℂ) :
    selfF Q s w = selfC Q * ((1 + Dirac.gamma 0) * selfN Q s 0 w).trace *
      ∏ i, ((selfS Q s).den 0 0 0 w i)⁻¹ := by
  simp only [selfF, ProjLines.ratF, selfP, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The integrand at real photon momenta.** -/
theorem selfF_selfT {Q : Params} (hm : Q.m ≠ 0) (s : Fin 2) (k : Fin 2 → Fin 4 → ℝ)
    (hk : ∀ c, dotV (cx (k c)) (cx (k c)) ≠ 0)
    (hD : ∀ i, (selfS Q s).den 0 0 0 (selfT Q fun c => cx (k c)) i ≠ 0) :
    selfF Q s (selfT Q fun c => cx (k c)) =
      linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1)) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hu : ∀ (c : Fin 2) (M : ℝ), (Q.m : ℂ) ^ 2 * dotV (cx (k c)) (cx (k c)) + (M : ℂ) ^ 2 =
      (Q.m : ℂ) ^ 2 * (dotV (cx (k c)) (cx (k c)) + ((M / Q.m : ℝ) : ℂ) ^ 2) := fun c M => by
    push_cast
    field_simp
  have h3 := hD 3
  have h4 := hD 4
  have h5 := hD 5
  have h6 := hD 6
  simp only [den_selfT] at h3 h4 h5 h6
  change (Q.m : ℂ) ^ 2 * dotV (cx (k 0)) (cx (k 0)) + (Q.mγ : ℂ) ^ 2 ≠ 0 at h3
  change (Q.m : ℂ) ^ 2 * dotV (cx (k 0)) (cx (k 0)) + (Q.Λ : ℂ) ^ 2 ≠ 0 at h4
  change (Q.m : ℂ) ^ 2 * dotV (cx (k 1)) (cx (k 1)) + (Q.mγ : ℂ) ^ 2 ≠ 0 at h5
  change (Q.m : ℂ) ^ 2 * dotV (cx (k 1)) (cx (k 1)) + (Q.Λ : ℂ) ^ 2 ≠ 0 at h6
  rw [hu] at h3 h4 h5 h6
  have hE : ∀ i : Fin 3, seCtDen2 s (cx (k 0)) (cx (k 1)) (seCtSeg2 s i) =
      dotV (seCtMom2 s (cx (k 0)) (cx (k 1)) (seCtSeg2 s i))
        (seCtMom2 s (cx (k 0)) (cx (k 1)) (seCtSeg2 s i)) + 1 := by
    intro i
    revert s
    refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩ <;> fin_cases i <;>
      simp [seCtDen2, seCtSeg2]
  have hprod : ∏ i, ((selfS Q s).den 0 0 0 (selfT Q fun c => cx (k c)) i)⁻¹ =
      ((Q.m : ℂ) ^ 6)⁻¹ * (∏ i, seCtDen2 s (cx (k 0)) (cx (k 1)) (seCtSeg2 s i))⁻¹ *
      (((Q.m : ℂ) ^ 2 * (dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2))⁻¹ *
        ((Q.m : ℂ) ^ 2 * (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2))⁻¹ *
        ((Q.m : ℂ) ^ 2 * (dotV (cx (k 1)) (cx (k 1)) + ((Q.mγ / Q.m : ℝ) : ℂ) ^ 2))⁻¹ *
        ((Q.m : ℂ) ^ 2 * (dotV (cx (k 1)) (cx (k 1)) + ((Q.Λ / Q.m : ℝ) : ℂ) ^ 2))⁻¹) := by
    simp only [den_selfT, Fin.prod_univ_seven, Fin.prod_univ_three, hE, ← hu]
    simp only [selfU, massesSE, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : ∀ x : ℂ, (Q.m : ℂ) ^ 2 * x + (Q.m : ℂ) ^ 2 = (Q.m : ℂ) ^ 2 * (x + 1) :=
      fun x => by ring
    simp only [e, mul_inv]
    ring
  rw [selfF_eq, hprod, selfN_selfT, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, seCtSelf,
    linkSelfK, linkPhot_eq hm _ (right_ne_zero_of_mul h3) (right_ne_zero_of_mul h4),
    linkPhot_eq hm _ (right_ne_zero_of_mul h5) (right_ne_zero_of_mul h6), selfC]
  have hI : (I * (Q.e : ℂ)) ^ 4 * (1 / I) ^ 3 * (1 / I) ^ 2 = -I * (Q.e : ℂ) ^ 4 := by
    rw [one_div, inv_I, mul_pow]
    linear_combination (-I * (Q.e : ℂ) ^ 4 * (I ^ 6 - I ^ 4 + I ^ 2 - 1)) * I_sq
  have h0 := hk 0
  have h1 := hk 1
  rw [mul_pow (1 / I)]
  push_cast
  generalize ((1 + Dirac.gamma 0) * seCtSelfNum s (cx (k 0)) (cx (k 1))).trace = T
  generalize (∏ i, seCtDen2 s (cx (k 0)) (cx (k 1)) (seCtSeg2 s i))⁻¹ = G
  simp only [mul_inv]
  generalize (dotV (cx (k 0)) (cx (k 0)) + ((Q.mγ : ℂ) / Q.m) ^ 2)⁻¹ = a₁
  generalize (dotV (cx (k 0)) (cx (k 0)) + ((Q.Λ : ℂ) / Q.m) ^ 2)⁻¹ = a₂
  generalize (dotV (cx (k 1)) (cx (k 1)) + ((Q.mγ : ℂ) / Q.m) ^ 2)⁻¹ = a₃
  generalize (dotV (cx (k 1)) (cx (k 1)) + ((Q.Λ : ℂ) / Q.m) ^ 2)⁻¹ = a₄
  rw [← hI]
  field_simp

/-! ### The contour value -/

theorem selfT_shiftPt (Q : Params) (σ : ℝ) (a : ℂ) (k : Fin 2 → Fin 4 → ℝ) :
    selfT Q (shiftPt a (fun _ => σ) k) =
      shiftPt a (selfB Q σ) (Q.m • matrixAct (Fin 4 → ℝ) selfLoop k) := by
  funext s μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [selfT, selfB, shiftPt, Fin.cons_zero, Pi.smul_apply, matrixAct_apply,
      Pi.add_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, smul_eq_mul,
      Fin.sum_univ_two, restMomentum, Matrix.cons_val_zero]
    push_cast
    ring
  · have h : restMomentum Q.m j.succ = 0 := by fin_cases j <;> rfl
    simp [selfT, shiftPt, matrixAct_apply, h]

/-- **The two-loop self-energy graph on the shell as a contour value.** `A` is the `ε → 0⁺` limit of
the graph at the rest momentum. -/
theorem contourValue_self {Q : Params} {σ : ℝ} (hσ : Shift Q σ) (s : Fin 2)
    {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ α β, Tendsto (fun ε : ℝ => contractionValue₂ { Q with ε := ε } (selfRep s)
      ![restMomentum Q.m] ![restMomentum Q.m] ![] ![α] ![β] ![]) (𝓝[>] 0) (𝓝 (A α β))) :
    ContourValue (L := 2) (fun _ => σ)
      (fun k => linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1)))
      (((Q.m : ℂ) ^ 8)⁻¹ * ((1 + Dirac.gamma 0) * A).trace) := by
  have hm := hσ.hm
  have hmne : Q.m ≠ 0 := hm.ne'
  have hb := gap_self hσ s
  have hU : IsUnit selfLoop.det := by simp [selfLoop, Matrix.det_fin_two]
  have hmp := measurePreserving_of_abs_det (abs_det_matrixAct hU).2
  have hder := fun α β => ProjLines.hasDerivAt_ratF (numer_self Q s α β) (powerCount_self Q s) hb
  have hval : ∀ α β, A α β = I ^ 2 * ∫ ℓ, (selfS Q s).ratF 0 (selfP Q s α β) 0 0
      (shiftPt I (selfB Q σ) ℓ) := by
    intro α β
    have h := (ProjLines.tendsto_ratF (numer_self Q s α β) (powerCount_self Q s) hb).self_of_nhds
    rw [ofReal_zero] at h
    refine tendsto_nhds_unique (hA α β) (h.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε using (contractionValue₂_self Q s hε α β).symm
  have hint : Integrable fun ℓ => selfF Q s (shiftPt I (selfB Q σ) ℓ) :=
    integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
      (hder β α).1.const_mul _
  have htr : ((1 + Dirac.gamma 0) * A).trace =
      I ^ 2 * ∫ ℓ, selfF Q s (shiftPt I (selfB Q σ) ℓ) := by
    have h : ∫ ℓ, selfF Q s (shiftPt I (selfB Q σ) ℓ) = ∑ α, ∑ β,
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) + Dirac.gamma 0) α β *
          ∫ ℓ, (selfS Q s).ratF 0 (selfP Q s β α) 0 0 (shiftPt I (selfB Q σ) ℓ) :=
      (integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
        (hder β α).1.const_mul _).trans (Finset.sum_congr rfl fun α _ =>
          (integral_finsetSum _ fun β _ => (hder β α).1.const_mul _).trans
            (Finset.sum_congr rfl fun β _ => integral_const_mul _ _))
    rw [h, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hval]
    ring
  refine ⟨fun w => selfF Q s (selfT Q w), fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb (Q.m • matrixAct (Fin 4 → ℝ) selfLoop ℓ)
    refine ⟨δ, hδ, fun a ha => ?_⟩
    have h3 := hD a ha
    rw [← selfT_shiftPt] at h3
    have hT : AnalyticAt ℂ (selfT Q) (shiftPt a (fun _ => σ) ℓ) := by
      refine analyticAt_pi_iff.2 fun s => analyticAt_pi_iff.2 fun μ => ?_
      refine analyticAt_const.add (analyticAt_const.mul
        (Finset.analyticAt_fun_sum _ fun r _ => analyticAt_const.mul ?_))
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) r)).analyticAt _
    refine Finset.analyticAt_fun_sum _ fun α _ => Finset.analyticAt_fun_sum _ fun β _ =>
      analyticAt_const.mul ?_
    exact (ProjLines.analyticAt_ratF (numer_self Q s β α) (ε := 0)
      (x := (0, selfT Q (shiftPt a (fun _ => σ) ℓ))) h3).comp
        (f := fun w => ((0 : ℂ), selfT Q w)) (analyticAt_const.prod hT)
  · obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip hb (Q.m • matrixAct (Fin 4 → ℝ) selfLoop ℓ)
    have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
    filter_upwards [eventually_dotV_ne_zero (fun _ => hσ.pos.ne') hℓ, hev] with a h3 h4
    have h5 := hD a (by simpa using h4)
    rw [← selfT_shiftPt, shiftPt_ofReal] at h5
    rw [shiftPt_ofReal]
    exact selfF_selfT hmne s _ h3 h5
  · simp only [selfT_shiftPt]
    exact hmp.integrable_comp_of_integrable ((integrable_comp_smul_iff volume _ hmne).2 hint)
  · simp only [selfT_shiftPt]
    rw [integral_comp_linearMap_of_abs_det_eq_one volume _ (abs_det_matrixAct hU).2
      fun ℓ => selfF Q s (shiftPt I (selfB Q σ) (Q.m • ℓ)), htr,
      Measure.integral_comp_smul volume (fun ℓ => selfF Q s (shiftPt I (selfB Q σ) ℓ)) Q.m,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos hm _)), Complex.real_smul]
    push_cast
    ring

end QED.ChainProof.SetECtProj

end
