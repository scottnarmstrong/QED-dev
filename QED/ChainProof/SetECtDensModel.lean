/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtChargeSplit
public import QED.ChainProof.SetECtDensValue
public import QED.ChainProof.SetECtSkelValue
public import QED.ChainProof.SetECrossDom
public import QED.ThreeLoopE.SetECtDensVal
import all QED.ChainProof.SetECtMassValue
import all QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetECtFacInst
import QED.ChainProof.SetECtFacTwo
import QED.ChainProof.SetECtTotalReal
import QED.ThreeLoopE.SetECtDensCont
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The counterterm density of the model

* `charge_value`: the two-loop charge constant is `4 i e x² ⟨⟨ctF₂⟩⟩`, with `x = e² / (16 π²)`, and
  `ctF₂` is integrable against the regulator;
* `onShellδ₂_eq`: `δ₂ = -x ⟨ctF₁⟩`;
* `ctSplitTotal_charge_eq`: `e⁴ ∑ d₁ = x² (-⟨⟨ctF₂⟩⟩ + ⟨ctF₁⟩² + ⟨ctS₁⟩ ⟨ctF₁'⟩)`;
* **`isCtDensity_ctDens`**: for `e ≠ 0` the density `ctDens` satisfies `IsCtDensity`.
-/

public section

open Complex MeasureTheory Set
open QED.WickModel QED.Algebra.IBPCert
open QED.ThreeLoopE QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEShp
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom (IsCtDensity)

namespace QED.ChainProof.SetECtProj

section Values

variable {Q : Params} {σ : ℝ} (he : Q.e ≠ 0) (hσ : Shift Q σ) (hΛ : Q.mγ < Q.Λ)
include he hσ hΛ

/-- A one-loop charge value, for a trace that is `z` times the labels `T`. -/
private theorem one_charge {n : ℕ} {m : ℤ} (hm1 : m ∈ [1, 2, 3, 4]) {T : LinComb}
    (hT : (ctPad1 T).all (ctOk {0, 1, 2, 3} [1, 0, 0, m]) = true) {z : ℂ} (hz : z ≠ 0)
    (hS : ∀ k, (∀ i, seCtDen1 k i ≠ 0) →
      seCtChgOne n k = z * LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 T) {v : ℂ}
    (h : ContourValue (L := 1) (fun _ => σ)
      (fun k => linkOneK Q (k 0) * seCtChgOne n (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = I * z * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) *
      regOne Q (ThreeLoopE.ctOne m T 4) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set c : ℂ := (Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ * ((Q.m : ℂ) ^ 2)⁻¹ * z with hc
  have hc0 : c ≠ 0 := by simp [hc, he', hm', hπ, hz]
  have g := (contourValue_ctOne hm ((mul_pos hm hσ.pos).trans hσ.lt_mγ) hΛ hσ.pos hσ.lt_one
    ((lt_div_iff₀' hm).2 hσ.lt_mγ) hm1 hT (h.lin h c⁻¹ 0) fun k hk => by
      rw [hS _ hk, linkOneK, SetECtProj.linkPhot_eq_ctPhot hm.ne', zero_mul, add_zero,
        inv_mul_eq_iff_eq_mul₀ hc0, hc]
      ring).2
  rw [zero_mul, add_zero, inv_mul_eq_iff_eq_mul₀ hc0] at g
  rw [g, hc, ← regOne]
  generalize regOne Q _ = r
  field_simp
  ring

/-- **The one-loop charge constant.** -/
theorem chargeOne_zero_value {v : ℂ} (h : ContourValue (L := 1) (fun _ => σ)
    (fun k => linkOneK Q (k 0) * seCtChgOne 0 (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = 4 * I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) *
      regOne Q (ctF₁ 4) := by
  have e : regOne Q (ThreeLoopE.ctOne 2 (f1aV0tTarget ++ ctF1aV0tRem) 4) =
      8 * regOne Q (ctF₁ 4) := by
    rw [regOne, regOne, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ctF₁]
    ring
  rw [one_charge he hσ hΛ (by simp) (ctOk_one (2, f1aV0tTarget ++ ctF1aV0tRem) (by simp))
    (z := 1 / 2) (by norm_num) (fun k hk => by rw [← seCtChgOne_zero hk]; ring) h, e]
  ring

/-- **The one-loop charge constant with a unit insertion.** -/
theorem chargeOne_one_value {v : ℂ} (h : ContourValue (L := 1) (fun _ => σ)
    (fun k => linkOneK Q (k 0) * seCtChgOne 1 (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = -4 * I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) *
      regOne Q (ctF₁' 4) := by
  have e : regOne Q (ThreeLoopE.ctOne 3 f1aV1tTarget 4) = 8 * regOne Q (ctF₁' 4) := by
    rw [regOne, regOne, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ctF₁']
    ring
  rw [one_charge he hσ hΛ (by simp) (ctOk_one (3, f1aV1tTarget) (by simp))
    (z := -1 / 2) (by norm_num) (fun k hk => by linear_combination seCtChgOne_one hk / 2) h, e]
  ring

/-- **The two-loop charge constant.** -/
theorem charge_value {v : Fin 2 → Fin 3 → ℂ} (h : ∀ s j, ContourValue (L := 2) (fun _ => σ)
    (fun k => linkTwoK Q (k 0) (k 1) * seCtChg s j (cx (k 0)) (cx (k 1))) (v s j)) :
    CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) (ctF₂ 4) ∧
      (Q.m : ℂ) ^ 8 * ∑ s, ∑ j, v s j = 4 * I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 2 *
        regTwo Q (ctF₂ 4) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z : ℂ := -I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ * (1 / 2) with hz
  have hz0 : z ≠ 0 := by simp [hz, he', hm', hπ]
  have hs : ∀ s, ContourValue (L := 2) (fun _ => σ) (fun k => linkTwoK Q (k 0) (k 1) *
      ∑ j, seCtChg s j (cx (k 0)) (cx (k 1))) (∑ j, v s j) := fun s =>
    (((h s 0).lin (h s 1) 1 1).lin (h s 2) 1 1).congr
      (fun k => by rw [Fin.sum_univ_three]; ring) (by rw [Fin.sum_univ_three]; ring)
  have hR : ∀ (s : Fin 2) (k : Fin 2 → Fin 4 → ℝ),
      (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) →
      linkTwoK Q (k 0) (k 1) * ∑ j, seCtChg s j (cx (k 0)) (cx (k 1)) =
        z * (linkPhot Q (k 0) * linkPhot Q (k 1)) *
          LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4 (ctChgLab s) :=
    fun s k hk => by
      rw [← seCtChg_eq s hk, linkTwoK, hz]
      ring
  obtain ⟨iA, gA⟩ := twoA_of_linkPhot hσ hΛ (m := 2) (by simp)
    (ctOk_twoA (2, f2aV0tTarget ++ ctF2aV0tRem) (by simp)) hz0 (hs 0) (hR 0)
  obtain ⟨iB, gB⟩ := twoB_of_linkPhot hσ hΛ (m := 2) (by simp)
    (ctOk_twoB (2, f2bV0tTarget ++ F2bBare.v0tCompletion) (by simp)) hz0 (hs 1) (hR 1)
  have e : ∀ p : ℝ × ℝ, ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
      ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * ctF₂ 4 p.1 p.2 =
      1 / 8 * (((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) *
        ctTwoA 2 (f2aV0tTarget ++ ctF2aV0tRem) 4 p.1 p.2 +
      ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) *
        ctTwoB (2 + 1) 2 (f2bV0tTarget ++ F2bBare.v0tCompletion) 4 p.1 p.2) := fun p => by
    rw [ctF₂, show (2 : ℤ) + 1 = 3 from rfl]
    ring
  refine ⟨((iA.add iB).const_mul (1 / 8)).congr (.of_forall fun p => (e p).symm), ?_⟩
  rw [regTwo, integral_congr_ae (.of_forall e), integral_const_mul, integral_add iA iB,
    Fin.sum_univ_two]
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoA _ _ _ _ _) = a at gA ⊢
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoB _ _ _ _ _ _) = b at gB ⊢
  have g : (Q.m : ℂ) ^ 8 * (∑ j, v 0 j + ∑ j, v 1 j) =
      (Q.m : ℂ) ^ 4 * (-z * (Real.pi : ℂ) ^ 4 * a + -z * (Real.pi : ℂ) ^ 4 * b) := by
    linear_combination (Q.m : ℂ) ^ 4 * (gA + gB)
  rw [g, hz]
  field_simp
  ring

end Values

/-! ### The constants of the model -/

section Main

variable {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ : ℝ} (hmγ : 0 < mγ) (hΛ : mγ < Λ)
include he hm hmγ hΛ

/-- **The level-`0` charge constant**: `δ₂ = -x ⟨ctF₁⟩`. -/
theorem onShellδ₂_eq : let Q := photonParams P₀ mγ Λ
    (onShellδ₂ Q : ℂ) = -((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * regOne Q (ctF₁ 4) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  obtain ⟨v, hv, -⟩ := exists_chOne hσ
  have h1 := chOne_shell hσ hv
  rw [chargeOne_zero_value (Q := Q) he hσ hΛ hv] at h1
  have h4 : -4 * I * (Q.e : ℂ) ≠ 0 := by
    have : (Q.e : ℂ) ≠ 0 := by exact_mod_cast (show Q.e ≠ 0 from he)
    simp [this]
  refine mul_left_cancel₀ h4 (h1.symm.trans ?_)
  change 4 * I * (Q.e : ℂ) * ((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * _ = _
  ring

/-- **The level-`1` charge constant.** The density `ctF₂` is integrable against the regulators. -/
theorem ctSplitTotal_charge_eq (hm2 : mγ < 2 * P₀.m) : let Q := photonParams P₀ mγ Λ
    let x : ℂ := (P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)
    CtTwoInt (mγ / P₀.m) (Λ / P₀.m) (ctF₂ 4) ∧
      ((P₀.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.1 : ℝ) : ℂ) =
        x ^ 2 * (-regTwo Q (ctF₂ 4) + regOne Q (ctF₁ 4) * regOne Q (ctF₁ 4) +
          regOne Q (ctS₁ 4) * regOne Q (ctF₁' 4)) := by
  intro Q x
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  obtain ⟨v, u₀, u₁, h2, h0, h1, e1⟩ :=
    exists_contourValue_ctCharge he hmγ (hmγ.trans hΛ) hm2 hσ
  obtain ⟨i2, g2⟩ := charge_value (Q := Q) he hσ hΛ h2
  have g0 := chargeOne_zero_value (Q := Q) he hσ hΛ h0
  have g1 := chargeOne_one_value (Q := Q) he hσ hΛ h1
  have gm := onShell_mass_eq he hm hmγ hΛ hm2
  have gd := onShellδ₂_eq he hm hmγ hΛ
  rw [ctSplitTotal_ward he hm hmγ (hmγ.trans hΛ) hm2] at e1
  have h4 : -4 * I * (Q.e : ℂ) ≠ 0 := by
    have : (Q.e : ℂ) ≠ 0 := by exact_mod_cast (show Q.e ≠ 0 from he)
    simp [this]
  refine ⟨i2, mul_left_cancel₀ h4 ?_⟩
  change _ = 4 * I * (Q.e : ℂ) * x ^ 2 * _ at g2
  change _ = 4 * I * (Q.e : ℂ) * x * _ at g0
  change _ = -4 * I * (Q.e : ℂ) * x * _ at g1
  change (onShellδm Q : ℂ) - onShellδ₂ Q = -x * _ at gm
  change (onShellδ₂ Q : ℂ) = -x * _ at gd
  change -4 * I * ((Q.e ^ 5 * (ctSplitTotal P₀ mγ Λ).2.1 : ℝ) : ℂ) = _ at e1
  change -4 * I * (Q.e : ℂ) * ((Q.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.1 : ℝ) : ℂ) = _
  rw [gm, gd] at e1
  push_cast at e1 ⊢
  linear_combination e1 + g2 - x * regOne Q (ctF₁ 4) * g0 + x * regOne Q (ctS₁ 4) * g1

/-- **The counterterm total is the regulated integral of the density.** -/
theorem ctTotalValue_eq (hm2 : mγ < 2 * P₀.m) : ctTotalValue P₀ mγ Λ =
    I * ((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 3 / 48 * regCt (photonParams P₀ mγ Λ) := by
  have he' : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
  set Q := photonParams P₀ mγ Λ with hQ
  have a1 := fun c => twoPv_value (Q := Q) he hm hmγ hΛ c
  have a2 := fun c => onePv_value (Q := Q) he hm hmγ hΛ c
  have gm := onShell_mass_eq he hm hmγ hΛ hm2
  have gd := onShellδ₂_eq he hm hmγ hΛ
  have gc := (ctSplitTotal_charge_eq he hm hmγ hΛ hm2).2
  have gs := (ctSplitTotal_mass_eq he hm hmγ hΛ hm2).2
  simp only [← hQ] at gm gd gc gs
  rw [mul_sub, ofReal_sub] at gs
  change ∀ c, (P₀.m : ℂ) ^ 8 * _ = I * (P₀.e : ℂ) * ((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 2 / 48 *
    _ at a1
  change ∀ c, (P₀.m : ℂ) ^ 4 * _ = I * (P₀.e : ℂ) * ((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) / 48 *
    _ at a2
  simp only [ctTotalValue, ← hQ, a1, a2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [gs, gm, gc, gd, inv_mul_eq_iff_eq_mul₀ he', regCt]
  ring

end Main

/-- The counterterm total is `i` times a real number. -/
theorem ctTotalValue_eq_I_mul (P₀ : Params) (mγ Λ : ℝ) :
    ctTotalValue P₀ mγ Λ = I * ((ctTotalValue P₀ mγ Λ).im : ℂ) := by
  set Q := photonParams P₀ mγ Λ with hQ
  set a := onShellδ₂ Q
  set b := onShellδm Q
  set a' := P₀.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.1
  set b' := P₀.e ^ 4 * (ctSplitTotal P₀ mγ Λ).2.2
  have h2 : ∀ s, (starRingEnd ℂ) (twoPv Q s ![(a : ℂ), b - a]) = -twoPv Q s ![(a : ℂ), b - a] :=
    fun s => by
      have h := conj_twoPv Q s ![a, b - a]
      rwa [show (fun n => ((![a, b - a] n : ℝ) : ℂ)) = ![(a : ℂ), b - a] by
        funext n; fin_cases n <;> simp] at h
  have h1 : ∀ x y z : ℝ, (starRingEnd ℂ) (onePv Q ![(x : ℂ), y, z]) = -onePv Q ![(x : ℂ), y, z] :=
    fun x y z => by
      have h := conj_onePv Q ![x, y, z]
      rwa [show (fun n => ((![x, y, z] n : ℝ) : ℂ)) = ![(x : ℂ), y, z] by
        funext n; fin_cases n <;> simp] at h
  have h3 := h1 0 0 ((b - a) ^ 2)
  have h4 := h1 a' (b' - a') 0
  push_cast at h3 h4
  refine eq_I_mul_im ?_
  change (starRingEnd ℂ) ((P₀.e : ℂ)⁻¹ * ((P₀.m : ℂ) ^ 8 * ∑ s, twoPv Q s ![(a : ℂ), b - a] +
    (P₀.m : ℂ) ^ 4 * onePv Q ![0, 0, (b - a : ℂ) ^ 2] +
    (P₀.m : ℂ) ^ 4 * onePv Q ![(a' : ℂ), b' - a', 0])) = -((P₀.e : ℂ)⁻¹ * ((P₀.m : ℂ) ^ 8 *
      ∑ s, twoPv Q s ![(a : ℂ), b - a] + (P₀.m : ℂ) ^ 4 * onePv Q ![0, 0, (b - a : ℂ) ^ 2] +
    (P₀.m : ℂ) ^ 4 * onePv Q ![(a' : ℂ), b' - a', 0]))
  simp only [map_mul, map_add, map_sum, map_inv₀, map_pow, conj_ofReal, h2, h3, h4,
    Finset.sum_neg_distrib]
  ring

/-- **The density `ctDens` is the counterterm density of the model.** -/
theorem isCtDensity_ctDens (P₀ : Params) (he : P₀.e ≠ 0) : IsCtDensity P₀ ctDens := by
  have two : ∀ {mγ Λ : ℝ}, 0 < P₀.m → 0 < mγ → mγ < Λ → mγ < 2 * P₀.m →
      ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4], CtTwoInt (mγ / P₀.m) (Λ / P₀.m) g := by
    intro mγ Λ hm hmγ hΛ hm2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(ctSplitTotal_charge_eq he hm hmγ hΛ hm2).1, ctTwoInt_ctS₂ hm hmγ hΛ,
      ctTwoInt_ctV0Two hm hmγ hΛ, ctTwoInt_ctV1Two hm hmγ hΛ⟩
  refine ⟨fun d => measurable_ctDens d, fun mγ Λ hmγ hΛ hm2 => ?_, fun mγ Λ hmγ hΛ hm2 => ?_,
    fun d hd h4 => ?_⟩
  · have hm : 0 < P₀.m := by linarith
    exact integrableOn_ctDens_of_two hm hmγ hΛ (two hm hmγ hΛ hm2)
  · have hm : 0 < P₀.m := by linarith
    have he' : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hv := ctTotalValue_eq he hm hmγ hΛ hm2
    have hr := ctTotalValue_eq_I_mul P₀ mγ Λ
    rw [integral_ctDens_photonParams P₀ hm hmγ hΛ (two hm hmγ hΛ hm2), setEConst_four, ctCoeff]
    push_cast
    have h3 := hr.symm.trans hv
    refine mul_left_cancel₀ I_ne_zero ?_
    have h5 : I * (64 * (Real.pi : ℂ) ^ 6 / (P₀.e : ℂ) ^ 6 * ((ctTotalValue P₀ mγ Λ).im : ℂ)) =
        64 * (Real.pi : ℂ) ^ 6 / (P₀.e : ℂ) ^ 6 * (I * ((ctTotalValue P₀ mγ Λ).im : ℂ)) := by ring
    rw [h5, h3]
    field_simp
    ring
  · exact QED.ThreeLoopE.CtVal.hasVal_ctDens hd h4

end QED.ChainProof.SetECtProj

end
