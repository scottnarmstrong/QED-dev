/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtFacValue
public import QED.ChainProof.SetECtProjSelfSum
import QED.ChainProof.SetECtFacInst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The mass constants of the counterterms as parametric integrals

With `x = e² / (16 π²)` and the photon regulator `ctReg (m_γ / m) (Λ / m)`:

* `linkPhot_eq_ctPhot`: the regulated photon in units of the electron mass;
* **`onShell_mass_eq`**: `δ_m - δ₂ = -x ⟨ctS₁⟩` at level `0`;
* **`ctSplitTotal_mass_eq`**: at level `1`,
  `e⁴ (∑ δ_m - ∑ δ₂) = x² (-⟨⟨ctS₂⟩⟩ + ⟨ctS₁⟩ ⟨ctS₁'⟩) - x δ₂ ⟨ctS₁⟩`, with `δ₂ = onShellδ₂`.
-/

public section

open Complex MeasureTheory Set
open QED.WickModel QED.Algebra.IBPCert
open QED.Algebra.DiracTrace (dotV)
open QED.ThreeLoopE QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetEThree

namespace QED.ChainProof.SetECtProj

/-- The regulated photon in units of the electron mass. -/
theorem linkPhot_eq_ctPhot {Q : Params} (hm : Q.m ≠ 0) (k : Fin 4 → ℝ) :
    linkPhot Q k = ((Q.m : ℂ) ^ 2)⁻¹ * ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx k) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e : ((Minkowski.dot (Q.m • k) (Q.m • k) : ℝ) : ℂ) = (Q.m : ℂ) ^ 2 * dotV (cx k) (cx k) := by
    have h : cx (Q.m • k) = (Q.m : ℂ) • cx k := by funext μ; simp [cx]
    rw [dot_eq, h, Check.dotV_smul_left, Check.dotV_smul_right]
    ring
  have hu : ∀ M : ℝ, (Q.m : ℂ) ^ 2 * dotV (cx k) (cx k) + (M : ℂ) ^ 2 =
      (Q.m : ℂ) ^ 2 * (dotV (cx k) (cx k) + ((M / Q.m : ℝ) : ℂ) ^ 2) := fun M => by
    push_cast
    field_simp
  rw [linkPhot, ctPhot, QED.TwoLoop.Insertion.photonScalar]
  push_cast [e]
  rw [hu, hu, zero_mul, sub_zero, sub_zero, mul_inv, mul_inv]
  push_cast
  ring

private theorem eval_append (J : List ℤ → ℂ) (d : ℂ) (S T : LinComb) :
    LinComb.eval J d (S ++ T) = LinComb.eval J d S + LinComb.eval J d T := by
  induction S with
  | nil => simp
  | cons t S ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

/-- The integral of a one-loop density against the photon regulator. -/
noncomputable def regOne (Q : Params) (g : ℝ → ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) x : ℂ) * g x

/-- The integral of a two-loop density against the photon regulators. -/
noncomputable def regTwo (Q : Params) (g : ℝ → ℝ → ℂ) : ℂ :=
  ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
    ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * g p.1 p.2

section Values

variable {Q : Params} {σ : ℝ} (he : Q.e ≠ 0) (hσ : Shift Q σ) (hΛ : Q.mγ < Q.Λ)
include he hσ hΛ

/-- A one-loop value on the shell, for a trace that is `z` times the labels `T`. -/
private theorem one_value {n : ℕ} {m : ℤ} (hm1 : m ∈ [1, 2, 3, 4]) {T : LinComb}
    (hT : (ctPad1 T).all (ctOk {0, 1, 2, 3} [1, 0, 0, m]) = true) {z : ℂ} (hz : z ≠ 0)
    (hS : ∀ k, (∀ i, seCtDen1 k i ≠ 0) →
      seCtSelfOne n k = z * LinComb.eval (seCtEvalKira (seCtDen1 k)) 4 T) {v : ℂ}
    (h : ContourValue (L := 1) (fun _ => σ)
      (fun k => linkSelfOneK Q (k 0) * seCtSelfOne n (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = I * z * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * Q.m *
      regOne Q (ThreeLoopE.ctOne m T 4) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set c : ℂ := (Q.e : ℂ) ^ 2 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ))⁻¹ * ((Q.m : ℂ) ^ 2)⁻¹ * z with hc
  have hc0 : c ≠ 0 := by simp [hc, he', hm', hπ, hz]
  have g := (contourValue_ctOne hm ((mul_pos hm hσ.pos).trans hσ.lt_mγ) hΛ hσ.pos hσ.lt_one
    ((lt_div_iff₀' hm).2 hσ.lt_mγ) hm1 hT (h.lin h c⁻¹ 0) fun k hk => by
      rw [hS _ hk, linkSelfOneK, linkPhot_eq_ctPhot hm.ne', zero_mul, add_zero,
        inv_mul_eq_iff_eq_mul₀ hc0, hc]
      ring).2
  rw [zero_mul, add_zero, inv_mul_eq_iff_eq_mul₀ hc0] at g
  rw [g, hc, ← regOne]
  generalize regOne Q _ = r
  field_simp
  ring

/-- **The value of the one-loop self-energy on the shell.** -/
theorem selfOne_zero_value {v : ℂ} (h : ContourValue (L := 1) (fun _ => σ)
    (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 0 (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = -4 * I * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * Q.m *
      regOne Q (ctS₁ 4) := by
  have e : regOne Q (ThreeLoopE.ctOne 1 (f1aS0Target ++ ctF1aS0Rem) 4) = 2 * regOne Q (ctS₁ 4) := by
    rw [regOne, regOne, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ctS₁]
    ring
  rw [one_value he hσ hΛ (by simp) (ctOk_one (1, f1aS0Target ++ ctF1aS0Rem) (by simp))
    (z := -2) (by norm_num) (fun k hk => by
      rw [seCtSelfOne_zero hk, eval_append]; rfl) h, e]
  ring

/-- **The value of the one-loop self-energy with a unit insertion.** -/
theorem selfOne_one_value {v : ℂ} (h : ContourValue (L := 1) (fun _ => σ)
    (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 1 (cx (k 0))) v) :
    (Q.m : ℂ) ^ 4 * v = 4 * I * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * Q.m *
      regOne Q (ctS₁' 4) := by
  have e : regOne Q (ThreeLoopE.ctOne 2 f1aS1Target 4) = 2 * regOne Q (ctS₁' 4) := by
    rw [regOne, regOne, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ctS₁']
    ring
  rw [one_value he hσ hΛ (by simp) (ctOk_one (2, f1aS1Target) (by simp))
    (z := 2) (by norm_num) (fun k hk => seCtSelfOne_one hk) h, e]
  ring

/-- **The value of the two two-loop graphs on the shell.** -/
theorem self_value {v : Fin 2 → ℂ} (h : ∀ s, ContourValue (L := 2) (fun _ => σ)
    (fun k => linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1))) (v s)) :
    CtTwoInt (Q.mγ / Q.m) (Q.Λ / Q.m) (ctS₂ 4) ∧
      (Q.m : ℂ) ^ 8 * ∑ s, v s = -4 * I * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 2 * Q.m *
        regTwo Q (ctS₂ 4) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hγ := (mul_pos hm hσ.pos).trans hσ.lt_mγ
  have hσγ := (lt_div_iff₀' hm).2 hσ.lt_mγ
  set c : ℂ := -I * (Q.e : ℂ) ^ 4 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 3)⁻¹ *
    (((Q.m : ℂ) ^ 2)⁻¹) ^ 2 * -2 with hc
  have hc0 : c ≠ 0 := by simp [hc, he', hm', hπ]
  have hR : ∀ (s : Fin 2) (k : Fin 2 → Fin 4 → ℝ),
      (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) →
      c⁻¹ * (linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1))) +
        0 * (linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1))) =
      LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4
        (seCtS0Target s ++ seCtS0Rem s) * (ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx (k 0)) *
          ctPhot (Q.mγ / Q.m) (Q.Λ / Q.m) (cx (k 1))) := fun s k hk => by
    rw [seCtSelf_eq s hk, linkSelfK, linkPhot_eq_ctPhot hm.ne', linkPhot_eq_ctPhot hm.ne',
      zero_mul, add_zero, inv_mul_eq_iff_eq_mul₀ hc0, hc, eval_append]
    ring
  obtain ⟨iA, gA⟩ := contourValue_ctTwoA hm hγ hΛ hσ.pos hσ.lt_one hσγ (m := 1) (by simp)
    (ctOk_twoA (1, f2aS0Target ++ ctF2aS0Rem) (by simp)) ((h 0).lin (h 0) c⁻¹ 0) (hR 0)
  obtain ⟨iB, gB⟩ := contourValue_ctTwoB hm hγ hΛ hσ.pos hσ.lt_one hσγ (m := 1) (by simp)
    (ctOk_twoB (1, f2bS0Target ++ F2bBare.s0Completion) (by simp)) ((h 1).lin (h 1) c⁻¹ 0) (hR 1)
  rw [zero_mul, add_zero, inv_mul_eq_iff_eq_mul₀ hc0] at gA gB
  have e : ∀ p : ℝ × ℝ, ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
      ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * ctS₂ 4 p.1 p.2 =
      1 / 2 * (((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) *
        ctTwoA 1 (f2aS0Target ++ ctF2aS0Rem) 4 p.1 p.2 +
      ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) * ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) *
        ctTwoB (1 + 1) 1 (f2bS0Target ++ F2bBare.s0Completion) 4 p.1 p.2) := fun p => by
    rw [ctS₂, show (1 : ℤ) + 1 = 2 from rfl]
    ring
  refine ⟨((iA.add iB).const_mul (1 / 2)).congr (.of_forall fun p => (e p).symm), ?_⟩
  rw [regTwo, integral_congr_ae (.of_forall e), integral_const_mul, integral_add iA iB,
    Fin.sum_univ_two, gA, gB, hc, I_sq]
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoA _ _ _ _ _) = a
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoB _ _ _ _ _ _) = b
  field_simp
  ring

end Values

/-! ### The mass constants -/

section Main

variable {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ : ℝ} (hmγ : 0 < mγ) (hΛ : mγ < Λ)
include he hm hmγ hΛ

/-- **The level-`0` mass constant**: `δ_m - δ₂ = -x ⟨ctS₁⟩`. -/
theorem onShell_mass_eq (hm2 : mγ < 2 * P₀.m) : let Q := photonParams P₀ mγ Λ
    (onShellδm Q : ℂ) - onShellδ₂ Q =
      -((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * regOne Q (ctS₁ 4) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  obtain ⟨v₂, v₀, v₁, -, h0, -, e0, -⟩ :=
    exists_contourValue_ctSplit he hmγ (hmγ.trans hΛ) hm2 hσ
  have hm' : 4 * I * (Q.m : ℂ) ≠ 0 := by
    have : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [this]
  refine mul_left_cancel₀ hm' (e0.symm.trans ((selfOne_zero_value (Q := Q) he hσ hΛ h0).trans ?_))
  change -4 * I * ((P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) * _ * _ = _
  ring

/-- **The level-`1` mass constant.** The density `ctS₂` is integrable against the regulators. -/
theorem ctSplitTotal_mass_eq (hm2 : mγ < 2 * P₀.m) : let Q := photonParams P₀ mγ Λ
    let x : ℂ := (P₀.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)
    CtTwoInt (mγ / P₀.m) (Λ / P₀.m) (ctS₂ 4) ∧
      ((P₀.e ^ 4 * ((ctSplitTotal P₀ mγ Λ).2.2 - (ctSplitTotal P₀ mγ Λ).2.1) : ℝ) : ℂ) =
        x ^ 2 * (-regTwo Q (ctS₂ 4) + regOne Q (ctS₁ 4) * regOne Q (ctS₁' 4)) -
          x * onShellδ₂ Q * regOne Q (ctS₁ 4) := by
  intro Q x
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hm hmγ (hmγ.trans hΛ)
  obtain ⟨v₂, v₀, v₁, h2, h0, h1, -, e1⟩ :=
    exists_contourValue_ctSplit he hmγ (hmγ.trans hΛ) hm2 hσ
  obtain ⟨i2, g2⟩ := self_value (Q := Q) he hσ hΛ h2
  have g0 := selfOne_zero_value (Q := Q) he hσ hΛ h0
  have g1 := selfOne_one_value (Q := Q) he hσ hΛ h1
  have gm := onShell_mass_eq he hm hmγ hΛ hm2
  have hm' : 4 * I * (Q.m : ℂ) ≠ 0 := by
    have : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [this]
  refine ⟨i2, mul_left_cancel₀ hm' (e1.trans ?_)⟩
  change _ = -4 * I * x ^ 2 * _ * _ at g2
  change _ = -4 * I * x * _ * _ at g0
  change _ = 4 * I * x * _ * _ at g1
  change (onShellδm Q : ℂ) - onShellδ₂ Q = -x * _ at gm
  rw [gm]
  linear_combination g2 + (onShellδ₂ Q : ℂ) * g0 + x * regOne Q (ctS₁ 4) * g1

end Main

end QED.ChainProof.SetECtProj

end
