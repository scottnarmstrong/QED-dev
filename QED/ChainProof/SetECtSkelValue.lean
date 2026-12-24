/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtMassValue
import all QED.ChainProof.SetECtMassValue
public import QED.ChainProof.SetECtProjOnePv
public import QED.ChainProof.SetECtProjTwoPv
import all QED.ChainProof.SetECtFacTwo
import QED.ChainProof.SetECtFacInst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The skeleton values of the counterterm graphs as parametric integrals

With `x = e² / (16 π²)` and general multipliers `c` of the targets:

* `ContourValue.reflect`: the reflection `k ↦ -k` of a contour value;
* **`twoPv_value`**: `m⁸ ∑ₛ twoPv Q s c = (i e x² / 48) (c₀ ⟨⟨ctV0Two⟩⟩ + c₁ ⟨⟨ctV1Two⟩⟩)`;
* **`onePv_value`**: `m⁴ onePv Q c = (i e x / 48) (c₀ ⟨ctV0One⟩ + c₁ ⟨ctV1One⟩ + c₂ ⟨ctV2One⟩)`.

The contour values of the single targets are those of the graphs `seTwoG`, `seTwoF`, `seOneGG`,
`seOneGF` and `seOneFF`, for counterterms with `δ₁ = δm = 1` and `δ₂ = 0`.
-/

public section

open Complex MeasureTheory Set
open QED.WickModel QED.Algebra.IBPCert
open QED.Algebra.DiracTrace (dotV)
open QED.ThreeLoopE QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetEThree
open QED.ChainProof.SetCLink (ctParamsLevel)

namespace QED.ChainProof.SetECtProj

/-- **The reflection of the loop momenta** exchanges the shifts `β` and `-β`. -/
theorem ContourValue.reflect {L : ℕ} {β : Fin L → ℝ} {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue (fun s => -β s) R v) : ContourValue β (fun k => R (-k)) v := by
  obtain ⟨F, hF, hR, hi, hv⟩ := h
  have e : ∀ (a : ℂ) (ℓ : Fin L → Fin 4 → ℝ),
      -shiftPt a β ℓ = shiftPt a (fun s => -β s) (-ℓ) := fun a ℓ => by
    funext s μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [shiftPt]; ring
    · simp [shiftPt]
  have e' : ∀ (a : ℝ) (ℓ : Fin L → Fin 4 → ℝ),
      -realPt a β ℓ = realPt a (fun s => -β s) (-ℓ) := fun a ℓ => by
    funext s μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [realPt]; ring
    · simp [realPt]
  refine ⟨fun k => F (-k), fun ℓ => ?_, fun ℓ hℓ => ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hF (-ℓ)
    exact ⟨δ, hδ, fun a ha => AnalyticAt.comp (g := F) (f := fun k => -k)
      (by simpa only [e] using h a ha) analyticAt_id.neg⟩
  · filter_upwards [hR (-ℓ) fun s => by simpa using hℓ s] with a h
    simpa only [e, e'] using h
  · simpa only [e] using hi.comp_neg
  · simp only [e]
    rw [hv, ← integral_neg_eq_self]

/-- The parameters of `Q`, with bare counterterms zero. -/
private def prm (Q : Params) : Params := ⟨Q.e, 0, 0, 0, 0, Q.m, Q.mγ, Q.Λ, 0, 1, 1, 0, 0⟩

private def flv (Q : Params) : Lepton.Flavors Unit := ⟨fun _ => Q.m, fun _ => 1, ()⟩

/-- Counterterms with `δ₁ = δm = 1`, `δ₂ = 0`. -/
private noncomputable def cts (Q : Params) : Graded.Counterterms Unit :=
  ⟨fun _ _ => (Q.e ^ 2)⁻¹, fun _ _ => 0, fun _ _ => (Q.e ^ 2)⁻¹, fun _ => 0⟩

private noncomputable abbrev lev (Q : Params) : Params := ctParamsLevel (prm Q) (flv Q) (cts Q) 0

section Values

variable {Q : Params} {σ : ℝ} (he : Q.e ≠ 0) (hσ : Shift Q σ) (hΛ : Q.mγ < Q.Λ)

include he in
private theorem lev_ct : (lev Q).δ₁ = 1 ∧ (lev Q).δ₂ = 0 ∧ (lev Q).δm = 1 := by
  simp [lev, ctParamsLevel, prm, cts, he]

include hσ in
private theorem shift_lev : Shift (lev Q) σ :=
  ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩

include hσ in
private theorem mγ_pos : 0 < Q.mγ := (mul_pos hσ.hm hσ.pos).trans hσ.lt_mγ

include he hσ hΛ

/-- The contour value of a single two-loop target. -/
private theorem exists_two (s n : Fin 2) : ∃ R v, ContourValue (L := 2) (fun _ => σ) R v ∧
    ∀ k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) →
      R k = linkTwoK Q (k 0) (k 1) * seCtTarget2 s n (cx (k 0)) (cx (k 1)) := by
  obtain ⟨q1, q2, q3⟩ := lev_ct he
  have hγ := mγ_pos hσ
  revert n
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := pauliValue_twoG (prm Q) (flv Q) (cts Q) hγ (hγ.trans hΛ) (shift_lev hσ) s
    refine ⟨_, _, hv.contour.lin hv.contour (48 / 5) 0, fun k hk => ?_⟩
    have h := seCtTwoG_sum s hk ((lev Q).δ₁ : ℂ)
    change 48 / 5 * (linkTwoK Q (k 0) (k 1) *
      ∑ j, ∑ v, seCtTwoG s j v ((lev Q).δ₁ : ℂ) (cx (k 0)) (cx (k 1))) + 0 * _ = _
    rw [q1] at h ⊢
    push_cast at h ⊢
    linear_combination linkTwoK Q (k 0) (k 1) / 5 * h
  · obtain ⟨v, hv⟩ := pauliValue_twoF (prm Q) (flv Q) (cts Q) hγ (hγ.trans hΛ) (shift_lev hσ) s
    refine ⟨_, _, hv.contour.lin hv.contour 48 0, fun k hk => ?_⟩
    have h := seCtTwoF_sum s hk ((lev Q).δ₂ : ℂ) ((lev Q).δm : ℂ)
    change 48 * (linkTwoK Q (k 0) (k 1) *
      ∑ j, ∑ l, seCtTwoF s j l ((lev Q).δ₂ : ℂ) ((lev Q).δm : ℂ) (cx (k 0)) (cx (k 1))) +
        0 * _ = _
    rw [q2, q3] at h ⊢
    push_cast at h ⊢
    linear_combination linkTwoK Q (k 0) (k 1) * h

/-- The contour value of a single one-loop target. -/
private theorem exists_one (n : Fin 3) : ∃ R v, ContourValue (L := 1) (fun _ => -σ) R v ∧
    ∀ k, (∀ i, seCtDen1 (cx (-k 0)) i ≠ 0) →
      R k = linkOneK Q (k 0) * seCtTarget1 n (cx (-k 0)) := by
  obtain ⟨q1, q2, q3⟩ := lev_ct he
  have hγ := mγ_pos hσ
  fin_cases n
  · obtain ⟨v, hv⟩ := pauliValue_oneGG (prm Q) (flv Q) (cts Q) hγ (hγ.trans hΛ) (shift_lev hσ)
    refine ⟨_, _, hv.contour.lin hv.contour 16 0, fun k hk => ?_⟩
    have h := seCtOneGG_sum hk ((lev Q).δ₁ : ℂ)
    change 16 * (linkOneK Q (k 0) * ∑ v, seCtOneGG v ((lev Q).δ₁ : ℂ) (cx (-k 0))) + 0 * _ =
      _ * seCtTarget1 0 _
    rw [q1] at h ⊢
    push_cast at h ⊢
    linear_combination linkOneK Q (k 0) / 3 * h
  · obtain ⟨v, hv⟩ := pauliValue_oneGF (prm Q) (flv Q) (cts Q) hγ (hγ.trans hΛ) (shift_lev hσ)
    refine ⟨_, _, hv.contour.lin hv.contour 16 0, fun k hk => ?_⟩
    have h := seCtOneGF_sum hk ((lev Q).δ₁ : ℂ) ((lev Q).δ₂ : ℂ) ((lev Q).δm : ℂ)
    change 16 * (linkOneK Q (k 0) * ∑ v, ∑ l, seCtOneGF v l ((lev Q).δ₁ : ℂ) ((lev Q).δ₂ : ℂ)
      ((lev Q).δm : ℂ) (cx (-k 0))) + 0 * _ = _ * seCtTarget1 1 _
    rw [q1, q2, q3] at h ⊢
    push_cast at h ⊢
    linear_combination linkOneK Q (k 0) / 3 * h
  · obtain ⟨v, hv⟩ := pauliValue_oneFF (prm Q) (flv Q) (cts Q) hγ (hγ.trans hΛ) (shift_lev hσ)
    refine ⟨_, _, hv.contour.lin hv.contour 48 0, fun k hk => ?_⟩
    have h := seCtOneFF_sum hk ((lev Q).δ₂ : ℂ) ((lev Q).δm : ℂ)
    change 48 * (linkOneK Q (k 0) * ∑ r, seCtOneFF r ((lev Q).δ₂ : ℂ) ((lev Q).δm : ℂ)
      (cx (-k 0))) + 0 * _ = _ * seCtTarget1 2 _
    rw [q2, q3] at h ⊢
    push_cast at h ⊢
    linear_combination linkOneK Q (k 0) * h

/-- The two skeletons of a two-loop form factor. -/
private theorem two_value (n : Fin 2) {R : Fin 2 → (Fin 2 → Fin 4 → ℝ) → ℂ} {v : Fin 2 → ℂ}
    (h : ∀ s, ContourValue (fun _ => σ) (R s) (v s))
    (hR : ∀ s k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) →
      R s k = linkTwoK Q (k 0) (k 1) * seCtTarget2 s n (cx (k 0)) (cx (k 1))) :
    (Q.m : ℂ) ^ 8 * (v 0 + v 1) = I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 2 *
      regTwo Q (![ctV0Two 4, ctV1Two 4] n) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hσ.hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : -I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ ≠ 0 := by
    simp [he', hm', hπ]
  have hn : (![2, 3] n : ℤ) ∈ [(1 : ℤ), 2, 3] := by clear * -; revert n; decide
  have hR' : ∀ s k, (∀ i, seCtDen2 s (cx (k 0)) (cx (k 1)) i ≠ 0) → R s k =
      -I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ *
        (linkPhot Q (k 0) * linkPhot Q (k 1)) *
          LinComb.eval (seCtEvalKira (seCtDen2 s (cx (k 0)) (cx (k 1)))) 4 (ctVTwo s n) :=
    fun s k hk => by rw [hR s k hk, target2_eq_ctVTwo, linkTwoK]
  obtain ⟨iA, gA⟩ := twoA_of_linkPhot hσ hΛ hn (T := ctVTwo 0 n) (by
    clear * -; revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoA (2, f2aV0pTarget ++ ctF2aV0pRem)
      (.tail _ (.tail _ (.head _))), ctOk_twoA (3, f2aV1pTarget ++ ctF2aV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩) hz (h 0) (hR' 0)
  obtain ⟨iB, gB⟩ := twoB_of_linkPhot hσ hΛ hn (T := ctVTwo 1 n) (by
    clear * -; revert n
    exact Fin.forall_fin_two.2 ⟨ctOk_twoB (2, f2bV0pTarget ++ ctF2bV0pRem)
      (.tail _ (.tail _ (.head _))), ctOk_twoB (3, f2bV1pTarget ++ ctF2bV1pRem)
        (.tail _ (.tail _ (.tail _ (.head _))))⟩) hz (h 1) (hR' 1)
  have e : regTwo Q (![ctV0Two 4, ctV1Two 4] n) =
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
        ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) * ctTwoA (![2, 3] n) (ctVTwo 0 n) 4 p.1 p.2) +
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ((ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.1 : ℂ) *
        ctReg (Q.mγ / Q.m) (Q.Λ / Q.m) p.2) *
          ctTwoB (![2, 3] n + 1) (![2, 3] n) (ctVTwo 1 n) 4 p.1 p.2 := by
    rw [regTwo, ← integral_add iA iB]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [← mul_add]
    congr 1
    clear * -; revert n
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [e, show (Q.m : ℂ) ^ 8 * (v 0 + v 1) =
    (Q.m : ℂ) ^ 4 * ((Q.m : ℂ) ^ 4 * v 0 + (Q.m : ℂ) ^ 4 * v 1) by ring, gA, gB]
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoA _ _ _ _ _) = a
  generalize (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), _ * ctTwoB _ _ _ _ _ _) = b
  field_simp
  ring

omit he hσ hΛ in
/-- At `d = 4` the one-loop targets are the labels of the densities. -/
private theorem target1_labels (n : Fin 3) (k : Fin 4 → ℂ) : seCtTarget1 n k =
    LinComb.eval (seCtEvalKira (seCtDen1 k)) 4
      (![f1aV0pTarget ++ ctF1aV0pRem, f1aV1pTarget, f1aV2pTarget] n) := by
  generalize hJ : seCtEvalKira (seCtDen1 k) = J
  fin_cases n
  · refine Eq.trans ?_ (linComb_eval_append _ _ _ _).symm
    simp only [seCtTarget1, hJ]
    refine congrArg _ ?_
    simp only [ctF1aV0Rem, ctF1aV0pRem, LinComb.eval_cons, LinComb.eval_nil, Poly.eval_cons,
      Poly.eval_nil, Matrix.cons_val_zero, Fin.zero_eta]
    push_cast
    ring
  · simp only [seCtTarget1, hJ]
    exact add_zero _
  · simp only [seCtTarget1, hJ]
    exact add_zero _

/-- A one-loop form factor. -/
private theorem one_target_value (n : Fin 3) {R : (Fin 1 → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue (fun _ => -σ) R v)
    (hR : ∀ k, (∀ i, seCtDen1 (cx (-k 0)) i ≠ 0) →
      R k = linkOneK Q (k 0) * seCtTarget1 n (cx (-k 0))) :
    (Q.m : ℂ) ^ 4 * v = I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) *
      regOne Q (![ctV0One 4, ctV1One 4, ctV2One 4] n) := by
  have hm := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he' : (Q.e : ℂ) ≠ 0 := by exact_mod_cast he
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set c : ℂ := (Q.e : ℂ) ^ 3 * ((2 * Real.pi) ^ 4 * (Q.m : ℂ) ^ 2)⁻¹ * ((Q.m : ℂ) ^ 2)⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc, he', hm', hπ]
  have h' : ContourValue (fun _ => σ) (fun k => R (-k)) v :=
    ContourValue.reflect (β := fun _ => σ) h
  have g := (contourValue_ctOne hm (mγ_pos hσ) hΛ hσ.pos hσ.lt_one
    ((lt_div_iff₀' hm).2 hσ.lt_mγ) (m := ![2, 3, 4] n) (by clear * -; revert n; decide)
    (T := ![f1aV0pTarget ++ ctF1aV0pRem, f1aV1pTarget, f1aV2pTarget] n) (by
      clear * -
      fin_cases n
      · exact ctOk_one (2, f1aV0pTarget ++ ctF1aV0pRem) (by simp)
      · exact ctOk_one (3, f1aV1pTarget) (by simp)
      · exact ctOk_one (4, f1aV2pTarget) (by simp))
    (h'.lin h' c⁻¹ 0) fun k hk => by
      have h1 := hR (-k) (by simpa using hk)
      simp only [Pi.neg_apply, neg_neg] at h1
      rw [h1, ← target1_labels, linkOneK, SetECtProj.linkPhot_eq_ctPhot hm.ne', zero_mul, add_zero,
        inv_mul_eq_iff_eq_mul₀ hc0, hc, ctPhot, ctPhot, dotV_cx_neg]
      ring).2
  rw [zero_mul, add_zero, inv_mul_eq_iff_eq_mul₀ hc0] at g
  have e : ThreeLoopE.ctOne (![2, 3, 4] n)
      (![f1aV0pTarget ++ ctF1aV0pRem, f1aV1pTarget, f1aV2pTarget] n) 4 =
      ![ctV0One 4, ctV1One 4, ctV2One 4] n := by
    clear * -
    fin_cases n <;> rfl
  rw [g, hc, ← regOne, e]
  generalize regOne Q _ = r
  field_simp
  ring

end Values

section Main

variable {Q : Params} (he : Q.e ≠ 0) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : Q.mγ < Q.Λ)
include he hm hmγ hΛ

/-- **The two-loop skeletons.** -/
theorem twoPv_value (c : Fin 2 → ℂ) : (Q.m : ℂ) ^ 8 * ∑ s, twoPv Q s c =
    I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) ^ 2 / 48 *
      (c 0 * regTwo Q (ctV0Two 4) + c 1 * regTwo Q (ctV1Two 4)) := by
  obtain ⟨σ, hσ⟩ := exists_shift hm hmγ (hmγ.trans hΛ)
  choose R v h hR using exists_two he hσ hΛ
  have e : ∀ s, twoPv Q s c = c 0 / 48 * v s 0 + c 1 / 48 * v s 1 := fun s =>
    (eq_pvL_two hσ s ((h s 0).lin (h s 1) (c 0 / 48) (c 1 / 48)) (fun n => c n / 48)
      fun k hk => by rw [hR s 0 k hk, hR s 1 k hk, Fin.sum_univ_two]; ring).symm
  have h0 := two_value he hσ hΛ 0 (fun s => h s 0) fun s => hR s 0
  have h1 := two_value he hσ hΛ 1 (fun s => h s 1) fun s => hR s 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [Fin.sum_univ_two, e, e]
  linear_combination c 0 / 48 * h0 + c 1 / 48 * h1

/-- **The one-loop skeleton.** -/
theorem onePv_value (c : Fin 3 → ℂ) : (Q.m : ℂ) ^ 4 * onePv Q c =
    I * Q.e * ((Q.e : ℂ) ^ 2 / (16 * Real.pi ^ 2)) / 48 *
      (c 0 * regOne Q (ctV0One 4) + c 1 * regOne Q (ctV1One 4) + c 2 * regOne Q (ctV2One 4)) := by
  obtain ⟨σ, hσ⟩ := exists_shift hm hmγ (hmγ.trans hΛ)
  choose R v h hR using exists_one he hσ hΛ
  have e : onePv Q c = 1 * (c 0 / 48 * v 0 + c 1 / 48 * v 1) + c 2 / 48 * v 2 :=
    (eq_pvL_one hσ (((h 0).lin (h 1) (c 0 / 48) (c 1 / 48)).lin (h 2) 1 (c 2 / 48))
      (fun n => c n / 48) fun k hk => by
        rw [hR 0 k hk, hR 1 k hk, hR 2 k hk, Fin.sum_univ_three]; ring).symm
  have h0 := one_target_value he hσ hΛ 0 (h 0) (hR 0)
  have h1 := one_target_value he hσ hΛ 1 (h 1) (hR 1)
  have h2 := one_target_value he hσ hΛ 2 (h 2) (hR 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [e]
  linear_combination c 0 / 48 * h0 + c 1 / 48 * h1 + c 2 / 48 * h2

end Main

end QED.ChainProof.SetECtProj

end
