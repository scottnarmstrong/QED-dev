/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronRemoval
public import QED.FourLoop.SetOneD.ElectronSchwinger
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable majorant from the bounds in all sectors

`rayStatement`: if an integrand is bounded in every ordering of the parameters by the ratios of
consecutive items, with a positive exponent for every ray, then one product of functions of the
single parameters is an integrable majorant.
-/

@[expose] public section

open MeasureTheory Set QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The majorant -/

theorem logMajor_integrable {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (logMajor δ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun x : ℝ => x ^ (δ - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    have h1 : x ≤ x⁻¹ := hx.2.trans ((one_le_inv₀ hx.1).mpr hx.2)
    simp only [logMajor]
    rw [min_eq_left h1, Real.rpow_sub hx.1, Real.rpow_one, div_eq_mul_inv, mul_comm]
  · have h : IntegrableOn (fun x : ℝ => x ^ (-1 - δ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h.congr_fun (fun x (hx : 1 < x) => ?_) measurableSet_Ioi
    have x0 : 0 < x := one_pos.trans hx
    have h1 : x⁻¹ ≤ x := (inv_le_one_of_one_le₀ hx.le).trans hx.le
    simp only [logMajor]
    rw [min_eq_right h1, Real.rpow_sub x0, Real.rpow_neg_one, Real.inv_rpow x0.le, div_eq_mul_inv]

theorem rayMajor_integrable (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (rayMajor n δ) (allParams n) := by
  have h := logMajor_integrable hδ
  have h2 : IntegrableOn (fun t : ℝ × ℝ => logMajor δ t.1 * logMajor δ t.2) quadrant := by
    rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod h h
  have h3 : IntegrableOn (fun α : Fin n → ℝ => ∏ i, logMajor δ (α i)) (posT n) := by
    rw [IntegrableOn, posT_measure]
    exact Integrable.fintype_prod (f := fun _ x => logMajor δ x) fun _ => h
  rw [IntegrableOn, allParams_measure]
  exact Integrable.mul_prod h2 h3

/-! ### The ratios -/

theorem ratios_prod : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ), (∀ i, 0 < f i) →
    ∏ k : Fin N, f k.castSucc / f k.succ = f 0 / f (Fin.last N)
  | 0, f, hf => by simp [div_self (hf 0).ne']
  | N + 1, f, hf => by
    have h := ratios_prod N (fun i => f i.castSucc) fun i => hf _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last] at h ⊢
    rw [h, div_mul_div_cancel₀ (hf _).ne']

/-- **Bounds in all sectors give an integrable majorant.** -/
theorem rayStatement : RayStatement := by
  intro n F e C r ⟨hC, he, hF⟩
  -- the smallest exponent
  let R : Finset (Finset (Fin (n + 4))) :=
    Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ
  have hR : R.Nonempty := by
    refine ⟨{0}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have := congrArg Finset.card h
    simp at this
  obtain ⟨S₀, hS₀, hmin⟩ := R.exists_min_image e hR
  obtain ⟨-, hn, hu⟩ := Finset.mem_filter.mp hS₀
  set ε := e S₀ with hε
  have ε0 : 0 < ε := he S₀ hn hu
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  set δ := ε / (n + 2) with hδ
  have δ0 : 0 < δ := by positivity
  refine ⟨δ, δ0, rayMajor_integrable n δ0, fun s hs p hp => ?_⟩
  have p1 : 0 < p.1.1 := hp.1.1
  have p2 : 0 < p.1.2 := hp.1.2
  have p3 : ∀ i, 0 < p.2 i := hp.2
  have y0 : ∀ i, 0 < item s p i := by
    refine Fin.cases one_pos (Fin.cases (inv_pos.mpr hs) (Fin.cases p1 (Fin.cases p2 p3)))
  set σ := Tuple.sort (item s p) with hσ
  have hm : Monotone (item s p ∘ σ) := Tuple.monotone_sort _
  set f : Fin (n + 4) → ℝ := item s p ∘ σ with hf
  have f0 : ∀ i, 0 < f i := fun i => y0 _
  have low (i) : f 0 ≤ item s p i := by
    have := hm (Fin.zero_le (σ.symm i))
    simpa [hf] using this
  have high (i) : item s p i ≤ f (Fin.last _) := by
    have := hm (Fin.le_last (σ.symm i))
    simpa [hf] using this
  set Q := f 0 / f (Fin.last (n + 3)) with hQ
  have Q0 : 0 < Q := div_pos (f0 _) (f0 _)
  -- one parameter
  have one (x : ℝ) (hx : 0 < x) (h1 : f 0 ≤ x) (h2 : x ≤ f (Fin.last _)) : Q ≤ min x x⁻¹ := by
    have a1 : f 0 ≤ 1 := low 0
    have a2 : 1 ≤ f (Fin.last _) := high 0
    refine le_min ?_ ?_
    · rw [hQ, div_le_iff₀ (f0 _)]
      nlinarith
    · rw [hQ, div_le_iff₀ (f0 _), inv_mul_eq_div, le_div_iff₀ hx]
      nlinarith [f0 0]
  have oneδ (x : ℝ) (hx : 0 < x) (h1 : f 0 ≤ x) (h2 : x ≤ f (Fin.last _)) :
      Q ^ δ ≤ min x x⁻¹ ^ δ := Real.rpow_le_rpow Q0.le (one x hx h1 h2) δ0.le
  have qδ : 0 ≤ Q ^ δ := (Real.rpow_pos_of_pos Q0 _).le
  have prod : ∏ k : Fin (n + 3), (item s p (σ k.castSucc) / item s p (σ k.succ)) ^ e (ray σ k) ≤
      Q ^ ε := by
    have h1 : ∏ k : Fin (n + 3), (f k.castSucc / f k.succ) ^ ε = Q ^ ε := by
      rw [Real.finsetProd_rpow _ _ fun k _ => (div_pos (f0 _) (f0 _)).le, ratios_prod _ f f0]
    rw [← h1]
    refine Finset.prod_le_prod₀ (fun k _ =>
      (Real.rpow_pos_of_pos (div_pos (y0 _) (y0 _)) _).le) fun k _ => ?_
    refine Real.rpow_le_rpow_of_exponent_ge (div_pos (f0 _) (f0 _))
      ((div_le_one (f0 _)).mpr (hm (Fin.castSucc_lt_succ).le)) ?_
    refine hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ 0, ?_⟩, fun h => ?_⟩)
    · simp [ray]
    · have h1 : σ (Fin.last _) ∈ ray σ k := h ▸ Finset.mem_univ _
      simp only [ray, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at h1
      exact absurd h1 (not_le.mpr (Fin.castSucc_lt_last k))
  have power : Q ^ ε ≤ min p.1.1 p.1.1⁻¹ ^ δ * min p.1.2 p.1.2⁻¹ ^ δ *
      ∏ i, min (p.2 i) (p.2 i)⁻¹ ^ δ := by
    have h1 : Q ^ ε = Q ^ δ * Q ^ δ * ∏ _i : Fin n, Q ^ δ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_two, ← pow_add,
        ← Real.rpow_natCast, ← Real.rpow_mul Q0.le, hδ]
      congr 1
      push_cast
      field_simp
      ring
    rw [h1]
    have a1 := oneδ _ p1 (low 2) (high 2)
    have a2 := oneδ _ p2 (low 3) (high 3)
    refine mul_le_mul (mul_le_mul a1 a2 qδ (qδ.trans a1)) ?_
      (Finset.prod_nonneg fun _ _ => qδ) (mul_nonneg (qδ.trans a1) (qδ.trans a2))
    exact Finset.prod_le_prod₀ (fun _ _ => qδ) fun i _ =>
      oneδ _ (p3 i) (low i.succ.succ.succ.succ) (high i.succ.succ.succ.succ)
  have v0 : 0 < volumeForm p := mul_pos (mul_pos p1 p2) (Finset.prod_pos fun i _ => p3 i)
  have c0 : 0 ≤ C * (1 + s) ^ r := mul_nonneg hC (Real.rpow_pos_of_pos (by linarith) _).le
  have key := (hF σ s p hs hp hm).trans
    (mul_le_mul_of_nonneg_left (prod.trans power) c0)
  rw [← le_div_iff₀ v0] at key
  refine key.trans (le_of_eq ?_)
  simp only [rayMajor, logMajor, volumeForm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have v3 : ∏ i, p.2 i ≠ 0 := (Finset.prod_pos fun i _ => p3 i).ne'
  field_simp

end

end QED.FourLoop.QuenchedLoop.Electron
end
