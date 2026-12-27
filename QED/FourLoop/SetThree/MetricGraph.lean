/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MetricPiece
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The self-energy and vertex graphs with metric photons in terms of the photon weights

The photons have the functions `photonOf w` in units of the electron mass, up to a factor.

* `two_shell`, `two_rest`: the self-energy graphs with two photons and the vertex graphs with two
  photons, as integrals of the traces `seCtSelf` and `seCtChg`.
* `one_shell`: a self-energy graph with one photon whose electron line is `a P + b P²`, with the
  propagator `P`: value and slope in terms of the one-loop densities.
* `one_rest`: a vertex graph with one photon and the external photon between two propagators.
* `line_rest`: the two vertex graphs with one photon and one counterterm of the electron line.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.ThreeLoopE QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV slashV)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id)
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetECtProj
open QED.ThreeLoopD.SetDTrace
open QED.FourLoop.Rows QED.FourLoop.Rows.Step

namespace QED.FourLoop.SetThree

variable {X : Params} {c : ℝ}

/-! ### Two photons -/

section Two

variable {Φ : Fin 2 → ℝ → ℂ → ℂ} {q : Fin 2 → ℂ} {w : Fin 2 → ℝ → ℝ} {β : Fin 2 → ℝ}

/-- The trace of the self-energy graph `s` with the photon functions `photonOf (w i)`. -/
noncomputable def selfKern (w : Fin 2 → ℝ → ℝ) (β : Fin 2 → ℝ) (s : Fin 2)
    (ℓ : Fin 2 → Fin 4 → ℝ) : ℂ :=
  seCtSelf s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
    (lineFun (photonOf (w 0)) (shiftPt I β ℓ 0) * lineFun (photonOf (w 1)) (shiftPt I β ℓ 1))

/-- The trace of the vertex graph `s`, `j` with the photon functions `photonOf (w i)`. -/
noncomputable def chargeKern (w : Fin 2 → ℝ → ℝ) (β : Fin 2 → ℝ) (s : Fin 2) (j : Fin 3)
    (ℓ : Fin 2 → Fin 4 → ℝ) : ℂ :=
  seCtChg s j (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
    (lineFun (photonOf (w 0)) (shiftPt I β ℓ 0) * lineFun (photonOf (w 1)) (shiftPt I β ℓ 1))

/-- **The self-energy graphs with two photons at the mass shell.** -/
theorem two_shell (h : Physical X) (hu : ∀ s, Units X c (Φ s) (q s) (w s)) (hc0 : 0 < c)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) (s : Fin 2) :
    ShellReading X.m (fun ε p => LineGraph.amp ⟨3, 2, selfWord s⟩ X E (fun s => .scalar (Φ s))
        ε p p 0)
      (unitC X q * ((I * X.e) ^ 4 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 * ∫ ℓ, selfKern w β s ℓ))
      (unitC X q * ((I * X.e) ^ 4 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 *
        (-(X.m : ℂ)⁻¹ * ∫ ℓ, ∑ j, chargeKern w β s j ℓ))) := by
  generalize hz : (I * (X.e : ℂ)) ^ 4 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 = z
  have hm := h.hm.ne'
  obtain ⟨-, -, r⟩ := shell_units (x := ⟨3, 2, selfWord s⟩) h (fit_selfWord s) hu hc hβ E
    (f := fun k => z * (dotV (k 0) (k 0) * dotV (k 1) (k 1) * seCtSelf s (k 0) (k 1)))
    (g := fun k => z * (-(X.m : ℂ)⁻¹ * ∑ j, dotV (k 0) (k 0) * dotV (k 1) (k 1) *
      seCtChg s j (k 0) (k 1))) (by
    filter_upwards [ae_den_two hc0 (lowContour_of hβ hc) s] with ℓ hℓ
    have h0 : dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) ≠ 0 := by
      simpa [seCtDen2, seCtMom2] using hℓ 0
    have h1 : dotV (shiftPt I β ℓ 1) (shiftPt I β ℓ 1) ≠ 0 := by
      simpa [seCtDen2, seCtMom2] using hℓ 1
    simp only [lineSum_self, hz]
    refine ⟨by rw [mul_smul_comm, trace_smul, trace_openTwo s _ h0 h1, smul_eq_mul], ?_⟩
    have hs (i : Fin 3) := slope_propU hm (κ := ∑ c, if above s i c then -shiftPt I β ℓ c else 0)
      (by have := hℓ (seCtSeg2 s i); rwa [← den_seg s (shiftPt I β ℓ) i] at this)
    have key := ((slope_openTwo s hs).smul z).trace (1 + gamma 0)
    refine key.congr_deriv ?_
    rw [mul_smul_comm, trace_smul, mul_smul_comm, trace_smul, Finset.mul_sum, trace_sum,
      smul_eq_mul, smul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun j _ => trace_openTwo_vertex s j _ h0 h1)
  convert r using 2
  · rw [← integral_const_mul]
    congr 1
    funext ℓ
    change _ = (∏ i : Fin 2, _) * _
    rw [Fin.prod_univ_two, selfKern, lineFun, lineFun]
    ring
  · rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext ℓ
    change _ = (∏ i : Fin 2, _) * _
    rw [Fin.prod_univ_two, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chargeKern, lineFun, lineFun]
    ring

/-- **The vertex graphs with two photons at rest.** -/
theorem two_rest (h : Physical X) (hu : ∀ s, Units X c (Φ s) (q s) (w s)) (hc0 : 0 < c)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) (s : Fin 2)
    (j : Fin 3) (he : X.e ≠ 0) :
    Integrable (chargeKern w β s j) ∧
      RestReading X.m (LineGraph.amp ⟨4, 2, vertexWord s j⟩ X E fun s => .scalar (Φ s))
        (unitC X q * ((I * X.e) ^ 5 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 4 *
          ∫ ℓ, chargeKern w β s j ℓ)) := by
  have hz0 : (I * (X.e : ℂ)) ^ 5 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 4 ≠ 0 := by
    simp [he, h.hm.ne']
  generalize hz : (I * (X.e : ℂ)) ^ 5 * ((1 / I) * (X.m : ℂ)⁻¹) ^ 4 = z at hz0 ⊢
  obtain ⟨i, r⟩ := rest_units (x := ⟨4, 2, vertexWord s j⟩) h (fit_vertexWord s j) hu hc hβ E
    (f := fun k => z * (dotV (k 0) (k 0) * dotV (k 1) (k 1) * seCtChg s j (k 0) (k 1))) (by
    filter_upwards [ae_den_two hc0 (lowContour_of hβ hc) s] with ℓ hℓ
    have h0 : dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) ≠ 0 := by
      simpa [seCtDen2, seCtMom2] using hℓ 0
    have h1 : dotV (shiftPt I β ℓ 1) (shiftPt I β ℓ 1) ≠ 0 := by
      simpa [seCtDen2, seCtMom2] using hℓ 1
    rw [lineSum_vertex, hz, mul_smul_comm, trace_smul, trace_openTwo_vertex s j _ h0 h1,
      smul_eq_mul])
  have e : (fun ℓ : Fin 2 → Fin 4 → ℝ => (∏ i : Fin 2, photonOf (w i)
      (dotV (shiftPt I β ℓ i) (shiftPt I β ℓ i))) * (z * (dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) *
        dotV (shiftPt I β ℓ 1) (shiftPt I β ℓ 1) * seCtChg s j (shiftPt I β ℓ 0)
          (shiftPt I β ℓ 1)))) = fun ℓ => z * chargeKern w β s j ℓ := by
    funext ℓ
    rw [Fin.prod_univ_two, chargeKern, lineFun, lineFun]
    ring
  change Integrable (fun ℓ : Fin 2 → Fin 4 → ℝ => (∏ i : Fin 2, _) * _) at i
  change RestReading _ _ (_ * ∫ ℓ : Fin 2 → Fin 4 → ℝ, (∏ i : Fin 2, _) * _) at r
  rw [e] at i r
  rw [integral_const_mul] at r
  exact ⟨(i.const_mul z⁻¹).congr (.of_forall fun ℓ => inv_mul_cancel_left₀ hz0 _), r⟩

end Two

/-! ### One photon -/

section One

variable {Φ : ℝ → ℂ → ℂ} {q : ℂ} {w : ℝ → ℝ} {β : Fin 1 → ℝ}

private theorem one_raw (h : Physical X) (hu : Units X c Φ q w) (hc0 : 0 < c)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) {n : ℕ}
    {st : Fin (n + 1) → Rows.Step 1} (hx : (⟨n, 1, st⟩ : LineGraph).Fit) {z a b : ℂ}
    (hL : ∀ (u : Fin 4 → ℂ) (k : Fin 1 → Fin 4 → ℂ), dotV (u - k 0) (u - k 0) + 1 ≠ 0 →
      LineGraph.lineSum ⟨n, 1, st⟩ X E u k 0 =
        z • openOne (a • propU (u - k 0) + b • propU (u - k 0) ^ 2)) :
    Integrable (fun ℓ => z * ((a * seCtSelfOne 0 (shiftPt I β ℓ 0) +
        b * seCtSelfOne 1 (shiftPt I β ℓ 0)) * lineFun (photonOf w) (shiftPt I β ℓ 0))) ∧
      Integrable (fun ℓ => z * (-(X.m : ℂ)⁻¹ * ((a * seCtChgOne 0 (shiftPt I β ℓ 0) +
        b * seCtChgOne 1 (shiftPt I β ℓ 0)) * lineFun (photonOf w) (shiftPt I β ℓ 0)))) ∧
      ShellReading X.m (fun ε p => LineGraph.amp ⟨n, 1, st⟩ X E (fun _ => .scalar Φ) ε p p 0)
        (unitC X (fun _ : Fin 1 => q) * ∫ ℓ, z * ((a * seCtSelfOne 0 (shiftPt I β ℓ 0) +
          b * seCtSelfOne 1 (shiftPt I β ℓ 0)) * lineFun (photonOf w) (shiftPt I β ℓ 0)))
        (unitC X (fun _ : Fin 1 => q) * ∫ ℓ, z * (-(X.m : ℂ)⁻¹ *
          ((a * seCtChgOne 0 (shiftPt I β ℓ 0) + b * seCtChgOne 1 (shiftPt I β ℓ 0)) *
            lineFun (photonOf w) (shiftPt I β ℓ 0)))) := by
  have hm := h.hm.ne'
  have key := shell_units (x := ⟨n, 1, st⟩) (Φ := fun _ => Φ) (q := fun _ => q) (w := fun _ => w)
    h hx (fun _ => hu) hc hβ E
    (f := fun k => z * (dotV (k 0) (k 0) * (a * seCtSelfOne 0 (k 0) + b * seCtSelfOne 1 (k 0))))
    (g := fun k => z * (-(X.m : ℂ)⁻¹ * (dotV (k 0) (k 0) *
      (a * seCtChgOne 0 (k 0) + b * seCtChgOne 1 (k 0))))) (by
    filter_upwards [ae_den_one hc0 (lowContour_of hβ hc)] with ℓ hℓ
    have h0 : dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) ≠ 0 := hℓ 0
    have h1 : dotV (sdUnitRestMomentum + -shiftPt I β ℓ 0)
        (sdUnitRestMomentum + -shiftPt I β ℓ 0) + 1 ≠ 0 := by
      rw [← sub_eq_add_neg]; exact hℓ 1
    have t0 := trace_openOne 0 _ h0
    have t1 := trace_openOne 1 _ h0
    have v0 := trace_openOne_vertex 0 _ h0
    have v1 := trace_openOne_vertex 1 _ h0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.sub_zero,
      Nat.sub_self, Nat.reduceAdd] at t0 t1 v0 v1
    refine ⟨?_, ?_⟩
    · rw [hL _ _ (by rw [sub_eq_add_neg]; exact h1), openOne_add, openOne_smul, openOne_smul,
        mul_smul_comm, trace_smul, mul_add, trace_add, mul_smul_comm, mul_smul_comm, trace_smul,
        trace_smul, t0, t1]
      simp only [smul_eq_mul]
      ring
    · have hP := slope_propU hm h1
      have hS := (slope_openOne ((hP.smul a).add ((hP.mul hP).smul b))).smul z
      have hd := (hS.congr (G := fun t => LineGraph.lineSum ⟨n, 1, st⟩ X E (shellU X.m t)
        (shiftPt I β ℓ) 0) (by
          filter_upwards [eventually_den hm h1] with t ht
          rw [hL _ _ (by rw [sub_eq_add_neg]; exact ht)]
          simp only [sub_eq_add_neg, pow_two])).trace (1 + gamma 0)
      refine hd.congr_deriv ?_
      rw [← sub_eq_add_neg]
      set P := propU (sdUnitRestMomentum - shiftPt I β ℓ 0)
      have e : a • (-(X.m : ℂ)⁻¹ • (P * gamma 0 * P)) +
          b • ((-(X.m : ℂ)⁻¹ • (P * gamma 0 * P)) * P + P * (-(X.m : ℂ)⁻¹ • (P * gamma 0 * P))) =
            -(X.m : ℂ)⁻¹ • (a • (P * gamma 0 * P) +
              b • (P * gamma 0 * P ^ 2 + P ^ 2 * gamma 0 * P)) := by
        simp only [smul_mul_assoc, mul_smul_comm, pow_two, ← mul_assoc]
        module
      rw [e, openOne_smul, openOne_add, openOne_smul, openOne_smul, mul_smul_comm, trace_smul,
        mul_smul_comm, trace_smul, mul_add, trace_add, mul_smul_comm, mul_smul_comm, trace_smul,
        trace_smul, v0, v1]
      simp only [smul_eq_mul]
      ring)
  have e0 : (fun ℓ : Fin 1 → Fin 4 → ℝ => (∏ _i : Fin 1, photonOf w
      (dotV (shiftPt I β ℓ _i) (shiftPt I β ℓ _i))) * (z * (dotV (shiftPt I β ℓ 0)
        (shiftPt I β ℓ 0) * (a * seCtSelfOne 0 (shiftPt I β ℓ 0) +
          b * seCtSelfOne 1 (shiftPt I β ℓ 0))))) = fun ℓ =>
      z * ((a * seCtSelfOne 0 (shiftPt I β ℓ 0) + b * seCtSelfOne 1 (shiftPt I β ℓ 0)) *
        lineFun (photonOf w) (shiftPt I β ℓ 0)) := by
    funext ℓ
    rw [Fin.prod_univ_one, lineFun]
    ring
  have e1 : (fun ℓ : Fin 1 → Fin 4 → ℝ => (∏ _i : Fin 1, photonOf w
      (dotV (shiftPt I β ℓ _i) (shiftPt I β ℓ _i))) * (z * (-(X.m : ℂ)⁻¹ * (dotV (shiftPt I β ℓ 0)
        (shiftPt I β ℓ 0) * (a * seCtChgOne 0 (shiftPt I β ℓ 0) +
          b * seCtChgOne 1 (shiftPt I β ℓ 0)))))) = fun ℓ =>
      z * (-(X.m : ℂ)⁻¹ * ((a * seCtChgOne 0 (shiftPt I β ℓ 0) +
        b * seCtChgOne 1 (shiftPt I β ℓ 0)) * lineFun (photonOf w) (shiftPt I β ℓ 0))) := by
    funext ℓ
    rw [Fin.prod_univ_one, lineFun]
    ring
  exact ⟨e0 ▸ key.1, e1 ▸ key.2.1, e0 ▸ e1 ▸ key.2.2⟩

/-- The electron line under one photon with one counterterm of level `n`. -/
theorem lineSum_line_eq (E : Ct) (n : ℕ) (u : Fin 4 → ℂ) (k : Fin 1 → Fin 4 → ℂ)
    (hD : dotV (u - k 0) (u - k 0) + 1 ≠ 0) :
    LineGraph.lineSum ⟨2, 1, ![out 0, line n, back 0]⟩ X E u k 0 =
      (I * X.e * (I * X.e) * (-I * X.m) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 2) •
        openOne (((X.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ) • propU (u - k 0) +
          (((X.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) -
            ((X.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ)) • propU (u - k 0) ^ 2) := by
  have h := lineSum_line X E none none n u k 0
  rw [kinU, propU_insert hD] at h
  exact h

/-- The one-loop traces are integrable with the photon function of the theory. -/
private theorem one_integrable (h : Physical X) (hu : Units X c Φ q w) (hc0 : 0 < c)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) {n : ℕ}
    (hn : n = 0 ∨ n = 1) :
    Integrable (fun ℓ => seCtSelfOne n (shiftPt I β ℓ 0) *
        lineFun (photonOf w) (shiftPt I β ℓ 0)) ∧
      Integrable (fun ℓ => seCtChgOne n (shiftPt I β ℓ 0) *
        lineFun (photonOf w) (shiftPt I β ℓ 0)) := by
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hm : (X.m : ℂ) ≠ 0 := ofReal_ne_zero.2 h.hm.ne'
  have hz : (I * X.e * (I * X.e) * (-I * X.m) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 2) ≠ 0 := by
    simp [h.he, h.hm.ne']
  let E (a b : ℝ) : Ct := ⟨fun _ _ => 0, fun _ _ => a / X.e ^ 2, fun _ _ => (a + b) / X.e ^ 2,
    fun _ => 0⟩
  have key (a b : ℝ) := one_raw h hu hc0 hc hβ (E a b) (st := ![out 0, line 0, back 0])
    (by decide +kernel) (fun u k hD => lineSum_line_eq (E a b) 0 u k hD)
  have ea (a b : ℝ) : ((X.e ^ (2 * (0 + 1)) * (E a b).d₂ electron 0 : ℝ) : ℂ) = a :=
    congrArg _ (mul_div_cancel₀ a (pow_ne_zero 2 h.he))
  have eb (a b : ℝ) : ((X.e ^ (2 * (0 + 1)) * (E a b).dm electron 0 : ℝ) : ℂ) = (a + b : ℝ) :=
    congrArg _ (mul_div_cancel₀ (a + b) (pow_ne_zero 2 h.he))
  simp only [ea, eb] at key
  generalize (I * X.e * (I * X.e) * (-I * X.m) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 2) = z at hz key
  rcases hn with rfl | rfl
  · obtain ⟨i, j, -⟩ := key 1 0
    exact ⟨(i.const_mul z⁻¹).congr (.of_forall fun ℓ => by simp [hz]),
      (j.const_mul (z⁻¹ * -X.m)).congr (.of_forall fun ℓ => by simp; field_simp)⟩
  · obtain ⟨i, j, -⟩ := key 0 1
    exact ⟨(i.const_mul z⁻¹).congr (.of_forall fun ℓ => by simp [hz]),
      (j.const_mul (z⁻¹ * -X.m)).congr (.of_forall fun ℓ => by simp; field_simp)⟩

/-- **A self-energy graph with one photon at the mass shell**, if its electron line is `a P + b P²`
with the propagator `P`. -/
theorem one_shell (h : Physical X) (hu : Units X c Φ q w)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) {n : ℕ}
    {st : Fin (n + 1) → Rows.Step 1} (hx : (⟨n, 1, st⟩ : LineGraph).Fit) {z a b : ℂ}
    (hL : ∀ (u : Fin 4 → ℂ) (k : Fin 1 → Fin 4 → ℂ), dotV (u - k 0) (u - k 0) + 1 ≠ 0 →
      LineGraph.lineSum ⟨n, 1, st⟩ X E u k 0 =
        z • openOne (a • propU (u - k 0) + b • propU (u - k 0) ^ 2)) :
    ShellReading X.m (fun ε p => LineGraph.amp ⟨n, 1, st⟩ X E (fun _ => .scalar Φ) ε p p 0)
      (unitC X (fun _ : Fin 1 => q) * (z * (4 * (Real.pi : ℂ) ^ 2 *
        (-(a * oneW w (ctS₁ 4)) + b * oneW w (ctS₁' 4)))))
      (unitC X (fun _ : Fin 1 => q) * (z * (-(X.m : ℂ)⁻¹ * (4 * (Real.pi : ℂ) ^ 2 *
        (a * oneW w (ctF₁ 4) - b * oneW w (ctF₁' 4)))))) := by
  have hc0 := hu.weight.pos
  have hl := lowContour_of hβ hc
  obtain ⟨-, -, r⟩ := one_raw h hu hc0 hc hβ E hx hL
  obtain ⟨s0, v0⟩ := one_integrable h hu hc0 hc hβ (.inl rfl)
  obtain ⟨s1, v1⟩ := one_integrable h hu hc0 hc hβ (.inr rfl)
  have es : ∫ ℓ, (a * seCtSelfOne 0 (shiftPt I β ℓ 0) + b * seCtSelfOne 1 (shiftPt I β ℓ 0)) *
      lineFun (photonOf w) (shiftPt I β ℓ 0) =
        4 * (Real.pi : ℂ) ^ 2 * (-(a * oneW w (ctS₁ 4)) + b * oneW w (ctS₁' 4)) := by
    simp only [add_mul, mul_assoc a, mul_assoc b]
    rw [integral_add (s0.const_mul a) (s1.const_mul b), integral_const_mul, integral_const_mul]
    have h1 := (selfOne_zero_value hu.weight hl).2
    have h2 := (selfOne_one_value hu.weight hl).2
    linear_combination a * h1 + b * h2
  have ev : ∫ ℓ, (a * seCtChgOne 0 (shiftPt I β ℓ 0) + b * seCtChgOne 1 (shiftPt I β ℓ 0)) *
      lineFun (photonOf w) (shiftPt I β ℓ 0) =
        4 * (Real.pi : ℂ) ^ 2 * (a * oneW w (ctF₁ 4) - b * oneW w (ctF₁' 4)) := by
    simp only [add_mul, mul_assoc a, mul_assoc b]
    rw [integral_add (v0.const_mul a) (v1.const_mul b), integral_const_mul, integral_const_mul]
    have h1 := (chargeOne_zero_value hu.weight hl).2
    have h2 := (chargeOne_one_value hu.weight hl).2
    linear_combination a * h1 + b * h2
  rw [integral_const_mul, integral_const_mul, integral_const_mul, es, ev] at r
  exact r

/-- **A vertex graph with one photon at rest**, with the external photon between two propagators. -/
theorem one_rest (h : Physical X) (hu : Units X c Φ q w)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) {n : ℕ}
    {st : Fin (n + 1) → Rows.Step 1} (hx : (⟨n, 1, st⟩ : LineGraph).Fit) {z : ℂ}
    (hL : ∀ k : Fin 1 → Fin 4 → ℂ, LineGraph.lineSum ⟨n, 1, st⟩ X E sdUnitRestMomentum k 0 =
      z • openOne (propU (sdUnitRestMomentum - k 0) * gamma 0 *
        propU (sdUnitRestMomentum - k 0))) :
    RestReading X.m (LineGraph.amp ⟨n, 1, st⟩ X E fun _ => .scalar Φ)
      (unitC X (fun _ : Fin 1 => q) * (z * (4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁ 4)))) := by
  have hl := lowContour_of hβ hc
  obtain ⟨-, r⟩ := rest_units (x := ⟨n, 1, st⟩) (Φ := fun _ => Φ) (q := fun _ => q)
    (w := fun _ => w) h hx (fun _ => hu) hc hβ E
    (f := fun k => z * (dotV (k 0) (k 0) * seCtChgOne 0 (k 0))) (by
    filter_upwards [ae_den_one hu.weight.pos hl] with ℓ hℓ
    have v0 := trace_openOne_vertex 0 _ (hℓ 0)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
      Nat.sub_self] at v0
    rw [hL, mul_smul_comm, trace_smul, v0, smul_eq_mul])
  convert r using 2
  rw [← (chargeOne_zero_value hu.weight hl).2, ← integral_const_mul]
  congr 1
  funext ℓ
  change _ = (∏ _i : Fin 1, _) * _
  rw [Fin.prod_univ_one, lineFun]
  ring

private theorem trace_line (z a b : ℂ) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ((1 + gamma 0) * (z • openOne (a • A + b • B))).trace =
      z * (a * ((1 + gamma 0) * openOne A).trace + b * ((1 + gamma 0) * openOne B).trace) := by
  rw [openOne_add, openOne_smul, openOne_smul, mul_smul_comm, trace_smul, Matrix.mul_add,
    trace_add, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul]
  rfl

private theorem line_left (a b : ℂ) (A B C : Matrix (Fin 4) (Fin 4) ℂ) :
    A * (a • B + b • C) = a • (A * B) + b • (A * C) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm]

private theorem line_right (a b : ℂ) (A B C D : Matrix (Fin 4) (Fin 4) ℂ) :
    (a • B + b • C) * A * D = a • (B * A * D) + b • (C * A * D) := by
  simp only [add_mul, smul_mul_assoc]

private theorem assoc_five (A B K : Matrix (Fin 4) (Fin 4) ℂ) :
    A * B * A * K * A = A * B * (A * K * A) := by simp only [mul_assoc]

/-- **The two vertex graphs with one photon and one counterterm of the electron line**, at rest. -/
theorem line_rest (h : Physical X) (hu : Units X c Φ q w)
    (hc : (X.mγ / 2 / X.m) ^ 2 < c) (hβ : LowShift (X.mγ / 2 / X.m) β) (E : Ct) (n : ℕ)
    (h₁ : (⟨3, 1, ![out 0, line n, .ext, back 0]⟩ : LineGraph).Fit)
    (h₂ : (⟨3, 1, ![out 0, .ext, line n, back 0]⟩ : LineGraph).Fit) :
    RestReading X.m (fun ε p' p μ =>
        LineGraph.amp ⟨3, 1, ![out 0, line n, .ext, back 0]⟩ X E (fun _ => .scalar Φ) ε p' p μ +
          LineGraph.amp ⟨3, 1, ![out 0, .ext, line n, back 0]⟩ X E (fun _ => .scalar Φ) ε p' p μ)
      (unitC X (fun _ : Fin 1 => q) * (I * X.e * (I * X.e) * (-I * X.m) * (I * X.e) *
        ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 * (4 * (Real.pi : ℂ) ^ 2 *
          (2 * ((X.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ) * oneW w (ctF₁ 4) -
            (((X.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ) -
              ((X.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ)) * oneW w (ctF₁' 4))))) := by
  have hl := lowContour_of hβ hc
  have hc0 := hu.weight.pos
  have l1 (k : Fin 1 → Fin 4 → ℂ) := lineSum_line_ext X E none none none n sdUnitRestMomentum k 0
  have l2 (k : Fin 1 → Fin 4 → ℂ) := lineSum_ext_line X E none none none n sdUnitRestMomentum k 0
  simp only [amp, kinU] at l1 l2
  set a := ((X.e ^ (2 * (n + 1)) * E.d₂ electron n : ℝ) : ℂ)
  set d := ((X.e ^ (2 * (n + 1)) * E.dm electron n : ℝ) : ℂ)
  have ez : I * X.e * (I * X.e) * (I * X.e) * (-I * X.m) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 =
    I * X.e * (I * X.e) * (-I * X.m) * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 := by ring
  rw [ez] at l2
  generalize I * X.e * (I * X.e) * (-I * X.m) * (I * X.e) * ((1 / I) * (X.m : ℂ)⁻¹) ^ 3 = z
    at l1 l2 ⊢
  let P (q : Fin 4 → ℂ) := propU (sdUnitRestMomentum - q)
  let t₁ (q : Fin 4 → ℂ) := ((1 + gamma 0) * openOne (P q * gamma 0 * P q ^ 2)).trace
  let t₂ (q : Fin 4 → ℂ) := ((1 + gamma 0) * openOne (P q ^ 2 * gamma 0 * P q)).trace
  obtain ⟨i1, r1⟩ := rest_units (x := ⟨3, 1, ![out 0, line n, .ext, back 0]⟩) (Φ := fun _ => Φ)
    (q := fun _ => q) (w := fun _ => w) h h₁ (fun _ => hu) hc hβ E
    (f := fun k => z * (a * (dotV (k 0) (k 0) * seCtChgOne 0 (k 0)) + (d - a) * t₁ (k 0))) (by
    filter_upwards [ae_den_one hc0 hl] with ℓ hℓ
    have v0 := trace_openOne_vertex 0 _ (hℓ 0)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
      Nat.sub_self] at v0
    have hi := propU_insert (κ := sdUnitRestMomentum - shiftPt I β ℓ 0) (hℓ 1) a d
    refine (congrArg (fun M => ((1 + gamma 0) * M).trace) (l1 _)).trans ?_
    rw [assoc_five, hi, line_left, trace_line, v0])
  obtain ⟨i2, r2⟩ := rest_units (x := ⟨3, 1, ![out 0, .ext, line n, back 0]⟩) (Φ := fun _ => Φ)
    (q := fun _ => q) (w := fun _ => w) h h₂ (fun _ => hu) hc hβ E
    (f := fun k => z * (a * (dotV (k 0) (k 0) * seCtChgOne 0 (k 0)) + (d - a) * t₂ (k 0))) (by
    filter_upwards [ae_den_one hc0 hl] with ℓ hℓ
    have v0 := trace_openOne_vertex 0 _ (hℓ 0)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
      Nat.sub_self] at v0
    have hi := propU_insert (κ := sdUnitRestMomentum - shiftPt I β ℓ 0) (hℓ 1) a d
    refine (congrArg (fun M => ((1 + gamma 0) * M).trace) (l2 _)).trans ?_
    rw [hi, line_right, trace_line, v0])
  convert r1.add r2 using 1
  obtain ⟨-, j0⟩ := one_integrable h hu hc0 hc hβ (.inl rfl)
  obtain ⟨-, j1⟩ := one_integrable h hu hc0 hc hβ (.inr rfl)
  have es : ∫ ℓ, (2 * a * (seCtChgOne 0 (shiftPt I β ℓ 0) * lineFun (photonOf w)
      (shiftPt I β ℓ 0)) + (d - a) * (seCtChgOne 1 (shiftPt I β ℓ 0) * lineFun (photonOf w)
        (shiftPt I β ℓ 0))) =
          4 * (Real.pi : ℂ) ^ 2 * (2 * a * oneW w (ctF₁ 4) - (d - a) * oneW w (ctF₁' 4)) := by
    rw [integral_add (j0.const_mul _) (j1.const_mul _), integral_const_mul, integral_const_mul]
    have h1 := (chargeOne_zero_value hu.weight hl).2
    have h2 := (chargeOne_one_value hu.weight hl).2
    linear_combination 2 * a * h1 + (d - a) * h2
  rw [← mul_add, ← integral_add i1 i2, ← es, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_den_one hc0 hl] with ℓ hℓ
  have v1 := trace_openOne_vertex 1 _ (hℓ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_one, openOne_add, Matrix.mul_add,
    Matrix.trace_add] at v1
  simp only [zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceAdd, pow_one] at v1
  change t₁ (shiftPt I β ℓ 0) + t₂ (shiftPt I β ℓ 0) = _ at v1
  change _ = (∏ _i : Fin 1, _) * _ + (∏ _i : Fin 1, _) * _
  rw [Fin.prod_univ_one, lineFun]
  linear_combination (-(z * (d - a) * photonOf w (dotV (shiftPt I β ℓ 0)
    (shiftPt I β ℓ 0)))) * v1

end One

end QED.FourLoop.SetThree

end
