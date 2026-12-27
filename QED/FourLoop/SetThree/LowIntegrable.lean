/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LowLine
import Mathlib.Tactic.FinCases

/-!
# The one- and two-loop integrals with photon weights, without hypotheses of integrability

The values in `LowValue` assume that the traces are integrable over the shifted contour when each
photon has the function `(z + c)⁻²`. This is a case of `LineGraph.tendsto_low`: such a trace belongs
to an open-line graph of an electron of mass and charge one, at rest.

* `integrable_selfTwo`, `integrable_chargeTwo`, `integrable_selfOne`, `integrable_chargeOne`: the
  integrability, for every contour with `LowContour c β`.
* `selfTwo_value`, `chargeTwo_value`, `selfOne_zero_value`, `selfOne_one_value`,
  `chargeOne_zero_value`, `chargeOne_one_value`: the values for arbitrary weights.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.WickModel QED.OrderNine QED.Dirac QED.ThreeLoopE QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.ThreeLoopD.SetDTrace
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Rows QED.FourLoop.Rows.Step

namespace QED.FourLoop.SetThree

/-- Regulators for an electron of mass one and charge one. The other entries are not used. -/
private noncomputable def unitParams : Params := ⟨1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩

/-- Counterterms with the mass counterterm one at level `0`. -/
private noncomputable def unitCt : Ct := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, fun _ => 0⟩

/-- The photon function `(z + c)⁻²`. -/
private noncomputable def squarePole (c : ℝ) (ε : ℝ) (s : ℂ) : ℂ :=
  ((s + (Real.sqrt c : ℂ) ^ 2 - (ε : ℂ) * I) ^ 2)⁻¹

private theorem squarePole_zero {c : ℝ} (hc : 0 < c) (z : ℂ) : squarePole c 0 z = poleTwo c z := by
  have h : (Real.sqrt c : ℂ) ^ 2 = c := by exact_mod_cast Real.sq_sqrt hc.le
  rw [squarePole, poleTwo, h]
  simp

private theorem rest_cv : cv (restMomentum unitParams.m) =
    (unitParams.m : ℂ) • sdUnitRestMomentum := by
  funext μ
  fin_cases μ <;> simp [cv, restMomentum, unitParams, sdUnitRestMomentum]

/-- The trace of the open line of a graph at rest is integrable with the double poles. -/
private theorem integrable_line {x : LineGraph} (hx : x.Fit) {c : ℝ} (hc : 0 < c)
    {β : Fin x.c → ℝ} (hβ : LowContour c β) : Integrable fun ℓ : Fin x.c → Fin 4 → ℝ =>
      (∏ s, poleTwo c (dotV (shiftPt I β ℓ s) (shiftPt I β ℓ s))) *
        ((1 + gamma 0) * x.lineSum unitParams unitCt sdUnitRestMomentum (shiftPt I β ℓ)
          0).trace := by
  have hr := Real.sqrt_pos.2 hc
  -- an energy between the shifts and the pole
  obtain ⟨G, hG0, hG, hGc⟩ : ∃ G, 0 < G ∧ (∀ s, β s < G) ∧ G < Real.sqrt c := by
    have h1 : ∀ᶠ G in 𝓝[<] Real.sqrt c, 0 < G ∧ (∀ s, β s < G) ∧ G < Real.sqrt c := by
      refine ((eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds).and
        ((eventually_all.2 fun s => (eventually_gt_nhds (hβ.1 s).2).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    exact h1.exists
  have hm : (0 : ℝ) < unitParams.m := one_pos
  have hA (s : Fin x.c) : (PhotonFun.scalar (squarePole c)).Decays (G ^ 2) :=
    PhotonFun.decays_scalar (fast_double (pow_lt_pow_left₀ hGc hG0.le two_ne_zero))
  have hs : LowShift (G / unitParams.m) β :=
    ⟨fun s => ⟨(hβ.1 s).1, by simpa [unitParams] using hG s⟩, hβ.2⟩
  have h := (x.tendsto_low hx hm hA hs unitCt).self_of_nhds 0
  -- the trace is a combination of the entries
  have hi : Integrable fun ℓ => ((1 + gamma 0) * x.ker unitParams unitCt
      (fun _ => .scalar (squarePole c)) 0 (lowPt unitParams.m β ℓ) (restMomentum unitParams.m)
        (restMomentum unitParams.m) 0).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
      (h t s).1.const_mul _
  have hn := hi.comp_neg
  have hz : (Mixed.norm x.c : ℂ) ≠ 0 := by
    rw [Mixed.norm]
    exact inv_ne_zero (ofReal_ne_zero.2 (by positivity))
  refine (hn.const_mul (Mixed.norm x.c)⁻¹).congr (.of_forall fun ℓ => ?_)
  have e : lowPt unitParams.m β (-ℓ) = fun s => (unitParams.m : ℂ) • -shiftPt I β ℓ s := by
    rw [lowPt_neg]
    simp [unitParams]
    rfl
  simp only [e]
  rw [x.ker_wordU unitParams hm.ne' unitCt (fun _ => squarePole c) (shiftPt I β ℓ) rest_cv]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, squarePole_zero hc]
  rw [mul_assoc, inv_mul_cancel_left₀ hz]
  simp [unitParams]

private theorem amp_unit : amp unitParams unitCt none = I := by simp [amp, unitParams]

private theorem factor_ne (n k : ℕ) :
    (I * (unitParams.e : ℂ)) ^ n * ((1 / I) * (unitParams.m : ℂ)⁻¹) ^ k ≠ 0 := by
  simp [unitParams]

variable {c : ℝ}

/-! ### Integrability -/

theorem fit_selfWord : ∀ s, (⟨3, 2, selfWord s⟩ : LineGraph).Fit := by decide +kernel

theorem fit_vertexWord : ∀ s j, (⟨4, 2, vertexWord s j⟩ : LineGraph).Fit := by decide +kernel

/-- The two-loop self-energy traces with double poles are integrable. -/
theorem integrable_selfTwo (hc : 0 < c) {β : Fin 2 → ℝ} (hβ : LowContour c β) (s : Fin 2) :
    Integrable fun ℓ => seCtSelf s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
      (lineFun (poleTwo c) (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 1)) := by
  have h := integrable_line (fit_selfWord s) hc hβ
  refine (h.const_mul ((I * (unitParams.e : ℂ)) ^ 4 *
    ((1 / I) * (unitParams.m : ℂ)⁻¹) ^ 3)⁻¹).congr ?_
  filter_upwards [ae_den_two hc hβ 0] with ℓ hℓ
  have e := trace_openTwo s (shiftPt I β ℓ) (by simpa [seCtDen2, seCtMom2] using hℓ 0)
    (by simpa [seCtDen2, seCtMom2] using hℓ 1)
  rw [lineSum_self, Matrix.mul_smul, Matrix.trace_smul, e, smul_eq_mul, Fin.prod_univ_two,
    lineFun, lineFun]
  have hz := factor_ne 4 3
  generalize (I * (unitParams.e : ℂ)) ^ 4 * ((1 / I) * (unitParams.m : ℂ)⁻¹) ^ 3 = z at hz ⊢
  field_simp

/-- The two-loop vertex traces with double poles are integrable. -/
theorem integrable_chargeTwo (hc : 0 < c) {β : Fin 2 → ℝ} (hβ : LowContour c β) (s : Fin 2) :
    Integrable fun ℓ => (∑ j, seCtChg s j (shiftPt I β ℓ 0) (shiftPt I β ℓ 1)) *
      (lineFun (poleTwo c) (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 1)) := by
  simp only [Finset.sum_mul]
  refine integrable_finsetSum _ fun j _ => ?_
  have h := integrable_line (fit_vertexWord s j) hc hβ
  refine (h.const_mul ((I * (unitParams.e : ℂ)) ^ 5 *
    ((1 / I) * (unitParams.m : ℂ)⁻¹) ^ 4)⁻¹).congr ?_
  filter_upwards [ae_den_two hc hβ 0] with ℓ hℓ
  have e := trace_openTwo_vertex s j (shiftPt I β ℓ)
    (by simpa [seCtDen2, seCtMom2] using hℓ 0) (by simpa [seCtDen2, seCtMom2] using hℓ 1)
  rw [lineSum_vertex, Matrix.mul_smul, Matrix.trace_smul, e, smul_eq_mul, Fin.prod_univ_two,
    lineFun, lineFun]
  have hz := factor_ne 5 4
  generalize (I * (unitParams.e : ℂ)) ^ 5 * ((1 / I) * (unitParams.m : ℂ)⁻¹) ^ 4 = z at hz ⊢
  field_simp

/-- A trace with one photon from a graph whose open line is a multiple of `openOne`. -/
private theorem integrable_one (hc : 0 < c) {β : Fin 1 → ℝ} (hβ : LowContour c β) {m : ℕ}
    {st : Fin (m + 1) → Rows.Step 1} (hx : (⟨m, 1, st⟩ : LineGraph).Fit) {z : ℂ} (hz : z ≠ 0)
    {M : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ} {f : (Fin 4 → ℂ) → ℂ}
    (hM : ∀ k : Fin 1 → Fin 4 → ℂ, seCtDen1 (k 0) 1 ≠ 0 → LineGraph.lineSum ⟨m, 1, st⟩ unitParams
      unitCt sdUnitRestMomentum k 0 = z • openOne (M (k 0)))
    (hf : ∀ q, dotV q q ≠ 0 → ((1 + gamma 0) * openOne (M q)).trace = dotV q q * f q) :
    Integrable fun ℓ => f (shiftPt I β ℓ 0) * lineFun (poleTwo c) (shiftPt I β ℓ 0) := by
  refine ((integrable_line hx hc hβ).const_mul z⁻¹).congr ?_
  filter_upwards [ae_den_one hc hβ] with ℓ hℓ
  rw [hM _ (hℓ 1), Matrix.mul_smul, Matrix.trace_smul, hf _ (hℓ 0), smul_eq_mul,
    Fin.prod_univ_one, lineFun]
  field_simp

private theorem kin_unit (κ : Fin 4 → ℂ) : kinU unitParams unitCt 0 κ = 1 := by
  simp [kinU, unitParams, unitCt]

/-- The one-loop self-energy traces with a double pole are integrable. -/
theorem integrable_selfOne (hc : 0 < c) {β : Fin 1 → ℝ} (hβ : LowContour c β) (n : Fin 2) :
    Integrable fun ℓ => seCtSelfOne n (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0) := by
  match n with
  | 0 =>
    refine integrable_one hc hβ (st := ![out 0, back 0]) (by decide +kernel)
      (z := I * I * (1 / I * (unitParams.m : ℂ)⁻¹)) (by simp [unitParams])
      (M := fun q => propU (sdUnitRestMomentum - q) ^ (0 + 1)) (fun k _ => ?_)
      fun q hq => trace_openOne 0 q hq
    have h := lineSum_pair unitParams unitCt none none sdUnitRestMomentum k 0
    rw [amp_unit] at h
    rw [zero_add, pow_one]
    exact h
  | 1 =>
    refine integrable_one hc hβ (st := ![out 0, line 0, back 0]) (by decide +kernel)
      (z := I * I * (-I * unitParams.m) * (1 / I * (unitParams.m : ℂ)⁻¹) ^ 2)
      (by simp [unitParams]) (M := fun q => propU (sdUnitRestMomentum - q) ^ (1 + 1))
      (fun k _ => ?_) fun q hq => trace_openOne 1 q hq
    have h := lineSum_line unitParams unitCt none none 0 sdUnitRestMomentum k 0
    rw [amp_unit, kin_unit, mul_one] at h
    rw [show 1 + 1 = 2 from rfl, pow_two (propU _)]
    exact h

/-- The one-loop vertex traces with a double pole are integrable. -/
theorem integrable_chargeOne (hc : 0 < c) {β : Fin 1 → ℝ} (hβ : LowContour c β) (n : Fin 2) :
    Integrable fun ℓ => seCtChgOne n (shiftPt I β ℓ 0) *
      lineFun (poleTwo c) (shiftPt I β ℓ 0) := by
  match n with
  | 0 =>
    refine integrable_one hc hβ (st := ![out 0, .ext, back 0]) (by decide +kernel)
      (z := I * I * I * (1 / I * (unitParams.m : ℂ)⁻¹) ^ 2) (by simp [unitParams])
      (M := fun q => ∑ a ∈ Finset.range (0 + 1), propU (sdUnitRestMomentum - q) ^ (a + 1) *
        gamma 0 * propU (sdUnitRestMomentum - q) ^ (0 - a + 1)) (fun k _ => ?_)
      fun q hq => trace_openOne_vertex 0 q hq
    have h := lineSum_ext unitParams unitCt none none none sdUnitRestMomentum k 0
    rw [amp_unit] at h
    simp only [zero_add, Finset.sum_range_one, pow_one, Nat.sub_self]
    exact h
  | 1 =>
    let z : ℂ := I * I * (-I * unitParams.m) * I * (1 / I * (unitParams.m : ℂ)⁻¹) ^ 3
    have hz : z ≠ 0 := by simp [z, unitParams]
    -- the two orders of the insertion and the external photon
    have h1 (k : Fin 1 → Fin 4 → ℂ) : LineGraph.lineSum ⟨3, 1, ![out 0, line 0, .ext, back 0]⟩
        unitParams unitCt sdUnitRestMomentum k 0 = z • openOne (propU (sdUnitRestMomentum - k 0) *
          gamma 0 * propU (sdUnitRestMomentum - k 0) * propU (sdUnitRestMomentum - k 0)) := by
      have h := lineSum_line_ext unitParams unitCt none none none 0 sdUnitRestMomentum k 0
      rw [amp_unit, kin_unit, mul_one] at h
      exact h
    have h2 (k : Fin 1 → Fin 4 → ℂ) : LineGraph.lineSum ⟨3, 1, ![out 0, .ext, line 0, back 0]⟩
        unitParams unitCt sdUnitRestMomentum k 0 = z • openOne (propU (sdUnitRestMomentum - k 0) *
          propU (sdUnitRestMomentum - k 0) * gamma 0 * propU (sdUnitRestMomentum - k 0)) := by
      have h := lineSum_ext_line unitParams unitCt none none none 0 sdUnitRestMomentum k 0
      rw [amp_unit, kin_unit, mul_one] at h
      refine h.trans (congrArg (· • _) ?_)
      simp only [z]
      ring
    have i1 := (integrable_line (x := ⟨3, 1, ![out 0, line 0, .ext, back 0]⟩)
      (by decide +kernel) hc hβ).add (integrable_line
        (x := ⟨3, 1, ![out 0, .ext, line 0, back 0]⟩) (by decide +kernel) hc hβ)
    refine (i1.const_mul z⁻¹).congr ?_
    filter_upwards [ae_den_one hc hβ] with ℓ hℓ
    let A := propU (sdUnitRestMomentum - shiftPt I β ℓ 0)
    have e : ((1 + gamma 0) * openOne (A * gamma 0 * A * A)).trace +
        ((1 + gamma 0) * openOne (A * A * gamma 0 * A)).trace =
          dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0) * seCtChgOne 1 (shiftPt I β ℓ 0) := by
      rw [← trace_openOne_vertex 1 _ (hℓ 0), Finset.sum_range_succ, Finset.sum_range_one,
        openOne_add, Matrix.mul_add, Matrix.trace_add]
      simp only [zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceAdd, pow_one, pow_two,
        ← mul_assoc, A]
    simp only [Pi.add_apply]
    rw [h1, h2, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Fin.prod_univ_one, lineFun]
    change z⁻¹ * (_ * (z * ((1 + gamma 0) * openOne (A * gamma 0 * A * A)).trace) +
      _ * (z * ((1 + gamma 0) * openOne (A * A * gamma 0 * A)).trace)) = _
    generalize ((1 + gamma 0) * openOne (A * gamma 0 * A * A)).trace = a at e ⊢
    generalize ((1 + gamma 0) * openOne (A * A * gamma 0 * A)).trace = b at e ⊢
    clear_value z
    change _ = seCtChgOne 1 (shiftPt I β ℓ 0) * _
    field_simp
    linear_combination poleTwo c (dotV (shiftPt I β ℓ 0) (shiftPt I β ℓ 0)) * e

/-! ### Values -/

variable {w v : ℝ → ℝ}

/-- **The two-loop self-energy on the shell** with the weights `w`, `v` of the two photons. -/
theorem selfTwo_value (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ}
    (hβ : LowContour c β) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctS₂ 4 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ∑ s, ∫ ℓ, seCtSelf s (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) *
        (lineFun (photonOf w) (shiftPt I β ℓ 0) * lineFun (photonOf v) (shiftPt I β ℓ 1)) =
          -4 * (Real.pi : ℂ) ^ 4 * twoW w v (ctS₂ 4) :=
  selfTwo_weight hw hv hβ (integrable_selfTwo hw.pos hβ)

/-- **The two-loop vertex at zero transfer** with the weights `w`, `v` of the two photons. -/
theorem chargeTwo_value (hw : PhotonWeight c w) (hv : PhotonWeight c v) {β : Fin 2 → ℝ}
    (hβ : LowContour c β) :
    IntegrableOn (fun p : ℝ × ℝ => ((w p.1 : ℂ) * v p.2) * ctF₂ 4 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ∑ s, ∫ ℓ, (∑ j, seCtChg s j (shiftPt I β ℓ 0) (shiftPt I β ℓ 1)) *
        (lineFun (photonOf w) (shiftPt I β ℓ 0) * lineFun (photonOf v) (shiftPt I β ℓ 1)) =
          4 * (Real.pi : ℂ) ^ 4 * twoW w v (ctF₂ 4) :=
  chargeTwo_weight hw hv hβ (integrable_chargeTwo hw.pos hβ)

section One

variable (hw : PhotonWeight c w) {β : Fin 1 → ℝ} (hβ : LowContour c β)

include hw hβ

/-- **The one-loop self-energy on the shell** with the weight `w` of the photon. -/
theorem selfOne_zero_value : IntegrableOn (fun a : ℝ => (w a : ℂ) * ctS₁ 4 a) (Ioi 0) ∧
    ∫ ℓ, seCtSelfOne 0 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
      -4 * (Real.pi : ℂ) ^ 2 * oneW w (ctS₁ 4) :=
  selfOne_zero_weight hw hβ (integrable_selfOne hw.pos hβ 0)

/-- **The one-loop self-energy on the shell with a unit insertion.** -/
theorem selfOne_one_value : IntegrableOn (fun a : ℝ => (w a : ℂ) * ctS₁' 4 a) (Ioi 0) ∧
    ∫ ℓ, seCtSelfOne 1 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
      4 * (Real.pi : ℂ) ^ 2 * oneW w (ctS₁' 4) :=
  selfOne_one_weight hw hβ (integrable_selfOne hw.pos hβ 1)

/-- **The one-loop vertex at zero transfer** with the weight `w` of the photon. -/
theorem chargeOne_zero_value : IntegrableOn (fun a : ℝ => (w a : ℂ) * ctF₁ 4 a) (Ioi 0) ∧
    ∫ ℓ, seCtChgOne 0 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
      4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁ 4) :=
  chargeOne_zero_weight hw hβ (integrable_chargeOne hw.pos hβ 0)

/-- **The one-loop vertex at zero transfer with a unit insertion.** -/
theorem chargeOne_one_value : IntegrableOn (fun a : ℝ => (w a : ℂ) * ctF₁' 4 a) (Ioi 0) ∧
    ∫ ℓ, seCtChgOne 1 (shiftPt I β ℓ 0) * lineFun (photonOf w) (shiftPt I β ℓ 0) =
      -4 * (Real.pi : ℂ) ^ 2 * oneW w (ctF₁' 4) :=
  chargeOne_one_weight hw hβ (integrable_chargeOne hw.pos hβ 1)

end One

end QED.FourLoop.SetThree

end
