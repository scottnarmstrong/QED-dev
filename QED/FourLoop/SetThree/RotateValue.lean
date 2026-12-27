/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateLimit
import QED.ChainProof.SetEThreeFubBound
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The projected integrand of the open line at complex momenta

For photon lines without longitudinal part the Pauli projection of the integrand `openKer` is
computed at complex loop momenta.

* `linkProj_metric`: for one graph it is the numerator `seCovNumerator` over the squares of the
  electron denominators, times the three photon functions.
* `linkProj_family`: for the sum over the five graphs of a family it is `unitOpen`, the labels of
  the trace identity times the three photon functions, each multiplied by the square of its
  momentum.
* `value_open`: the sum of the projections of the five limits is the integral of `unitOpen` over the
  shifted contour.
* `integrable_unitOpen`, `integrable_double`: the integral converges absolutely, in particular with
  a pole of order two for each photon.
* `linkIntegrand_open`: at real loop momenta `openKer` with the regulated photon is the integrand of
  the graph, up to the constant `openK`.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel (Params)
open QED.Dirac QED.Algebra.DiracTrace QED.Algebra.IBPCert
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetEEnum QED.ChainProof.SetEThree QED.ChainProof.SetEFixed
open QED.ChainProof.SetECtSmooth QED.ChainProof.SetECtProj QED.ChainProof.SetECtNumLink
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Link

namespace QED.FourLoop.SetThree

/-! ### The propagator at a complex momentum -/

section Propagator

theorem slashV_axis (κ : Fin 4 → ℂ) (z s : ℂ) (a : Fin 3) :
    slashV (z • (κ + s • cx (axis a))) = z • (slashV κ + s • gamma a.succ) := by
  fin_cases a <;>
    simp [slashV, cx, axis, Minkowski.metric, Fin.sum_univ_four] <;> module

theorem dotV_axis (κ : Fin 4 → ℂ) (z s : ℂ) (a : Fin 3) :
    dotV (z • (κ + s • cx (axis a))) (z • (κ + s • cx (axis a))) =
      z ^ 2 * (dotV κ κ + 2 * κ a.succ * s + s ^ 2) := by
  fin_cases a <;>
    simp [dotV, cx, axis, Minkowski.metric, Fin.sum_univ_four] <;> ring

private theorem num_mul_gamma_mul_num (v : Fin 4 → ℂ) (a : Fin 4) :
    sdUnitNumerator v * gamma a * sdUnitNumerator v =
      (dotV v v + 1) • gamma a + (2 * v a) • sdUnitNumerator v := by
  have h1 : slashV v * gamma a = -(gamma a * slashV v) - (2 * v a) • 1 := by
    rw [Check.gamma_mul_slashV]; module
  have h2 : slashV v * slashV v = (-dotV v v) • 1 := by
    have h := slashV_mul_slashV_add v v
    have h2 := congrArg (fun M => (1 / 2 : ℂ) • M) h
    simp only [← two_smul ℂ (slashV v * slashV v), smul_smul] at h2
    norm_num at h2
    rw [h2]; simp
  unfold sdUnitNumerator
  have h3 : (1 - slashV v) * gamma a = gamma a * (1 + slashV v) + (2 * v a) • 1 := by
    rw [Matrix.sub_mul, h1, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have h4 : (1 + slashV v) * (1 - slashV v) = (dotV v v + 1) • 1 := by
    have : (1 + slashV v) * (1 - slashV v) = 1 - slashV v * slashV v := by noncomm_ring
    rw [this, h2]; module
  rw [h3, Matrix.add_mul, Matrix.mul_assoc, h4]
  simp

theorem epC_scaled {m : ℝ} (hm : m ≠ 0) (κ : Fin 4 → ℂ) (s : ℂ) (a : Fin 3) :
    epC m 0 ((m : ℂ) • (κ + s • cx (axis a))) =
      (m : ℂ)⁻¹ • ((dotV κ κ + 1 + 2 * κ a.succ * s + s ^ 2)⁻¹ •
        (sdUnitNumerator κ - s • gamma a.succ)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hD : denC m 0 ((m : ℂ) • (κ + s • cx (axis a))) =
      (m : ℂ) ^ 2 * (dotV κ κ + 1 + 2 * κ a.succ * s + s ^ 2) := by
    have := dotV_axis κ m s a
    unfold denC
    change dotV _ _ + _ - _ = _
    rw [this]
    push_cast
    ring
  have hN : numC m ((m : ℂ) • (κ + s • cx (axis a))) =
      (m : ℂ) • (sdUnitNumerator κ - s • gamma a.succ) := by
    have := slashV_axis κ m s a
    unfold numC
    change _ - slashV _ = _
    rw [this, sdUnitNumerator]
    module
  rw [epC, hD, hN, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, sq, mul_inv]
  field_simp

/-- **The jet of the propagator** at a complex momentum, with the transfer coefficient `c`. -/
theorem jet_epC {m : ℝ} (hm : m ≠ 0) (κ : Fin 4 → ℂ) (c : ℂ) (a : Fin 3) (hD : dotV κ κ + 1 ≠ 0) :
    Jet (fun t : ℝ => epC m 0 ((m : ℂ) • (κ + ((t : ℂ) * c) • cx (axis a))))
      ((m : ℂ)⁻¹ • seCtProp c κ a) := by
  simp only [epC_scaled hm]
  refine Jet.smul _ ⟨?_, fun i j => ?_⟩
  · simp [seCtProp, TrivSqZeroExt.fst]
  · set D := dotV κ κ + 1 with hDdef
    set N := sdUnitNumerator κ with hN
    have h1 : HasDerivAt (fun z : ℂ => D + 2 * κ a.succ * (z * c) + (z * c) ^ 2)
        (2 * κ a.succ * c) (0 : ℂ) := by
      have h := (((hasDerivAt_id (0 : ℂ)).mul_const c).const_mul
        (2 * κ a.succ)).const_add D |>.add
          (((hasDerivAt_id (0 : ℂ)).mul_const c).pow 2)
      exact h.congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℂ => N i j - (z * c) * gamma a.succ i j)
        (-(c * gamma a.succ i j)) (0 : ℂ) := by
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const c).mul_const
        (gamma a.succ i j)).const_sub (N i j))
    have h3 := (h1.fun_inv (by simpa using hD)).mul h2
    have h4 := h3.comp_ofReal (z := 0)
    have key := congrFun (congrFun (num_mul_gamma_mul_num κ a.succ) i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hN, ← hDdef] at key
    have hs : (seCtProp c κ a).snd i j =
        -(c * (D⁻¹ * (D⁻¹ * (N * gamma a.succ * N) i j))) := by
      simp [seCtProp, TrivSqZeroExt.snd, ← hN, ← hDdef]
    rw [hs, key]
    convert h4 using 1
    · funext t
      simp [mul_comm]
    · simp only [zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      field_simp
      ring

end Propagator

/-! ### The contraction of the photon indices -/

/-- With metric photon lines the six indices reduce to three. -/
theorem sum_metric {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Fin 10)
    (F : (Fin 6 → Fin 4) → E) :
    ∑ u : Fin 6 → Fin 4,
        (∏ c, (Minkowski.metric (u (ends f c).1) (u (ends f c).2) : ℂ)) • F u =
      ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
        F fun v => r (seTracePhotonOrder f v) := by
  have h1 (c : Fin 3) : seTracePhotonOrder f (ends f c).1 = c := (ends_iff f _ c).2 (.inl rfl)
  have h2 (c : Fin 3) : seTracePhotonOrder f (ends f c).2 = c := (ends_iff f _ c).2 (.inr rfl)
  symm
  refine Fintype.sum_of_injective (fun (r : Fin 3 → Fin 4) v => r (seTracePhotonOrder f v))
    (fun r r' h => funext fun c => ?_) _ _ (fun u hu => ?_) fun r => ?_
  · have := congrFun h (ends f c).1
    simpa only [h1] using this
  · have : ∃ c, u (ends f c).1 ≠ u (ends f c).2 := by
      by_contra hc
      push Not at hc
      refine hu ⟨fun c => u (ends f c).1, funext fun v => ?_⟩
      rcases (ends_iff f v _).1 rfl with h | h
      · exact congrArg u h.symm
      · exact (hc _).trans (congrArg u h.symm)
    obtain ⟨c, hc⟩ := this
    have h0 : (Minkowski.metric (u (ends f c).1) (u (ends f c).2) : ℂ) = 0 := by
      simp [Minkowski.metric, hc]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) h0, zero_smul]
  · congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [h1, h2]
    simp only [Minkowski.metric, sdTraceMetricSign, ite_true]
    split_ifs <;> simp

variable {f : Fin 10} {j : Fin 5} {m G : ℝ}

/-- The integrand with metric photon lines. -/
theorem openKer_scalar (Φ : Fin 3 → ℝ → ℂ → ℂ) (ε : ℝ) (w : CLoops) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) : openKer f j m (fun c => .scalar (Φ c)) ε w p' p μ =
      (∏ c, Φ c ε (dotC (w c) (w c))) • ∑ r : Fin 3 → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
        line13 (seCtVertex (seTracePhotonOrder f) j r μ)
          fun i => epC m ε (lc (openRow f j i) (openExt j i p' p) w) := by
  unfold openKer openPhotons
  simp only [PhotonFun.tensor, PhotonFun.scalar, mul_zero, add_zero, Finset.prod_mul_distrib]
  rw [Finset.smul_sum]
  simp only [mul_comm (∏ c, (Minkowski.metric _ _ : ℂ)), mul_smul, ← Finset.smul_sum]
  rw [sum_metric f fun u => openLine f j m ε u w p' p μ]
  rfl

/-! ### The projection of one graph -/

/-- The momentum of the electron slot at rest, in units of the mass. -/
theorem lc_slot (f : Fin 10) (j : Fin 5) (i : Fin 6) (k : CLoops) :
    lc (openRow f j i) restU k =
      seTraceMomentum f (k 0) (k 1) (k 2) (seTraceSegmentOrder f (seTraceSlot j i)) := by
  have h3 := (coeffs_segThree f j i).1
  unfold segThree at h3
  unfold lc seTraceMomentum openRow
  simp only [row_openThree, segThree, Fin.sum_univ_three, Fin.sum_univ_four, h3, ← cx_restU]
  simp
  rfl

theorem den_slot (f : Fin 10) (j : Fin 5) (i : Fin 6) (k : CLoops) :
    dotV (lc (openRow f j i) restU k) (lc (openRow f j i) restU k) + 1 =
      seTraceElectronDen f j (k 0) (k 1) (k 2) i := by
  have h := (coeffs_segThree f j i).2
  unfold segThree at h
  simp only [seTraceElectronDen, seTraceDen, h, ← lc_slot, Int.cast_one]

theorem lc_symm (f : Fin 10) (j : Fin 5) (i : Fin 6) (k : CLoops) (a : Fin 3) (t : ℝ) :
    lc (openRow f j i) (openExt j i (m • (restU + (t / 2) • axis a))
      (m • (restU - (t / 2) • axis a))) ((m : ℂ) • k) =
      (m : ℂ) • (lc (openRow f j i) restU k + ((t : ℂ) * seCtCoeff j i) • cx (axis a)) := by
  funext μ
  unfold openExt seCtCoeff
  split_ifs <;>
    simp only [lc, cv, cx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_mul,
      ofReal_add, ofReal_sub, ofReal_div, ofReal_ofNat, Fin.sum_univ_three] <;> ring

/-- **The projection of the integrand** of one graph with metric photon lines, at complex loop
momenta. -/
theorem linkProj_metric (hm : m ≠ 0) (Φ : Fin 3 → ℝ → ℂ → ℂ) (k : CLoops)
    (hD : ∀ i, seTraceElectronDen f j (k 0) (k 1) (k 2) i ≠ 0) :
    linkProj m (openKer f j m (fun c => .scalar (Φ c)) 0 ((m : ℂ) • k)) = ((m : ℂ) ^ 6)⁻¹ *
      (∏ c, Φ c 0 ((m : ℂ) ^ 2 * dotV (k c) (k c))) * (seCovNumerator f j (k 0) (k 1) (k 2) /
        (∏ i, seTraceElectronDen f j (k 0) (k 1) (k 2) i) ^ 2) := by
  set S : Fin 6 → Fin 3 → SeCtDual :=
    fun i a => seCtProp (seCtCoeff j i) (lc (openRow f j i) restU k) a with hS
  set z : ℂ := (∏ c, Φ c 0 ((m : ℂ) ^ 2 * dotV (k c) (k c))) * ((m : ℂ) ^ 6)⁻¹ with hz
  have hdot (c : Fin 3) : dotC (((m : ℂ) • k) c) (((m : ℂ) • k) c) =
      (m : ℂ) ^ 2 * dotV (k c) (k c) := by
    change dotV ((m : ℂ) • k c) ((m : ℂ) • k c) = _
    simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have key (a : Fin 3) (μ : Fin 4) : Jet (fun t : ℝ => openKer f j m (fun c => .scalar (Φ c)) 0
      ((m : ℂ) • k) (m • (restU + (t / 2) • axis a)) (m • (restU - (t / 2) • axis a)) μ)
      (z • seCtContract (seTracePhotonOrder f) j 1 (fun i => S i a) μ) := by
    simp only [openKer_scalar, hdot, lc_symm]
    have h1 (r : Fin 3 → Fin 4) : Jet (fun t : ℝ =>
        line13 (seCtVertex (seTracePhotonOrder f) j r μ) fun i => epC m 0 ((m : ℂ) •
          (lc (openRow f j i) restU k + ((t : ℂ) * seCtCoeff j i) • cx (axis a))))
        (((m : ℂ) ^ 6)⁻¹ • seCtLine (seTracePhotonOrder f) j 1 (fun i => S i a) r μ) := by
      have h2 (i : Fin 6) := jet_epC hm (lc (openRow f j i) restU k) (seCtCoeff j i) a
        (by rw [den_slot]; exact hD i)
      have h3 (i : Fin 7) := Jet.const (seCtVertex (seTracePhotonOrder f) j r μ i)
      have h4 := (((((((((((h3 6).mul (h2 5)).mul (h3 5)).mul (h2 4)).mul (h3 4)).mul
        (h2 3)).mul (h3 3)).mul (h2 2)).mul (h3 2)).mul (h2 1)).mul (h3 1)).mul (h2 0) |>.mul (h3 0)
      have e : ((m : ℂ) ^ 6)⁻¹ • seCtLine (seTracePhotonOrder f) j 1 (fun i => S i a) r μ =
          line13 (fun i => TrivSqZeroExt.inl (seCtVertex (seTracePhotonOrder f) j r μ i))
            fun i => (m : ℂ)⁻¹ • S i a := by
        rw [seCtLine_three]
        simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring
      rw [e]
      exact h4
    have h5 := (Jet.sum Finset.univ fun r => (h1 r).smul (∏ c, sdTraceMetricSign (r c))).smul
      (∏ c, Φ c 0 ((m : ℂ) ^ 2 * dotV (k c) (k c)))
    have e : z • seCtContract (seTracePhotonOrder f) j 1 (fun i => S i a) μ =
        (∏ c, Φ c 0 ((m : ℂ) ^ 2 * dotV (k c) (k c))) • ∑ r : Fin 3 → Fin 4,
          (∏ c, sdTraceMetricSign (r c)) • (((m : ℂ) ^ 6)⁻¹ •
            seCtLine (seTracePhotonOrder f) j 1 (fun i => S i a) r μ) := by
      rw [hz, mul_smul, seCtContract, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
    rw [e]
    exact h5
  rw [linkProj_eq_of_jet hm key]
  refine (seCovPauliValue_smul z _ _).trans ?_
  have h6 := seCtTrace_three f j (k 0) (k 1) (k 2) (fun i => lc (openRow f j i) restU k)
    (fun i => lc_slot f j i k) (fun i => den_slot f j i k) hD
  rw [hz, mul_comm (∏ c, _) (((m : ℂ) ^ 6)⁻¹)]
  exact congrArg _ h6

/-! ### The families -/

/-- **The integrand of the family** `f` in units of the electron mass, with the photon functions
`φ c` of the square of the momentum: the labels of the trace identity, and for each photon the
square of its momentum times its function. -/
noncomputable def unitOpen (f : Fin 10) (φ : Fin 3 → ℂ → ℂ) (k : CLoops) : ℂ :=
  (∏ c, dotV (k c) (k c) * φ c (dotV (k c) (k c))) * (1 / 48 *
    LinComb.eval (seTraceEvalKiraLabel (seTraceDen f (k 0) (k 1) (k 2))) 4 (labelsThree f))

theorem den_photonC (f : Fin 10) (k : CLoops) (c : Fin 3) :
    seTraceDen f (k 0) (k 1) (k 2) (c.castLE (by decide)) = dotV (k c) (k c) := by
  have h : seTraceMomentum f (k 0) (k 1) (k 2) (c.castLE (by decide)) = k c := by
    unfold seTraceMomentum
    simp only [(coeffs_photon f c _).1]
    fin_cases c <;> simp
  simp only [seTraceDen, h, (coeffs_photon f c 0).2, Int.cast_zero, add_zero]

/-- **The projection of the integrands of a family**, summed over the five graphs. -/
theorem linkProj_family (hm : m ≠ 0) (Φ : Fin 3 → ℝ → ℂ → ℂ) (k : CLoops)
    (hD : ∀ i, seTraceDen f (k 0) (k 1) (k 2) i ≠ 0) :
    ∑ j, linkProj m (openKer f j m (fun c => .scalar (Φ c)) 0 ((m : ℂ) • k)) =
      ((m : ℂ) ^ 6)⁻¹ * unitOpen f (fun c s => Φ c 0 ((m : ℂ) ^ 2 * s)) k := by
  have h0 (c : Fin 3) : dotV (k c) (k c) ≠ 0 := by rw [← den_photonC f]; exact hD _
  have h1 (j : Fin 5) : seCovNumerator f j (k 0) (k 1) (k 2) /
      (∏ i, seTraceElectronDen f j (k 0) (k 1) (k 2) i) ^ 2 = (∏ c, dotV (k c) (k c)) *
        (seCovNumerator f j (k 0) (k 1) (k 2) / seCovDenominator f j (k 0) (k 1) (k 2)) := by
    have h2 : ∏ i, seTraceElectronDen f j (k 0) (k 1) (k 2) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => hD _
    unfold seCovDenominator
    dsimp only
    rw [show seTraceDen f (k 0) (k 1) (k 2) 0 = _ from den_photonC f k 0,
      show seTraceDen f (k 0) (k 1) (k 2) 1 = _ from den_photonC f k 1,
      show seTraceDen f (k 0) (k 1) (k 2) 2 = _ from den_photonC f k 2, Fin.prod_univ_three]
    have := h0 0; have := h0 1; have := h0 2
    field_simp
  simp only [linkProj_metric hm Φ k fun i => hD _, h1, ← Finset.mul_sum]
  rw [sum_seCov f _ _ _ hD, unitOpen, Finset.prod_mul_distrib]
  ring

/-! ### The value -/

theorem shiftPt_scale (m : ℝ) (β : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    shiftPt I (m • β) (m • ℓ) = (m : ℂ) • shiftPt I β ℓ := by
  funext s μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [shiftPt, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, ofReal_mul]
    ring
  · simp only [shiftPt, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ofReal_mul]

/-- A line without mass has no external momentum, and its row is a nonempty sum of loop momenta. -/
theorem mass_or_free : ∀ (f : Fin 10) (i : Fin 9), seTraceMassSq f i = 1 ∨
    seTraceMassSq f i = 0 ∧ extCo f i = 0 ∧ (∀ a, lineCo f i a = 0 ∨ lineCo f i a = 1) ∧
      ∃ a, lineCo f i a = 1 := by decide

/-- A nontrivial integer combination of the loop energies vanishes only on a null set. -/
theorem ae_energy_sum_ne_zero {r : Fin 3 → ℤ} (hr : r ≠ 0) :
    ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∑ a, (r a : ℝ) * ℓ a 0 ≠ 0 := by
  let φ : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ a, (r a : ℝ) •
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 4 → ℝ) a))
  have hφ (ℓ : Fin 3 → Fin 4 → ℝ) : φ ℓ = ∑ a, (r a : ℝ) * ℓ a 0 := by
    simp [φ, LinearMap.sum_apply]
  have h : LinearMap.ker φ ≠ ⊤ := fun h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hr
    have h1 : φ (Pi.single a (Pi.single 0 1)) = 0 := by
      rw [LinearMap.ker_eq_top.1 h]; rfl
    rw [hφ, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at h1
    exact ha (by simpa using h1)
  refine measure_mono_null (fun ℓ hℓ => ?_) (Measure.addHaar_submodule volume _ h)
  have : ∑ a, (r a : ℝ) * ℓ a 0 = 0 := not_not.1 hℓ
  exact LinearMap.mem_ker.2 ((hφ ℓ).trans this)

/-- The imaginary part of a massless denominator on the shifted contour. -/
theorem free_den_im (f : Fin 10) (β : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9)
    (h0 : extCo f i = 0) (hM : seTraceMassSq f i = 0) :
    (seTraceDen f (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) (shiftPt I β ℓ 2) i).im =
      -(2 * ((∑ a, (lineCo f i a : ℝ) * ℓ a 0) * ∑ a, (lineCo f i a : ℝ) * β a)) := by
  have h : seTraceMomentum f (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) (shiftPt I β ℓ 2) i =
      lc (lineCo f i) 0 (turnPt β ℓ) := by
    unfold extCo at h0
    rw [turnPt_eq]
    funext μ
    simp only [seTraceMomentum, Fin.sum_univ_four, h0, lc, Fin.sum_univ_three, lineCo]
    simp [cv]
  have h1 : seTraceDen f (shiftPt I β ℓ 0) (shiftPt I β ℓ 1) (shiftPt I β ℓ 2) i =
      dotC (lc (lineCo f i) 0 (turnPt β ℓ)) (lc (lineCo f i) 0 (turnPt β ℓ)) := by
    simp only [seTraceDen, h, hM, Int.cast_zero, add_zero]
    rfl
  rw [h1, turnPt, lc_tl, dotC_mk]
  simp only [height, linF_real, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_self, zero_add,
    add_im, ofReal_im, add_zero, neg_im, pow_two, mul_im, add_re, mul_re, I_re, I_im, ofReal_re,
    one_mul, mul_zero]
  ring

/-- On the shifted contour no denominator vanishes, except on a set of measure zero. -/
theorem ae_den_ne_zero (f : Fin 10) {lam : ℝ} (hl : 0 < lam) {β : Fin 3 → ℝ}
    (hβ : ShiftThree lam β) : ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∀ i, seTraceDen f (shiftPt I β ℓ 0)
      (shiftPt I β ℓ 1) (shiftPt I β ℓ 2) i ≠ 0 := by
  obtain ⟨C, -, hC⟩ := exists_contour_bound f hl (lt_add_one lam) hβ
  refine ae_all_iff.2 fun i => ?_
  rcases mass_or_free f i with h | ⟨hM, h0, h1, a, ha⟩
  · refine .of_forall fun ℓ h0 => ?_
    have := ((hC ℓ).1 i h).1
    rw [h0] at this
    exact lt_irrefl _ this
  · filter_upwards [ae_energy_sum_ne_zero (r := lineCo f i) fun h => by simp [h] at ha] with ℓ hℓ h2
    have h3 := free_den_im f β ℓ i h0 hM
    have h4 : 0 < ∑ a, (lineCo f i a : ℝ) * β a := by
      refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, by simp [ha, (hβ.1 a).1]⟩
      rcases h1 b with h | h <;> simp [h, (hβ.1 b).1.le]
    rw [h2, zero_im] at h3
    exact mul_ne_zero hℓ h4.ne' (by linarith)

/-- **The value of a family.** The Pauli projections of the limits of its five graphs add up to the
integral of `unitOpen` over the shifted contour, which converges absolutely. -/
theorem value_open (hm : 0 < m) (hG : 0 < G) {Φ : Fin 3 → ℝ → ℂ → ℂ}
    (hΦ : ∀ c, Fast 2 (G ^ 2) (Φ c)) {β : Fin 3 → ℝ} (hβ : ShiftThree (G / m) β)
    {V : Fin 5 → VertexFun} (hV : ∀ j, ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m),
      EntryLim (openAmp f j m fun c => .scalar (Φ c)) x.1 x.2 (V j x.1 x.2)) :
    Integrable (fun ℓ => unitOpen f (fun c s => Φ c 0 ((m : ℂ) ^ 2 * s)) (shiftPt I β ℓ)) ∧
      ∑ j, linkProj m (V j) = (m : ℂ) ^ 6 * (I ^ 3 * ∫ ℓ,
        unitOpen f (fun c s => Φ c 0 ((m : ℂ) ^ 2 * s)) (shiftPt I β ℓ)) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have h (j : Fin 5) := linkProj_open hm (fun c => PhotonFun.decays_scalar (hΦ c)) hβ (hV j)
  set g : (Fin 3 → Fin 4 → ℝ) → ℂ := fun ℓ =>
    ∑ j, linkProj m (openKer f j m (fun c => .scalar (Φ c)) 0 (shiftPt I (m • β) ℓ)) with hg
  have hi : Integrable g := integrable_finsetSum _ fun j _ => (h j).1
  have he : (fun ℓ => g (m • ℓ)) =ᵐ[volume] fun ℓ => ((m : ℂ) ^ 6)⁻¹ *
      unitOpen f (fun c s => Φ c 0 ((m : ℂ) ^ 2 * s)) (shiftPt I β ℓ) := by
    filter_upwards [ae_den_ne_zero f (div_pos hG hm) hβ] with ℓ hℓ
    simp only [hg, shiftPt_scale]
    exact linkProj_family hm.ne' Φ _ hℓ
  have hs : ∫ ℓ, g (m • ℓ) = ((m : ℂ) ^ 12)⁻¹ * ∫ ℓ, g ℓ := by
    rw [Measure.integral_comp_smul]
    have : Module.finrank ℝ (Fin 3 → Fin 4 → ℝ) = 12 := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [this, abs_of_pos (by positivity), Complex.real_smul]
    push_cast
    rfl
  constructor
  · have h1 := ((integrable_comp_smul_iff volume g hm.ne').2 hi).congr he
    refine (h1.const_mul ((m : ℂ) ^ 6)).congr (.of_forall fun ℓ => ?_)
    simp only
    rw [mul_inv_cancel_left₀ (pow_ne_zero 6 hm')]
  · rw [Finset.sum_congr rfl fun j _ => (h j).2, ← Finset.mul_sum]
    rw [← integral_finsetSum _ fun j _ => (h j).1]
    change I ^ 3 * ∫ ℓ, g ℓ = _
    have h2 : ∫ ℓ, g ℓ = (m : ℂ) ^ 12 * ∫ ℓ, g (m • ℓ) := by
      rw [hs, mul_inv_cancel_left₀ (pow_ne_zero 12 hm')]
    rw [h2, integral_congr_ae he, integral_const_mul]
    field_simp

/-- The integrand of a family is integrable over the shifted contour. -/
theorem integrable_unitOpen (f : Fin 10) (hm : 0 < m) (hG : 0 < G) {Φ : Fin 3 → ℝ → ℂ → ℂ}
    (hΦ : ∀ c, Fast 2 (G ^ 2) (Φ c)) {β : Fin 3 → ℝ} (hβ : ShiftThree (G / m) β) :
    Integrable fun ℓ => unitOpen f (fun c s => Φ c 0 ((m : ℂ) ^ 2 * s)) (shiftPt I β ℓ) := by
  choose V _ hV using fun j : Fin 5 => (smooth_open (f := f) (j := j) hm hG
    fun c => PhotonFun.decays_scalar (hΦ c)).exists_linkDiff
  exact (value_open hm hG hΦ hβ hV).1

/-- **A pole of order two for each photon**: the integrand of a family with the photon functions
`((z + c) ^ 2)⁻¹` is integrable over the shifted contour. -/
theorem integrable_double (f : Fin 10) {lam c : ℝ} (hl : 0 < lam) (hc : lam ^ 2 < c)
    {β : Fin 3 → ℝ} (hβ : ShiftThree lam β) :
    Integrable fun ℓ => unitOpen f (fun _ z => ((z + (c : ℂ)) ^ 2)⁻¹) (shiftPt I β ℓ) := by
  have hc0 : 0 ≤ c := (sq_nonneg lam).trans hc.le
  have h1 : lam ^ 2 < Real.sqrt c ^ 2 := by rwa [Real.sq_sqrt hc0]
  have h2 := integrable_unitOpen f (m := 1) one_pos hl (fun _ => fast_double h1)
    (by simpa using hβ)
  have e : ((Real.sqrt c : ℝ) : ℂ) ^ 2 = (c : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt hc0]
  simpa only [ofReal_one, one_pow, one_mul, ofReal_zero, zero_mul, sub_zero, e] using h2

/-! ### The graph with the regulated photon -/

/-- The constant of a three-loop graph of the open line: seven vertices and nine lines. -/
noncomputable def openK (Q : Params) : ℂ :=
  (((2 * Real.pi) ^ (4 * 3) : ℝ) : ℂ)⁻¹ * (1 / I) ^ 9 * (I * Q.e) ^ 7

open QED.ChainProof.SetECtLine (rowMom) in
/-- **The integrand of the graph** `seDiag f j` is `openKer` with the regulated photon. -/
theorem linkIntegrand_open (Q : Params) (ℓ : Fin 3 → Fin 4 → ℝ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) : linkIntegrand Q (seDiag f j) (rowThree f j) (extThree f j) ℓ p' p μ =
      openK Q • openKer f j Q.m (fun _ => .scalar (photC Q)) Q.ε (fun s => cv (ℓ s)) p' p μ := by
  have hlab : ∀ (r : Fin 3 → Fin 4) (i : Fin 7),
      gamma ((openThree f j).lab μ r i) = seCtVertex (seTracePhotonOrder f) j r μ i := by
    intro r i
    have hx : i = (openThree f j).x0.1 ↔ i.val = j.val + 1 := by
      change i = seExt j ↔ _
      simp [seExt, Fin.ext_iff]
    unfold OpenData.lab seCtVertex
    by_cases h : i.val = j.val + 1
    · rw [ite_eq_left (hx.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hx.1 h), ite_eq_right h]; rfl
  have hel (i : Fin 6) : QED.OneLoop.electronPropagator Q.m Q.ε
      (rowMom (rowThree f j) (extThree f j) p p' ℓ (.inl ((openThree f j).line i))) =
        epC Q.m Q.ε (lc (openRow f j i) (openExt j i p' p) fun s => cv (ℓ s)) := by
    have h : lc (openRow f j i) (openExt j i p' p) (fun s => cv (ℓ s)) =
        cv (rowMom (rowThree f j) (extThree f j) p p' ℓ (.inl ((openThree f j).line i))) := by
      funext ν
      simp only [lc, cv, rowMom, ext_openThree, openRow, openExt, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases h : j.val < i.val
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    rw [h, epC_cv]
  have hph (c : Fin 3) : QED.TwoLoop.Insertion.photonScalar Q.mγ Q.Λ Q.ε
      (rowMom (rowThree f j) (extThree f j) p p' ℓ (.inr ((openThree f j).phot c))) =
        photC Q Q.ε (dotC (cv (ℓ c)) (cv (ℓ c))) := by
    rw [rowMom_phot, dotC_cv, photC, QED.TwoLoop.Insertion.photonScalar]
    push_cast
    rfl
  have hline (V : Fin 7 → SeSpinMatrix) (N : Fin 6 → SeSpinMatrix) :
      QED.ChainProof.SetECtLine.lineProd 6 (fun i => (I * (Q.e : ℂ)) • V i)
        (fun i => (1 / I) • N i) = ((I * (Q.e : ℂ)) ^ 7 * (1 / I) ^ 6) • line13 V N := by
    change line13 (fun i => (I * (Q.e : ℂ)) • V i) (fun i => (1 / I) • N i) = _
    rw [line13_smul]
    simp only [line13, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    ring
  ext s t
  rw [openKer_scalar]
  change _ * QED.WickModel.regulatedAmplitude₂ _ _ _ _ _ _ _ _ = _
  rw [(openThree f j).regulatedAmplitude_eq]
  change _ * ((∏ c : Fin 3, (1 / I) * QED.TwoLoop.Insertion.photonScalar Q.mγ Q.Λ Q.ε
      (rowMom (rowThree f j) (extThree f j) p p' ℓ (.inr ((openThree f j).phot c)))) *
    ∑ r : Fin 3 → Fin 4, _ * QED.ChainProof.SetECtLine.lineProd 6 (fun i : Fin 7 =>
      (I * (Q.e : ℂ)) • gamma ((openThree f j).lab μ r i)) (fun i : Fin 6 => (1 / I) •
        QED.OneLoop.electronPropagator Q.m Q.ε (rowMom (rowThree f j) (extThree f j) p p' ℓ
          (.inl ((openThree f j).line i)))) s t) = _
  simp only [hel, hph, hlab, hline, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, openK,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

end QED.FourLoop.SetThree

end
