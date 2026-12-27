/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.FourLoop.SetThree.PhotonExchange
public import QED.ChainProof.SetECrossDom
import QED.ChainProof.SetEThreeShift
import QED.ChainProof.SetEThreeFubBound
import QED.ChainProof.SetECtProjTwoPv
import QED.ChainProof.SetECtFacCase

/-!
# The value of a family of three-loop graphs with three photon weights

A family has the projected trace of its graphs as numerator. `famIntegrand f φ` is this trace over
the electron denominators, times `k² φ_c(k²)` for each photon `c`, at three complex loop momenta.
For photon functions `φ_c = photonOf (w c)`, given by weights `w c` of the Schwinger parameter, the
integral over the contour with the energies `β` is computed here from the table of the family.

* `DoublePole f κ β`: the integral converges with `1 / (k² + κ)²` for each photon. It is a
  hypothesis of all results on values in this file. It is proved as `doublePole_three` in
  ValueAll.lean for contours with `ShiftThree (√κ) β`.
* `famIntegrand_value`: the value is `π⁶ / 48` times the integral of the weights against the
  Gaussian density `densThree`.
* `famIntegrand_value_photon`: the same in the three photon parameters, when the density is `z B`
  with a function `B` of `3 + q` parameters.
* `FamilyValue f σ`: the value of the family `f` in terms of its density `bareRho 4 f`, where `σ`
  assigns the photons of the family to the parameters of the density. `familyValue_of_table` proves
  it for `σ = 1` from the table of the family.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.Algebra.IBPCert QED.Algebra.DiracTrace
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.DimReg.DilVal (orth)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom (eInt bareRho)

namespace QED.FourLoop.SetThree

/-- The projected trace of the graphs of the family `f` over the electron denominators, with the
factor `k² φ_c(k²)` for each photon `c`, at the complex loop momenta `k`. -/
noncomputable def famIntegrand (f : Fin 10) (φ : Fin 3 → ℂ → ℂ) (k : Fin 3 → Fin 4 → ℂ) : ℂ :=
  (∏ c, dotV (k c) (k c) * φ c (dotV (k c) (k c))) * (1 / 48 *
    LinComb.eval (seTraceEvalKiraLabel (seTraceDen f (k 0) (k 1) (k 2))) 4 (labelsThree f))

/-- The integrand of the family `f` with the double pole `1 / (k² + κ)²` for each photon is
integrable over the contour with the energies `β`. -/
def DoublePole (f : Fin 10) (κ : ℝ) (β : Fin 3 → ℝ) : Prop :=
  Integrable fun ℓ => famIntegrand f (fun _ z => ((z + κ) ^ 2)⁻¹) (shiftPt I β ℓ)

/-- The weights of the three photons as weights of the first three of `n` parameters. -/
def extW {n : ℕ} (w : Fin 3 → ℝ → ℝ) (i : Fin n) : ℝ → ℝ :=
  if h : i.val < 3 then w ⟨i.val, h⟩ else 0

/-! ### The denominators on the contour -/

theorem denW_photon (f : Fin 10) (k : Fin 3 → Fin 4 → ℂ) (c : Fin 3) :
    denW f k (c.castLE (by decide)) = dotV (k c) (k c) := by
  have hm : seTraceMassSq f (c.castLE (by decide)) ≠ 1 := by
    rw [(coeffs_photon f c 0).2]; decide
  obtain ⟨he, h0, -⟩ := massless_rows f _ hm
  rw [denW_eq, he, h0]
  simp [lineCo_photon]

/-- At almost every point of the contour the denominators without mass do not vanish. -/
theorem ae_massless_ne (f : Fin 10) {β : Fin 3 → ℝ} (hβ : ∀ s, 0 < β s) :
    ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∀ i, seTraceMassSq f i ≠ 1 → denW f (shiftPt I β ℓ) i ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hm : seTraceMassSq f i = 1
  · exact .of_forall fun _ h => absurd hm h
  obtain ⟨he, h0, hr, s, hs⟩ := massless_rows f i hm
  have hae : ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∑ t, (lineCo f i t : ℝ) * ℓ t 0 ≠ 0 := by
    let g : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      ∑ t, (lineCo f i t : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 4 → ℝ) t)
    have hg : LinearMap.ker g ≠ ⊤ := fun h => by
      have h1 : g (Pi.single s fun _ => 1) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      simp [g, Pi.single_apply, hs, ite_apply] at h1
    exact measure_mono_null (fun ℓ hℓ => by simpa [g] using hℓ)
      (Measure.addHaar_submodule volume _ hg)
  have hb : 0 < ∑ t, (lineCo f i t : ℝ) * β t :=
    Finset.sum_pos' (fun t _ => by rcases hr t with e | e <;> simp [e, (hβ t).le])
      ⟨s, Finset.mem_univ s, by simp [hs, hβ s]⟩
  filter_upwards [hae] with ℓ hℓ _ h
  have h1 : (denW f (shiftPt I β ℓ) i).im =
      -(2 * ((∑ t, (lineCo f i t : ℝ) * β t) * ∑ t, (lineCo f i t : ℝ) * ℓ t 0)) := by
    rw [denW_eq, he, h0, ProjLines.dotV_self]
    simp [shiftPt, Fin.sum_univ_three, pow_two]
    ring
  rw [h, zero_im] at h1
  exact mul_ne_zero hb.ne' hℓ (by linarith)

theorem continuous_denW (f : Fin 10) (β : Fin 3 → ℝ) (i : Fin 9) :
    Continuous fun ℓ => denW f (shiftPt I β ℓ) i :=
  continuous_iff_continuousAt.2 fun _ => (analyticAt_denW f i _).continuousAt.comp
    (continuous_shiftPt I β).continuousAt

/-- The bounds for the denominators, with the square `κ` of the photon mass. -/
theorem exists_famBound (f : Fin 10) {κ : ℝ} (hκ : 0 < κ) {β : Fin 3 → ℝ}
    (hβ : ShiftThree (√κ) β) : ∃ C : ℝ, ∀ ℓ : Fin 3 → Fin 4 → ℝ,
      (∀ i, seTraceMassSq f i = 1 → 0 < (denW f (shiftPt I β ℓ) i).re ∧
        ‖denW f (shiftPt I β ℓ) i‖ ≤ C * (denW f (shiftPt I β ℓ) i).re) ∧
      ∀ i : Fin 9, i.val < 3 → 0 < (denW f (shiftPt I β ℓ) i + κ).re ∧
        ‖denW f (shiftPt I β ℓ) i + κ‖ ≤ C * (denW f (shiftPt I β ℓ) i + κ).re := by
  obtain ⟨C, -, h⟩ := exists_contour_bound f (Real.sqrt_pos.2 hκ) (lt_add_one √κ) hβ
  have e : ((√κ : ℝ) : ℂ) ^ 2 = κ := by rw [← ofReal_pow, Real.sq_sqrt hκ.le]
  exact ⟨C, fun ℓ => ⟨(h ℓ).1, fun i hi => by
    have := (h ℓ).2 ⟨i.val, hi⟩ _ (.inl rfl)
    rwa [e] at this⟩⟩

/-- At almost every point of the contour no denominator vanishes. -/
theorem ae_denW_ne (f : Fin 10) {κ : ℝ} (hκ : 0 < κ) {β : Fin 3 → ℝ}
    (hβ : ShiftThree (√κ) β) :
    ∀ᵐ ℓ : Fin 3 → Fin 4 → ℝ, ∀ i, denW f (shiftPt I β ℓ) i ≠ 0 := by
  obtain ⟨C, h⟩ := exists_famBound f hκ hβ
  filter_upwards [ae_massless_ne f fun s => (hβ.1 s).1] with ℓ h0 i
  by_cases hm : seTraceMassSq f i = 1
  · exact fun h1 => by simpa [h1] using ((h ℓ).1 i hm).1
  · exact h0 i hm

/-! ### The value of a family -/

section Family

variable {n : ℕ} {f : Fin 10} {ν : Fin n → ℕ} (T : FamTable f ν)
  (hl : (labelsThree f).all (labelOkT ν) = true)
include T hl

/-- The integrand of a family over its `n` lines. -/
theorem famIntegrand_eq (φ : Fin 3 → ℂ → ℂ) {k : Fin 3 → Fin 4 → ℂ}
    (hD : ∀ i, denW f k i ≠ 0) : famIntegrand f φ k = 1 / 48 *
      (MvPolynomial.eval (denW f k) (numThree f (fun t => (sgT t : ℂ)) (kkT ν)) *
        ((∏ c, φ c (denW f k (c.castLE (by decide)))) *
          ∏ i ∈ (phT n)ᶜ, (denW f k (i.castLE T.le_nine) ^ ν i)⁻¹)) := by
  have he : ∏ i ∈ (phT n)ᶜ, (denW f k (i.castLE T.le_nine) ^ ν i)⁻¹ =
      ∏ i with seTraceMassSq f i = 1, (denW f k i ^ nuT ν i)⁻¹ := by
    rw [← T.prod_electrons fun i => (denW f k i ^ nuT ν i)⁻¹]
    simp [nuT]
  rw [he, ← eval_labelsT f hl hD, T.prod_pow, famIntegrand]
  simp only [← denW_photon f k, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  change _ * (_ * LinComb.eval (seTraceEvalKiraLabel (denW f k)) 4 _) = _
  have h0 : ∏ i with seTraceMassSq f i = 1, denW f k i ^ nuT ν i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hD i)
  field_simp

variable {κ : ℝ} {w : Fin 3 → ℝ → ℝ} {β : Fin 3 → ℝ}

omit hl in
theorem prod_photonOf (w : Fin 3 → ℝ → ℝ) (D : Fin 9 → ℂ) :
    ∏ i ∈ phT n, photonOf (extW w i) (D (i.castLE T.le_nine)) =
      ∏ c : Fin 3, photonOf (w c) (D (c.castLE (by decide))) := by
  have h := T.prod_photons fun i => if h : i.val < 3 then photonOf (w ⟨i.val, h⟩) (D i) else 1
  simp only [Fin.val_castLE, Fin.is_lt, dite_true] at h
  refine Eq.trans (Finset.prod_congr rfl fun i hi => ?_) h
  simp only [extW, (Finset.mem_filter.1 hi).2, dite_true]

/-- **The value of a family with three photon weights**, with the integrability of both sides. The
hypothesis `hP` is the convergence with a double pole for each photon, proved as `doublePole_three`
in ValueAll.lean. -/
theorem famIntegrand_value (hw : ∀ c, PhotonWeight κ (w c)) (hβ : ShiftThree (√κ) β)
    (hP : DoublePole f κ β) :
    Integrable (fun ℓ => famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ)) ∧
    IntegrableOn (fun α => (photonRegulator (phT n) (extW w) α : ℂ) * densThree f extT (wT ν)
      (fun t => (sgT t : ℂ)) (kkT ν) (gGauss (lineCo f) (extCo f) 4) α) (posT n) ∧
    ∫ ℓ, famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ) = (Real.pi : ℂ) ^ 6 / 48 *
      ∫ α in posT n, (photonRegulator (phT n) (extW w) α : ℂ) * densThree f extT (wT ν)
        (fun t => (sgT t : ℂ)) (kkT ν) (gGauss (lineCo f) (extCo f) 4) α := by
  have hκ := (hw 0).pos
  set P := numThree f (fun t => (sgT t : ℂ)) (kkT ν) with hPdef
  obtain ⟨C, hb⟩ := exists_famBound f hκ hβ
  have hae := ae_denW_ne f hκ hβ
  have hph : ∀ i ∈ phT n, ν i = 1 := fun i hi => T.phot i (Finset.mem_filter.1 hi).2
  have hw' : ∀ i ∈ phT n, PhotonWeight κ (extW w i) := fun i hi => by
    simp only [extW, (Finset.mem_filter.1 hi).2, dite_true]; exact hw _
  have hN : Measurable fun ℓ => MvPolynomial.eval (denW f (shiftPt I β ℓ)) P :=
    ((MvPolynomial.continuous_eval P).comp (continuous_pi (continuous_denW f β))).measurable
  have hDm : ∀ i : Fin n, Measurable fun ℓ => denW f (shiftPt I β ℓ) (i.castLE T.le_nine) :=
    fun i => (continuous_denW f β _).measurable
  have h1 : ∀ ℓ, ∀ i ∉ phT n, 0 < (denW f (shiftPt I β ℓ) (i.castLE T.le_nine)).re ∧
      ‖denW f (shiftPt I β ℓ) (i.castLE T.le_nine)‖ ≤
        C * (denW f (shiftPt I β ℓ) (i.castLE T.le_nine)).re := fun ℓ i hi =>
    (hb ℓ).1 _ ((T.mass _).2
      ⟨not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), i.2⟩)
  have h2 : ∀ ℓ, ∀ i ∈ phT n, 0 < (denW f (shiftPt I β ℓ) (i.castLE T.le_nine) + κ).re ∧
      ‖denW f (shiftPt I β ℓ) (i.castLE T.le_nine) + κ‖ ≤
        C * (denW f (shiftPt I β ℓ) (i.castLE T.le_nine) + κ).re := fun ℓ i hi =>
    (hb ℓ).2 _ (Finset.mem_filter.1 hi).2
  have hint : Integrable fun ℓ => MvPolynomial.eval (denW f (shiftPt I β ℓ)) P *
      ((∏ i ∈ phT n, ((denW f (shiftPt I β ℓ) (i.castLE T.le_nine) + κ) ^ 2)⁻¹) *
        ∏ i ∈ (phT n)ᶜ, (denW f (shiftPt I β ℓ) (i.castLE T.le_nine) ^ ν i)⁻¹) := by
    refine (hP.const_mul 48).congr ?_
    filter_upwards [hae] with ℓ hℓ
    rw [famIntegrand_eq T hl _ hℓ,
      T.prod_photons fun i => ((denW f (shiftPt I β ℓ) i + κ) ^ 2)⁻¹]
    ring
  have e : (fun ℓ => famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ)) =ᵐ[volume]
      fun ℓ => 1 / 48 * (MvPolynomial.eval (denW f (shiftPt I β ℓ)) P *
        ((∏ i ∈ phT n, photonOf (extW w i) (denW f (shiftPt I β ℓ) (i.castLE T.le_nine))) *
          ∏ i ∈ (phT n)ᶜ, (denW f (shiftPt I β ℓ) (i.castLE T.le_nine) ^ ν i)⁻¹)) := by
    filter_upwards [hae] with ℓ hℓ
    rw [famIntegrand_eq T hl _ hℓ, prod_photonOf T w (denW f (shiftPt I β ℓ))]
  have hL := integrable_schwinger_left (phT n) ν T.pos hph hw' hN hDm h1 h2 hint
  have hR := integrable_schwinger_right (phT n) ν T.pos hph hw' hN hDm h1 h2 hint
  have hS := integral_schwinger_weight (phT n) ν T.pos hph hw' hN hDm h1 h2 hint
  have h0 : (∏ i, ((ν i - 1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hπ : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hd : ∀ α ∈ posT n, (photonRegulator (phT n) (extW w) α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * ∫ ℓ, MvPolynomial.eval (denW f (shiftPt I β ℓ)) P *
        exp (-∑ i, (α i : ℂ) * denW f (shiftPt I β ℓ) (i.castLE T.le_nine))) =
      (∏ i, ((ν i - 1).factorial : ℂ)) * (Real.pi : ℂ) ^ 6 *
        ((photonRegulator (phT n) (extW w) α : ℂ) * densThree f extT (wT ν)
          (fun t => (sgT t : ℂ)) (kkT ν) (gGauss (lineCo f) (extCo f) 4) α) := fun α hα => by
    have hx := densThree_gaussMom f (wT ν) (fun t => (sgT t : ℂ)) (kkT ν) (T.extT_mem hα)
    simp only [T.sum_lines, integral_shift_gauss f (T.extT_mem hα), hPdef,
      integral_numThree f _ _ (T.extT_mem hα)]
    rw [mul_assoc _ ((Real.pi : ℂ) ^ 6), mul_left_comm ((Real.pi : ℂ) ^ 6), ← hx, densThree, wT,
      facT]
    field_simp
  refine ⟨(hL.const_mul (1 / 48)).congr (.symm e), ?_, ?_⟩
  · have h3 := (integrableOn_congr_fun hd (measurableSet_posT n)).1 hR
    refine (h3.const_mul ((∏ i, ((ν i - 1).factorial : ℂ)) * (Real.pi : ℂ) ^ 6)⁻¹).congr
      (.of_forall fun α => ?_)
    exact inv_mul_cancel_left₀ (mul_ne_zero h0 hπ) _
  · rw [integral_congr_ae e, integral_const_mul]
    change _ = ∫ α in posT n, _ at hS
    rw [setIntegral_congr_fun (measurableSet_posT n) hd, integral_const_mul, mul_assoc] at hS
    rw [mul_left_cancel₀ h0 hS]
    ring

end Family

/-! ### The photon parameters -/

theorem photonRegulator_ext {q : ℕ} (w : Fin 3 → ℝ → ℝ) (a : Fin 3 → ℝ) (y : Fin q → ℝ) :
    photonRegulator (phT (3 + q)) (extW w) (Fin.append a y) =
      photonRegulator Finset.univ w a := by
  simp [photonRegulator, extW, phT, Finset.prod_filter, Fin.prod_univ_add]

/-- **The value of a family in the three photon parameters**, when its density is `z B`. -/
theorem famIntegrand_value_photon {q : ℕ} {f : Fin 10} {ν : Fin (3 + q) → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) {B : (Fin (3 + q) → ℝ) → ℂ} {z : ℂ}
    (hB : ∀ α ∈ posT (3 + q), densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
      (gGauss (lineCo f) (extCo f) 4) α = z * B α)
    {κ : ℝ} {w : Fin 3 → ℝ → ℝ} {β : Fin 3 → ℝ} (hw : ∀ c, PhotonWeight κ (w c))
    (hβ : ShiftThree (√κ) β) (hP : DoublePole f κ β) :
    Integrable (fun ℓ => famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ)) ∧
    IntegrableOn (fun a => (photonRegulator Finset.univ w a : ℂ) * (z * eInt B a))
      (orth (Fin 3)) ∧
    ∫ ℓ, famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ) = (Real.pi : ℂ) ^ 6 / 48 *
      ∫ a in orth (Fin 3), (photonRegulator Finset.univ w a : ℂ) * (z * eInt B a) := by
  obtain ⟨h1, h2, h3⟩ := famIntegrand_value T hl hw hβ hP
  have hd : ∀ α ∈ posT (3 + q), (photonRegulator (phT (3 + q)) (extW w) α : ℂ) *
      densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν) (gGauss (lineCo f) (extCo f) 4) α =
        (photonRegulator (phT (3 + q)) (extW w) α : ℂ) * (z * B α) := fun α hα => by rw [hB α hα]
  rw [setIntegral_congr_fun (measurableSet_posT _) hd] at h3
  obtain ⟨h4, h5⟩ := integrableOn_append ((integrableOn_congr_fun hd (measurableSet_posT _)).1 h2)
  simp only [photonRegulator_ext, integral_const_mul] at h4 h5
  exact ⟨h1, h4, h3.trans (congrArg _ h5)⟩

/-- **The value of the family `f` with the photon weights `w`.** If the integral converges with a
double pole for each photon, then the integral over the contour is `π⁶ / 48` times the integral of
the weights against the density `bareRho 4 f`, and both integrals converge absolutely. The photon
`σ c` of the family belongs to the parameter `c` of the density. -/
def FamilyValue (f : Fin 10) (σ : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (κ : ℝ) (w : Fin 3 → ℝ → ℝ) (β : Fin 3 → ℝ), (∀ c, PhotonWeight κ (w c)) →
    ShiftThree (√κ) β → DoublePole f κ β →
    Integrable (fun ℓ => famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ)) ∧
    IntegrableOn (fun a => (photonRegulator Finset.univ (w ∘ σ) a : ℂ) * bareRho 4 f a)
      (orth (Fin 3)) ∧
    ∫ ℓ, famIntegrand f (fun c => photonOf (w c)) (shiftPt I β ℓ) = (Real.pi : ℂ) ^ 6 / 48 *
      ∫ a in orth (Fin 3), (photonRegulator Finset.univ (w ∘ σ) a : ℂ) * bareRho 4 f a

theorem familyValue_of_table {q : ℕ} {f : Fin 10} {ν : Fin (3 + q) → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) {B : (Fin (3 + q) → ℝ) → ℂ} {z : ℂ}
    (hB : ∀ α ∈ posT (3 + q), densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
      (gGauss (lineCo f) (extCo f) 4) α = z * B α)
    (hρ : bareRho 4 f = fun a => z * eInt B a) : FamilyValue f 1 := by
  intro κ w β hw hβ hP
  rw [hρ]
  exact famIntegrand_value_photon T hl hB hw hβ hP

end QED.FourLoop.SetThree

end
