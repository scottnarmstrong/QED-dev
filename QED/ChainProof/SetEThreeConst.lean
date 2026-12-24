/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLink
public import QED.ChainProof.SetEThreeGauss
public import QED.ChainProof.SetECtTotalLink
public import QED.ChainProof.SetECtProjSum
import QED.ChainProof.SetECtTotalSum
public import QED.ThreeLoopE.SetEInterior
public import QED.ThreeLoopE.SetETraceF3a
public import QED.ThreeLoopE.SetETraceF3b
public import QED.ThreeLoopE.SetETraceF3c
public import QED.ThreeLoopE.SetETraceF3d
public import QED.ThreeLoopE.SetETraceF3e
public import QED.ThreeLoopE.SetETraceF3f
public import QED.ThreeLoopE.SetETraceF3g
public import QED.ThreeLoopE.SetETraceF3h
public import QED.ThreeLoopE.SetETraceF3i
public import QED.ThreeLoopE.SetETraceF3j

/-!
# The factor 1/3072 of set (e)

`familyDiagLink_of_open` states what is proved about `setEConst 4 = 1/3072`, and what is assumed.

**Proved**, for each of the ten families: the projected integrand of the five diagrams with sign and
all factors `i`, `-e⁷ / ((2 π)¹² m¹²) · 1/48` times photon factors and labels at unit mass
(`sum_link_seDiag`); the Gaussian integrations with insertions, `π⁶` (`gInsPow_gaussMom`); and the
product of these factors with `i³` (contour), `1/i` (`diagVertex`) and `e⁻¹` (projection), which is
`setEConst 4 · e⁶ / (64 π⁶)` (`three_arith`).

**Assumed in this file** (`SetEThreeOpen`), and proved in later files: `contour` for all ten families
(`contourForm`), `schwinger` for all but f3e and f3f, whose links come from the mirror symmetry
(`familyDiagLink_aSetE`). The field `contour` is the
limits `ε → 0` of the diagrams, their covariance, and their Pauli projection as a contour integral;
`schwinger`, the contour integral at unit mass as `i³` times the parametric integral of the Gaussian
momentum integral `gaussMom` with insertions. These assumptions display no power of `π`, `e` or `2`,
but the weight `w` and the signs `sg` are free: an instance must give them without a hidden
constant.
-/

@[expose] public section

open Complex Filter Topology Matrix MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetEEnum QED.ChainProof.SetECtProj
open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

/-- The certificate targets of the ten families. -/
noncomputable def targetThree (f : Fin 10) : LinComb :=
  ![f3aTarget, f3bTarget, f3cTarget, f3dTarget, f3eTarget, f3fTarget, f3gTarget, f3hTarget,
    f3iTarget, f3jTarget] f

/-- The scaleless labels of the ten families. -/
noncomputable def scalelessThree (f : Fin 10) : LinComb :=
  ![f3aScalelessRemainder, f3bScalelessRemainder, f3cScalelessRemainder, f3dScalelessRemainder,
    f3eScalelessRemainder, f3fScalelessRemainder, f3gScalelessRemainder, f3hScalelessRemainder,
    f3iScalelessRemainder, f3jScalelessRemainder] f

/-- All labels of the family `f`. -/
noncomputable def labelsThree (f : Fin 10) : LinComb := rApp (targetThree f) (scalelessThree f)

/-- **The trace identities of the ten families**, with the factor `1/48` of the projector. -/
theorem sum_seCov (f : Fin 10) (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen f k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator f j k₁ k₂ k₃ / seCovDenominator f j k₁ k₂ k₃ =
      1 / 48 * LinComb.eval (seTraceEvalKiraLabel (seTraceDen f k₁ k₂ k₃)) 4 (labelsThree f) := by
  rw [labelsThree, Check.eval_rApp]
  fin_cases f
  exacts [f3a_trace_identity _ _ _ hD, f3b_trace_identity _ _ _ hD, f3c_trace_identity _ _ _ hD,
    f3d_trace_identity _ _ _ hD, f3e_trace_identity _ _ _ hD, f3f_trace_identity _ _ _ hD,
    f3g_trace_identity _ _ _ hD, f3h_trace_identity _ _ _ hD, f3i_trace_identity _ _ _ hD,
    f3j_trace_identity _ _ _ hD]

/-! ### The integrand at unit mass -/

/-- The photon factor at unit electron mass. -/
theorem linkPhot_unit (Q : Params) (hm : Q.m ≠ 0) (k : Fin 4 → ℝ) :
    linkPhot Q k = ((Q.m : ℂ) ^ 2)⁻¹ *
      (dotV (cx k) (cx k) * photonScalar (Q.mγ / Q.m) (Q.Λ / Q.m) 0 k) := by
  have h : ∀ s : ℝ, ((Minkowski.dot (Q.m • k) (Q.m • k) + s ^ 2 : ℝ) : ℂ)⁻¹ =
      ((Q.m : ℂ) ^ 2)⁻¹ * ((Minkowski.dot k k + (s / Q.m) ^ 2 : ℝ) : ℂ)⁻¹ := fun s => by
    have e : Minkowski.dot (Q.m • k) (Q.m • k) + s ^ 2 =
        Q.m ^ 2 * (Minkowski.dot k k + (s / Q.m) ^ 2) := by
      simp only [Minkowski.dot_eq, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [e, ofReal_mul, ofReal_pow, mul_inv]
  simp only [linkPhot, photonScalar, ofReal_zero, zero_mul, sub_zero, h]
  ring

/-- The integrand of the family `f` at unit electron mass, with photon masses `lam`, `Lam`:
photon numerators times Pauli–Villars differences times the labels. -/
noncomputable def unitThree (f : Fin 10) (lam Lam : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ c, dotV (cx (ℓ c)) (cx (ℓ c)) * photonScalar lam Lam 0 (ℓ c)) *
    LinComb.eval (seTraceEvalKiraLabel (seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)))) 4
      (labelsThree f)

/-- The projected integrand of the five diagrams of the family `f`. -/
noncomputable def projThree (Q : Params) (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∑ j, linkProj Q.m (linkIntegrand { Q with ε := 0 } (seDiag f j) (rowThree f j) (extThree f j)
    fun s => Q.m • ℓ s)

/-- **The projected integrand of a family**, with its constant. -/
theorem sum_link_seDiag (Q : Params) (hm : Q.m ≠ 0) (f : Fin 10) (ℓ : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) i ≠ 0) :
    projThree Q f ℓ = -(Q.e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 * (Q.m : ℂ) ^ 12)⁻¹ * (1 / 48) *
      unitThree f (Q.mγ / Q.m) (Q.Λ / Q.m) ℓ := by
  have h : ∀ j, linkProj Q.m (linkIntegrand { Q with ε := 0 } (seDiag f j) (rowThree f j)
      (extThree f j) fun s => Q.m • ℓ s) = linkThreeK { Q with ε := 0 } ℓ *
        (seCovNumerator f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) /
          seCovDenominator f j (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2))) := fun j =>
    link_seDiag { Q with ε := 0 } hm rfl f j ℓ (fun c => by rw [← den_photon f]; exact hD _)
      fun i => hD _
  simp only [projThree, h, ← Finset.mul_sum, sum_seCov f _ _ _ hD, linkThreeK, unitThree]
  simp only [linkPhot_unit { Q with ε := 0 } hm, Fin.prod_univ_three, mul_inv]
  ring

/-- **The factor 1/3072.** The factors of the projection (`e⁻¹`), of `diagVertex` (`1/i`), of the
scaling of the loop momenta (`m¹²`), of the integrand, of the contour (`i³`) and of the Gaussian
integrations (`π⁶`) give `setEConst 4` in the normalization of `FamilyDiagLink`. -/
theorem three_arith {e m : ℝ} (he : e ≠ 0) (hm : m ≠ 0) (x : ℂ) :
    (e : ℂ)⁻¹ * ((1 / I) * ((m : ℂ) ^ 12 * ((-(e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 *
      (m : ℂ) ^ 12)⁻¹ * (1 / 48)) * (I ^ 3 * ((Real.pi : ℂ) ^ 6 * x))))) =
      (e : ℂ) ^ 6 * (setEConst 4 * x) / (64 * (Real.pi : ℂ) ^ 6) := by
  have he' : (e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (1 / I) * I ^ 3 = -1 := by
    rw [one_div, inv_mul_eq_div, div_eq_iff I_ne_zero]
    linear_combination I * I_sq
  trans ((1 / I) * I ^ 3) * ((e : ℂ)⁻¹ * ((m : ℂ) ^ 12 * ((-(e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 *
    (m : ℂ) ^ 12)⁻¹ * (1 / 48)) * ((Real.pi : ℂ) ^ 6 * x))))
  · generalize I = y
    ring
  · rw [hI, setEConst_four]
    push_cast
    field_simp
    ring

/-! ### The conditional link -/

/-- The energies of a contour without poles: positive photon energies below the photon mass, with
sum below `2` (electron mass `1`). -/
def ShiftThree (lam : ℝ) (β : Fin 3 → ℝ) : Prop := (∀ s, 0 < β s ∧ β s < lam) ∧ ∑ s, β s < 2

/-- The density of the labels of the family `f`, lifted with the powers `kk` and the signs `sg`,
for the Gaussian `G` at the nine parameters `ext α`, with the weight `w`. -/
noncomputable def densThree {n : ℕ} (f : Fin 10) (ext : (Fin n → ℝ) → Fin 9 → ℝ)
    (w : (Fin n → ℝ) → ℂ) (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) (G : (Fin 9 → ℝ) → ℂ)
    (α : Fin n → ℝ) : ℂ :=
  w α * ((labelsThree f).map fun t => Poly.eval 4 t.2 * sg t.1 * gInsPow (kk t.1) G (ext α)).sum

/-- In the density the three Gaussian integrations give `π⁶`. -/
theorem densThree_gaussMom {n : ℕ} (f : Fin 10) {ext : (Fin n → ℝ) → Fin 9 → ℝ}
    (w : (Fin n → ℝ) → ℂ) (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) {α : Fin n → ℝ}
    (hα : ext α ∈ gaussDom) : densThree f ext w sg kk (gaussMom f) α =
      (Real.pi : ℂ) ^ 6 * densThree f ext w sg kk (gGauss (lineCo f) (extCo f) 4) α := by
  simp only [densThree, gInsPow_gaussMom f _ hα, mul_left_comm _ ((Real.pi : ℂ) ^ 6),
    List.sum_map_mul_left]

/-- **The Schwinger form of the contour integral at unit mass**, for the family `f`. -/
def SchwingerForm (P₀ : Params) (f : Fin 10) {n : ℕ} (ph : Finset (Fin n)) (S : Set (Fin n → ℝ))
    (ext : (Fin n → ℝ) → Fin 9 → ℝ) (w : (Fin n → ℝ) → ℂ) (sg : List ℤ → ℂ)
    (kk : List ℤ → Fin 9 → ℕ) : Prop :=
  ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → ∀ β, ShiftThree (mγ / P₀.m) β →
    ∀ (R : (Fin 3 → Fin 4 → ℝ) → ℂ) (v : ℂ),
      (∀ ℓ, (∀ i, seTraceDen f (cx (ℓ 0)) (cx (ℓ 1)) (cx (ℓ 2)) i ≠ 0) →
        R ℓ = unitThree f (mγ / P₀.m) (Λ / P₀.m) ℓ) → ContourValue β R v →
      v = I ^ 3 * ∫ α in S, (setERegulator ph P₀.m (mγ, Λ) α : ℂ) *
        densThree f ext w sg kk (gaussMom f) α

/-- **The contour part**, for the family `f`: the limits `ε → 0`, their covariance, and the contour
integral of the projected integrand. -/
def ContourForm (P₀ : Params) (f : Fin 10) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      let P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
      let Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ
      ∃ β, ShiftThree (mγ / P₀.m) β ∧ ∃ v, PauliValue P₀.m
        (fun ε => famDiag { P with ε := ε } Φ D f) β (projThree (ctParamsLevel P Φ D 0) f) v

/-- **What this file assumes about the family `f`**, for a parametrization `ext` of the nine
parameters on the set `S`, with photon parameters `ph`, weight `w`, signs `sg` and powers `kk`. -/
structure SetEThreeOpen (P₀ : Params) (f : Fin 10) {n : ℕ} (ph : Finset (Fin n))
    (S : Set (Fin n → ℝ)) (ext : (Fin n → ℝ) → Fin 9 → ℝ) (w : (Fin n → ℝ) → ℂ)
    (sg : List ℤ → ℂ) (kk : List ℤ → Fin 9 → ℕ) : Prop where
  /-- The limits `ε → 0`, their covariance, and the contour integral of the projected integrand. -/
  contour : ContourForm P₀ f
  /-- The Schwinger form of the contour integral at unit mass. -/
  schwinger : SchwingerForm P₀ f ph S ext w sg kk

theorem contourValue_mul {L : ℕ} {β : Fin L → ℝ} {R : (Fin L → Fin 4 → ℝ) → ℂ} {v : ℂ}
    (h : ContourValue β R v) (z : ℂ) : ContourValue β (fun k => z * R k) (z * v) := by
  obtain ⟨F, hF, hR, hint, rfl⟩ := h
  refine ⟨fun k => z * F k, fun ℓ => ?_, fun ℓ hℓ => (hR ℓ hℓ).mono fun a ha => congrArg (z * ·) ha,
    hint.const_mul z, by rw [integral_const_mul]; ring⟩
  obtain ⟨δ, hδ, h⟩ := hF ℓ
  exact ⟨δ, hδ, fun a ha => analyticAt_const.mul (h a ha)⟩

/-- **The link of a family with the factor `setEConst 4 = 1/3072`, conditional on
`SetEThreeOpen`.** The value `a` of the diagrams is `setEConst 4` times the regulated parametric
integral; the weight `w` and the signs `sg` are those of `H`. See the file docstring. -/
theorem familyDiagLink_of_open {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {f : Fin 10} {n : ℕ}
    {ph : Finset (Fin n)} {S : Set (Fin n → ℝ)} {ext : (Fin n → ℝ) → Fin 9 → ℝ}
    {w : (Fin n → ℝ) → ℂ} {sg : List ℤ → ℂ} {kk : List ℤ → Fin 9 → ℕ}
    (H : SetEThreeOpen P₀ f ph S ext w sg kk) (hS : MeasurableSet S)
    (hext : ∀ α ∈ S, ext α ∈ gaussDom) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = setEConst 4 *
      ∫ α in S, (setERegulator ph P₀.m (mγ, Λ) α : ℂ) *
        densThree f ext w sg kk (gGauss (lineCo f) (extCo f) 4) α) :
    FamilyDiagLink P₀ f a := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ _ hmΛ hm2 D _ x _
  obtain ⟨β, hβ, v, hv⟩ := H.contour M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hmΛ hm2 D
  set z : ℂ := -(P₀.e : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 * (P₀.m : ℂ) ^ 12)⁻¹ * (1 / 48) with hz
  have hz0 : z ≠ 0 := by simp [hz, he, hm.ne', Real.pi_ne_zero]
  have h := H.schwinger mγ Λ hmγ hmΛ hm2 β hβ _ _ (fun ℓ hℓ =>
    (congrArg (z⁻¹ * ·) (sum_link_seDiag (ctParamsLevel (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D 0) hm.ne' f ℓ hℓ)).trans (inv_mul_cancel_left₀ hz0 _))
    (contourValue_mul hv.contour z⁻¹)
  have hint : ∫ α in S, (setERegulator ph P₀.m (mγ, Λ) α : ℂ) *
      densThree f ext w sg kk (gaussMom f) α = (Real.pi : ℂ) ^ 6 *
        ∫ α in S, (setERegulator ph P₀.m (mγ, Λ) α : ℂ) *
          densThree f ext w sg kk (gGauss (lineCo f) (extCo f) 4) α := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hS fun α hα => by
      simp only [densThree_gaussMom f w sg kk (hext α hα)]
      ring
  rw [hint, inv_mul_eq_iff_eq_mul₀ hz0] at h
  refine ⟨covFamily_smul hv.cov (1 / I), ?_⟩
  rw [ha mγ Λ hmγ hmΛ hm2, ← three_arith he hm.ne', ← hz, ← h, mul_left_comm]
  exact tendsto_pauliAtCanonical_smul hv.cov (1 / I) (hv.lim P₀.e)

end QED.ChainProof.SetEThree

end
