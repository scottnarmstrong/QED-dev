/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassPhoton
public import QED.FourLoop.SetOneD.TraceMassNone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with one photon and one mass insertion

`onePhotonExpansion` proves `OnePhotonExpansion`: the loops with one photon and one mass insertion
as integrals over the parameters of the five electron lines, in the form of `Expansion`.

The integrability of the coefficients (`photonCoeff_integrable`) follows as for two photons from
that of the Gaussian integrals at the squared mass `1 / 4` and at several momenta, because the rate
in the squared external momentum lies between zero and the sum of the electron parameters.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.Integration.LoopWick (euclQuad)
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {X : Params} {l : List (Letter 1)} {t : Fin 1 → ℝ} {α : Fin 5 → ℝ}
  {P : List (Fin 9 × Fin 9)}

/-! ### One product of scalar products -/

/-- What is needed of a product `P` in the table of a word with five lines. -/
def PhotonRow (P : List (Fin 9 × Fin 9)) : Prop :=
  P.length ≤ 2 ∧ (P.flatMap fun p => [p.1, p.2]).Nodup ∧ ∀ p ∈ P, (p.1 : ℕ) < 5 ∧ (p.2 : ℕ) < 5

theorem photon_rows (hl : l ∈ loopWords 1 1) : ∀ q ∈ massTable l, PhotonRow q.2 :=
  (massTable_one l hl).2.2

/-- A product of the table grows at most linearly in the momentum of every electron line. -/
theorem pairs_photon_le (v : Fin 9 → Vec) (hP : PhotonRow P) : |pairProduct v P| ≤
    ∏ i : Fin 5, √(dotE (v (Fin.castLE (by norm_num) i)) (v (Fin.castLE (by norm_num) i)) + 1) := by
  obtain ⟨-, hn, h5⟩ := hP
  refine (pairs_le v P).trans ?_
  rw [← List.prod_toFinset _ hn,
    ← prod_lines (by norm_num) fun i : Fin 9 => √(dotE (v i) (v i) + 1)]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (fun i hi => ?_) (fun _ _ => Real.sqrt_nonneg _)
    fun i _ _ => ?_
  · rw [List.mem_toFinset, List.mem_flatMap] at hi
    obtain ⟨p, hp, h⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h5 p hp).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h5 p hp).2⟩
  · exact Real.one_le_sqrt.mpr (by linarith [dotE_nonneg (v i)])

theorem pairs_photon_cont (l : List (Letter 1)) (κ : ℝ) (P : List (Fin 9 × Fin 9)) :
    Continuous fun z => pairProduct (massMom l κ z) P := by
  unfold pairProduct
  refine continuous_list_prod _ fun p _ => ?_
  have h1 := massMom_cont l κ p.1
  have h2 := massMom_cont l κ p.2
  unfold dotE
  fun_prop

/-- The integrand of the product `P` for the word `l` at the squared electron mass `c` and the
squared external momentum `z`. -/
def photonDensity (l : List (Letter 1)) (t : Fin 1 → ℝ) (P : List (Fin 9 × Fin 9)) (c z : ℝ)
    (α : Fin 5 → ℝ) : ℝ :=
  (gU (massRow l) (massParam t α))⁻¹ ^ 2 * Real.exp (-(c * ∑ i, α i + z * massRate l t α)) *
    pairMean (cov (massRow l) (massParam t α)) (mean (massRow l) (massExt l) (massParam t α)) z P

/-- **One product of scalar products**: the integral over the loop momenta as an integral over the
parameters, both absolutely convergent. -/
theorem photon_product (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) (hP : PhotonRow P) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (κ : ℝ) :
    let F := fun z => Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) *
      (pairProduct (massMom l κ z) P * ∏ i : Fin 5,
        (dotE (massMom l κ z (Fin.castLE (by norm_num) i))
          (massMom l κ z (Fin.castLE (by norm_num) i)) + c)⁻¹)
    Integrable F ∧ IntegrableOn (photonDensity l t P c (κ ^ 2)) (posT 5) ∧
      ∫ z, F z = Real.pi ^ 4 * ∫ α in posT 5, photonDensity l t P c (κ ^ 2) α := by
  intro F
  obtain ⟨h1, h2, h3⟩ := schwinger_mass hl ht hc hc1 κ (pairs_photon_cont l κ P)
    ⟨1, fun z => by
      rw [one_mul]
      exact pairs_photon_le _ hP⟩
  have e {α : Fin 5 → ℝ} (hα : α ∈ posT 5) : Real.exp (-(c * ∑ i, α i)) *
      ∫ z, pairProduct (massMom l κ z) P *
        Real.exp (-∑ i, massParam t α i * dotE (massMom l κ z i) (massMom l κ z i)) =
      Real.pi ^ 4 * photonDensity l t P c (κ ^ 2) α := by
    rw [photon_gauss l ht hα κ (hP.1.trans (by norm_num)) hP.2.2, photonDensity, neg_add,
      Real.exp_add]
    ring
  refine ⟨h1, ?_, ?_⟩
  · have h4 : IntegrableOn (fun α => Real.pi ^ 4 * photonDensity l t P c (κ ^ 2) α) (posT 5) :=
      IntegrableOn.congr_fun h2 (fun α hα => e hα) (measurableSet_posT 5)
    refine (h4.const_mul (Real.pi ^ 4)⁻¹).congr (ae_of_all _ fun α => ?_)
    simp only
    rw [inv_mul_cancel_left₀ (by positivity)]
  · refine h3.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_posT 5) fun α hα => e hα

/-! ### The rate -/

/-- **The rate lies between zero and the sum of the electron parameters.** -/
theorem photonRate_bounds (l : List (Letter 1)) (ht : ∀ i, 0 < t i) (hα : ∀ i, 0 < α i) :
    0 ≤ massRate l t α ∧ massRate l t α ≤ ∑ i, α i := by
  have hA := posDef_photon l ht hα
  have hU : gU (massRow l) (massParam t α) ≠ 0 := hA.det_pos.ne'
  have hβ := param_nonneg ht hα
  have hq (ℓ : Fin 3 → Vec) : 0 ≤ euclQuad (gMat (massRow l) (massParam t α)) ℓ := by
    obtain ⟨c, hc, h⟩ := quad_coercive (massRow l) hA
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (h ℓ)
  constructor
  · have h := action_eq (massRow l) (massExt l) 1 hU
      (-centre (massRow l) (massExt l) (massParam t α) 1)
    have h0 : euclQuad (gMat (massRow l) (massParam t α)) 0 = 0 := by simp [euclQuad]
    rw [neg_add_cancel, h0, zero_add, one_pow, one_mul] at h
    rw [massRate, ← h]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (dotE_nonneg _)
  · have h := action_eq (massRow l) (massExt l) 1 hU 0
    rw [one_pow, one_mul] at h
    have h1 : action (massRow l) (massExt l) (massParam t α) 1 0 =
        ∑ i, massParam t α i * (massExt l i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [dotE, lineMom_apply, axis, Fin.sum_univ_four, sq]
    have h2 : ∑ i, massParam t α i * (massExt l i : ℝ) ^ 2 ≤ ∑ i, α i := by
      have he (i : Fin 9) : (massExt l i : ℝ) ^ 2 ≤ 1 := by
        rw [massExt, lineExt]
        split_ifs <;> simp
      have h6 : (massExt l 6 : ℝ) = 0 ∧ (massExt l 7 : ℝ) = 0 := by
        constructor <;> simp [massExt, lineExt]
      rw [sum_photon t α fun i => (massExt l i : ℝ) ^ 2, h6.1, h6.2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hα i).le (he _)
    rw [massRate]
    linarith [hq (0 + centre (massRow l) (massExt l) (massParam t α) 1)]

theorem photonRate_meas (l : List (Letter 1)) (t : Fin 1 → ℝ) :
    Measurable fun α : Fin 5 → ℝ => massRate l t α := by
  have h (i : Fin 9) : Continuous fun α : Fin 5 → ℝ => massParam t α i := by
    fin_cases i <;> simp [massParam, lineParam] <;> fun_prop
  have hM : Continuous fun α : Fin 5 → ℝ => gMat (massRow l) (massParam t α) := by
    refine continuous_matrix fun a b => ?_
    simp only [gMat, Matrix.of_apply]
    exact continuous_finsetSum _ fun i _ => (h i).mul continuous_const
  have hv : Continuous fun α : Fin 5 → ℝ => gVec (massRow l) (massExt l) (massParam t α) := by
    refine continuous_pi fun a => ?_
    simp only [gVec]
    exact continuous_finsetSum _ fun i _ => (h i).mul continuous_const
  have hF : Continuous fun α : Fin 5 → ℝ => gF (massRow l) (massExt l) (massParam t α) :=
    hv.dotProduct (hM.matrix_adjugate.matrix_mulVec hv)
  have hU : Continuous fun α : Fin 5 → ℝ => gU (massRow l) (massParam t α) := hM.matrix_det
  unfold massRate rad
  exact (continuous_finsetSum _ fun i _ => (h i).mul continuous_const).measurable.sub
    (hF.measurable.div hU.measurable)

/-! ### Integrability of the coefficients -/

/-- The factor of the density that depends neither on the product nor on the external momentum. -/
def photonFactor (l : List (Letter 1)) (t : Fin 1 → ℝ) (α : Fin 5 → ℝ) : ℝ :=
  (gU (massRow l) (massParam t α))⁻¹ ^ 2 * Real.exp (-∑ i, α i)

/-- The factor `exp (-z * massRate)` may be left out for small `z`, and the rate may be put in
front. -/
theorem photonRate_integrable (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) (hP : PhotonRow P)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 4) {j : ℕ} (hj : j ≤ 1) :
    IntegrableOn (fun α => massRate l t α ^ j * (photonFactor l t α *
      pairMean (cov (massRow l) (massParam t α)) (mean (massRow l) (massExt l) (massParam t α))
        z P)) (posT 5) := by
  have h := (photon_product hl ht hP (c := 1 / 4) (by norm_num) (by norm_num) √z).2.1
  rw [Real.sq_sqrt hz] at h
  let g : (Fin 5 → ℝ) → ℝ := fun α =>
    massRate l t α ^ j * Real.exp (-(3 / 4 * ∑ i, α i) + z * massRate l t α)
  have hg : Measurable g := by
    have := photonRate_meas l t
    fun_prop
  have e : (fun α => massRate l t α ^ j * (photonFactor l t α *
      pairMean (cov (massRow l) (massParam t α)) (mean (massRow l) (massExt l) (massParam t α))
        z P)) = fun α => g α * photonDensity l t P (1 / 4) z α := by
    funext α
    have : Real.exp (-∑ i, α i) = Real.exp (-(3 / 4 * ∑ i, α i) + z * massRate l t α) *
        Real.exp (-(1 / 4 * ∑ i, α i + z * massRate l t α)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [g, photonFactor, photonDensity, this]
    ring
  rw [e]
  refine (h.norm.const_mul 2).mono' (hg.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_posT 5)] with α hα
  obtain ⟨r0, r1⟩ := photonRate_bounds l ht hα
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  set R := ∑ i, α i with hR
  have h1 : massRate l t α ^ j ≤ 1 + R := by
    interval_cases j
    · rw [pow_zero]; linarith
    · rw [pow_one]; linarith
  have h2 : Real.exp (-(3 / 4 * R) + z * massRate l t α) ≤ Real.exp (-(R / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : 1 + R ≤ 2 * Real.exp (R / 2) := by linarith [Real.add_one_le_exp (R / 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg r0 j) (Real.exp_pos _).le)]
  calc _ ≤ (2 * Real.exp (R / 2)) * Real.exp (-(R / 2)) :=
        mul_le_mul (h1.trans h3) h2 (Real.exp_pos _).le (by positivity)
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The coefficients of a product are integrable**, also with the rate in front. The coefficients
are combinations of the values at `z = 0, 1 / 12, 1 / 6, 1 / 4`. -/
theorem photonPair_integrable (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) (hP : PhotonRow P)
    {j : ℕ} (hj : j ≤ 1) (k : Fin 4) :
    IntegrableOn (fun α => massRate l t α ^ j * (photonFactor l t α *
      pairCoeff (cov (massRow l) (massParam t α)) (mean (massRow l) (massExt l) (massParam t α))
        P k)) (posT 5) := by
  have h0 := photonRate_integrable hl ht hP (z := 0) le_rfl (by norm_num) hj
  have h1 := photonRate_integrable hl ht hP (z := 1 / 12) (by norm_num) (by norm_num) hj
  have h2 := photonRate_integrable hl ht hP (z := 1 / 6) (by norm_num) (by norm_num) hj
  have h3 := photonRate_integrable hl ht hP (z := 1 / 4) (by norm_num) (by norm_num) hj
  have key (a b c d : ℝ) := (((h0.const_mul a).add (h1.const_mul b)).add (h2.const_mul c)).add
    (h3.const_mul d)
  fin_cases k
  · refine (key 1 0 0 0).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
  · refine (key (-22) 36 (-18) 4).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring
  · refine (key 144 (-360) 288 (-72)).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring
  · refine (key (-288) 864 (-864) 288).congr (ae_of_all _ fun α => ?_)
    simp only [Pi.add_apply, pairMean_coeff, Fin.sum_univ_four]
    simp
    ring

/-- **The coefficients of a word are integrable**, also with the rate in front. -/
theorem photonCoeff_integrable (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) {j : ℕ} (hj : j ≤ 1)
    (k : Fin 4) :
    IntegrableOn (fun α : Fin 5 → ℝ => massRate l t α ^ j * massCoeff l t α k) (posT 5) := by
  have h := (massSum_integral (μ := volume.restrict (posT 5)) l
    (F := fun P α => massRate l t α ^ j * (photonFactor l t α *
      pairCoeff (cov (massRow l) (massParam t α)) (mean (massRow l) (massExt l) (massParam t α))
        P k)) fun q hq => photonPair_integrable hl ht (photon_rows hl q hq) hj k).1
  refine h.congr (ae_of_all _ fun α => ?_)
  simp only [massCoeff, massSum_mul]
  rfl

/-! ### The single word -/

/-- **The trace of a single word** at electron mass one, integrated over the loop momenta. -/
theorem photonWord_integral (hl : l ∈ loopWords 1 1) (ht : ∀ i, 0 < t i) (κ : ℝ) :
    ∑ a, (Minkowski.metric a a : ℂ) * ∫ z : Vec × (Fin 1 → Vec),
      ((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l =
      ((4 * Real.pi ^ 4 * ∫ α : Fin 5 → ℝ in posT 5, massDensity l t κ α : ℝ) : ℂ) := by
  have hrow (q) (hq : q ∈ massTable l) :=
    photon_product hl ht (photon_rows hl q hq) one_pos le_rfl κ
  obtain ⟨-, f2⟩ := massSum_integral (μ := volume) l (F := fun P z =>
    Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) * (pairProduct (massMom l κ z) P * ∏ i : Fin 5,
      (dotE (massMom l κ z (Fin.castLE (by norm_num) i))
        (massMom l κ z (Fin.castLE (by norm_num) i)) + 1)⁻¹)) fun q hq => (hrow q hq).1
  obtain ⟨-, g2⟩ := massSum_integral (μ := volume.restrict (posT 5)) l
    (F := fun P α => photonDensity l t P 1 (κ ^ 2) α) fun q hq => (hrow q hq).2.1
  have hd (α : Fin 5 → ℝ) : massDensity l t κ α =
      massSum l fun P => photonDensity l t P 1 (κ ^ 2) α := by
    simp only [massDensity, photonDensity, massSum_mul]
    refine massSum_congr fun q _ => ?_
    rw [one_mul, neg_add, ← sub_eq_add_neg, massRate]
  simp only [hd]
  rw [g2, mul_assoc, massSum_mul, massSum_congr (G := fun P => ∫ z : Vec × (Fin 1 → Vec),
    Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) * (pairProduct (massMom l κ z) P * ∏ i : Fin 5,
      (dotE (massMom l κ z (Fin.castLE (by norm_num) i))
        (massMom l κ z (Fin.castLE (by norm_num) i)) + 1)⁻¹)) fun q hq => (hrow q hq).2.2.symm,
    ← f2, ← integral_const_mul, ← integral_complex_ofReal]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (word_integrable le_rfl a (words_one l hl).1
    (words_one l hl).2 (by norm_num) ht κ).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h1 := Trace.massTraceStatement 1 1 (by simp) l hl z κ
  rw [show 2 * 1 + 2 + 1 = 5 from rfl, prod_lines (by norm_num) fun i : Fin 9 =>
    (dotE (massMom l κ z i) (massMom l κ z i) + 1)⁻¹] at h1
  have e : ∑ a, (Minkowski.metric a a : ℂ) *
      (((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l) =
      ((Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
        ∑ a, (Minkowski.metric a a : ℂ) * wordTraceAt a 1 z.1 ![0, κ, 0, 0] z.2 l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only
  rw [e, h1, ← Complex.ofReal_mul]
  congr 1
  have h2 (A B : ℝ) (G : List (Fin 9 × Fin 9) → ℝ) :
      massSum l (fun P => A * (G P * B)) = A * (massSum l G * B) := by
    rw [mul_comm (massSum l G), ← mul_assoc, massSum_mul]
    exact massSum_congr fun q _ => by ring
  rw [h2]
  ring

/-! ### The loops -/

/-- **The loops with one photon and one mass insertion** as the sum over the flavours and the
words. -/
theorem loopTensor_one (hX : Regulated X) (ht : ∀ i, 0 < t i) {κ : ℝ} (hκ : κ ≠ 0) :
    loopTensor X 1 1 t κ = ∑ f, (flavors X).coeff f * relMass X f ^ 4 / 12 *
      ∑ l ∈ loopWords 1 1, ∫ α : Fin 5 → ℝ in posT 5,
        massDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α := by
  have hM (f : Fields) : 0 < relMass X f := lt_of_lt_of_le one_pos (relMass_ge hX f)
  have ht' (f : Fields) (i : Fin 1) : 0 < relMass X f ^ 2 * t i :=
    mul_pos (pow_pos (hM f) 2) (ht i)
  rw [← loopTensorAt_two, Trace.component_third X t κ (leg_vanishes hX (by simp) ht hκ)]
  have hI (a : Fin 4) : ∫ z, loopIntegrandAt a X 1 1 t κ z = ∑ f, ((flavors X).coeff f : ℂ) *
      (-(relMass X f : ℂ) ^ 4 * ∑ l ∈ loopWords 1 1, ∫ z : Vec × (Fin 1 → Vec),
        ((Real.exp (-∑ i, relMass X f ^ 2 * t i * ∑ j, z.2 i j ^ 2) : ℝ) : ℂ) *
          wordTraceAt a 1 z.1 ![0, κ / relMass X f, 0, 0] z.2 l) := by
    have hw (f : Fields) (l) (hl : l ∈ loopWords 1 1) := word_integrable (relMass_ge hX f) a
      (words_one l hl).1 (words_one l hl).2 (by norm_num) ht κ
    rw [loopIntegrand_words, integral_finsetSum _ fun f _ =>
      (integrable_finsetSum _ fun l hl => hw f l hl).const_mul _]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hc : (relMass X f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM f).ne'
    rw [integral_const_mul, integral_finsetSum _ fun l hl => hw f l hl, mul_assoc]
    refine congrArg _ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := wordScaling 1 a l t (relMass X f) κ (hM f)
    rw [length_one l hl] at h
    refine (congrArg _ h).trans ?_
    rw [← mul_assoc]
    congr 1
    rw [inv_pow]
    field_simp
    ring
  have hS : ∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 1 1 t κ z =
      ((-4 * Real.pi ^ 4 * ∑ f, (flavors X).coeff f * (relMass X f ^ 4 * ∑ l ∈ loopWords 1 1,
        ∫ α : Fin 5 → ℝ in posT 5, massDensity l (fun i => relMass X f ^ 2 * t i)
          (κ / relMass X f) α) : ℝ) : ℂ) := by
    simp only [hI, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h := congrArg (fun y => -((flavors X).coeff f : ℂ) * (relMass X f : ℂ) ^ 4 * y)
      (photonWord_integral hl (ht' f) (κ / relMass X f))
    simp only [Finset.mul_sum] at h
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans ?_)
    · ring
    · push_cast
      ring
  have hR : ∑ a, Minkowski.metric a a * loopTensorAt a X 1 1 t κ =
      -((4 * Real.pi ^ 2) ^ 2)⁻¹ *
        (∑ a, (Minkowski.metric a a : ℂ) * ∫ z, loopIntegrandAt a X 1 1 t κ z).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_ofReal_mul, loopTensorAt]
    norm_num [Nat.factorial]
    ring
  rw [hR, hS, Complex.ofReal_re]
  have hp := Real.pi_ne_zero
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  generalize ∑ l ∈ loopWords 1 1, ∫ α : Fin 5 → ℝ in posT 5,
    massDensity l (fun i => relMass X f ^ 2 * t i) (κ / relMass X f) α = S
  field_simp
  ring

/-- **The loops with one photon and one mass insertion in the parameters of the five electron
lines.** -/
theorem onePhotonExpansion : OnePhotonExpansion := by
  intro X hX t ht
  have hM (f : Fields) : 0 < relMass X f := lt_of_lt_of_le one_pos (relMass_ge hX f)
  have ht' (f : Fields) (i : Fin 1) : 0 < relMass X f ^ 2 * t i :=
    mul_pos (pow_pos (hM f) 2) (ht i)
  refine ⟨fun i => ?_, fun i => ?_, fun i k => ?_, fun i k => ?_, fun κ hκ => ?_, ?_⟩
  · exact ((photonRate_meas _ _).div_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_posT 5)] with α hα
    exact div_nonneg (photonRate_bounds _ (ht' i.1) hα).1 (sq_nonneg _)
  · have h := photonCoeff_integrable i.2.2 (ht' i.1) (j := 0) (by norm_num) k
    simp only [pow_zero, one_mul] at h
    exact (h.div_const _).const_mul _
  · have h := photonCoeff_integrable i.2.2 (ht' i.1) (j := 1) le_rfl k
    refine (h.const_mul ((relMass X i.1 ^ 2)⁻¹ * ((flavors X).coeff i.1 * relMass X i.1 ^ 4 / 12) *
      ((relMass X i.1 ^ 2) ^ (k : ℕ))⁻¹)).congr (ae_of_all _ fun α => ?_)
    simp only [oneRate, oneCoeff, pow_one, div_eq_mul_inv]
    ring
  · rw [loopTensor_one hX ht hκ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [oneRate, oneCoeff, (curve_units (hM f).ne' _ _ _ κ).1, integral_const_mul,
      ← massDensity_curve]
    rw [← Finset.mul_sum, Finset.sum_coe_sort (loopWords 1 1) fun l =>
      ∫ α : Fin 5 → ℝ in posT 5, massDensity l (fun i => relMass X f ^ 2 * t i)
        (κ / relMass X f) α]
  · have h := tensor_cont hX 2 (n := 1) (r := 1) (by simp) ht
    have e : loopTensorAt 2 X 1 1 t = loopTensor X 1 1 t :=
      funext fun κ => loopTensorAt_two _ _ _ _ _
    rwa [e] at h

end

end QED.FourLoop.QuenchedLoop.Electron
end
