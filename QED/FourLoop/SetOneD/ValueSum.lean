/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueUnits
public import QED.FourLoop.SetOneD.RowsTheorem

/-!
# Closed loops as integrals over photon parameters

If the integrands of all words with regulated photons are integrable, the sum of their integrals is
the integral of `loopTensorAt` over the parameters of the inner photons (`pair_integral`,
`single_integral`, `plain_integral`). Renaming the photons of a word does not change its integral
(`graph_rename`).
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign.Source
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex MeasureTheory Set
open QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Polarization.Book
open QED.PowerCounting.Plane (point)
open QED.FourLoop.DressedLoop.PolarizationValue QED.FourLoop.Turn
open QED.FourLoop.QuenchedLoop.Rows QED.FourLoop.Nested
open QED.ChainProof.SetANestedAt (spVec)
open QED.ChainPilot.KS (Physical)
open QED.Dirac QED.GradedProof QED.GradedProof.VP2 QED.GradedProof.RPi4 QED.TwoLoop
open scoped QED.TwoLoop.Enumeration

variable {n : ℕ} (b : Fin 4)

/-! ### Continuity -/

theorem relMass_pos {X : Params} (hX : Regulated X) (f : Fields) : 0 < relMass X f :=
  div_pos (hX.hm.trans_le (DressedLoop.Flavour.mass_ge hX f)) hX.hm

theorem sq4_nonneg (v : Vec) : 0 ≤ sq4 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_sq4 : Continuous sq4 := by
  unfold sq4
  fun_prop

theorem continuous_line {M : ℝ} (hM : 0 < M) : Continuous (euclidLine M) := by
  have hp : Continuous fun v : Vec => point (turnPlane I) 0 v := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [point, turnPlane, Matrix.mulVec_diagonal, cv, Pi.add_apply] <;> fun_prop
  have hs : Continuous fun v : Vec => slashC (point (turnPlane I) 0 v) := by
    unfold slashC
    refine continuous_finsetSum _ fun μ _ => ?_
    have hc : Continuous fun v : Vec =>
        ∑ ν, (Minkowski.metric μ ν : ℂ) * point (turnPlane I) 0 v ν :=
      continuous_finsetSum _ fun ν _ => continuous_const.mul ((continuous_apply ν).comp hp)
    exact hc.smul (continuous_const (y := gamma μ))
  have hd : Continuous fun v : Vec => (denC M 0 (point (turnPlane I) 0 v))⁻¹ := by
    refine Continuous.inv₀ ?_ fun v => ?_
    · simp only [denC_euclid]
      exact continuous_ofReal.comp (continuous_sq4.add continuous_const)
    · rw [denC_euclid]
      exact ofReal_ne_zero.mpr (by have := sq4_nonneg v; positivity)
  unfold euclidLine epC numC
  exact hd.smul (continuous_const.sub hs)

theorem continuous_lineAfter (k : Vec) (l : List (Letter n)) :
    Continuous fun z : Vec × (Fin n → Vec) => lineAfter z.1 k z.2 l := by
  unfold lineAfter
  refine (continuous_fst.add continuous_const).add (continuous_finsetSum _ fun i _ => ?_)
  split_ifs
  · exact (continuous_apply i).comp continuous_snd
  · exact continuous_const

theorem continuous_product {M : ℝ} (hM : 0 < M) (k : Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) :
    Continuous fun z : Vec × (Fin n → Vec) => wordProductAt b M z.1 k z.2 ν done l := by
  induction l generalizing done with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [wordProductAt]
    exact (continuous_const.matrix_mul ((continuous_line hM).comp
      (continuous_lineAfter k _))).matrix_mul (ih _)

theorem continuous_unitTrace {X : Params} (hX : Regulated X) (r : ℕ) (k : Vec)
    (l : List (Letter n)) :
    Continuous fun z : Vec × (Fin n → Vec) => unitTrace b X r k z.1 z.2 l := by
  unfold unitTrace wordTraceAt
  refine continuous_finsetSum _ fun f _ => continuous_const.mul
    (continuous_finsetSum _ fun ν _ => continuous_const.mul ?_)
  have hM := relMass_pos hX f
  exact ((continuous_const.matrix_mul ((continuous_line hM).comp
    (continuous_lineAfter k _))).matrix_mul (continuous_product b hM k ν l [])).matrix_trace

/-! ### Exchange of the photons -/

/-- Renaming the photons of a word. -/
def rename (σ : Equiv.Perm (Fin n)) : Letter n → Letter n
  | .leg => .leg
  | .light i => .light (σ i)
  | .mass => .mass

theorem rename_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (rename σ) := by
  intro a c h
  cases a <;> cases c <;> simp_all [rename]

theorem line_rename (σ : Equiv.Perm (Fin n)) (x k : Vec) (q : Fin n → Vec)
    (l : List (Letter n)) :
    lineAfter x k q (l.map (rename σ)) = lineAfter x k (q ∘ σ) l := by
  have h1 : Letter.leg ∈ l.map (rename σ) ↔ Letter.leg ∈ l := by
    rw [show (Letter.leg : Letter n) = rename σ .leg from rfl,
      List.mem_map_of_injective (rename_injective σ)]
    rfl
  have h2 (i : Fin n) : (l.map (rename σ)).count (.light (σ i)) = l.count (.light i) :=
    List.count_map_of_injective l _ (rename_injective σ) (.light i)
  simp only [lineAfter, h1]
  congr 1
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => by rw [h2, Function.comp_apply]

theorem product_rename (σ : Equiv.Perm (Fin n)) (M : ℝ) (x k : Vec) (q : Fin n → Vec)
    (ν : Fin n → Fin 4) (l done : List (Letter n)) :
    wordProductAt b M x k q ν (done.map (rename σ)) (l.map (rename σ)) =
      wordProductAt b M x k (q ∘ σ) (ν ∘ σ) done l := by
  induction l generalizing done with
  | nil => rfl
  | cons a l ih =>
    have h : done.map (rename σ) ++ [rename σ a] = (done ++ [a]).map (rename σ) := by simp
    have h' : letterMatrixAt b ν (rename σ a) = letterMatrixAt b (ν ∘ σ) a := by cases a <;> rfl
    rw [List.map_cons, wordProductAt, wordProductAt, h, ih, line_rename, h']

theorem trace_rename (σ : Equiv.Perm (Fin n)) (M : ℝ) (x k : Vec) (q : Fin n → Vec)
    (l : List (Letter n)) :
    wordTraceAt b M x k q (l.map (rename σ)) = wordTraceAt b M x k (q ∘ σ) l := by
  unfold wordTraceAt
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin 4)))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h : (Equiv.arrowCongr σ (Equiv.refl (Fin 4)) ν) ∘ σ = ν := by funext i; simp
  have h0 := line_rename σ x k q []
  have hp := product_rename b σ M x k q (Equiv.arrowCongr σ (Equiv.refl (Fin 4)) ν) l []
  rw [List.map_nil] at h0 hp
  rw [h] at hp
  rw [hp, h0]
  congr 1
  rw [← Equiv.prod_comp σ]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Renaming the photons does not change the integral of a word. -/
theorem graph_rename (σ : Equiv.Perm (Fin n)) (X : Params) (r : ℕ) (κ : ℝ) (l : List (Letter n))
    (h : Integrable (unitGraph b X r κ l)) :
    Integrable (unitGraph b X r κ (l.map (rename σ))) ∧
      ∫ z, unitGraph b X r κ (l.map (rename σ)) z = ∫ z, unitGraph b X r κ l z := by
  let e := (MeasurableEquiv.refl Vec).prodCongr
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl Vec))
  have hp : MeasurePreserving e volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_arrowCongr' σ.symm
      (MeasurableEquiv.refl Vec) (MeasurePreserving.id volume))
  have he : unitGraph b X r κ (l.map (rename σ)) = unitGraph b X r κ l ∘ e := by
    funext z
    have h1 : e z = (z.1, z.2 ∘ σ) := rfl
    rw [Function.comp_apply, h1, unitGraph, unitGraph, unitTrace, unitTrace]
    simp only [trace_rename]
    congr 2
    exact (Equiv.prod_comp σ fun j => softPhoton X (sq4 (z.2 j))).symm
  rw [he]
  exact ⟨(hp.integrable_comp_emb e.measurableEmbedding).mpr h,
    hp.integral_comp e.measurableEmbedding _⟩

/-! ### The parameters of the photons -/

/-- The integrand of a word with Gaussian photons. -/
def softWord (X : Params) (r : ℕ) (t : Fin n → ℝ) (κ : ℝ) (l : List (Letter n))
    (z : Vec × (Fin n → Vec)) : ℂ :=
  (Real.exp (-∑ i, t i * sq4 (z.2 i)) : ℂ) * unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l

theorem integrand_words (X : Params) (r : ℕ) (t : Fin n → ℝ) (κ : ℝ) (z : Vec × (Fin n → Vec)) :
    loopIntegrandAt b X n r t κ z = ∑ l ∈ loopWords n r, softWord b X r t κ l z := by
  simp only [loopIntegrandAt, softWord, unitTrace, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rfl

variable {X : Params}

/-- The loops with two photons, integrated over the photon parameters. -/
theorem pair_integral (hX : Physical X) (r : ℕ) (κ : ℝ)
    (h : ∀ l ∈ loopWords 2 r, Integrable (unitGraph b X r κ l)) :
    IntegrableOn (fun t : ℝ × ℝ => pairWeight X t * loopTensorAt b X 2 r ![t.1,t.2] κ) quadrant ∧
      (∑ l ∈ loopWords 2 r, ∫ z, unitGraph b X r κ l z).re =
        -(2 * (4 * Real.pi ^ 2) ^ 3) *
          ∫ t in quadrant, pairWeight X t * loopTensorAt b X 2 r ![t.1,t.2] κ := by
  have hm := hX.hm
  have h0 := hX.hγ
  have h1 : X.mγ < X.Λ := hX.hL
  have key (l) (hl : l ∈ loopWords 2 r) := two_photons (X := X) (ν := volume)
    (F := fun z : Vec × (Fin 2 → Vec) => unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l)
    (c := fun z => sq4 (z.2 0)) (d := fun z => sq4 (z.2 1)) hm h0 h1
    (continuous_sq4.comp ((continuous_apply 0).comp continuous_snd)).measurable
    (continuous_sq4.comp ((continuous_apply 1).comp continuous_snd)).measurable
    (fun _ => sq4_nonneg _) (fun _ => sq4_nonneg _)
    (continuous_unitTrace b hX.toRegulated r _ l).aestronglyMeasurable
    ((h l hl).congr (ae_of_all _ fun z => by simp only [unitGraph, Fin.prod_univ_two]))
  have hs (l) (t : ℝ × ℝ) (z : Vec × (Fin 2 → Vec)) :
      ((pairWeight X t * Real.exp (-(t.1 * sq4 (z.2 0) + t.2 * sq4 (z.2 1))) : ℝ) : ℂ) *
        unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l =
      (pairWeight X t : ℂ) * softWord b X r ![t.1,t.2] κ l z := by
    rw [softWord, Fin.sum_univ_two, ofReal_mul, mul_assoc]
    rfl
  simp only [hs] at key
  have ht : ∀ᵐ t ∂(volume.restrict quadrant : Measure (ℝ × ℝ)), ∀ l ∈ loopWords 2 r,
      Integrable fun z => (pairWeight X t : ℂ) * softWord b X r ![t.1,t.2] κ l z :=
    (Filter.eventually_all_finset _).mpr fun l hl => (key l hl).1.prod_right_ae
  have hI := integrable_finsetSum (μ := (volume.restrict quadrant : Measure (ℝ × ℝ)))
    (loopWords 2 r) fun l hl => (key l hl).1.integral_prod_left
  have e : (fun t : ℝ × ℝ => ∑ l ∈ loopWords 2 r, ∫ z, (pairWeight X t : ℂ) *
      softWord b X r ![t.1,t.2] κ l z) =ᵐ[volume.restrict quadrant]
      fun t => (pairWeight X t : ℂ) * ∫ z, loopIntegrandAt b X 2 r ![t.1,t.2] κ z := by
    filter_upwards [ht] with t ht
    rw [← integral_finsetSum _ ht, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [integrand_words, Finset.mul_sum]
  have hv : (∑ l ∈ loopWords 2 r, ∫ z, unitGraph b X r κ l z) =
      ∫ t in quadrant, (pairWeight X t : ℂ) * ∫ z, loopIntegrandAt b X 2 r ![t.1,t.2] κ z := by
    rw [← integral_congr_ae e, integral_finsetSum _ fun l hl =>
      (key l hl).1.integral_prod_left]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← (key l hl).2]
    simp only [unitGraph, Fin.prod_univ_two]
  have hc : (2 * (4 * Real.pi ^ 2) ^ 3 : ℝ) ≠ 0 := by positivity
  have hr (t : ℝ × ℝ) : ((pairWeight X t : ℂ) *
      ∫ z, loopIntegrandAt b X 2 r ![t.1,t.2] κ z).re =
      -(2 * (4 * Real.pi ^ 2) ^ 3) * (pairWeight X t * loopTensorAt b X 2 r ![t.1,t.2] κ) := by
    rw [re_ofReal_mul, loopTensorAt]
    simp only [Nat.factorial, Nat.reduceAdd, Nat.cast_ofNat, Nat.succ_eq_add_one, mul_one]
    field_simp
  have hJ := (hI.congr e).re
  constructor
  · refine (hJ.const_mul (-(2 * (4 * Real.pi ^ 2) ^ 3))⁻¹).congr (ae_of_all _ fun t => ?_)
    have := hr t
    simp only [RCLike.re_eq_complex_re, this]
    exact inv_mul_cancel_left₀ (neg_ne_zero.mpr hc) _
  · rw [hv, ← integral_const_mul]
    simp only [← hr]
    exact (integral_re (hI.congr e)).symm

/-- The loops with one photon, integrated over the photon parameter. -/
theorem single_integral (hX : Physical X) (r : ℕ) (κ : ℝ)
    (h : ∀ l ∈ loopWords 1 r, Integrable (unitGraph b X r κ l)) :
    IntegrableOn (fun a : ℝ => photonWeight X a * loopTensorAt b X 1 r ![a] κ) (Ioi 0) ∧
      (∑ l ∈ loopWords 1 r, ∫ z, unitGraph b X r κ l z).re =
        -((4 * Real.pi ^ 2) ^ 2) *
          ∫ a in Ioi 0, photonWeight X a * loopTensorAt b X 1 r ![a] κ := by
  have hm := hX.hm
  have h0 := hX.hγ
  have h1 : X.mγ < X.Λ := hX.hL
  have key (l) (hl : l ∈ loopWords 1 r) := one_photon (X := X) (ν := volume)
    (F := fun z : Vec × (Fin 1 → Vec) => unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l)
    (c := fun z => sq4 (z.2 0)) hm h0 h1
    (continuous_sq4.comp ((continuous_apply 0).comp continuous_snd)).measurable
    (fun _ => sq4_nonneg _)
    (continuous_unitTrace b hX.toRegulated r _ l).aestronglyMeasurable
    ((h l hl).congr (ae_of_all _ fun z => by simp only [unitGraph, Fin.prod_univ_one]))
  have hs (l) (a : ℝ) (z : Vec × (Fin 1 → Vec)) :
      ((photonWeight X a * Real.exp (-(a * sq4 (z.2 0))) : ℝ) : ℂ) *
        unitTrace b X r ![0, κ, 0, 0] z.1 z.2 l =
      (photonWeight X a : ℂ) * softWord b X r ![a] κ l z := by
    rw [softWord, Fin.sum_univ_one, ofReal_mul, mul_assoc]
    rfl
  simp only [hs] at key
  have ht : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))), ∀ l ∈ loopWords 1 r,
      Integrable fun z => (photonWeight X a : ℂ) * softWord b X r ![a] κ l z :=
    (Filter.eventually_all_finset _).mpr fun l hl => (key l hl).1.prod_right_ae
  have hI := integrable_finsetSum (μ := volume.restrict (Ioi (0 : ℝ)))
    (loopWords 1 r) fun l hl => (key l hl).1.integral_prod_left
  have e : (fun a : ℝ => ∑ l ∈ loopWords 1 r, ∫ z, (photonWeight X a : ℂ) *
      softWord b X r ![a] κ l z) =ᵐ[volume.restrict (Ioi 0)]
      fun a => (photonWeight X a : ℂ) * ∫ z, loopIntegrandAt b X 1 r ![a] κ z := by
    filter_upwards [ht] with t ht
    rw [← integral_finsetSum _ ht, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [integrand_words, Finset.mul_sum]
  have hv : (∑ l ∈ loopWords 1 r, ∫ z, unitGraph b X r κ l z) =
      ∫ a in Ioi 0, (photonWeight X a : ℂ) * ∫ z, loopIntegrandAt b X 1 r ![a] κ z := by
    rw [← integral_congr_ae e, integral_finsetSum _ fun l hl =>
      (key l hl).1.integral_prod_left]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← (key l hl).2]
    simp only [unitGraph, Fin.prod_univ_one]
  have hc : ((4 * Real.pi ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity
  have hr (a : ℝ) : ((photonWeight X a : ℂ) *
      ∫ z, loopIntegrandAt b X 1 r ![a] κ z).re =
      -((4 * Real.pi ^ 2) ^ 2) * (photonWeight X a * loopTensorAt b X 1 r ![a] κ) := by
    rw [re_ofReal_mul, loopTensorAt]
    simp only [Nat.factorial, Nat.reduceAdd, Nat.succ_eq_add_one, mul_one, Nat.cast_one]
    field_simp
  have hJ := (hI.congr e).re
  constructor
  · refine (hJ.const_mul (-((4 * Real.pi ^ 2) ^ 2))⁻¹).congr (ae_of_all _ fun t => ?_)
    have := hr t
    simp only [RCLike.re_eq_complex_re, this]
    exact inv_mul_cancel_left₀ (neg_ne_zero.mpr hc) _
  · rw [hv, ← integral_const_mul]
    simp only [← hr]
    exact (integral_re (hI.congr e)).symm

/-- The loops without photon. -/
theorem plain_integral (r : ℕ) (κ : ℝ)
    (h : ∀ l ∈ loopWords 0 r, Integrable (unitGraph b X r κ l)) :
    (∑ l ∈ loopWords 0 r, ∫ z, unitGraph b X r κ l z).re =
      -(4 * Real.pi ^ 2) * loopTensorAt b X 0 r ![] κ := by
  rw [← integral_finsetSum _ h, loopTensorAt]
  have e : (fun z => ∑ l ∈ loopWords 0 r, unitGraph b X r κ l z) =
      loopIntegrandAt b X 0 r ![] κ := by
    funext z
    rw [integrand_words]
    exact Finset.sum_congr rfl fun l _ => by simp [unitGraph, softWord]
  rw [e]
  simp only [Nat.factorial, zero_add, pow_one, Nat.cast_one, one_mul]
  field_simp

end
end QED.FourLoop.QuenchedLoop.Euclid
end
