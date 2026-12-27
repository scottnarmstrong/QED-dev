/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadPieces
public import QED.FourLoop.SetFour.LoopChordWords
import QED.FourLoop.SetFour.LoopIntegrals
import QED.TotalProof.LblWordDirac

/-!
# Group IV(b): the integral over the inner photon in a loop with five sites

* `integral_inner`: at fixed line momenta the fifteen graphs with an inner photon, integrated over
  its momentum, are the renormalized loop and the mass insertions with `massOne s`. The terms with
  `fieldLoop` of the five lines cancel those of the five sites;
* `integral_five`: the same with the integral over the loop momentum. The graphs `turnFive` are
  taken at the momenta `L + l` and `-l`, which does not change the integral;
* `radTensor_eq_of`: the renormalized tensor at the parameter `s` is the integral of `radRing`, if
  the fifteen graphs converge absolutely.
-/

public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### A loop as a function of one matrix -/

private theorem slot {f : Mat → ℂ} (X Y : Mat) (h : ∀ A, f A = trace (X * (A * Y))) :
    ∃ K, ∀ A, f A = trace (A * K) :=
  ⟨Y * X, fun A => by rw [h, trace_mul_comm, Matrix.mul_assoc]⟩

private theorem slot_line (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five N (Function.update S j A) = trace (A * K) := by
  fin_cases j
  · refine slot (N 0) (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1) (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2) (N 3 * S 3 * (N 4 * S 4)) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3) (N 4 * S 4) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3 * N 4) 1 fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]

private theorem slot_site (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five (Function.update N j A) S = trace (A * K) := by
  fin_cases j
  · refine slot 1 (S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0) (S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1) (S 2 * (N 3 * S 3 * (N 4 * S 4))) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2) (S 3 * (N 4 * S 4)) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]
  · refine slot (N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3) (S 4) fun A => ?_
    simp [five_eq, Function.update, Matrix.mul_assoc]

private theorem ne_next : ∀ j : Fin 5, j ≠ j + 1 := by decide

private theorem slot_pair (N S : Fin 5 → Mat) (j : Fin 5) :
    ∃ K, ∀ A, five (Function.update (Function.update N j A) (j + 1) 1) S = trace (A * K) := by
  obtain ⟨K, h⟩ := slot_site (Function.update N (j + 1) 1) S j
  refine ⟨K, fun A => ?_⟩
  rw [← h, Function.update_comm (ne_next j)]

/-- The inner photon around two sites as one matrix. -/
private theorem pair_move (N S : Fin 5 → Mat) (G X Y Z : Mat) (j : Fin 5) :
    five (Function.update (Function.update N j (G * X * N j)) (j + 1) (N (j + 1) * Z * G))
        (Function.update S j Y) =
      five (Function.update (Function.update N j (G * X * N j * Y * N (j + 1) * Z * G)) (j + 1) 1)
        (Function.update S j 1) := by
  fin_cases j
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · simp [five_eq, Function.update, Matrix.mul_assoc]
  · have h := trace_mul_comm (N 0 * Z * G)
      (S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (G * X * N 4 * Y)))))
    simpa [five_eq, Function.update, Matrix.mul_assoc] using h

private theorem pairFive_eq (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    pairFive (fun i => gammaE (m i)) P l j =
      five (Function.update (Function.update (fun i => gammaE (m i)) j
        (pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1)) l)) (j + 1) 1)
        (Function.update (props P) j 1) := by
  obtain ⟨K, h⟩ := slot_pair (fun i => gammaE (m i)) (Function.update (props P) j 1) j
  rw [h, pairInt, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← h]
  exact pair_move (fun i => gammaE (m i)) (props P) (gammaE ν) _ _ _ j

/-! ### The integral over the inner photon -/

private theorem mean_trace {s : ℝ} (hs : 0 < s) {A : E4 → Mat} (hA : Tame A) (K : Mat) :
    Integrable (fun l => (gaussE s l : ℂ) * trace (A l * K)) ∧
      ∫ l, (gaussE s l : ℂ) * trace (A l * K) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * trace (innerMean s A * K) := by
  have e (l : E4) : (gaussE s l : ℂ) * trace (A l * K) =
      ∑ i, ∑ j, (gaussE s l : ℂ) * A l i j * K j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have hi (i j : Fin 4) : Integrable fun l => (gaussE s l : ℂ) * A l i j * K j i :=
    (hA.integrable hs i j).mul_const _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [integral_mul_const, innerMean, Matrix.of_apply, mul_assoc _ _ (K j i), ← mul_assoc,
    mul_inv_cancel₀ hp, one_mul]

private theorem mul_prop (p : E4) : (1 + slashE (castE p)) * propE p = 1 := by
  have hq : ((sqE p + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := sqE_nonneg p; positivity)
  have hsq : slashE (castE p) * slashE (castE p) = -((sqE p : ℝ) : ℂ) • (1 : Mat) := by
    rw [Word.slashE_sq]; congr 2; simp [castE, sqE]
  have h : (1 + slashE (castE p)) * numE 1 (castE p) = ((sqE p + 1 : ℝ) : ℂ) • (1 : Mat) := by
    have h1 : (1 + slashE (castE p)) * numE 1 (castE p) =
        1 - slashE (castE p) * slashE (castE p) := by
      simp only [numE, Complex.ofReal_one, one_smul]
      noncomm_ring
    rw [h1, hsq]
    push_cast
    module
  rw [propE, mul_smul_comm, h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- **The integral over the inner photon** at fixed momenta of the five lines. -/
theorem integral_inner {s : ℝ} (hs : 0 < s) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) :
    ∫ l, (gaussE s l : ℂ) * chordFive (fun i => gammaE (m i)) P l =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
        (radFive s m P + (massOne s : ℂ) * massFive (fun i => gammaE (m i)) P) := by
  set N : Fin 5 → Mat := fun i => gammaE (m i) with hN
  set c : ℂ := ((4 * Real.pi ^ 2 : ℝ) : ℂ) with hc
  -- the self-energy on the line `j`
  have h1 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) * selfFive N P l j) ∧
      ∫ l, (gaussE s l : ℂ) * selfFive N P l j = c * (selfRad s m P j +
        (fieldLoop s : ℂ) * five N (props P) + (massLoop s : ℂ) *
          five N (Function.update (props P) j (propE (P j) * propE (P j)))) := by
    obtain ⟨K, h⟩ := slot_line N (props P) j
    have e (A : Mat) : five N (Function.update (props P) j (propE (P j) * A * propE (P j))) =
        trace (A * (propE (P j) * K * propE (P j))) := by
      rw [h, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hm := mean_trace hs (tame_selfE (P j)) (propE (P j) * K * propE (P j))
    simp only [← e] at hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have hd : innerMean s (selfE (P j)) = selfRen s (P j) +
        (fieldLoop s : ℂ) • (1 + slashE (castE (P j))) + (massLoop s : ℂ) • (1 : Mat) := by
      rw [selfRen]; abel
    have e1 : five N (props P) = trace ((1 + slashE (castE (P j))) *
        (propE (P j) * K * propE (P j))) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, mul_prop, Matrix.one_mul, trace_mul_comm, ← h]
      congr 1
      exact (Function.update_eq_self j (props P)).symm
    have e2 : five N (Function.update (props P) j (propE (P j) * propE (P j))) =
        trace ((1 : Mat) * (propE (P j) * K * propE (P j))) := by
      rw [← e, Matrix.mul_one]
    rw [e, hd, e1, e2, selfRad, e]
    simp only [add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul, hc]
  -- the vertex correction at the site `j`
  have h2 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) * vertFive N P l j) ∧
      ∫ l, (gaussE s l : ℂ) * vertFive N P l j = c * (vertRad s m P j -
        (fieldLoop s : ℂ) * five N (props P)) := by
    obtain ⟨K, h⟩ := slot_site N (props P) j
    have hm := mean_trace hs (tame_vertE (m j) (P (j - 1)) (P j)) K
    simp only [← h] at hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have hd : innerMean s (vertE (gammaE (m j)) (P (j - 1)) (P j)) =
        vertRen s (m j) (P (j - 1)) (P j) - (fieldLoop s : ℂ) • gammaE (m j) := by
      rw [vertRen]; abel
    have e1 : five N (props P) = trace (gammaE (m j) * K) := by
      rw [← h]
      congr 1
      exact (Function.update_eq_self j N).symm
    rw [h, hd, e1, vertRad, h]
    simp only [sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, hc]
  -- the inner photon around two sites
  have h3 (j : Fin 5) : Integrable (fun l => (gaussE s l : ℂ) * pairFive N P l j) ∧
      ∫ l, (gaussE s l : ℂ) * pairFive N P l j = c * pairRad s m P j := by
    obtain ⟨K, h⟩ := slot_pair N (Function.update (props P) j 1) j
    have hm := mean_trace hs (tame_pairInt (m j) (m (j + 1)) (P (j - 1)) (P j) (P (j + 1))) K
    simp only [← h] at hm
    simp only [hN, pairFive_eq]
    exact ⟨hm.1, hm.2⟩
  have h4 (j : Fin 5) : Integrable fun l =>
      (gaussE s l : ℂ) * (selfFive N P l j + vertFive N P l j + pairFive N P l j) := by
    simp only [mul_add]
    exact ((h1 j).1.add (h2 j).1).add (h3 j).1
  simp only [chordFive, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => h4 j]
  have h5 (j : Fin 5) : ∫ l, (gaussE s l : ℂ) *
      (selfFive N P l j + vertFive N P l j + pairFive N P l j) =
        c * (selfRad s m P j + vertRad s m P j + pairRad s m P j) + c * (massLoop s : ℂ) *
          five N (Function.update (props P) j (propE (P j) * propE (P j))) := by
    simp only [mul_add]
    rw [integral_add ((h1 j).1.fun_add (h2 j).1) (h3 j).1, integral_add (h1 j).1 (h2 j).1,
      (h1 j).2, (h2 j).2, (h3 j).2]
    ring
  simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [radFive, massFive, massRen, ← hN]
  simp only [Finset.sum_add_distrib]
  push_cast
  ring

/-! ### The integral over both momenta -/

private def turn (x : E4 × E4) : E4 × E4 := (x.1 + x.2, -x.2)

private theorem turn_turn : Function.Involutive turn := fun x => by simp [turn]

private theorem turn_measure : MeasurePreserving turn (volume : Measure (E4 × E4)) volume := by
  have h1 := shear (ν := (volume : Measure E4)) measurable_id
  have h2 := (MeasurePreserving.id (volume : Measure E4)).prod
    (Measure.measurePreserving_neg (volume : Measure E4))
  exact h2.comp h1

private theorem turn_embedding : MeasurableEmbedding turn :=
  (MeasurableEquiv.ofInvolutive turn turn_turn turn_measure.measurable).measurableEmbedding

/-- The integral of the fifteen graphs over both momenta. -/
theorem integral_five {s : ℝ} (hs : 0 < s) (m : Fin 5 → Fin 4) (q : Fin 5 → E4)
    (h1 : ∀ j, Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      selfFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j)
    (h2 : ∀ j, Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      vertFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j)
    (h3 : ∀ j, Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      pairFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j) :
    Integrable (fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      (stayFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 +
        turnFive (fun i => gammaE (m i)) (fun i => x.1 + x.2 + q i) (-x.2))) ∧
    ∫ x : E4 × E4, (gaussE s x.2 : ℂ) *
      (stayFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 +
        turnFive (fun i => gammaE (m i)) (fun i => x.1 + x.2 + q i) (-x.2)) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * ∫ L : E4, (radFive s m (fun i => L + q i) +
        (massOne s : ℂ) * massFive (fun i => gammaE (m i)) fun i => L + q i) := by
  set N : Fin 5 → Mat := fun i => gammaE (m i) with hN
  have hstay : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      stayFive N (fun i => x.1 + q i) x.2 := by
    simp only [stayFive, mul_add, Finset.mul_sum]
    exact ((integrable_finsetSum _ fun j _ => h1 j).add
      ((((h2 1).add (h2 2)).add (h2 3)).add (h2 4))).add (((h3 1).add (h3 2)).add (h3 3))
  have hturn : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      turnFive N (fun i => x.1 + q i) x.2 := by
    simp only [turnFive, mul_add]
    exact ((h2 0).add (h3 0)).add (h3 4)
  have e (x : E4 × E4) : (gaussE s x.2 : ℂ) * turnFive N (fun i => x.1 + x.2 + q i) (-x.2) =
      (fun x : E4 × E4 => (gaussE s x.2 : ℂ) * turnFive N (fun i => x.1 + q i) x.2) (turn x) := by
    simp only [turn, gaussE_neg]
  have hturn' : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      turnFive N (fun i => x.1 + x.2 + q i) (-x.2) := by
    simp only [e]
    exact (turn_measure.integrable_comp_emb turn_embedding).2 hturn
  have hsum (x : E4 × E4) : (gaussE s x.2 : ℂ) * stayFive N (fun i => x.1 + q i) x.2 +
      (gaussE s x.2 : ℂ) * turnFive N (fun i => x.1 + q i) x.2 =
        (gaussE s x.2 : ℂ) * chordFive N (fun i => x.1 + q i) x.2 := by
    rw [← mul_add, chordFive_eq]
  have hchord : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
      chordFive N (fun i => x.1 + q i) x.2 := by
    simp only [← hsum]
    exact hstay.add hturn
  simp only [mul_add ((gaussE s _ : ℝ) : ℂ)]
  refine ⟨hstay.add hturn', ?_⟩
  rw [integral_add hstay hturn']
  simp only [e]
  rw [turn_measure.integral_comp turn_embedding
    (fun x : E4 × E4 => (gaussE s x.2 : ℂ) * turnFive N (fun i => x.1 + q i) x.2),
    ← integral_add hstay hturn]
  simp only [hsum]
  rw [Measure.volume_eq_prod, integral_prod _ hchord, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun L => integral_inner hs m fun i => L + q i)

/-! ### The tensor -/

private theorem mass_bounds : ∃ K, LoopBounds K fun m => massFive fun i => gammaE (m i) := by
  obtain ⟨K, _, h⟩ := near_mass
  exact ⟨K, measurable_massFive, h⟩

private theorem rad_bounds {s : ℝ} (hs : 0 < s) : ∃ K, LoopBounds K (radFive s) := by
  obtain ⟨C, hC, hP⟩ := exists_pieceBounds
  obtain ⟨K, _, h⟩ := near_rad hC
  exact ⟨K * radWeight s, measurable_radFive s, h _ s (radWeight_nonneg hs) (hP s hs)⟩

/-- **The renormalized tensor as one integral over the loop momentum.** The self-energy and the
vertex corrections occur only in their renormalized form, and of the mass counterterm only the
difference `massRen s` is left. The absolute convergence of the fifteen graphs is a hypothesis. -/
theorem radTensor_eq_of {s : ℝ} (hs : 0 < s)
    (h1 : ∀ (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (j : Fin 5), Integrable fun x : E4 × E4 =>
      (gaussE s x.2 : ℂ) * selfFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j)
    (h2 : ∀ (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (j : Fin 5), Integrable fun x : E4 × E4 =>
      (gaussE s x.2 : ℂ) * vertFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j)
    (h3 : ∀ (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (j : Fin 5), Integrable fun x : E4 × E4 =>
      (gaussE s x.2 : ℂ) * pairFive (fun i => gammaE (m i)) (fun i => x.1 + q i) x.2 j)
    (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    radTensor s k₁ k₃ a u ρ =
      ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ L, radRing s k₁ k₃ L a u ρ := by
  obtain ⟨K₁, b₁⟩ := mass_bounds
  obtain ⟨K₂, b₂⟩ := rad_bounds hs
  have key (i : Fin 6) (t : Fin 4) := integral_five hs (wordSite i t a u ρ) (wordMom i t k₁ k₃)
    (h1 _ _) (h2 _ _) (h3 _ _)
  have hchord : ∫ x : E4 × E4, (Real.exp (-s * sqE x.2) : ℂ) * chordRing k₁ k₃ x.1 x.2 a u ρ =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * ((∫ L, wordSum (radFive s) k₁ k₃ L a u ρ) +
        (massOne s : ℂ) *
          ∫ L, wordSum (fun m => massFive fun i => gammaE (m i)) k₁ k₃ L a u ρ) := by
    have hg (l : E4) : Real.exp (-s * sqE l) = gaussE s l := rfl
    simp only [hg, chordRing_eq, Finset.mul_sum, mul_left_comm _ (wordCoeff _ _)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => (key i t).1.const_mul _,
      b₂.integral_wordSum, b₁.integral_wordSum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun t _ => (key i t).1.const_mul _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_const_mul]
    refine (congrArg (wordCoeff i t * ·) (key i t).2).trans ?_
    rw [integral_add (b₂.integrable _ _) ((b₁.integrable _ _).const_mul _), integral_const_mul]
    ring
  have hmass : ∫ L, massRing k₁ k₃ L a u ρ =
      ∫ L, wordSum (fun m => massFive fun i => gammaE (m i)) k₁ k₃ L a u ρ := by
    simp only [massRing_eq]
    rfl
  have hr : ∫ L, radRing s k₁ k₃ L a u ρ = ∫ L, wordSum (radFive s) k₁ k₃ L a u ρ := rfl
  rw [radTensor, chordTensor, massTensor, hchord, hmass, hr]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

end QED.FourLoop.LoopB

end
