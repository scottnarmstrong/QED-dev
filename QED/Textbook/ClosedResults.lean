/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedAssembly
public import QED.Textbook.ClosedShift
public import QED.Textbook.InsertMain

/-!
# All-order vanishing and the next renormalization level from zero-transfer insertion
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.Numerical.Level QED.PowerCounting QED.LeptonFamilies QED.Textbook.Insertion
open QED.GradedProof.Bridge
open scoped Classical

namespace QED.Textbook

noncomputable section

/-- On the undisplaced imaginary-energy contour, differentiation of a
Pauli–Villars-summed one-photon amplitude along a closed fermion cycle,
multiplied by minus the charge, gives the ordinary and contact insertions
of a photon with the fixed component 2. This component is enough for the
vacuum polarization at zero momentum, by covariance (`closed_photon_origin`).
The derivative is absolutely integrable and its full loop integral is zero. -/
theorem closed_onePhoton_cycle_derivative {P : Params} {D : Ct}
    {N m : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 1 κ} {g : Grading κ}
    (hp : Regulated P) (hD : BlockedBelow D leptonRep (m+1))
    (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1)
    (z : ClosedLoop C) (μ : Fin 1 → Fin 4) :
    ∃ d : Loops (n C),
      (∀ x, HasDerivAt (fun s : ℝ => -(P.e : ℂ) *
        amplitude P (electronFlavors P) D g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 (x+s • d)) 0)
        (lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 x) 2 (some z) +
        contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 x) 2 (some z)) 0) ∧
      Integrable (fun x =>
        lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 x) 2 (some z) +
        contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 x) 2 (some z)) ∧
      (∫ x, lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
        (imaginaryLines 0 0 0 C 0 x) 2 (some z) +
        contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
          (imaginaryLines 0 0 0 C 0 x) 2 (some z)) = 0 := by
  obtain ⟨d, hd⟩ := closed_shift_of_routing (C := C) cycle_routing z
  have hl := closed_lineInsertions_integrable hp hD hc hg marked_density_correspondence μ z
  have ht := closed_contactInsertions_integrable hp hD hc hg marked_density_correspondence μ z
  refine ⟨d, ?_, hl.add ht, closed_cycle_zero hp hD hc (by omega) pointwise_insertion
    z μ d hd hl ht⟩
  intro x
  have hh := pointwise_insertion P (electronFlavors P) D C g 0 0 ![] ![] μ
    (imaginaryLines 0 0 0 C 0 x) 2 (some z) hp.he (closed_fermion_no_pole hp x)
  have he (s : ℝ) : shiftIncoming C (some z) 0 2 s = 0 := by
    funext i
    exact i.elim0
  simpa only [hd, he] using hh

private theorem marked_cancel (P : Params) (hp : Regulated P)
    (D : Ct) (m : ℕ) (hD : BlockedBelow D leptonRep (m+1))
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 1 κ) (g : Grading κ)
    (hc : IsOnePI C) (hg : gradedOrder κ g = 2*m+1) :
    integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true false +
      integratedInsertions P (electronFlavors P) D C g 0 0 0 ![] ![] ![2] 2 true true = 0 := by
  have hl (z : ClosedLoop C) :=
    closed_lineInsertions_integrable hp hD hc hg marked_density_correspondence ![2] z
  have ht (z : ClosedLoop C) :=
    closed_contactInsertions_integrable hp hD hc hg marked_density_correspondence ![2] z
  have hs (z : ClosedLoop C) := closed_shift_of_routing (C := C) cycle_routing z
  have hz := closed_cycles_zero hp hD hc (by omega : gradedOrder κ g < 2*(m+1+1))
    (pointwise_insertion (F := Fields) (κ := κ)) ![2] hs hl ht
  have he (x : Loops (n C)) : imaginaryMomenta C 0 0 0 0 x =
      imaginaryLines 0 0 0 C 0 x := rfl
  unfold integratedInsertions
  simp only [Bool.false_eq_true, ite_false, ite_true, integral_const_mul, he]
  rw [← mul_add, ← mul_add, hz, mul_zero, mul_zero]

private theorem origin_partition (P : Params) (hp : Regulated P)
    (D : Ct) (m : ℕ) (hD : BlockedBelow D leptonRep (m+1)) :
    photonLimit P (electronFlavors P) D (m+1) 0 2 2 =
      (1 / Complex.I) * (closedOrdinary P D m + ∑ j ∈ Finset.range m,
        countertermPart P (electronFlavors P) D (2*(m+1)) j true 0 0 0 ![] ![] ![2] 2) := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hq : (Fin.snoc (0 : Fin 1 → Vec) (0 : Vec) : Fin 2 → Vec) = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ j
  have hU : Unshifted P (electronFlavors P) 0 2 (2*(m+1)) 0 0 (Fin.snoc 0 0) := by
    rw [hq]
    exact fun _ _ _ _ => closed_lineClear hp
  have hblocked : BlockedBelow D leptonRep (2*(m+1)/2) := by
    simpa only [show 2*(m+1)/2 = m+1 by omega] using hD
  have hi := probe_partition P (electronFlavors P) D leptonRep (2*(m+1))
    0 0 0 ![] ![] ![2] 2 hA.toBlocks hblocked hU (by simp)
  have hfull := closed_fullOrdinary_eq P (electronFlavors P) D (2*(m+1)) ![2] 2
  have hopen := closed_fullOrdinary_open_zero P (electronFlavors P) D (2*(m+1)) ![2] 2
  have hct (j : ℕ) := closed_counterterm_open_zero P (electronFlavors P) D (2*(m+1)) j ![2] 2
  rw [show (2*(m+1)-1)/2 = m by omega, hfull, hopen, add_zero] at hi
  simp only [hct, add_zero] at hi
  have hq' : (Fin.snoc (0 : Fin 1 → Vec) (0 : Vec) : Fin 2 → Vec) = ![(0 : Vec), -0] := by
    rw [hq]
    funext i
    fin_cases i <;> simp
  have hμ : (Fin.snoc (![2] : Fin 1 → Fin 4) (2 : Fin 4) : Fin 2 → Fin 4) =
      ![2, 2] := by decide
  let W (p : Fin 0 → Vec) (q : Fin 2 → Vec) (μ : Fin 2 → Fin 4) :=
    limitPart P (electronFlavors P) D 0 2 (2*(m+1)) p p q ![] ![] μ
  have hp0 : (![] : Fin 0 → Vec) = 0 := Subsingleton.elim _ _
  have heq : W ![] ![(0 : Vec), -0] ![2, 2] =
      W 0 (Fin.snoc 0 0) (Fin.snoc ![2] 2) := by
    rw [← hq', ← hμ, hp0]
  have hmain : photonLimit P (electronFlavors P) D (m+1) 0 2 2 =
      (1 / Complex.I) * W 0 (Fin.snoc 0 0) (Fin.snoc ![2] 2) :=
    congrArg ((1 / Complex.I) * ·) heq
  rw [hmain]
  exact congrArg ((1 / Complex.I) * ·) hi

/-- For regulated parameters and at every charge order e^(2k), the vacuum
polarization at zero external momentum is zero, assuming shared fermion
counterterms in the electron Pauli–Villars block below level k. -/
theorem closed_vacuum_polarization_zero
    (P : Params) (hp : Regulated P) (D : Ct) (k : ℕ)
    (hD : BlockedBelow D leptonRep k) (μ ν : Fin 4) :
    photonLimit P (electronFlavors P) D k 0 μ ν = 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  apply closed_photon_origin hA hD
  apply closed_origin_localize hp hD
  intro E hE
  cases k with
  | zero => exact closed_photon_degree_zero P (electronFlavors P) E 0 2 2
  | succ m =>
    exact closed_vacuum_of_insertions hp hE ordinary_insertion
      contact_insertion counterterm_bookkeeping
      (fun C g l hc hg => marked_cancel P hp E l (hE _) C g hc hg)
      (fun l => origin_partition P hp E l (hE _)) m

/-- For the vacuum polarization of every charge order at zero external
momentum, the regulated amplitudes tend to zero as the prescription
is removed, when the coefficients below the required level are shared. -/
theorem closed_vacuumPolarization_tendsto_zero
    (P : Params) (hp : Regulated P) (D : Ct) (k : ℕ)
    (hD : BlockedBelow D leptonRep k) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (electronFlavors P) D k 0 μ ν)
      (𝓝[>] 0) (𝓝 0) := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hz : -(lightRadius P)^2 < QED.Minkowski.dot (0 : Vec) 0 := by
    simpa [QED.Minkowski.dot_eq] using neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have ht := photonLimit_tendsto hA hD hz μ ν
  rw [closed_vacuum_polarization_zero P hp D k hD μ ν] at ht
  exact ht

/-- The order-e⁸ vacuum polarization with counterterm level three cleared
vanishes at zero momentum when the coefficients are renormalized through e⁶. -/
theorem renormFour_photon_origin
    (P : Params) (hp : Regulated P) (D : Ct)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    photonLimit P (electronFlavors P) (cleared D 3) 4 0 2 2 = 0 := by
  have hD : BlockedBelow D leptonRep 3 := hd.1
  exact closed_vacuum_polarization_zero P hp (cleared D 3) 4 hD.cleared 2 2

/-- With level three cleared, the order-e⁸ vacuum polarization at zero
external momentum tends to zero when the prescription is removed. -/
theorem renormFour_photon_origin_tendsto
    (P : Params) (hp : Regulated P) (D : Ct)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (electronFlavors P)
      (cleared D 3) 4 0 2 2) (𝓝[>] 0) (𝓝 0) := by
  have hD : BlockedBelow D leptonRep 3 := hd.1
  exact closed_vacuumPolarization_tendsto_zero P hp (cleared D 3) 4 hD.cleared 2 2

/-- Through order e⁸ the counterterm extension of any solution through e⁶
exists and is unique at level three. -/
theorem renormFour_existsUnique
    (P : Params) (hp : Regulated P) (D : Ct)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    ∃! z : Coeffs Fields,
      IsRenormalizedThrough P (electronFlavors P) (D.withLevel 3 z.1 z.2) leptonRep 4 :=
  renormFour_of_origin hp hd (renormFour_photon_origin P hp D hd)

/-- Every set of counterterms renormalized through e⁶ extends through e⁸,
agreeing below level three; any two such extensions agree below level four. -/
theorem renormFour_exists_agree
    (P : Params) (hp : Regulated P) (D : Ct)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3) :
    ∃ E : Ct, Agree D E 3 ∧
      IsRenormalizedThrough P (electronFlavors P) E leptonRep 4 ∧
      ∀ G : Ct, Agree D G 3 →
        IsRenormalizedThrough P (electronFlavors P) G leptonRep 4 → Agree E G 4 :=
  closed_extension_agree hp hd (renormFour_photon_origin P hp D hd)

/-- At any positive previous renormalization level, the existing solution has
a unique extension at the next counterterm level. -/
theorem closed_existsUnique_next
    (P : Params) (hp : Regulated P) (D : Ct) (k : ℕ)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep (k+1)) :
    ∃! z : Coeffs Fields,
      IsRenormalizedThrough P (electronFlavors P) (D.withLevel (k+1) z.1 z.2)
        leptonRep (k+2) := by
  have hD : BlockedBelow D leptonRep (k+1) := hd.1
  exact closed_extension hp hd
    (closed_vacuum_polarization_zero P hp (cleared D (k+1)) (k+2) hD.cleared 2 2)

/-- For regulated parameters, counterterms satisfying the on-shell and charge
conditions exist through every finite level. -/
theorem closed_renormalized_all
    (P : Params) (hp : Regulated P) (k : ℕ) :
    ∃ D : Ct, IsRenormalizedThrough P (electronFlavors P) D leptonRep k :=
  closed_all_levels hp (fun D m hb => closed_vacuum_polarization_zero P hp D m hb 2 2) k

end

end QED.Textbook

end
