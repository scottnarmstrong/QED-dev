/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkReps
public import QED.ChainProof.SetANestLRoute
import QED.ChainProof.SetANestVA

/-!
# A common momentum routing for the six set (d) representatives

The first two integration variables are the photon momenta entering the open line, and the
third is the fermion momentum on the closed loop immediately after the external vertex.
-/

public section

namespace QED.ChainProof.SetDNest

open scoped QED.TwoLoop.Enumeration

open QED.WickModel QED.TwoLoop.Routing QED.ChainProof.SetDLink QED.ChainProof.SetANest

/-- Fermion lines indexed by their heads, in the order 0, 1, 3, 4, 5, 6. -/
@[expose] def sdFermion (i : Fin 6) : Fin 6 → FermionLine (repSD i) :=
  ![⟨fvSD 0, by revert i; decide +kernel⟩, ⟨fvSD 1, by revert i; decide +kernel⟩,
    ⟨fvSD 3, by revert i; decide +kernel⟩, ⟨fvSD 4, by revert i; decide +kernel⟩,
    ⟨fvSD 5, by revert i; decide +kernel⟩, ⟨fvSD 6, by revert i; decide +kernel⟩]

/-- Photon lines indexed by their open-line ends. -/
@[expose] def sdPhoton (i : Fin 6) : Fin 3 → PhotonLine (repSD i) :=
  ![⟨psSD 0, by revert i; decide +kernel⟩, ⟨psSD 1, by revert i; decide +kernel⟩,
    ⟨psSD 2, by revert i; decide +kernel⟩]

theorem sdFermion_bijective (i : Fin 6) : Function.Bijective (sdFermion i) := by
  revert i
  decide +kernel

theorem sdPhoton_bijective (i : Fin 6) : Function.Bijective (sdPhoton i) := by
  revert i
  decide +kernel

/-- The order of the open-line photon labels at closed vertices 4, 5 and 6. -/
@[expose] def sdOrder (i : Fin 6) : Fin 3 → Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]] :
    Fin 6 → Fin 3 → Fin 3) i

/-- The three momenta absorbed on the open line. -/
@[expose] def sdAbsorbed (kext : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![ℓ 0, ℓ 1, kext - ℓ 0 - ℓ 1]

/-- AKN routing with the closed-line momentum leaving vertex 3 equal to `ℓ 2`. -/
@[expose] def sdMom (i : Fin 6) (p kext : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (f : Line (repSD i)) : Fin 4 → ℝ :=
  let a := sdAbsorbed kext ℓ
  match f.label with
  | 0 => p + kext - ℓ 0
  | 1 => p + a 2
  | 3 => ℓ 2 - kext
  | 4 => ℓ 2 - a (sdOrder i 2) - a (sdOrder i 1)
  | 5 => ℓ 2 - a (sdOrder i 2)
  | 6 => ℓ 2
  | 7 => -ℓ 0
  | 9 => -ℓ 1
  | _ => -a 2

private theorem sd_sum_line (i : Fin 6) {A : Type*} [AddCommMonoid A]
    (g : Line (repSD i) → A) :
    ∑ f, g f = ∑ j : Fin 6, g (.inl (sdFermion i j)) +
      ∑ j : Fin 3, g (.inr (sdPhoton i j)) := by
  rw [Fintype.sum_sum_type, ← (Equiv.ofBijective _ (sdFermion_bijective i)).sum_comp,
    ← (Equiv.ofBijective _ (sdPhoton_bijective i)).sum_comp]
  rfl

private theorem sd_ext (i : Fin 6) (v : Fin 7) :
    ((∃ t : Wick.FermionVertex _, t.1 = v ∧ (repSD i).1.1 (.inr t) = .inl 0) ↔ v = 2) ∧
    ((∃ a : Wick.PhotonSlot _, a.1 = v ∧ (repSD i).1.2 (.inl 0) = .inr a) ↔ v = 3) ∧
    ((∃ t : Wick.FermionVertex _, t.1 = v ∧ (repSD i).1.1 (.inl 0) = .inr t) ↔ v = 0) := by
  revert i v
  decide +kernel

private theorem sd_fermion_ends : ∀ (i : Fin 6) (j : Fin 6),
    (Line.ends (.inl (sdFermion i j) : Line (repSD i))) =
      (![1, 2, 4, 5, 6, 3] j, ![0, 1, 3, 4, 5, 6] j) := by
  decide +kernel

private theorem sd_photon_ends : ∀ (i : Fin 6) (j : Fin 3),
    (Line.ends (.inr (sdPhoton i j) : Line (repSD i))) =
      (j.castLE (by decide), partnersSD i j) := by
  decide +kernel

/-- The common routing satisfies momentum conservation at each vertex. -/
theorem isConserved_sdMom (i : Fin 6) {pOut pIn kIn : Fin 1 → Fin 4 → ℝ}
    (hmom : pOut 0 = pIn 0 + kIn 0) (ℓ : Fin 3 → Fin 4 → ℝ) :
    IsConserved (repSD i) pOut pIn kIn (sdMom i (pIn 0) (kIn 0) ℓ) := by
  intro v
  obtain ⟨x0, x1, x2⟩ := sd_ext i v
  rw [inflow, sd_sum_line, QED.TwoLoop.Insertion.externalMomentum_one_one, hmom]
  simp only [x0, x1, x2, Fin.sum_univ_six, Fin.sum_univ_three]
  simp only [sd_fermion_ends, sd_photon_ends]
  simp only [sdMom, sdFermion, sdPhoton, Line.label, fvSD, psSD, Wick.photonKey]
  fin_cases i <;> fin_cases v <;> simp [sdAbsorbed, sdOrder, partnersSD] <;> abel

private theorem sd_chord (i : Fin 6) (f : Line (repSD i)) :
    IsChord f ↔ f = .inl (sdFermion i 0) ∨ f = .inl (sdFermion i 1) ∨
      f = .inl (sdFermion i 2) := by
  revert i
  decide +kernel

private def sdMat : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; -1, -1, 0; 0, 0, 1]

private theorem sd_hchord (i : Fin 6) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (f : Line (repSD i)) (hf : IsChord f) :
    sdMom i p q ℓ f =
      chordMomentum ((fun j => ∑ r, sdMat j r • ℓ r) + ![p + q, p + q, -q]) f := by
  have hc0 : ∀ i : Fin 6, (Finset.univ.filter fun g : Line (repSD i) =>
      IsChord g ∧ g.label < (Line.label (.inl (sdFermion i 0) : Line (repSD i)))).card = 0 := by
    decide +kernel
  have hc1 : ∀ i : Fin 6, (Finset.univ.filter fun g : Line (repSD i) =>
      IsChord g ∧ g.label < (Line.label (.inl (sdFermion i 1) : Line (repSD i)))).card = 1 := by
    decide +kernel
  have hc2 : ∀ i : Fin 6, (Finset.univ.filter fun g : Line (repSD i) =>
      IsChord g ∧ g.label < (Line.label (.inl (sdFermion i 2) : Line (repSD i)))).card = 2 := by
    decide +kernel
  rcases (sd_chord i f).mp hf with rfl | rfl | rfl
  · rw [chordMomentum_eq_of_card _ _ 0 (hc0 i)]
    simp [sdMom, sdFermion, Line.label, fvSD, sdMat, Fin.sum_univ_three]
    abel
  · rw [chordMomentum_eq_of_card _ _ 1 (hc1 i)]
    simp [sdMom, sdAbsorbed, sdFermion, Line.label, fvSD, sdMat, Fin.sum_univ_three]
    abel
  · rw [chordMomentum_eq_of_card _ _ 2 (hc2 i)]
    simp [sdMom, sdFermion, Line.label, fvSD, sdMat, Fin.sum_univ_three, sub_eq_add_neg]

private theorem sdMat_det_unit : IsUnit sdMat.det := by
  rw [Matrix.det_fin_three]
  simp [sdMat]

/-- The model value on the common routing. -/
theorem contractionValue_repSD (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (i : Fin 6) (p' p : Fin 4 → ℝ)
    (α β μ : Fin 4) :
    Graded.contractionValue P Φ D (repSD i) 0 (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => α) (fun _ => β) (fun _ => μ) =
      QED.TwoLoop.jointEnergyFirstIntegral 3 fun ℓ =>
        QED.ChainProof.SetANest.routedIntegrand P Φ D (repSD i) 0 3 (fun _ => p)
          (fun _ => p' - p) (sdMom i p (p' - p) ℓ) (fun _ => α) (fun _ => β) (fun _ => μ) := by
  refine contractionValue_eq_of_routing P Φ D (repSD i) 0 (repSD_loopCount i) _
    (isConserved_sdMom i (by abel)) sdMat sdMat_det_unit
    ![p + (p' - p), p + (p' - p), -(p' - p)]
    (sd_hchord i p (p' - p)) _ _ _

/-- The two energy-first integrability conditions pass to the common routing. -/
theorem sd_jointIntegrable_of_frozen (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (i : Fin 6)
    (p' p : Fin 4 → ℝ) (α β μ : Fin 4)
    (hJ : QED.TwoLoop.jointEnergyFirstIntegrable (loopCount (repSD i)) fun ℓ =>
      routedIntegrand P Φ D (repSD i) 0 (loopCount (repSD i)) (fun _ => p) (fun _ => p' - p)
        (lineMomentum₂ (repSD i) (fun _ => p') (fun _ => p) (fun _ => p' - p) ℓ)
        (fun _ => α) (fun _ => β) (fun _ => μ)) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3 fun ℓ =>
      routedIntegrand P Φ D (repSD i) 0 3 (fun _ => p) (fun _ => p' - p)
        (sdMom i p (p' - p) ℓ) (fun _ => α) (fun _ => β) (fun _ => μ) := by
  have hp : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 +
      (fun _ : Fin 1 => p' - p) 0 := by
    change p' = p + (p' - p)
    abel
  refine jointEnergyFirstIntegrable_of_routing P Φ D (repSD i) 0 (repSD_loopCount i)
    (pOut := fun _ => p') (pIn := fun _ => p) (kIn := fun _ => p' - p)
    (sdMom i p (p' - p)) (isConserved_sdMom i hp) sdMat sdMat_det_unit
    ![p + (p' - p), p + (p' - p), -(p' - p)] (sd_hchord i p (p' - p))
    (fun _ => α) (fun _ => β) (fun _ => μ) ?_
  exact hJ

end QED.ChainProof.SetDNest

end
