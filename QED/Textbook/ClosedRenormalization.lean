/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Counterterms
public import QED.Frozen.FourLoop.ElectronFlavors

/-!
# Renormalization from the vanishing of vacuum polarization at the origin
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.PowerCounting QED.PowerCounting.Source QED.Numerical.Level
open QED.LeptonFamilies QED.GradedProof QED.GradedProof.RPi4
open QED.Minkowski (dot)
open scoped Classical ComplexConjugate

namespace QED.Textbook

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {k : ℕ}

/-- If the limit of the vacuum polarization vanishes in component 22 at zero momentum,
its whole tensor on the light cone has the form b p^μ p^ν, with a single real b. -/
theorem closed_photonData (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hz : photonLimit P Φ D k 0 2 2 = 0) : ∃ b, PhotonData P Φ D k b := by
  have hr := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have hn : dot SE2.nullVec SE2.nullVec = 0 := SE2.dot_nullVec
  obtain ⟨b, hb⟩ := Complex.conj_eq_iff_real.mp
    (photonLimit_conj hA hD (p := SE2.nullVec) (by rwa [hn]) 0 0)
  refine ⟨b, fun p hq μ ν => ?_⟩
  have h := on_null (photonLimit_covariant hA hD) hr
    (photonLimit_continuous hA hD _ 2 2) hz hq μ ν
  rw [hb] at h
  rw [Complex.ofReal_mul, ← h]
  exact photonLimit_tendsto hA hD (by rwa [hq]) μ ν

/-- Vanishing at zero momentum in component 22 forces every component of the limiting
vacuum polarization at zero momentum to vanish. -/
theorem closed_photon_origin (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hz : photonLimit P Φ D k 0 2 2 = 0) (μ ν : Fin 4) :
    photonLimit P Φ D k 0 μ ν = 0 := by
  have hr := neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have h := on_null (photonLimit_covariant hA hD) hr
    (photonLimit_continuous hA hD _ 2 2) hz (p := 0) (by simp [dot]) μ ν
  simpa using h

/-- At any order the real mass, field, charge and photon readings for the next
renormalization level exist if the vacuum polarization vanishes at the origin. -/
theorem closed_inputs (hA : Admissible P Φ rep) (hD : BlockedBelow D rep k)
    (hz : photonLimit P Φ (cleared D k) (k+1) 0 2 2 = 0) :
    ∃ u, Inputs P Φ D rep k u := by
  choose s a hs using fun f => selfData_exists hA hD.cleared f
  choose c hc using fun f => chargeData_exists hA hD.cleared f
  obtain ⟨b, hb⟩ := closed_photonData hA hD.cleared hz
  exact ⟨⟨s, a, c, b⟩, fun f _ => ⟨hs f, hc f⟩, hb⟩

/-- For the electron and its two Pauli–Villars regulators, a renormalized set of
counterterms through order e^(2(k+1)) extends uniquely at the next level if
the next vacuum polarization, with that level cleared, vanishes at zero momentum. -/
theorem closed_extension {D : Ct} (hp : Regulated P)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep (k+1))
    (hz : photonLimit P (electronFlavors P) (cleared D (k+1)) (k+2) 0 2 2 = 0) :
    ∃! z : Coeffs Fields,
      IsRenormalizedThrough P (electronFlavors P) (D.withLevel (k+1) z.1 z.2)
        leptonRep (k+2) :=
  (extension_iff (k := k) hp.he hp.fixed leptonRep_idem hd).mpr
    (closed_inputs (admissible_one hp) hd.1 hz)

/-- An extension exists agreeing with the old coefficients below level k+1,
and any two such extensions agree also at level k+1, provided the cleared
photon origin value of order e^(2(k+2)) vanishes. -/
theorem closed_extension_agree {D : Ct} (hp : Regulated P)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep (k+1))
    (hz : photonLimit P (electronFlavors P) (cleared D (k+1)) (k+2) 0 2 2 = 0) :
    ∃ E : Ct, Agree D E (k+1) ∧
      IsRenormalizedThrough P (electronFlavors P) E leptonRep (k+2) ∧
      ∀ G : Ct, Agree D G (k+1) →
        IsRenormalizedThrough P (electronFlavors P) G leptonRep (k+2) → Agree E G (k+2) := by
  obtain ⟨z, hz, hu⟩ := closed_extension hp hd hz
  let E := replaceAt D (k+1) z
  refine ⟨E, below_symm (below D _ z), hz, fun G hG hr => ?_⟩
  have h := replace_read hG
  have hr' := (QED.ChainProof.SetANestedAt.isRenormalizedThrough_congr h P _ _).mpr hr
  have he : atLevel G (k+1) = z := hu _ hr'
  rw [he] at h
  exact h

/-- The cleared order-e⁸ origin cancellation is sufficient for existence and
uniqueness at counterterm level three, extending every solution through order e⁶. -/
theorem renormFour_of_origin {D : Ct} (hp : Regulated P)
    (hd : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (hz : photonLimit P (electronFlavors P) (cleared D 3) 4 0 2 2 = 0) :
    ∃! z : Coeffs Fields,
      IsRenormalizedThrough P (electronFlavors P) (D.withLevel 3 z.1 z.2) leptonRep 4 :=
  closed_extension (k := 2) hp hd hz

/-- To establish vanishing of the photon limit at a fixed order it suffices to
prove it for counterterms shared at every level. Levels above those occurring
in that order can always be replaced by shared values without altering the
limit. -/
theorem closed_origin_localize {D : Ct} (hp : Regulated P)
    (hD : BlockedBelow D leptonRep k)
    (hzero : ∀ E : Ct, (∀ l, BlockedBelow E leptonRep l) →
      photonLimit P (electronFlavors P) E k 0 2 2 = 0) :
    photonLimit P (electronFlavors P) D k 0 2 2 = 0 := by
  let E : Ct := { D with
    d₁ := fun _ => D.d₁ electron
    d₂ := fun _ => D.d₂ electron
    dm := fun _ => D.dm electron }
  have hb (l : ℕ) : BlockedBelow E leptonRep l := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hr : -(lightRadius P)^2 < dot (0 : Vec) 0 := by
    simpa [dot] using neg_neg_of_pos (sq_pos_of_pos hA.lightRadius_pos)
  have he (ε : ℝ) : vacuumPolarizationPart {P with ε}
      (electronFlavors P) D k 0 2 2 =
      vacuumPolarizationPart {P with ε} (electronFlavors P) E k 0 2 2 := by
    unfold vacuumPolarizationPart onePIPart
    rw [selectedPart_congr _ _ D E 0 2 _ (2*k) (fun f l hl => ?_) (fun _ _ => rfl)]
    simpa only [E, rep_eq] using hD f l (by omega)
  have ha := photonLimit_tendsto hA hD hr 2 2
  have hc := photonLimit_tendsto hA (hb k) hr 2 2
  rw [tendsto_nhds_unique ha (hc.congr fun ε => (he ε).symm)]
  exact hzero E hb

/-- If the origin cancellation holds at every order for coefficients shared
within the electron Pauli–Villars block, counterterms exist through every
finite renormalization level. -/
theorem closed_all_levels (hp : Regulated P)
    (hz : ∀ (D : Ct) (m : ℕ), BlockedBelow D leptonRep m →
      photonLimit P (electronFlavors P) D m 0 2 2 = 0) (n : ℕ) :
    ∃ D : Ct, IsRenormalizedThrough P (electronFlavors P) D leptonRep n := by
  induction n with
  | zero =>
    obtain ⟨D, hD⟩ := hp.lower_exists
    exact ⟨D, prev hD (by decide)⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨D, hD⟩ := hp.lower_exists
      exact ⟨D, prev hD (by decide)⟩
    | succ k =>
      obtain ⟨D, hD⟩ := ih
      have hb : BlockedBelow D leptonRep (k+1) := hD.1
      obtain ⟨z, hz, _⟩ := closed_extension (k := k) hp hD
        (hz (cleared D (k+1)) (k+2) hb.cleared)
      exact ⟨D.withLevel (k+1) z.1 z.2, hz⟩

end

end QED.Textbook

end
