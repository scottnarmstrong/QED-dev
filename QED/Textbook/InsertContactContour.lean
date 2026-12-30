/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertContactRouting
public import QED.TwoLoop.RelabelCountertermValue
public import QED.Textbook.EnergyAmplitude

/-!
# Fermion cycles and pole clearance after kinetic replacement
-/

@[expose] public section

open Equiv QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB QED.TwoLoop.Bridge
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind}
variable (v : Fin N) (hv : κ v = .fermionCt) (C : Contraction nf na κ)

/-- The original fermion cycles correspond to the cycles after the replacement. -/
def contactCycles : Classes C ≃ Classes (contactGraph v hv C) :=
  Quotient.congr (contactSpin v hv nf) fun a b => (sameCycle_permCongr_iff (contactSpin v hv nf)
    C.1.1 a b).symm

/-- The cycle of a transported fermion is its transported original cycle. -/
@[simp] theorem contactCycles_orbit (a : SpinEnds C) :
    contactCycles v hv C (orbit C a) = orbit (contactGraph v hv C) (contactSpin v hv nf a) := rfl

/-- Closed fermion cycles remain closed, and open fermion paths remain open. -/
def contactClosedLoops : ClosedLoop C ≃ ClosedLoop (contactGraph v hv C) :=
  Equiv.subtypeEquiv (contactCycles v hv C) fun q => by
    refine forall_congr' fun i => not_congr ?_
    change orbit C (.inl i) = q ↔ orbit (contactGraph v hv C) (.inl i) = contactCycles v hv C q
    rw [← contactSpin_external v hv i, ← contactCycles_orbit]
    exact (contactCycles v hv C).injective.eq_iff.symm

/-- The tag of a fermion field is transported along the equivalence of closed cycles. -/
theorem contactTag (a : SpinEnds C) :
    tag (contactGraph v hv C) (contactSpin v hv nf a) = (tag C a).map
      (contactClosedLoops v hv C) := by
  unfold tag classify
  have he : (∀ i : Fin nf, orbit (contactGraph v hv C) (.inl i) ≠ orbit (contactGraph v hv C)
    (contactSpin v hv nf a)) ↔
      ∀ i : Fin nf, orbit C (.inl i) ≠ orbit C a := by
    refine forall_congr' fun i => not_congr ?_
    rw [← (contactCycles v hv C).injective.eq_iff, contactCycles_orbit, contactCycles_orbit,
      contactSpin_external]
  by_cases h : ∀ i : Fin nf, orbit C (.inl i) ≠ orbit C a
  · rw [dite_eq_left h, dite_eq_left (he.mpr h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun hb => h (he.mp hb))]
    rfl

variable {F : Type}

/-- Transport the independent flavour choice of each closed cycle to the new graph. -/
def contactColor : Color C F ≃ Color (contactGraph v hv C) F :=
  Equiv.arrowCongr (contactClosedLoops v hv C) (Equiv.refl F)

/-- Colouring a transported fermion gives the same flavour as on the original graph. -/
theorem contactColoring (Φ : Lepton.Flavors F) (x : Color C F)
    (t : Wick.FermionVertex κ) :
    coloring Φ (contactColor v hv C x) (contactFermion v hv t) = coloring Φ x t := by
  unfold coloring
  rw [← contactSpin_internal (nf := nf) v hv, contactTag]
  cases tag C (.inr t) with
  | none => rfl
  | some z =>
    change contactColor v hv C x (contactClosedLoops v hv C z) = x z
    simp [contactColor]

/-- The set of masses carried by each internal line is unchanged. -/
theorem contactCarried (P : Params) (Φ : Lepton.Flavors F) (i : Line C) (m : ℝ) :
    Carried P Φ (contactLine v hv C i) m ↔ Carried P Φ i m := by
  rcases i with f | u
  · change (∃ x, (tag (contactGraph v hv C) (.inr (contactFermionLine v hv C f).1) = none →
        x = Φ.openLine) ∧ Φ.mass x = m) ↔
        ∃ x, (tag C (.inr f.1) = none → x = Φ.openLine) ∧ Φ.mass x = m
    rw [contactFermionLine_val, ← contactSpin_internal (nf := nf) v hv, contactTag]
    cases tag C (.inr f.1) <;> simp
  · rfl

private theorem gap_cast {L L' : ℕ} (h : L' = L) (a : Row L)
    (q : Vec) (m δ : ℝ) (hg : Gap a q 0 m δ) :
    Gap (fun j : Fin L' => a (Fin.cast h j)) q 0 m δ := by
  subst L'
  exact hg

/-- The unshifted pole-clearing contour is also the unshifted pole-clearing
contour of the graph with the added photon. -/
theorem contactClear (P : Params) (Φ : Lepton.Flavors F)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (hc : LineClear P Φ po pi q C 0) :
    LineClear P Φ po pi (Fin.snoc q 0) (contactGraph v hv C) 0 := by
  refine ⟨continuous_const, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := (contactLine v hv C).surjective i
  obtain ⟨m, δ, hg, hm⟩ := hc.allowance j
  refine ⟨m, δ, ?_, fun M hM => hm M ((contactCarried v hv C P Φ j M).mp hM)⟩
  rw [contactExtPart]
  rw [show coefficients (contactGraph v hv C) (contactLine v hv C j) =
      fun l => coefficients C j (Fin.cast (contactLoopCount v hv C) l) by
    funext l
    exact contactCoefficients v hv C j l]
  exact gap_cast (contactLoopCount v hv C) _ _ _ _ hg

/-- A pole-clearing contour avoids the mass poles of every particle that an
internal line can carry, on the imaginary-energy contour. -/
theorem contactImaginarySafe (P : Params) (Φ : Lepton.Flavors F)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (θ : Shift (n C))
    (ht : LineClear P Φ po pi q C θ) (x : Loops (n C)) :
    LineSafe P Φ (imaginaryMomenta C po pi q θ x) := by
  intro i m hm
  obtain ⟨M, δ, hg, hM⟩ := ht.allowance i
  exact hg.energy_ne (hM m hm) energySlope_I (times x) (spaces x)

end

end QED.Textbook.Insertion

end
