/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.ClosedAnalytic
public import QED.Textbook.InsertStatement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Integration of the local insertion identity on a closed fermion cycle
-/

@[expose] public section

open MeasureTheory Complex QED.WickModel QED.Graded QED.OrderNine QED.FourLoop
open QED.PowerCounting QED.LeptonFamilies QED.Textbook.Insertion
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {P : Params} {D : Ct} {N k : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction 0 1 κ} {g : Grading κ}

/-- With the Pauli–Villars flavour sum inside, the integral of the ordinary
and kinetic contact insertions on one closed cycle vanishes. The hypotheses
express the local derivative rule, the translation of loop coordinates
that shifts that cycle, and absolute integrability of the two insertion sums. -/
theorem closed_cycle_zero (hp : Regulated P) (hD : BlockedBelow D leptonRep k)
    (hc : IsOnePI C) (hg : gradedOrder κ g < 2*(k+1))
    (hpoint : PointwiseInsertion (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (z : ClosedLoop C) (μ : Fin 1 → Fin 4) (d : Loops (n C))
    (hshift : ∀ x (s : ℝ), imaginaryLines 0 0 0 C 0 (x + s • d) =
      shiftLines C (some z) (imaginaryLines 0 0 0 C 0 x) 2 s)
    (hline : Integrable (fun x => lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)))
    (hcontact : Integrable (fun x => contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z))) :
    (∫ x, lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z) +
      contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
        (imaginaryLines 0 0 0 C 0 x) 2 (some z)) = 0 := by
  let H (x : Loops (n C)) := -(P.e : ℂ) * amplitude P (electronFlavors P) D g 0 0
    ![] ![] μ (imaginaryLines 0 0 0 C 0 x) 0
  let G (x : Loops (n C)) :=
    lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z) +
    contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)
  have hH : Integrable H := (closed_onePhoton_integrable hp hD hc hg μ).const_mul _
  have hG : Integrable G := hline.add hcontact
  have hd0 (x : Loops (n C)) : HasDerivAt (fun s : ℝ => H (x+s • d)) (G x) 0 := by
    have h := hpoint P (electronFlavors P) D C g 0 0 ![] ![] μ (imaginaryLines 0 0 0 C 0 x)
      2 (some z) hp.he (closed_fermion_no_pole hp x)
    have he (s : ℝ) : shiftIncoming C (some z) 0 2 s = 0 := by
      ext i
      exact i.elim0
    simpa only [H, G, hshift, he] using h
  apply closed_loop_derivative d hH hG
  intro x s
  have hr : HasDerivAt (fun u : ℝ => H ((x+s • d) + u • d)) (G (x+s • d)) (s-s) := by
    simpa only [sub_self] using hd0 (x+s • d)
  convert hr.comp_sub_const s s using 1
  funext u
  rw [add_assoc, ← add_smul, show s + (u-s) = u by ring]

/-- The sums of ordinary and contact insertions over all fermion cycles of
one reduced graph have opposite integrals, with every regulator flavour
summed inside the integrands. -/
theorem closed_cycles_zero (hp : Regulated P) (hD : BlockedBelow D leptonRep k)
    (hc : IsOnePI C) (hg : gradedOrder κ g < 2*(k+1))
    (hpoint : PointwiseInsertion (nf := 0) (na := 1) (κ := κ) (F := Fields))
    (μ : Fin 1 → Fin 4)
    (hshift : ∀ z : ClosedLoop C, ∃ d : Loops (n C), ∀ x (s : ℝ),
      imaginaryLines 0 0 0 C 0 (x + s • d) =
        shiftLines C (some z) (imaginaryLines 0 0 0 C 0 x) 2 s)
    (hline : ∀ z : ClosedLoop C, Integrable (fun x =>
      lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
        (imaginaryLines 0 0 0 C 0 x) 2 (some z)))
    (hcontact : ∀ z : ClosedLoop C, Integrable (fun x =>
      contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
        (imaginaryLines 0 0 0 C 0 x) 2 (some z))) :
    (∫ x, ∑ z : ClosedLoop C, lineInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)) +
    (∫ x, ∑ z : ClosedLoop C, contactInsertions P (electronFlavors P) D C g 0 0 ![] ![] μ
      (imaginaryLines 0 0 0 C 0 x) 2 (some z)) = 0 := by
  rw [integral_finsetSum _ (fun z _ => hline z),
    integral_finsetSum _ (fun z _ => hcontact z), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← integral_add (hline z) (hcontact z)]
  obtain ⟨d, hd⟩ := hshift z
  exact closed_cycle_zero hp hD hc hg hpoint z μ d hd (hline z) (hcontact z)

end

end QED.Textbook

end
