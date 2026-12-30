/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenMarks
public import QED.Textbook.ClosedAnalytic

/-! # Vanishing of the integrated insertions on closed fermion cycles -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies QED.TwoLoop.Routing
open QED.ChainProof.RepsIntBB QED.GradedProof.X0
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (CycleRouting ClosedPointwiseInsertion NoFermionPole onPath direction
  imaginaryMomenta lineInsertions contactInsertions integratedInsertions)

variable {P : Params} {D : Ct} {N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction 1 0 κ} {g : Grading κ} {p : Vec}

private theorem direction_zero : direction 0 = ![-1, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [direction, Minkowski.metric]

private theorem cycle_shift (hroute : CycleRouting (nf := 1) (na := 0) (κ := κ))
    (z : ClosedLoop C) :
    ∃ d : Loops (n C), ∀ (x : Loops (n C)) (s : ℝ),
      imaginaryMomenta C ![p] ![p] ![] 0 (x+s • d) =
        fun i => imaginaryMomenta C ![p] ![p] ![] 0 x i + match i with
          | .inl f => if onPath C (some z) f.1 then s • (I • cv (direction 0)) else 0
          | .inr _ => 0 := by
  obtain ⟨r, hr⟩ := hroute C z
  let d : Loops (n C) := fun j => r j • direction 0
  refine ⟨d, fun x s => ?_⟩
  have hsum (i : Line C) : (∑ j, ((coefficients C i j : ℤ) : ℝ) * (r j : ℝ)) =
      match i with
      | .inl f => if onPath C (some z) f.1 then 1 else 0
      | .inr _ => 0 := by
    cases i with
    | inl f =>
      by_cases hf : onPath C (some z) f.1
      · push_cast [← Int.cast_mul]
        exact_mod_cast (by simpa [hf] using hr (.inl f))
      · push_cast [← Int.cast_mul]
        exact_mod_cast (by simpa [hf] using hr (.inl f))
    | inr f =>
      have hh : ∑ j, coefficients C (.inr f) j * r j = (0 : ℤ) := hr (.inr f)
      change (∑ j, (coefficients C (.inr f) j : ℝ) * (r j : ℝ)) = 0
      exact_mod_cast hh
  have hs (i : Line C) :
      reading (coefficients C i) (times (x+s • d)) =
      reading (coefficients C i) (times x) -
        s * (∑ j, ((coefficients C i j : ℤ) : ℝ) * (r j : ℝ)) := by
    have hd0 (j : Fin (n C)) : d j 0 = -(r j : ℝ) := by
      simp [d, direction_zero, zsmul_eq_mul]
    simp only [reading_real, times, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hd0, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have he : (∑ j, (coefficients C i j : ℝ) * (s * -(r j : ℝ))) =
        -(∑ j, s * ((coefficients C i j : ℝ) * (r j : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, sub_eq_add_neg]
  have hv : spaces (x+s • d) = spaces x := by
    funext j l
    fin_cases l <;> simp [spaces, d, direction_zero, Fin.tail]
  funext i
  simp only [imaginaryMomenta, move_line, hv, hs, hsum]
  cases i with
  | inl f =>
    by_cases h : onPath C (some z) f.1
    · funext l
      refine Fin.cases ?_ (fun j => ?_) l
      · simp [h, direction_zero, QED.ChainProof.RepsIntBB.mk, cv]
        ring
      · have hz' : cv (direction 0) j.succ = 0 := by
          fin_cases j <;> simp [direction_zero, cv]
        simp [h, QED.ChainProof.RepsIntBB.mk, Pi.smul_apply, hz']

    · simp [h]
  | inr f => simp

private theorem cycle_no_pole (hp : Regulated P)
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0) (x : Loops (n C)) :
    NoFermionPole (electronFlavors P) C (imaginaryMomenta C ![p] ![p] ![] 0 x) := by
  intro f y
  obtain ⟨m, δ, hg, hm⟩ := ht.allowance (.inl f)
  have hbase : Carried P (electronFlavors P) (.inl f : Line C) P.m := ⟨electron, fun _ => rfl, rfl⟩
  exact hg.energy_ne ((hm P.m hbase).trans
    (pow_le_pow_left₀ hp.hm.le ((admissible_one hp).lightest y) 2))
    energySlope_I (times x) (spaces x)

/-- The imaginary-energy integral of the two types of insertion on one closed
fermion cycle of an electron self-energy graph vanishes. The derivative is
with respect to a real translation of imaginary loop-energy coordinates. -/
theorem open_closed_cycle_zero (hp : Regulated P) (hc : IsOnePI C)
    (hb : Blocked (electronFlavors P) D g leptonRep C) (ht : LineClear P (electronFlavors P)
      ![p] ![p] ![] C 0)
    (hroute : CycleRouting (nf := 1) (na := 0) (κ := κ))
    (hpoint : ClosedPointwiseInsertion (nf := 1) (na := 0) (κ := κ) (F := Fields))
    (a b : Fin 4) (z : ClosedLoop C)
    (hline : Integrable (fun x => lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z)))
    (hcontact : Integrable (fun x => contactInsertions P (electronFlavors P) D C g ![p] ![]
      ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z))) :
    (∫ x, lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z)) +
    (∫ x, contactInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z)) = 0 := by
  let H (x : Loops (n C)) := -(P.e : ℂ) * amplitude P (electronFlavors P) D g ![p] ![] ![a] ![b] ![]
    (imaginaryMomenta C ![p] ![p] ![] 0 x) 0
  let G (x : Loops (n C)) := I * (lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
    (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z) +
    contactInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z))
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hH : Integrable H := ((wick_contraction P ![p] ![p] ![] ![a] ![b] ![]
    hA.toBlocks hb (External.of_one hc (by decide)) ht).2.1).const_mul _
  have hG : Integrable G := (hline.add hcontact).const_mul I
  obtain ⟨d, hd⟩ := cycle_shift (p := p) hroute z
  have hD (x : Loops (n C)) : HasDerivAt (fun s : ℝ => H (x+s • d)) (G x) 0 := by
    have hh := hpoint P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 z I hp.he (cycle_no_pole hp ht x)
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by dsimp only [H]; rw [hd]; rfl
  have hzero := QED.Textbook.closed_loop_derivative d hH hG (fun x s => by
    have hh : HasDerivAt (fun u : ℝ => H ((x+s • d)+u • d)) (G (x+s • d)) (s-s) := by
      simpa only [sub_self] using hD (x+s • d)
    convert hh.comp_sub_const s s using 1
    funext u
    rw [add_assoc, ← add_smul, show s+(u-s) = u by ring])
  have hEq : I * ((∫ x, lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z)) +
      (∫ x, contactInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
        (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 (some z))) = 0 := by
    simpa only [G, integral_const_mul, integral_add hline hcontact] using hzero
  exact (mul_eq_zero.mp hEq).resolve_left I_ne_zero

/-- The ordinary and contact insertions over all closed cycles of a self-energy
contraction sum to zero after the imaginary-energy integration. -/
theorem open_closed_cycles_zero {j : ℕ} (hp : Regulated P) (hc : IsOnePI C)
    (hb : BlockedBelow D leptonRep j) (hg : gradedOrder κ g = 2*j)
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0)
    (hroute : CycleRouting (nf := 1) (na := 0) (κ := κ))
    (hpoint : ClosedPointwiseInsertion (nf := 1) (na := 0) (κ := κ) (F := Fields))
    (hmark : QED.Textbook.Insertion.MarkedDensityCorrespondence
      (nf := 1) (na := 0) (κ := κ) (F := Fields)) (a b : Fin 4) :
    integratedInsertions P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 true false +
      integratedInsertions P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 true true =
        0 := by
  have hi (z : ClosedLoop C) := open_mark_sums_integrable hp hb hc hg ht hmark a b (some z)
  have hblk : Blocked (electronFlavors P) D g leptonRep C := hb.blocked (by omega)
  unfold integratedInsertions
  simp only [Bool.false_eq_true, ite_false, ite_true, integral_const_mul]
  rw [← mul_add, ← mul_add, integral_finsetSum _ (fun z _ => (hi z).1),
    integral_finsetSum _ (fun z _ => (hi z).2), ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero (fun z _ => open_closed_cycle_zero hp hc hblk ht hroute hpoint a b z
    (hi z).1 (hi z).2), mul_zero, mul_zero]

end

end QED.GradedProof.Bridge

end
