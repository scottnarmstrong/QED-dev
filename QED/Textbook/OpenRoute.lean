/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenOrigin

/-! # Contour transport and differentiation along the open fermion path -/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies QED.TwoLoop.Routing
open QED.ChainProof.RepsIntBB QED.GradedProof.X0
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

open QED.Textbook.Insertion (OpenRouting PointwiseInsertion NoFermionPole onPath direction
  shiftLines shiftIncoming imaginaryMomenta lineInsertions contactInsertions integratedInsertions)

private theorem time_direction : direction 0 = -(V5Zero.Dirac.restVec 1) := by
  funext i
  fin_cases i <;> simp [direction, V5Zero.Dirac.restVec, Minkowski.metric]

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}

private def openDir (i : Line C) : Vec :=
  match i with
  | .inl f => if onPath C none f.1 then direction 0 else 0
  | .inr _ => 0

private def openPart (p : Vec) (s : ℝ) (i : Line C) : Vec :=
  extPart C ![p] ![p] ![] i + s • openDir i

private theorem openPart_momenta (p : Vec) (s : ℝ) (x : Loops (n C)) :
    (fun i => lc (coefficients C i) (openPart p s i) (move 0 I (times x) (spaces x))) =
      shiftLines C none (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 s := by
  funext i
  rw [openPart, lc_shift (coefficients C i) _ (extPart C ![p] ![p] ![] i)]
  have he : cv (extPart C ![p] ![p] ![] i+s • openDir i) -
      cv (extPart C ![p] ![p] ![] i) = s • cv (openDir i) := by
    funext j
    simp [cv, smul_eq_mul]
  rw [he]
  unfold shiftLines imaginaryMomenta
  have hcv0 : cv (0 : Vec) = 0 := by funext j; simp [cv]
  cases i with
  | inl f =>
    by_cases h : onPath C none f.1
    · simp [openDir, h]
    · simp [openDir, h, hcv0]
  | inr f => simp [openDir, hcv0]

/-- A real time displacement along the open fermion path can be represented by moving
the external time component and displacing the imaginary contour, while preserving
pole clearance for sufficiently small displacements, given the integer routing relation. -/
theorem openPath_contour_transport {P : Params} {p : Vec} (hc : IsOnePI C)
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0)
    (hroute : OpenRouting (nf := 1) (na := 0) (κ := κ)) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ θ : Shift (n C),
      LineClear P (electronFlavors P) ![p+s • direction 0] ![p+s • direction 0] ![] C θ ∧
      ∀ x, imaginaryMomenta C ![p+s • direction 0] ![p+s • direction 0] ![] θ x =
        shiftLines C none (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 s := by
  obtain ⟨r, hr⟩ := hroute C ![p] ![p] ![] hc.1 hc.2.1 (by simp)
  let θ (s : ℝ) : Shift (n C) := fun _ j => (r j • (s • direction 0 : Vec)) 0
  let u (s : ℝ) (i : Line C) := extPart C ![p+s • direction 0] ![p+s • direction 0] ![] i
  have hreal (s : ℝ) (i : Line C) :
      (∑ j, ((coefficients C i j : ℤ) : ℝ) • (r j • (s • direction 0 : Vec))) +
        u s i = openPart p s i := by
    have h := hr (s • direction 0) 0 i
    rw [momentum_eq, momentum_eq] at h
    have he : (fun j : Fin 1 => ![p] j + s • direction 0) = ![p+s • direction 0] := by
      funext j
      fin_cases j
      rfl
    rw [he] at h
    simp only [momentum, Pi.zero_apply, zero_add, smul_zero, Finset.sum_const_zero] at h
    change _ = _
    cases i with
    | inl f =>
      by_cases h' : onPath C none f.1
      · simpa [u, openPart, openDir, h'] using h
      · simpa [u, openPart, openDir, h'] using h
    | inr f => simpa [u, openPart, openDir] using h
  have htail (s : ℝ) (i : Line C) : Fin.tail (u s i) = Fin.tail (openPart p s i) := by
    funext j
    have h := congrFun (hreal s i) j.succ
    fin_cases j <;>
      simpa [time_direction, V5Zero.Dirac.restVec, Pi.smul_apply, Finset.sum_apply, Fin.tail]
        using h
  have hoff (s : ℝ) (i : Line C) (y : Spaces (n C)) :
      offset (coefficients C i) (u s i) (θ s) y =
        offset (coefficients C i) (openPart p s i) 0 y := by
    have h := congrFun (hreal s i) 0
    simpa [offset, θ, reading_real, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      mul_left_comm s] using h
  choose m δ hg hm using ht.allowance
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
      ‖cv (openPart p s i) - cv (extPart C ![p] ![p] ![] i)‖ ≤
        room (δ i) (m i) (extPart C ![p] ![p] ![] i) :=
    eventually_all.mpr fun i => close_vec
      (EntireLift.continuous (Curve.linear (extPart C ![p] ![p] ![] i) (openDir i)))
      (by simp) (hg i).positive
  filter_upwards [hnear] with s hs
  refine ⟨θ s, ⟨continuous_const, fun i => ⟨m i, δ i / 2, ?_, hm i⟩⟩, ?_⟩
  · have h := (hg i).stable (hs i)
    refine ⟨h.positive, h.small, fun y => ?_⟩
    have h' := h.margin y
    change _ ≤ sq3 (reading (coefficients C i) y + Fin.tail (u s i)) + m i^2 -
      offset (coefficients C i) (u s i) (θ s) y^2
    rw [htail, hoff]
    exact h'
  · intro x
    rw [← openPart_momenta]
    funext i
    simp only [imaginaryMomenta, move_line]
    change mk _ (reading (coefficients C i) (spaces x) + Fin.tail (u s i)) = _
    rw [htail, hoff]

private theorem open_no_fermion_pole {P : Params} (hp : Regulated P) {p : Vec}
    (ht : LineClear P (electronFlavors P) ![p] ![p] ![] C 0) (x : Loops (n C)) :
    NoFermionPole (electronFlavors P) C (imaginaryMomenta C ![p] ![p] ![] 0 x) := by
  intro f y
  obtain ⟨m, δ, hg, hm⟩ := ht.allowance (.inl f)
  have hbase : Carried P (electronFlavors P) (.inl f : Line C) P.m := ⟨electron, fun _ => rfl, rfl⟩
  have hmass := (admissible_one hp).lightest y
  exact hg.energy_ne ((hm P.m hbase).trans (pow_le_pow_left₀ hp.hm.le hmass 2))
    energySlope_I (times x) (spaces x)

private theorem shift_incoming_rest (p : Vec) (s : ℝ) :
    shiftIncoming C none ![p] 0 s = ![p+s • direction 0] := by
  funext i
  fin_cases i
  simp [shiftIncoming]

/-- Under the pointwise insertion and routing identities, the integral of the open-path
line and contact insertions equals the ordinary real-time derivative integral times
the charge. This uses the moving contour only to identify the differentiated function,
and all differentiated densities are absolutely integrable. -/
theorem openPath_integrated_derivative {P : Params} {D : Ct} {g : Grading κ}
    {p : Vec} (hp : Regulated P) (hc : IsOnePI C)
    (hb : Blocked (electronFlavors P) D g leptonRep C) (ht : LineClear P (electronFlavors P)
      ![p] ![p] ![] C 0)
    (hroute : OpenRouting (nf := 1) (na := 0) (κ := κ))
    (hpoint : PointwiseInsertion (nf := 1) (na := 0) (κ := κ) (F := Fields))
    (a b : Fin 4)
    (hline : Integrable (fun x => lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 none))
    (hcontact : Integrable (fun x => contactInsertions P (electronFlavors P) D C g ![p] ![]
      ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 none)) :
    integratedInsertions P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 false false +
      integratedInsertions P (electronFlavors P) D C g ![p] ![p] ![] ![a] ![b] ![] 0 false true =
      (P.e : ℂ) * (I ^ n C * ∫ x, selfDerivativeDensity P D C g p (V5Zero.Dirac.restVec 1)
        a b x) := by
  let e : ℂ := P.e
  let c : ℂ := (((2 * Real.pi) ^ (4*n C) : ℝ) : ℂ)⁻¹
  let A (x : Loops (n C)) :=
    lineInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 none
  let B (x : Loops (n C)) :=
    contactInsertions P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 none
  let F (s : ℝ) (x : Loops (n C)) := -e *
    (c * amplitude P (electronFlavors P) D g ![p+s • direction 0] ![] ![a] ![b] ![]
      (shiftLines C none (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 s) 0)
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hpath : ExternalCurve (fun s => ![p+s • direction 0])
      (fun s => ![p+s • direction 0]) (fun _ => (![] : Fin 0 → Vec)) :=
    (Curve.linear p (direction 0)).self_path
  have ht' : LineClear P (electronFlavors P) ![p+(0:ℝ) • direction 0] ![p+(0:ℝ) • direction 0]
    ![] C 0 :=
    by simpa only [zero_smul, add_zero] using ht
  have hbase : openPart (C := C) p 0 =
      extPart C ![p+(0:ℝ) • direction 0] ![p+(0:ℝ) • direction 0] ![] := by
    funext i
    simp [openPart]
  have hF : UniformDisk F := by
    refine (UniformDisk.scale (-e) (imaginary_line_disk P ![a] ![b] ![]
      hA.toBlocks hb (External.of_one hc (by decide)) ht' hpath hbase
      (fun i => Curve.linear _ _))).congr ?_
    intro s x
    dsimp only [F, c]
    rw [openPart_momenta]
  have htan : tangent F = fun x => c * (A x+B x) := by
    funext x
    have hh := (hpoint P (electronFlavors P) D C g ![p] ![] ![a] ![b] ![]
      (imaginaryMomenta C ![p] ![p] ![] 0 x) 0 none hp.he
      (open_no_fermion_pole hp ht x)).const_mul c
    have h' : HasDerivAt (fun s => F s x) (c * (A x+B x)) 0 := by
      apply hh.congr_of_eventuallyEq
      exact Eventually.of_forall fun s => by
        dsimp only [F, e]
        rw [shift_incoming_rest]
        ring
    exact h'.deriv
  have hF' := hF.analytic.2.2.const_mul (I ^ n C)
  rw [htan] at hF'
  have hlim : HasDerivAt (fun s : ℝ => -e * limitValue P (electronFlavors P) D C g
        ![p+s • direction 0] ![p+s • direction 0] ![] ![a] ![b] ![])
      (I ^ n C * ∫ x, c * (A x+B x)) 0 := by
    apply hF'.congr_of_eventuallyEq
    filter_upwards [openPath_contour_transport hc ht hroute] with s hs
    obtain ⟨θ, hθ, he⟩ := hs
    rw [limitValue_imaginary P ![p+s • direction 0] ![p+s • direction 0]
      ![] ![a] ![b] ![] hA.toBlocks hb (External.of_one hc (by decide)) hθ]
    unfold imaginaryValue F
    simp only [← he, integral_const_mul]
    change -e * (I ^ n C * c * ∫ x, amplitude P (electronFlavors P) D g
      ![p+s • direction 0] ![] ![a] ![b] ![] (imaginaryMomenta C
        ![p+s • direction 0] ![p+s • direction 0] ![] θ x) 0) = _
    ring
  have hpath' : ExternalCurve (fun s => ![p+s • V5Zero.Dirac.restVec 1])
      (fun s => ![p+s • V5Zero.Dirac.restVec 1]) (fun _ => (![] : Fin 0 → Vec)) :=
    (Curve.linear p (V5Zero.Dirac.restVec 1)).self_path
  have ht'' : LineClear P (electronFlavors P) ![p+(0:ℝ) • V5Zero.Dirac.restVec 1]
    ![p+(0:ℝ) • V5Zero.Dirac.restVec 1]
    ![] C 0 :=
    by simpa only [zero_smul, add_zero] using ht
  have hfixed := (limitValue_imaginary_derivative P ![a] ![b] ![]
    hA.toBlocks hb (External.of_one hc (by decide)) ht'' hpath').2
  have hfixed' : HasDerivAt (fun s : ℝ => limitValue P (electronFlavors P) D C g
      ![p+s • V5Zero.Dirac.restVec 1] ![p+s • V5Zero.Dirac.restVec 1] ![] ![a] ![b] ![])
      (I ^ n C * ∫ x, selfDerivativeDensity P D C g p (V5Zero.Dirac.restVec 1) a b x) 0 := by
    rw [selfDerivativeDensity_unshifted a b hp ht]
    exact hfixed
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id 0).neg
  have hfixed'' := hfixed'
  rw [← neg_zero] at hfixed''
  have hh := (hfixed''.scomp 0 (h := fun s : ℝ => -s) hneg).const_mul (-e)
  have hcomp : HasDerivAt (fun s : ℝ => -e * limitValue P (electronFlavors P) D C g
        ![p+s • direction 0] ![p+s • direction 0] ![] ![a] ![b] ![])
      (e * (I ^ n C * ∫ x, selfDerivativeDensity P D C g p (V5Zero.Dirac.restVec 1) a b x)) 0 := by
    simpa only [time_direction, Function.comp_def, smul_neg, neg_smul, neg_one_smul, one_smul,
      neg_mul_neg] using hh
  have hEq := hlim.unique hcomp
  unfold integratedInsertions
  simp only [Bool.false_eq_true, ite_false, ite_true]
  change I ^ n C * (∫ x, c * A x) + I ^ n C * (∫ x, c * B x) = _
  rw [← mul_add, ← integral_add (hline.const_mul c) (hcontact.const_mul c)]
  simpa only [A, B, c, mul_add] using hEq

end

end QED.GradedProof.Bridge

end
