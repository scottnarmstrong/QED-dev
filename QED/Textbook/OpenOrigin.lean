/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenSelf
public import QED.Textbook.OpenContinuation

/-! # Common undisplaced contours near zero rest-frame energy -/

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies QED.TwoLoop.Routing
open QED.ChainProof.RepsIntBB QED.GradedProof.X0
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

private theorem order_ge_vertices {N : ℕ} (κ : Fin N → Wick.VertexKind) (g : Grading κ) :
    N ≤ gradedOrder κ g := by
  have h : (∑ _ : Fin N, 1) ≤ ∑ i : Fin N, (κ i).order := by
    apply Finset.sum_le_sum
    intro i _
    cases κ i <;> simp [Wick.VertexKind.order]
  simpa [gradedOrder] using h.trans (Nat.le_add_right _ _)

private theorem rest_cont : Continuous (V5Zero.Dirac.restVec : ℝ → Vec) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t : ℝ => t)
    exact continuous_id
  all_goals simpa [V5Zero.Dirac.restVec] using continuous_const (y := (0 : ℝ))

/-- At a fixed perturbative order, all contractions with one external fermion pair
and zero photon momenta allow zero contour displacement simultaneously throughout a
neighborhood of zero rest-frame energy. -/
theorem rest_unshifted_legs {P : Params} (hp : Regulated P) (na K : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, QED.Textbook.Insertion.Unshifted P (electronFlavors P) 1 na K
      (fun _ => V5Zero.Dirac.restVec t) (fun _ => V5Zero.Dirac.restVec t) 0 := by
  let path (t : ℝ) : ExternalMomenta ℝ 1 na := ((fun _ => V5Zero.Dirac.restVec t),
    (fun _ => V5Zero.Dirac.restVec t), 0)
  have hpath : Continuous path :=
    (continuous_pi fun _ => rest_cont).prodMk
      ((continuous_pi fun _ => rest_cont).prodMk continuous_const)
  have hz : path 0 = 0 := by
    ext i j
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · rfl
  have ht : Tendsto path (𝓝 0) (𝓝 0) := hz ▸ hpath.tendsto 0
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ N : Fin (K+1), ∀ κ : Fin N → Wick.VertexKind,
      ∀ C : Contraction 1 na κ, energyOffsetsOK P C (path t) 0 := by
    apply eventually_all.mpr
    intro N
    apply eventually_all.mpr
    intro κ
    apply eventually_all.mpr
    intro C
    exact ht.eventually (small_offsets (C := C) hp)
  filter_upwards [he] with t h
  intro N κ C g _ hg
  have hn : N < K+1 := by have := order_ge_vertices κ g; omega
  exact (energyOffsetsOK_iff hp).1 (h ⟨N,hn⟩ κ C)

/-- At any fixed self-energy order, all contractions allow zero contour
displacement simultaneously in a neighborhood of zero rest-frame energy. -/
theorem rest_unshifted {P : Params} (hp : Regulated P) (K : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0, QED.Textbook.Insertion.Unshifted P (electronFlavors P) 1 0 K
      ![V5Zero.Dirac.restVec t] ![V5Zero.Dirac.restVec t] ![] := by
  filter_upwards [rest_unshifted_legs hp 0 K] with t ht
  have he : (fun _ : Fin 1 => V5Zero.Dirac.restVec t) = ![V5Zero.Dirac.restVec t] := by
    funext i
    fin_cases i
    rfl
  have he' : (0 : Fin 0 → Vec) = ![] := by funext i; exact i.elim0
  rwa [he, he'] at ht

/-- When zero displacement clears every contributing graph, the derivative densities
in the full directional derivative sum use the undisplaced imaginary-energy contour. -/
theorem selfDerivativeDensity_unshifted {P : Params} {D : Ct} {N : ℕ}
    {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ} {g : Grading κ}
    {p v : Vec} (a b : Fin 4)
    (hp : Regulated P) (h : LineClear P (electronFlavors P) ![p] ![p] ![] C 0) :
    selfDerivativeDensity P D C g p v a b =
      tangent (fun t x => imaginaryDensity P D C g
        (![p+t • v], ![p+t • v], ![]) ![a] ![b] ![] 0 x) := by
  have he := (energyOffsetsOK_iff (p := (![p], ![p], ![])) hp).2 h
  simp only [selfDerivativeDensity, energyOffset, ite_eq_left he]

/-- The derivative of the self-energy in the real time direction equals the sum of
imaginary-energy derivative integrals throughout the open rest-energy interval. -/
theorem rest_self_derivative {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j) {t : ℝ}
    (ht : t ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) (a b : Fin 4) :
    deriv (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec s) a b) t =
      selfDerivative P D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec 1) a b := by
  have hr : -(P.m + lightRadius P)^2 < Minkowski.dot (V5Zero.Dirac.restVec t)
    (V5Zero.Dirac.restVec t) := by
    rw [V5Zero.Dirac.dot_restVec]
    have h₁ := ht.1
    have h₂ := ht.2
    nlinarith [mul_pos (show 0 < P.m + lightRadius P + t by linarith)
      (show 0 < P.m + lightRadius P - t by linarith)]
  have h := (selfLimit_derivative_integral hp hb hr (V5Zero.Dirac.restVec 1) a b).2
  have he (s : ℝ) : V5Zero.Dirac.restVec t + s • V5Zero.Dirac.restVec 1 =
    V5Zero.Dirac.restVec (t+s) := by
    funext i
    fin_cases i <;> simp [V5Zero.Dirac.restVec]
  have hh : HasDerivAt (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec (t+s))
    a b)
      (selfDerivative P D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec 1) a b)
        0 := h.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by
      change selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec (t+s)) a b =
        selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t+s • V5Zero.Dirac.restVec 1) a b
      rw [he])
  have hc : HasDerivAt (fun s : ℝ => s-t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  rw [← sub_self t] at hh
  have hcomp := hh.scomp t (h := fun s : ℝ => s-t) hc
  have h' : HasDerivAt (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec s) a b)
      (selfDerivative P D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec 1) a b) t := by
    simpa only [Function.comp_def, add_comm t, sub_add_cancel, one_smul] using hcomp
  exact h'.deriv

end

end QED.GradedProof.Bridge

end
