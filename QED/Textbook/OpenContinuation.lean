/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBridge
public import QED.GradedProof.LeptonFamilies.ChargeShell
public import QED.GradedProof.WI2Core

/-! # Analytic continuation of the rest-frame Ward identity to the mass shell -/

@[expose] public section

open Filter Topology Matrix Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

private theorem rest_curve (s : ℝ) : Curve (fun t => V5Zero.Dirac.restVec (s+t)) := by
  convert Curve.linear (V5Zero.Dirac.restVec s) (V5Zero.Dirac.restVec 1) using 1
  funext t i
  fin_cases i <;> simp [V5Zero.Dirac.restVec]

private theorem rest_region {P : Params} (hp : Regulated P) {t : ℝ}
    (ht : t ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) :
    -(P.m + lightRadius P)^2 < Minkowski.dot (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) := by
  rw [V5Zero.Dirac.dot_restVec]
  have hr := (admissible_one hp).lightRadius_pos
  have h₁ := ht.1
  have h₂ := ht.2
  nlinarith [mul_pos (show 0 < P.m + lightRadius P + t by linarith)
    (show 0 < P.m + lightRadius P - t by linarith)]

private theorem rest_cone {P : Params} (hp : Regulated P) {t : ℝ}
    (ht : t ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) :
    VertexCone P (electronFlavors P) (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) := by
  have hr := rest_region hp ht
  have hpos := (admissible_one hp).lightRadius_pos
  refine ⟨hr, hr, ?_⟩
  rw [sub_self]
  simp [Minkowski.dot_eq]
  positivity

/-- The full electron self-energy at zero prescription is analytic in the rest-frame energy
up to and including the mass shell, entry by entry and at every perturbative order. -/
theorem rest_self_analytic {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j) (a b : Fin 4) :
    AnalyticOnNhd ℝ (fun t => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) a b)
      (Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) := by
  intro t ht
  apply Plane.from_zero
  apply selfLimit_analytic (admissible_one hp) hb _ (rest_curve t)
  rw [add_zero, LeptonFamilies.reach]
  exact rest_region hp ht

/-- The full zero-transfer electron vertex is analytic in the rest-frame energy
up to and including the mass shell, entry by entry and at every perturbative order. -/
theorem rest_vertex_analytic {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j) (μ a b : Fin 4) :
    AnalyticOnNhd ℝ (fun t => vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t)
      (V5Zero.Dirac.restVec t) μ a b)
      (Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) := by
  intro s hs
  apply Plane.from_zero
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hcone := rest_cone hp hs
  have hu : ExternalCurve (fun (t : ℝ) (_ : Fin 1) => V5Zero.Dirac.restVec (s+t))
      (fun t _ => V5Zero.Dirac.restVec (s+t)) (fun t (_ : Fin 1) => V5Zero.Dirac.restVec (s+t)
        - V5Zero.Dirac.restVec (s+t)) :=
    ⟨fun _ => rest_curve s, fun _ => rest_curve s,
      fun _ => (rest_curve s).sub (rest_curve s)⟩
  unfold vertexLimit limitPart
  simp only [Matrix.of_apply]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun N _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun κ _ =>
      Finset.analyticAt_fun_sum _ fun g hg => Finset.analyticAt_fun_sum _ fun C hc =>
        analyticAt_const.mul ?_))
  have hC := (Finset.mem_filter.mp hc).2
  exact limitValue_analytic _ _ _ hA.toBlocks
    (hb.blocked (by have := (Finset.mem_filter.mp hg).2; omega))
    (.of_one hC (by decide)) (by simpa only [add_zero] using hA.vertex_clear hC hcone) hu

/-- The zero-transfer Ward relation at a given order near zero momentum, with the
explicit difference between the two top-level counterterms. The derivative is with
respect to the real time component of momentum. -/
def OpenWardNearOrigin (P : Params) (D : Ct) (j : ℕ) : Prop :=
  ∀ a b : Fin 4, ∀ᶠ t : ℝ in 𝓝 0,
    vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) (V5Zero.Dirac.restVec t) 0 a b =
      (P.e : ℂ) * deriv (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec s) a b)
        t +
      ((P.e ^ (2*j+1) * (D.d₁ electron (j-1) - D.d₂ electron (j-1)) : ℝ) : ℂ) *
        Dirac.gamma 0 a b

/-- If the Ward relation holds near zero energy, analyticity continues it to the electron
mass shell with the same sign and the same top-level counterterm contribution. -/
theorem openWard_at_shell {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j) (hW : OpenWardNearOrigin P D j) (a b : Fin 4) :
    vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec P.m) (V5Zero.Dirac.restVec P.m)
      0 a b =
      (P.e : ℂ) * deriv (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec s) a b)
        P.m +
      ((P.e ^ (2*j+1) * (D.d₁ electron (j-1) - D.d₂ electron (j-1)) : ℝ) : ℂ) *
        Dirac.gamma 0 a b := by
  have h₀ := rest_vertex_analytic hp hb 0 a b
  have h₁ := rest_self_analytic hp hb a b
  have h₂ : AnalyticOnNhd ℝ (fun t =>
      (P.e : ℂ) * deriv (fun s => selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec s) a b)
        t +
      ((P.e ^ (2*j+1) * (D.d₁ electron (j-1) - D.d₂ electron (j-1)) : ℝ) : ℂ) *
        Dirac.gamma 0 a b) (Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P)) :=
    fun t ht => (analyticAt_const.mul (h₁ t ht).deriv).add analyticAt_const
  have hr := (admissible_one hp).lightRadius_pos
  have hz : (0 : ℝ) ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P) :=
    ⟨by linarith [hp.hm], by linarith [hp.hm]⟩
  have hm : P.m ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P) :=
    ⟨by linarith [hp.hm], by linarith⟩
  exact h₀.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_Ioo hz (hW a b) hm

end

end QED.GradedProof.Bridge

end
