/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.OpenContinuation
public import QED.Frozen.Graded.WardIdentityZero
public import QED.Frozen.Graded.WardIdentityOne

/-! # The on-shell Ward identity and equality of counterterms at a fixed level -/

@[expose] public section

open Filter Topology Matrix Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.LeptonFamilies
open scoped Classical

namespace QED.GradedProof.Bridge

noncomputable section

private theorem rest_mem {P : Params} (hp : Regulated P) :
    P.m ∈ Ioo (-(P.m + lightRadius P)) (P.m + lightRadius P) := by
  have hr := (admissible_one hp).lightRadius_pos
  exact ⟨by linarith [hp.hm], by linarith⟩

private theorem rest_gamma {M : ℝ} (hM : 0 < M) {u : Fin 4 → ℂ}
    (hu : Dirac.slash (V5Zero.Dirac.restVec M) *ᵥ u = -((M : ℂ) • u)) :
    Dirac.gamma 0 *ᵥ u = u := by
  have hM' : (-(M : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hM.ne')
  apply smul_right_injective (Fin 4 → ℂ) hM'
  simp only
  rw [← Matrix.smul_mulVec, ← V5Zero.Dirac.slash_restVec, hu, neg_smul]

private theorem sandwich_rest_deriv {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j)
    (hon : IsOnShellAt P (electronFlavors P) D electron j) (u w : Fin 4 → ℂ)
    (hu : Dirac.gamma 0 *ᵥ u = u) :
    HasDerivAt (fun t => w ⬝ᵥ (selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) *ᵥ u))
      0 P.m := by
  obtain ⟨r, hr, A, B, hlim, _, hd⟩ := hon
  change HasDerivAt (GEx2.shellFun A B P.m) 0 (-P.m) at hd
  have hc : HasDerivAt (fun t : ℝ => -t) (-1) P.m := (hasDerivAt_id P.m).neg
  have hder : HasDerivAt (fun t => GEx2.shellFun A B P.m (-t) * (w ⬝ᵥ u)) 0 P.m := by
    simpa only [Function.comp_def, smul_zero, zero_mul] using
      (hd.scomp P.m hc).mul_const (w ⬝ᵥ u)
  apply hder.congr_of_eventuallyEq
  have hr' := (admissible_one hp).lightRadius_pos
  have hneigh (v : ℝ) (hv : 0 < v) :
      ∀ᶠ t : ℝ in 𝓝 P.m, -(P.m + v)^2 < -t^2 :=
    continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg
      (by nlinarith [hp.hm, mul_pos hp.hm hv])
  filter_upwards [hneigh r hr, hneigh (lightRadius P) hr'] with t ht ht'
  have he : selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t) =
      A (-t^2) • Dirac.slash (V5Zero.Dirac.restVec t) +
        (B (-t^2) * (P.m : ℂ)) • (1 : (Matrix (Fin 4) (Fin 4) ℂ)) := by
    ext a b
    have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
    have h₁ := selfLimit_tendsto hA hb
      (p := V5Zero.Dirac.restVec t)
      (by rw [V5Zero.Dirac.dot_restVec, LeptonFamilies.reach]; exact ht') a b
    have h₂ := hlim (V5Zero.Dirac.restVec t) (by rw [V5Zero.Dirac.dot_restVec]; exact ht) a b
    rw [V5Zero.Dirac.dot_restVec] at h₂
    exact tendsto_nhds_unique h₁ h₂
  rw [he, V5Zero.Dirac.slash_restVec]
  simp only [GEx2.shellFun, neg_sq, Matrix.add_mulVec, Matrix.smul_mulVec, hu,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

private theorem sandwich_vertex_zero {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j)
    (hK : IsChargeNormalizedAt P (electronFlavors P) D electron j)
    (u w : Fin 4 → ℂ) (hu : Dirac.slash (V5Zero.Dirac.restVec P.m) *ᵥ u = -((P.m : ℂ) • u))
    (hw : w ᵥ* Dirac.slash (V5Zero.Dirac.restVec P.m) = -((P.m : ℂ) • w)) :
    w ⬝ᵥ (vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec P.m)
      (V5Zero.Dirac.restVec P.m) 0 *ᵥ u) = 0 := by
  have hA : Admissible P (electronFlavors P) leptonRep := admissible_one hp
  have hr := hA.lightRadius_pos
  have hs : -(P.m + lightRadius P)^2 < -P.m^2 := by nlinarith [hp.hm]
  have hc : VertexCone P (electronFlavors P) (V5Zero.Dirac.restVec P.m)
    (V5Zero.Dirac.restVec P.m) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [V5Zero.Dirac.dot_restVec]; exact hs
    · rw [V5Zero.Dirac.dot_restVec]; exact hs
    · rw [sub_self]
      simp [Minkowski.dot_eq]
      positivity
  have hlim : Tendsto (fun ε => vertexPart {P with ε} (electronFlavors P) D electron j
      (V5Zero.Dirac.restVec P.m) (V5Zero.Dirac.restVec P.m) 0) (𝓝[>] 0)
      (𝓝 (vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec P.m)
        (V5Zero.Dirac.restVec P.m) 0)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b =>
      vertexLimit_tendsto hA hb hc 0 a b
  have hcont : Continuous (fun A : (Matrix (Fin 4) (Fin 4) ℂ) => w ⬝ᵥ (A *ᵥ u)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
    (hK (V5Zero.Dirac.restVec P.m) (V5Zero.Dirac.dot_restVec _)
      (by simp [V5Zero.Dirac.restVec, hp.hm])
      0 u w hu hw)

/-- On-shell and charge normalization at a fixed positive order force equality of the two
counterterms at that order, provided the zero-transfer Ward relation holds near zero momentum. -/
theorem openWard_level {P : Params} {D : Ct} {j : ℕ} (hp : Regulated P)
    (hb : BlockedBelow D leptonRep j)
    (hon : IsOnShellAt P (electronFlavors P) D electron j)
    (hK : IsChargeNormalizedAt P (electronFlavors P) D electron j)
    (hW : OpenWardNearOrigin P D j) :
    D.d₁ electron (j-1) = D.d₂ electron (j-1) := by
  obtain ⟨u, w, hu, hw, hne⟩ := WI2.exists_rest_sandwich_ne_zero hp.hm
  have hg := rest_gamma hp.hm hu
  let S (t : ℝ) := selfLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec t)
  let T : (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.of fun a b => deriv (fun t => S t a b) P.m
  let c : ℂ := ((P.e ^ (2*j+1) * (D.d₁ electron (j-1) - D.d₂ electron (j-1)) : ℝ) : ℂ)
  have hmat : vertexLimit P (electronFlavors P) D j (V5Zero.Dirac.restVec P.m)
    (V5Zero.Dirac.restVec P.m) 0 =
      (P.e : ℂ) • T + c • Dirac.gamma 0 := by
    ext a b
    exact openWard_at_shell hp hb hW a b
  have hS (a b : Fin 4) : HasDerivAt (fun t => S t a b) (T a b) P.m :=
    ((rest_self_analytic hp hb a b) _ (rest_mem hp)).differentiableAt.hasDerivAt
  have hD : HasDerivAt (fun t => w ⬝ᵥ (S t *ᵥ u)) (w ⬝ᵥ (T *ᵥ u)) P.m := by
    simp only [dotProduct, Matrix.mulVec]
    exact HasDerivAt.fun_sum fun a _ =>
      (HasDerivAt.fun_sum fun b _ => (hS a b).mul_const (u b)).const_mul (w a)
  have hz : w ⬝ᵥ (T *ᵥ u) = 0 :=
    hD.unique (sandwich_rest_deriv hp hb hon u w hg)
  have hv := sandwich_vertex_zero hp hb hK u w hu hw
  rw [hmat] at hv
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hz, mul_zero, zero_add, hg] at hv
  have hc : c = 0 := (mul_eq_zero.mp hv).resolve_right hne
  have hc' : P.e ^ (2*j+1) * (D.d₁ electron (j-1) - D.d₂ electron (j-1)) = 0 :=
    Complex.ofReal_eq_zero.mp hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left (pow_ne_zero _ hp.he))

/-- If the near-zero Ward relation is available at every order with equal lower
counterterms, on-shell renormalization implies equality throughout all the fixed levels,
including the Pauli–Villars partner flavours. -/
theorem d₁_eq_d₂_through_of_openWard (P : Params) (hp : Regulated P) (D : Ct) (n : ℕ)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep n)
    (hW : ∀ k < n, (∀ f l, l < k → D.d₁ f l = D.d₂ f l) →
      OpenWardNearOrigin P D (k+1)) :
    ∀ f k, k < n → D.d₁ f k = D.d₂ f k := by
  suffices h : ∀ k < n, ∀ f, D.d₁ f k = D.d₂ f k from fun f k hk => h k hk f
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk f
    have hlow : ∀ f l, l < k → D.d₁ f l = D.d₂ f l :=
      fun f l hl => ih l hl (hl.trans hk) f
    have hb : BlockedBelow D leptonRep (k+1) := fun f l hl => hD.1 f l (by omega)
    obtain ⟨hon, hK⟩ := (hD.2 (k+1) (by omega) (by omega)).1 electron (rep_eq _)
    have he := openWard_level hp hb hon hK (hW k hk hlow)
    have hf := hD.1 f k hk
    rw [rep_eq] at hf
    simpa only [Nat.add_sub_cancel] using (hf.1.trans (he.trans hf.2.1.symm))

end

end QED.GradedProof.Bridge

end
