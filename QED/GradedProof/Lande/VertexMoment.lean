/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.SmoothMoment
public import QED.FourLoop.PowerCounting.JointVertex
public import QED.FourLoop.PowerCounting.SharpTwo

/-!
# The 1PI vertex of the electron at zero momentum transfer, through order `e⁹`

`exists_vertex_limits`: at fixed regulators, for counterterms renormalized through `e^(2n)`, the
form factors of the order-`e^(2n+1)` 1PI vertex satisfy `F₁ → 0`, and `F₂` has a real limit, as
`q → 0⁺` in the Breit frame. No heavy leptons.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop
open QED.OrderNine (Ct flavors Regulated)
open QED.PowerCounting (vertex0)

namespace QED.GradedProof.Lande

/-- Renormalization through a higher order contains renormalization through a lower one. -/
theorem isRenormalizedThrough_mono {P : Params} {F : Type} [Fintype F] [DecidableEq F]
    {Φ : Lepton.Flavors F} {D : Counterterms F} {rep : F → F} {n N : ℕ} (h : n ≤ N)
    (hD : IsRenormalizedThrough P Φ D rep N) : IsRenormalizedThrough P Φ D rep n :=
  ⟨fun f k hk => hD.1 f k (hk.trans_le h), fun j h1 hj => hD.2 j h1 (hj.trans h)⟩

variable {P : Params} {D : Ct}

/-- The `ε → 0⁺` limit of the order-`K` 1PI vertex at the Breit pair. -/
noncomputable def breitVertex (P : Params) (D : Ct) (K : ℕ) (q : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  vertex0 P D (fun C _ => IsOnePI C) K (breitOut P.m q) (breitIn P.m q)

theorem vertexRegion_breit (hp : Regulated P) (q : ℝ) :
    PowerCounting.Network.VertexRegion P (breitOut P.m q) (breitIn P.m q) :=
  PowerCounting.Network.spacelike hp (dot_breitOut q) (dot_breitIn q)
    (by rw [dot_breit_sub]; positivity)

theorem isFamilyVertexLimit_breitVertex (hp : Regulated P) (hD : OrderNine.lower P D) {K : ℕ}
    (hK : K ≤ 9) (q : ℝ) : IsFamilyVertexLimit P (flavors P) D (fun C _ => IsOnePI C) K
      (breitOut P.m q) (breitIn P.m q) (breitVertex P D K q) :=
  PowerCounting.Network.family hp hD _ hK (fun _ _ _ h => h) (vertexRegion_breit hp q)

theorem differentiableAt_breitVertex (hp : Regulated P) (hD : OrderNine.lower P D) {K : ℕ}
    (hK : K ≤ 9) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun q => breitVertex P D K q μ i j) 0 := by
  have hv := PowerCounting.Joint.pair hp hD (fun C _ => IsOnePI C) hK (fun _ _ _ h => h)
    (x := ![breitOut P.m 0, breitIn P.m 0]) (vertexRegion_breit hp 0) μ i j
  have hx : DifferentiableAt ℝ (fun q => ![breitOut P.m q, breitIn P.m q]) 0 := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact differentiable_breitOut hp.hm 0
    · exact differentiable_breitIn hp.hm 0
  exact DifferentiableAt.comp (0 : ℝ) (f := fun q => ![breitOut P.m q, breitIn P.m q])
    (g := fun y : Fin 2 → Fin 4 → ℝ => vertex0 P D (fun C _ => IsOnePI C) K (y 0) (y 1) μ i j) hv hx

/-- The charge condition at the rest pair, for the limit vertex. -/
theorem breitVertex_zero (hp : Regulated P) {N n : ℕ} (hN : 2 ≤ N)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep N) (h1 : 1 ≤ n) (hn : n ≤ N)
    (h4 : n ≤ 4) (μ : Fin 4) :
    Dirac.bar (Dirac.spinor P.m (breitIn P.m 0) 0) ⬝ᵥ
      (breitVertex P D (2 * n + 1) 0 μ *ᵥ Dirac.spinor P.m (breitIn P.m 0) 0) = 0 := by
  have hr := dot_breitIn (m := P.m) 0
  have hu := Dirac.slash_mulVec_spinor P.m _ hr 0
  have hl := isFamilyVertexLimit_breitVertex hp (isRenormalizedThrough_mono hN hD)
    (K := 2 * n + 1) (by omega) 0
  rw [breitOut_zero] at hl
  have hl' : Tendsto (fun ε => familyVertex { P with ε := ε } (flavors P) D (fun C _ => IsOnePI C)
      (2 * n + 1) (breitIn P.m 0) (breitIn P.m 0) μ) (𝓝[>] 0)
      (𝓝 (breitVertex P D (2 * n + 1) 0 μ)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hl μ i j
  have hc : Continuous fun A : Matrix (Fin 4) (Fin 4) ℂ =>
      Dirac.bar (Dirac.spinor P.m (breitIn P.m 0) 0) ⬝ᵥ
        (A *ᵥ Dirac.spinor P.m (breitIn P.m 0) 0) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact tendsto_nhds_unique ((hc.tendsto _).comp hl')
    (((hD.2 n h1 hn).1 (Sum.inl 0) rfl).2 _ hr (breitIn_zero_pos hp.hm 0) μ _ _ hu
      (Dirac.bar_vecMul_slash P.m _ _ hu))

/-- **The form factors of the 1PI vertex at zero momentum transfer**, at fixed regulators: `F₁ → 0`
and `F₂` has a real limit. -/
theorem exists_vertex_limits (hp : Regulated P) {N n : ℕ} (hN : 2 ≤ N)
    (hD : IsRenormalizedThrough P (flavors P) D leptonRep N) (h1 : 1 ≤ n) (hn : n ≤ N)
    (h4 : n ≤ 4) {G : ℝ → ℂ × ℂ}
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e P.m (breitOut P.m q) (breitIn P.m q)
      (breitVertex P D (2 * n + 1) q) (G q)) :
    ∃ a : ℝ, Tendsto (fun q => (G q).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  have hl := isRenormalizedThrough_mono hN hD
  refine exists_limit_of_smooth hp.hm hp.he
    (fun μ i j => differentiableAt_breitVertex hp hl (K := 2 * n + 1) (by omega) μ i j)
    (breitVertex_zero hp hN hD h1 hn h4) hG ?_
  filter_upwards [hG, self_mem_nhdsWithin] with q hq (hq0 : 0 < q)
  have hs : 0 < Minkowski.dot (breitOut P.m q - breitIn P.m q)
      (breitOut P.m q - breitIn P.m q) := by rw [dot_breit_sub]; positivity
  rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' (dot_breitOut q) (dot_breitIn q) hs hq]
  exact conj_formFactorProj₂ _ _ _ _ fun μ => PowerCounting.RealForm.vertex_fixed hp hl _
    (k := 2 * n + 1) (by omega) (fun _ _ _ h => h) (vertexRegion_breit hp q) μ

end QED.GradedProof.Lande

end
