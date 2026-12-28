/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.DysonLow
public import QED.GradedProof.X2Seal

/-!
# The LSZ amplitudes of orders `e` and `e³`

* `isLSZAmplitudePart_one`: the order-`1` amplitude is the tree `e ū' γ^μ u`.
* `isLSZAmplitudePart_three`: the order-`3` amplitude is `lszThree`, the sandwiched vertex limit
  plus the one-loop photon leg on the tree.
* `lszThree_eq`: on shell the photon leg acts as the scalar `κ = D(q²) Pol₁(q²) q²`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

open QED.GradedProof.X2 (legLim zLim_photonLeg_spacelike dprop sum_legOne_mul
  dotProduct_tree_mulVec sum_lower_mul_gamma_sandwich photonPropagator_zero_eq)
open QED.GradedProof.X1F (outLim inLim)

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The tree vertex `e γ^ν`. -/
noncomputable def tree (ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (P.e : ℂ) * Dirac.gamma ν i j

theorem vertexPart_zero_eq_tree (ε : ℝ) (r' r : Fin 4 → ℝ) (ν : Fin 4) :
    vertexPart { P with ε := ε } Φ D Φ.openLine 0 r' r ν = tree P ν := by
  ext i j
  exact X1F.vertexPart_zero_apply _ Φ D _ _ _ ν i j

/-- **The order-`1` LSZ amplitude is the tree.** -/
theorem isLSZAmplitudePart_one {rep : F → F} {m₀ : ℝ}
    (hT : ∀ ε > 0, X1C.T9Hyps { P with ε := ε } Φ D rep m₀) (p' p : Fin 4 → ℝ) :
    IsLSZAmplitudePart P Φ D 1 p' p fun s' s μ =>
      Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
        (tree P μ *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s) := by
  refine X1.isLSZAmplitudePart_of_tendsto fun s' s μ => ⟨fun _ => _, ?_, tendsto_const_nhds⟩
  refine Eventually.of_forall fun x _ _ => tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := (dyson_low (hT ε hε) x.1 x.2 μ).1
  unfold connMatrixAt at h
  rw [X1.sandwich, h, vertexPart_zero_eq_tree, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, one_div, inv_mul_cancel₀ I_ne_zero, one_mul]

/-- The order-`3` LSZ amplitude at `(p', p)` from the order-`3` vertex limit `V₁`. -/
noncomputable def lszThree (rep : F → F) (m₀ : ℝ) (V₁ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (p' p : Fin 4 → ℝ) (s' s : Fin 2) (μ : Fin 4) : ℂ :=
  Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
      (V₁ μ *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s) +
    ∑ ν, legLim P Φ D rep m₀ 1 (p' - p) ν μ *
      (Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
        (tree P ν *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s))

/-- **The order-`3` LSZ amplitude.** -/
theorem isLSZAmplitudePart_three (rep : F → F) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hmass : ∀ g, m₀ ≤ Φ.mass g) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hopen : rep Φ.openLine = Φ.openLine) (hD : IsRenormalizedThrough P Φ D rep 2)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2)
    (hp : Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) {V₁ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV₁ : ∀ μ, Tendsto (fun ε => vertexPart { P with ε := ε } Φ D Φ.openLine 1 p' p μ)
      (𝓝[>] 0) (𝓝 (V₁ μ))) :
    IsLSZAmplitudePart P Φ D 3 p' p (lszThree P Φ D rep m₀ V₁ p' p) := by
  classical
  set m := Φ.mass Φ.openLine with hm_def
  have hm : 0 < m := hm₀.trans_le (hmass _)
  have h₁ := GEx2.sum_eq_zero_of_blocks rep hrep Φ.coeff hPV₁
  have h₂ := GEx2.sum_eq_zero_of_blocks rep hrep (fun f => Φ.coeff f * Φ.mass f ^ 2) hPV₂
  obtain ⟨R₁, hR₁, A₁, B₁, hAB₁, h0₁, hd₁⟩ :=
    ((hD.2 1 le_rfl (by norm_num)).1 Φ.openLine hopen).1
  obtain ⟨R₂, hR₂, A₂, B₂, hAB₂, h0₂, hd₂⟩ :=
    ((hD.2 2 (by norm_num) le_rfl).1 Φ.openLine hopen).1
  have hA₁ : ContinuousAt A₁ (-m ^ 2) :=
    X1C.continuousAt_A_selfEnergyPart_one P Φ D Φ.openLine hm hmγ hΛ
      (R := m + R₁) (by linarith) A₁ B₁ hAB₁
  have hA₂ : ContinuousAt A₂ (-m ^ 2) :=
    X1.continuousAt_A_selfEnergyPart_two P Φ D Φ.openLine m₀ hm₀ hmass hmγ hΛ h₁ h₂
      (R := m + R₂) (by linarith) A₂ B₂ hAB₂
  obtain ⟨W₁, hW₁, hW₁c⟩ :=
    X1D.exists_vertexPart_one_offShell P Φ D Φ.openLine hm hmγ hΛ hp hp' hp0 hp0'
  have eW₁ : W₁ (p', p) = V₁ := funext fun μ =>
    tendsto_nhds_unique (hW₁.self_of_nhds μ) (hV₁ μ)
  have hZ := fun ν μ => zLim_photonLeg_spacelike hq P Φ D rep m₀ hm₀ hmass hmγ hΛ hrep hPV₁
    hPV₂ hD (d := 1) (by norm_num) ν μ
  choose PL hPL using hZ
  have hsubT : Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1 - x.2) (𝓝 (p', p))
      (𝓝 (p' - p)) :=
    (continuous_fst.sub continuous_snd).tendsto (p', p)
  refine X1.isLSZAmplitudePart_of_tendsto fun s' s μ => ?_
  set w := Dirac.bar (Dirac.spinor m p' s') with hw_def
  set u := Dirac.spinor m p s with hu_def
  have hu : Dirac.slash p *ᵥ u = -((m : ℂ) • u) := Dirac.slash_mulVec_spinor _ p hp s
  have hw : w ᵥ* Dirac.slash p' = -((m : ℂ) • w) :=
    Dirac.bar_vecMul_slash _ p' _ (Dirac.slash_mulVec_spinor _ p' hp' s')
  have hcβ : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ => w ⬝ᵥ (M *ᵥ u) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  refine ⟨fun x => w ⬝ᵥ ((W₁ x μ + ∑ ν, PL ν μ (x.1 - x.2) • tree P ν +
    outLim m A₁ B₁ A₂ B₂ 1 x.1 * tree P μ + tree P μ * inLim m A₁ B₁ A₂ B₂ 1 x.2) *ᵥ u), ?_, ?_⟩
  · -- the `ε → 0⁺` limits at off-shell pairs near `(p', p)`
    have Ed : ∀ᶠ x : (Fin 4 → ℝ) × (Fin 4 → ℝ) in 𝓝 (p', p), ∀ ν, Tendsto
        (fun ε : ℝ => X1C.photonLeg { P with ε := ε } Φ D 1 (x.1 - x.2) ν μ) (𝓝[>] 0)
        (𝓝 (PL ν μ (x.1 - x.2))) :=
      eventually_all.2 fun ν => hsubT.eventually (hPL ν μ).1
    have E₁ := X1F.eventually_dot_gt_of_shell hm hR₁ hp
    have E₂ := X1F.eventually_dot_gt_of_shell hm hR₂ hp
    have E₁' := X1F.eventually_dot_gt_of_shell hm hR₁ hp'
    have E₂' := X1F.eventually_dot_gt_of_shell hm hR₂ hp'
    filter_upwards [Ed, hW₁, continuous_fst.continuousAt.eventually E₁',
      continuous_fst.continuousAt.eventually E₂', continuous_snd.continuousAt.eventually E₁,
      continuous_snd.continuousAt.eventually E₂] with x e1 v1 a1 a2 b1 b2 hx1 hx2
    have hO := X1F.tendsto_outLeg P Φ D hx1 (hAB₁ x.1 a1) (hAB₂ x.1 a2) 1
    have hI := X1F.tendsto_inLeg P Φ D hx2 (hAB₁ x.2 b1) (hAB₂ x.2 b2) 1
    have hT' := (((v1 μ).add (tendsto_finsetSum Finset.univ fun ν _ =>
      (e1 ν).smul (tendsto_const_nhds (x := tree P ν)))).add
        (hO.mul (tendsto_const_nhds (x := tree P μ)))).add
          ((tendsto_const_nhds (x := tree P μ)).mul hI)
    refine ((hcβ.tendsto _).comp hT').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := (dyson_low (X1C.T9Hyps.of_x1 P Φ D rep m₀ hm₀ hmass hmγ hΛ hrep hPV₁ hPV₂ hD hε)
      x.1 x.2 μ).2
    unfold connMatrixAt at h
    simp only [vertexPart_zero_eq_tree] at h
    rw [X1.sandwich, h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, one_div,
      inv_mul_cancel₀ I_ne_zero, one_mul]
    rfl
  · -- the off-shell limit
    have hfst := WickModel.LszLimit.tendsto_fst_offShell m p' p
    have hsnd := WickModel.LszLimit.tendsto_snd_offShell m p' p
    have lO := (X1F.tendsto_vecMul_outLim hm hp' hA₁ h0₁ hd₁ hA₂ h0₂ hd₂ hw one_ne_zero).comp hfst
    have lI := (X1F.tendsto_inLim_mulVec hm hp hA₁ h0₁ hd₁ hA₂ h0₂ hd₂ hu one_ne_zero).comp hsnd
    have lV : Tendsto (fun x => W₁ x μ) (𝓝[WickModel.LszLimit.offShellPairs m] (p', p))
        (𝓝 (V₁ μ)) := by
      rw [← eW₁]
      exact ((tendsto_pi_nhds.1 hW₁c.tendsto) μ).mono_left nhdsWithin_le_nhds
    have lL : ∀ ν, Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => PL ν μ (x.1 - x.2))
        (𝓝[WickModel.LszLimit.offShellPairs m] (p', p))
        (𝓝 (legLim P Φ D rep m₀ 1 (p' - p) ν μ)) := fun ν => by
      have h := ((hPL ν μ).2.1.tendsto).comp hsubT
      rw [(hPL ν μ).2.2] at h
      exact h.mono_left nhdsWithin_le_nhds
    have t1 := (hcβ.tendsto _).comp lV
    have t2 := tendsto_finsetSum Finset.univ fun ν _ =>
      (lL ν).mul (tendsto_const_nhds (x := w ⬝ᵥ (tree P ν *ᵥ u)))
    have t3 := ((continuous_id.dotProduct (continuous_const (y := tree P μ *ᵥ u))).tendsto _).comp
      lO
    have t4 := (((continuous_const (y := w ᵥ* tree P μ)).dotProduct continuous_id).tendsto _).comp
      lI
    have t := ((t1.add t2).add t3).add t4
    simp only [id_eq, zero_dotProduct, dotProduct_zero, add_zero] at t
    refine t.congr fun x => ?_
    simp only [Function.comp_apply, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec w (outLim _ _ _ _ _ _ _),
      Matrix.dotProduct_mulVec w (tree P μ) (inLim _ _ _ _ _ _ _ *ᵥ u)]

omit [DecidableEq F] in
/-- On shell the one-loop photon leg on the tree is the scalar `κ = D(q²) a q²`. -/
theorem lszThree_eq (rep : F → F) (m₀ : ℝ) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2)
    (hp : Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2) (V₁ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (s' s : Fin 2) (μ : Fin 4) :
    lszThree P Φ D rep m₀ V₁ p' p s' s μ =
      Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
          (V₁ μ *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s) +
        (P.e : ℂ) * (dprop P.mγ P.Λ (Minkowski.dot (p' - p) (p' - p)) *
            X2.polOne P Φ D (Minkowski.dot (p' - p) (p' - p)) *
            ((Minkowski.dot (p' - p) (p' - p) : ℝ) : ℂ)) *
          (Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
            (Dirac.gamma μ *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s)) := by
  set m := Φ.mass Φ.openLine
  set w := Dirac.bar (Dirac.spinor m p' s') with hw_def
  set u := Dirac.spinor m p s with hu_def
  have hu : Dirac.slash p *ᵥ u = -((m : ℂ) • u) := Dirac.slash_mulVec_spinor _ p hp s
  have hw : w ᵥ* Dirac.slash p' = -((m : ℂ) • w) :=
    Dirac.bar_vecMul_slash _ p' _ (Dirac.slash_mulVec_spinor _ p' hp' s')
  have hY : ∑ ν, ((Minkowski.lower (p' - p) ν : ℝ) : ℂ) * (w ⬝ᵥ (tree P ν *ᵥ u)) = 0 := by
    simp only [tree, dotProduct_tree_mulVec, mul_left_comm _ (P.e : ℂ), ← Finset.mul_sum,
      sum_lower_mul_gamma_sandwich hu hw, mul_zero]
  have L := sum_legOne_mul (p' - p) (photonPropagator_zero_eq P.mγ P.Λ (p' - p))
    (X2.piOneLim_eq P Φ D (p' - p)) _ hY μ
  change w ⬝ᵥ (V₁ μ *ᵥ u) + (∑ ν, (∑ ρ, QED.OneLoop.photonPropagator P.mγ P.Λ 0 (p' - p) ν ρ *
      X1E.piOneLim P Φ D (p' - p) μ ρ) * (w ⬝ᵥ (tree P ν *ᵥ u))) = _
  rw [L, tree, dotProduct_tree_mulVec]
  ring

end QED.GradedProof.Lande

end
