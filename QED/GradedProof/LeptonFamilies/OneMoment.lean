/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Chain
public import QED.GradedProof.Lande.LszVertex

/-!
# One magnetic moment, for every lepton and at every number of loops

`lsz_iff_vertex`: in a theory with any number of leptons, renormalized through order `e^(2L)`, `μ`
is the magnetic moment of the LSZ amplitude through `L` loops if and only if it is the magnetic
moment of the renormalized 1PI vertex through `L` loops. The external lepton is any one of the
physical leptons.

The insertions on the open lepton line vanish on shell; the vacuum-polarization chain on the
external photon is `o(q)`, because each vacuum polarization is.
-/

@[expose] public section

open Matrix Complex Filter Topology Asymptotics
open QED.WickModel QED.Graded QED.OneLoop
open QED.PowerCounting (Vec)

namespace QED.LeptonFamilies

open QED.GradedProof QED.GradedProof.Lande

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {b K L : ℕ}

/-- The limit `ε → 0⁺` of the vertex of order `e^K` at the Breit pair of the open lepton. -/
def restVertex (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (q : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  coneVertex P Φ D K (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q)

theorem Admissible.breit_cone (hA : Admissible P Φ rep) (q : ℝ) : VertexCone P Φ
    (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) :=
  hA.vertex_shell (dot_breitOut q) (dot_breitIn q) (by rw [dot_breit_sub]; positivity)

theorem restVertex_limit (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b)
    (hK : K ≤ 2 * b + 1) (q : ℝ) : IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C) K
      (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) (restVertex P Φ D K q) :=
  coneVertex_limit hA hD hK (hA.breit_cone q)

/-- The magnetic component of the 1PI vertex of order `K` at the Breit pair. -/
def vertexPull (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (q : ℝ) : ℂ :=
  Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) (breitOut (Φ.mass Φ.openLine) q) 0) ⬝ᵥ
    (restVertex P Φ D K q 2 *ᵥ
      Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) q) 0)

/-- The magnetic component of the LSZ amplitude of order `K` at the Breit pair. -/
def amplitudePull (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (q : ℝ) : ℂ :=
  (1 / I) * (Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) (breitOut (Φ.mass Φ.openLine) q) 0) ⬝ᵥ
    (chain P Φ D K (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q) 2 *ᵥ
      Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) q) 0))

/-- The vertex moment is a statement on the asymptotics of the magnetic component. -/
theorem vertex_moment_iff (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b) (hL : L ≤ b)
    {μ : ℝ} : IsVertexResponseMomentThrough P Φ D L μ ↔
      (fun q : ℝ => ∑ j ∈ Finset.range (L + 1), vertexPull P Φ D (2 * j + 1) q -
        2 * I * Φ.mass Φ.openLine * μ * q) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hm := hA.mass_pos Φ.openLine
  have hlim (j : ℕ) (hj : j ≤ L) (q : ℝ) :=
    restVertex_limit hA hD (K := 2 * j + 1) (by omega) q
  constructor
  · intro h
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, H⟩ := h c hc
    filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
    obtain ⟨V, hV, hb⟩ := H q (breitOut _ q) (breitIn _ q) (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq.1 hq.2 rfl rfl rfl rfl rfl rfl
    have e : ∑ j ∈ Finset.range (L + 1), vertexPull P Φ D (2 * j + 1) q =
        ∑ j ∈ Finset.range (L + 1),
          Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) (breitOut (Φ.mass Φ.openLine) q) 0) ⬝ᵥ
          (V j 2 *ᵥ Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) q) 0) :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have : V j = restVertex P Φ D (2 * j + 1) q := funext fun μ => Matrix.ext fun a b =>
          tendsto_nhds_unique (hV j hj' μ a b) (hlim j hj' q μ a b)
        rw [this, vertexPull]
    rw [e, Real.norm_of_nonneg hq.1.le]
    exact hb
  · intro h c hc
    obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 (isLittleO_iff.1 h hc)
    refine ⟨δ, hδ, fun q p' p hp' hpp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_breit q hp' hpp hp0' hp0 h1' h1 h2' h2 h3' h3
    refine ⟨fun j => restVertex P Φ D (2 * j + 1) q, fun j hj => hlim j hj q, ?_⟩
    have hb := H ⟨hq, hqδ⟩
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg hq.le] at hb
    exact hb

section Renormalized

variable (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
include hA hD

/-- The LSZ moment is a statement on the asymptotics of the magnetic component. -/
theorem lsz_moment_iff (ho : rep Φ.openLine = Φ.openLine) (hL : L ≤ b) {μ : ℝ} :
    IsLSZResponseMomentThrough P Φ D L μ ↔
      (fun q : ℝ => ∑ j ∈ Finset.range (L + 1), amplitudePull P Φ D (2 * j + 1) q -
        2 * I * Φ.mass Φ.openLine * μ * q) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hm := hA.mass_pos Φ.openLine
  have hlim (j : ℕ) (hj : j ≤ L) (q : ℝ) :=
    amplitude_chain hA hD ho (dot_breitOut (m := Φ.mass Φ.openLine) q) (dot_breitIn q)
      (by rw [dot_breit_sub]; positivity) (K := 2 * j + 1) (by omega)
  constructor
  · intro h
    refine isLittleO_iff.2 fun c hc => ?_
    obtain ⟨δ, hδ, H⟩ := h c hc
    filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
    obtain ⟨M, hM, hb⟩ := H q (breitOut _ q) (breitIn _ q) (dot_breitOut q) (dot_breitIn q)
      (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq.1 hq.2 rfl rfl rfl rfl rfl rfl
    have e : ∑ j ∈ Finset.range (L + 1), amplitudePull P Φ D (2 * j + 1) q =
        ∑ j ∈ Finset.range (L + 1), M j 0 0 2 :=
      Finset.sum_congr rfl fun j hj => by
        have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [X1.eq_of_isLSZAmplitudePart (Φ := Φ) hm.ne' (dot_breitOut q) (dot_breitIn q)
          (hM j hj') (hlim j hj' q), amplitudePull]
    rw [e, Real.norm_of_nonneg hq.1.le]
    exact hb
  · intro h c hc
    obtain ⟨δ, hδ, H⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 (isLittleO_iff.1 h hc)
    refine ⟨δ, hδ, fun q p' p hp' hpp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_breit q hp' hpp hp0' hp0 h1' h1 h2' h2 h3' h3
    refine ⟨_, fun j hj => hlim j hj q, ?_⟩
    have hb := H ⟨hq, hqδ⟩
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg hq.le] at hb
    exact hb

/-- The photon-leg insertion of every order is `o(q)` in the Breit frame. -/
theorem photonLeg_isLittleO (hK : K ≤ 2 * b + 1) (m : ℝ) (ν μ : Fin 4) :
    (fun q : ℝ => photonLeg P Φ D K (breitOut m q - breitIn m q) ν μ) =o[𝓝[>] 0]
      fun q : ℝ => q := by
  set d : ℝ → Vec := fun q => breitOut m q - breitIn m q with hd
  have hdq (q : ℝ) : d q = q • ![0, 1, 0, 0] := by
    ext i
    fin_cases i <;> simp [hd, breitOut, breitIn]
  have hd0 : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous d := continuous_breitOut.sub continuous_breitIn
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hdq 0, zero_smul] at this
  have hO : d =O[𝓝[>] 0] fun q : ℝ => q :=
    IsBigO.of_bound ‖(![0, 1, 0, 0] : Vec)‖ (Eventually.of_forall fun q => by
      rw [hdq, norm_smul, mul_comm])
  have h00 : 0 ≤ Minkowski.dot (0 : Vec) 0 := by simp [Minkowski.dot_eq]
  refine IsLittleO.fun_sum fun ρ _ => ?_
  have h1 : (fun q => photonPropagator P.mγ P.Λ 0 (d q) ν ρ) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((X2.continuousAt_photonPropagator_spacelike h00 hA.photon_pos hA.cutoff_pos ν
      ρ).tendsto.comp hd0).isBigO_one ℝ
  have h2 : (fun q => vacuumLimit P Φ D K (d q) μ ρ) =o[𝓝[>] 0] fun q : ℝ => q :=
    ((vacuumLimit_isLittleO hA hD hK μ ρ).comp_tendsto hd0).trans_isBigO hO
  simpa using h1.mul_isLittleO h2

/-- **The photon chain changes the magnetic component by `o(q)`.** -/
theorem amplitudePull_sub (hK : K ≤ 2 * b + 1) :
    (fun q : ℝ => amplitudePull P Φ D K q - vertexPull P Φ D K q) =o[𝓝[>] 0] fun q : ℝ => q := by
  have hm := hA.mass_pos Φ.openLine
  set m := Φ.mass Φ.openLine with hmdef
  set w : ℝ → Fin 4 → ℂ := fun q => Dirac.bar (Dirac.spinor m (breitOut m q) 0) with hw
  set u : ℝ → Fin 4 → ℂ := fun q => Dirac.spinor m (breitIn m q) 0 with hu
  set A : ℕ → Fin 4 → ℝ → ℂ := fun i ν q =>
    w q ⬝ᵥ (chain P Φ D i (breitOut m q) (breitIn m q) ν *ᵥ u q) with hA'
  have e (q : ℝ) : amplitudePull P Φ D K q - vertexPull P Φ D K q =
      (1 / I) * ∑ i : Fin K, ∑ ν,
        photonLeg P Φ D (K - i) (breitOut m q - breitIn m q) ν 2 * A i ν q := by
    have h : chain P Φ D K (breitOut m q) (breitIn m q) 2 =
        I • restVertex P Φ D K q 2 + ∑ i : Fin K, ∑ ν,
          photonLeg P Φ D (K - i) (breitOut m q - breitIn m q) ν 2 •
            chain P Φ D i (breitOut m q) (breitIn m q) ν := by
      rw [chain, solvePhoton]
      rfl
    rw [amplitudePull, vertexPull, ← hmdef, h, add_mulVec, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel I_ne_zero, one_mul,
      add_sub_cancel_left]
    simp only [hA', hw, hu, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hbd (i : ℕ) (hi : i ≤ 2 * b + 1) (ν : Fin 4) : A i ν =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
    have hx : Tendsto (fun q => (breitOut m q, breitIn m q)) (𝓝 0)
        (𝓝 (breitOut m 0, breitIn m 0)) :=
      (continuous_breitOut.prodMk continuous_breitIn).tendsto 0
    have hC := (chain_continuous hA hD.1 (hA.breit_cone 0)
      (by rw [dot_breit_sub]; positivity) hi ν).comp hx
    have hw0 : Continuous w := by
      have h := continuous_spinor_breitOut hm (m := m) 0
      simp only [hw, Dirac.bar]
      fun_prop
    have hu0 := (continuous_spinor_breitIn hm 0).tendsto (0 : ℝ)
    have hT : Tendsto (A i ν) (𝓝 0) (𝓝 (A i ν 0)) := by
      simp only [hA', mulVec, dotProduct]
      exact tendsto_finsetSum _ fun a _ => (tendsto_pi_nhds.1 (hw0.tendsto 0) a).mul
        (tendsto_finsetSum _ fun c _ =>
          (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hC a) c).mul (tendsto_pi_nhds.1 hu0 c))
    exact (hT.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  simp only [e]
  refine IsLittleO.const_mul_left (IsLittleO.fun_sum fun i _ => IsLittleO.fun_sum fun ν _ => ?_) _
  simpa using (photonLeg_isLittleO hA hD ((Nat.sub_le K i).trans hK) m ν 2).mul_isBigO
    (hbd i (i.2.le.trans hK) ν)

/-- **The LSZ amplitude and the renormalized 1PI vertex have the same magnetic moment**, for every
physical lepton on the external line and at every number `L ≤ b` of loops, in a theory renormalized
through order `e^(2b)`. -/
theorem lsz_iff_vertex (ho : rep Φ.openLine = Φ.openLine) (hL : L ≤ b) {μ : ℝ} :
    IsLSZResponseMomentThrough P Φ D L μ ↔ IsVertexResponseMomentThrough P Φ D L μ := by
  rw [lsz_moment_iff hA hD ho hL, vertex_moment_iff hA hD.1 hL]
  have h : (fun q : ℝ => ∑ j ∈ Finset.range (L + 1),
      (amplitudePull P Φ D (2 * j + 1) q - vertexPull P Φ D (2 * j + 1) q)) =o[𝓝[>] 0]
        fun q : ℝ => q :=
    IsLittleO.fun_sum fun j hj => amplitudePull_sub hA hD (by
      have := Finset.mem_range.1 hj
      omega)
  constructor
  · intro h1
    refine (h1.sub h).congr_left fun q => ?_
    rw [Finset.sum_sub_distrib]
    ring
  · intro h1
    refine (h1.add h).congr_left fun q => ?_
    rw [Finset.sum_sub_distrib]
    ring

end Renormalized

/-! ### The form factors at zero momentum transfer -/

theorem restVertex_differentiable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b)
    (hK : K ≤ 2 * b + 1) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun q => restVertex P Φ D K q μ i j) 0 := by
  have hm := hA.mass_pos Φ.openLine
  have hv := coneVertex_differentiable hA hD hK
    (x := ![breitOut (Φ.mass Φ.openLine) 0, breitIn (Φ.mass Φ.openLine) 0]) (hA.breit_cone 0) μ i j
  have hx : DifferentiableAt ℝ
      (fun q => ![breitOut (Φ.mass Φ.openLine) q, breitIn (Φ.mass Φ.openLine) q]) 0 := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact differentiable_breitOut hm 0
    · exact differentiable_breitIn hm 0
  exact DifferentiableAt.comp (0 : ℝ)
    (f := fun q => ![breitOut (Φ.mass Φ.openLine) q, breitIn (Φ.mass Φ.openLine) q])
    (g := fun y : Fin 2 → Fin 4 → ℝ => coneVertex P Φ D K (y 0) (y 1) μ i j) hv hx

/-- The charge condition at the rest pair, for the limit vertex. -/
theorem restVertex_zero (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (ho : rep Φ.openLine = Φ.openLine) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ b) (μ : Fin 4) :
    Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) 0) 0) ⬝ᵥ
      (restVertex P Φ D (2 * j + 1) 0 μ *ᵥ
        Dirac.spinor (Φ.mass Φ.openLine) (breitIn (Φ.mass Φ.openLine) 0) 0) = 0 := by
  have hm := hA.mass_pos Φ.openLine
  set m := Φ.mass Φ.openLine with hmdef
  have hr := dot_breitIn (m := m) 0
  have hu := Dirac.slash_mulVec_spinor m _ hr 0
  have hl := restVertex_limit hA hD.1 (K := 2 * j + 1) (by omega) 0
  rw [← hmdef, breitOut_zero] at hl
  have hl' : Tendsto (fun ε => familyVertex {P with ε := ε} Φ D (fun C _ => IsOnePI C)
      (2 * j + 1) (breitIn m 0) (breitIn m 0) μ) (𝓝[>] 0) (𝓝 (restVertex P Φ D (2 * j + 1) 0 μ)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hl μ i j
  have hc : Continuous fun A : Matrix (Fin 4) (Fin 4) ℂ =>
      Dirac.bar (Dirac.spinor m (breitIn m 0) 0) ⬝ᵥ (A *ᵥ Dirac.spinor m (breitIn m 0) 0) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact tendsto_nhds_unique ((hc.tendsto _).comp hl')
    (((hD.2 j h1 hj).1 Φ.openLine ho).2 _ hr (breitIn_zero_pos hm 0) μ _ _ hu
      (Dirac.bar_vecMul_slash m _ _ hu))

/-- The limit of the vertex of odd order is fixed by the Dirac conjugation. -/
theorem coneVertex_sharp (hA : Admissible P Φ rep) {j : ℕ} (hD : BlockedBelow D rep j)
    {p' p : Vec} (hr : VertexCone P Φ p' p) (μ : Fin 4) :
    SE2Real.sharp (coneVertex P Φ D (2 * j + 1) p' p μ) =
      coneVertex P Φ D (2 * j + 1) p' p μ :=
  vertexLimit_sharp hA hD hr μ

/-- **The form factors of the 1PI vertex at zero momentum transfer**, at fixed regulators: `F₁ → 0`
and `F₂` has a real limit. -/
theorem form_limits (hA : Admissible P Φ rep) (hD : IsRenormalizedThrough P Φ D rep b)
    (ho : rep Φ.openLine = Φ.openLine) (he : P.e ≠ 0) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ b)
    {G : ℝ → ℂ × ℂ}
    (hG : ∀ᶠ q in 𝓝[>] (0 : ℝ), IsFormFactorPair P.e (Φ.mass Φ.openLine)
      (breitOut (Φ.mass Φ.openLine) q) (breitIn (Φ.mass Φ.openLine) q)
      (restVertex P Φ D (2 * j + 1) q) (G q)) :
    ∃ a : ℝ, Tendsto (fun q => (G q).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun q => (G q).2) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  have hm := hA.mass_pos Φ.openLine
  refine exists_limit_of_smooth hm he
    (fun μ i j => restVertex_differentiable hA hD.1 (by omega) μ i j)
    (restVertex_zero hA hD ho h1 hj) hG ?_
  filter_upwards [hG, self_mem_nhdsWithin] with q hq (hq0 : 0 < q)
  have hs : 0 < Minkowski.dot
      (breitOut (Φ.mass Φ.openLine) q - breitIn (Φ.mass Φ.openLine) q)
      (breitOut (Φ.mass Φ.openLine) q - breitIn (Φ.mass Φ.openLine) q) := by
    rw [dot_breit_sub]
    positivity
  rw [eq_formFactorProj_of_isFormFactorPair he hm.ne' (dot_breitOut q) (dot_breitIn q) hs hq]
  exact conj_formFactorProj₂ _ _ _ _ fun μ =>
    coneVertex_sharp hA (fun f k hk => hD.1 f k (by omega)) (hA.breit_cone q) μ

end

end QED.LeptonFamilies

end
