/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Legs
public import QED.GradedProof.LeptonFamilies.Recursion
public import QED.GradedProof.Lande.Reduction

/-!
# The LSZ reduction for any family of leptons, at every order

`amplitude_chain`: for a theory renormalized through order `e^(2b)` and on-shell momenta of the open
lepton with spacelike transfer, the LSZ amplitude of order `K ≤ 2b + 1` exists. It is the 1PI vertex
with the vacuum-polarization chain on the external photon; the insertions on the open lepton line
vanish on shell.
-/

@[expose] public section

open Matrix Complex Filter Topology Finset
open QED.WickModel QED.Graded QED.OneLoop
open QED.PowerCounting (Vec lightRadius)
open QED.Minkowski (dot dot_eq)

namespace QED.LeptonFamilies

open QED.GradedProof QED.GradedProof.X1C QED.GradedProof.Lande

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
variable {D : Counterterms F} {rep : F → F} {b K : ℕ}

/-- The limit `ε → 0⁺` of the photon-leg insertion of order `K`. -/
def photonLeg (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (q : Vec)
    (ν μ : Fin 4) : ℂ :=
  ∑ ρ, photonPropagator P.mγ P.Λ 0 q ν ρ * vacuumLimit P Φ D K q μ ρ

/-- The limit `ε → 0⁺` of the 1PI vertex of order `K` with the vacuum-polarization chain on the
external photon, times `i`. -/
def chain (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (r' r : Vec) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  solvePhoton (fun j μ => I • coneVertex P Φ D j r' r μ) (fun j => photonLeg P Φ D j (r' - r)) K

theorem Admissible.at_eps (hA : Admissible P Φ rep) (ε : ℝ) :
    Admissible {P with ε := ε} Φ rep :=
  { idem := hA.idem, charge := hA.charge, mass := hA.mass, electron_pos := hA.electron_pos,
    photon_pos := hA.photon_pos, cutoff_pos := hA.cutoff_pos, lightest := hA.lightest }

theorem photonLeg_tendsto (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b)
    (hK : K ≤ 2 * b + 1) {q : Vec} (h : -(lightRadius P) ^ 2 < dot q q) (ν μ : Fin 4) :
    Tendsto (fun ε : ℝ => countDysonQ {P with ε := ε} Φ D q K ν μ) (𝓝[>] 0)
      (𝓝 (photonLeg P Φ D K q ν μ)) := by
  have hr := hA.lightRadius_pos
  have hne (M : ℝ) (hM : lightRadius P ≤ M) : dot q q ≠ -M ^ 2 := by
    intro h'
    have := pow_le_pow_left₀ hr.le hM 2
    linarith
  exact tendsto_finsetSum _ fun ρ _ =>
    (tendsto_photonPropagator_zero (hne _ ((min_le_right _ _).trans (min_le_left _ _)))
      (hne _ ((min_le_right _ _).trans (min_le_right _ _))) ν ρ).mul
      (vacuumLimit_tendsto hA hD hK h μ ρ)

theorem photonLeg_continuous (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b)
    (hK : K ≤ 2 * b + 1) {q : Vec} (h : 0 ≤ dot q q) (ν μ : Fin 4) :
    ContinuousAt (fun k => photonLeg P Φ D K k ν μ) q := by
  have hr := hA.lightRadius_pos
  exact tendsto_finsetSum _ fun ρ _ =>
    (X2.continuousAt_photonPropagator_spacelike h hA.photon_pos hA.cutoff_pos ν ρ).mul
      (vacuumLimit_differentiable hA hD hK (by nlinarith) μ ρ).continuousAt

variable (hA : Admissible P Φ rep) (hD : BlockedBelow D rep b)
include hA hD

/-- The peeled function `J_K` converges to the chain as `ε → 0⁺`. -/
theorem selJ_tendsto {r' r : Vec} (hr : VertexCone P Φ r' r)
    (hq : -(lightRadius P) ^ 2 < dot (r' - r) (r' - r)) (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun ε : ℝ => countDysonSel {P with ε := ε} Φ D selJ r' r K μ) (𝓝[>] 0)
      (𝓝 (chain P Φ D K r' r μ)) := by
  have hV (j : ℕ) (hj : j ≤ 2 * b + 1) (μ : Fin 4) :
      Tendsto (fun ε : ℝ => countDysonSel {P with ε := ε} Φ D (fun C _ => IsOnePI C)
        r' r j μ) (𝓝[>] 0) (𝓝 (I • coneVertex P Φ D j r' r μ)) := by
    have h' : Tendsto (fun ε : ℝ => familyVertex {P with ε := ε} Φ D
        (fun C _ => IsOnePI C) j r' r μ) (𝓝[>] 0) (𝓝 (coneVertex P Φ D j r' r μ)) :=
      tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => coneVertex_limit hA hD hj hr μ α β
    refine (h'.const_smul I).congr fun ε => ?_
    ext α β
    simp only [familyVertex, countDysonSel, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      countDyson_fun_eq]
    rw [← mul_assoc, mul_one_div_cancel I_ne_zero, one_mul]
  refine (tendsto_solvePhoton hV (fun j hj ν μ => photonLeg_tendsto hA hD hj hq ν μ) K hK
    μ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (congrFun (eq_solvePhoton
    (J := fun j => countDysonSel {P with ε := ε} Φ D selJ r' r j) ?_
    (fun j hj μ => peelP_rec (P := {P with ε := ε}) hA.toBlocks hD hε r' r hj μ) K hK) μ).symm
  exact countDysonQ_eq_zero {P with ε := ε} Φ D (r' - r) (by norm_num) (by norm_num) (by norm_num)

/-- The 1PI vertex limits are continuous in the pair of momenta. -/
theorem coneVertex_continuous {p' p : Vec} (hreg : VertexCone P Φ p' p) (hK : K ≤ 2 * b + 1)
    (μ : Fin 4) : Tendsto (fun x : Vec × Vec => coneVertex P Φ D K x.1 x.2 μ) (𝓝 (p', p))
      (𝓝 (coneVertex P Φ D K p' p μ)) := by
  refine tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => ?_
  have h := (coneVertex_differentiable hA hD hK (x := ![p', p]) hreg μ α β).continuousAt
  exact ContinuousAt.comp (x := ((p', p) : Vec × Vec))
    (f := fun x : Vec × Vec => (![x.1, x.2] : PowerCounting.Joint.Data 2))
    (g := fun y : PowerCounting.Joint.Data 2 => coneVertex P Φ D K (y 0) (y 1) μ α β) h
    (continuous_pairData).continuousAt

/-- The photon chain on the vertex is continuous in the pair of momenta. -/
theorem chain_continuous {p' p : Vec} (hreg : VertexCone P Φ p' p)
    (hq : 0 ≤ dot (p' - p) (p' - p)) (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun x : Vec × Vec => chain P Φ D K x.1 x.2 μ) (𝓝 (p', p))
      (𝓝 (chain P Φ D K p' p μ)) :=
  tendsto_solvePhoton (N := 2 * b + 1)
    (fun _ hj μ => (coneVertex_continuous hA hD hreg hj μ).const_smul I)
    (fun _ hj ν μ => ContinuousAt.comp (x := ((p', p) : Vec × Vec))
      (f := fun x : Vec × Vec => x.1 - x.2) (g := fun k => photonLeg P Φ D _ k ν μ)
      (photonLeg_continuous hA hD hj hq ν μ)
      (continuous_fst.sub continuous_snd).continuousAt) K hK μ

/-- **The Dyson decomposition as `ε → 0⁺`** at one pair of momenta: if the leg insertions converge
there, the connected function converges to the solution of the three recursions. -/
theorem connected_tendsto {r' r : Vec} (hr : VertexCone P Φ r' r)
    (hq : -(lightRadius P) ^ 2 < dot (r' - r) (r' - r)) {X₀ Y₀ : ℕ → Matrix (Fin 4) (Fin 4) ℂ}
    (hX : ∀ j ≤ 2 * b + 1, Tendsto (fun ε : ℝ => countDysonX {P with ε := ε} Φ D r j)
      (𝓝[>] 0) (𝓝 (X₀ j)))
    (hY : ∀ j ≤ 2 * b + 1, Tendsto (fun ε : ℝ => countDysonY {P with ε := ε} Φ D r' j)
      (𝓝[>] 0) (𝓝 (Y₀ j))) (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun ε : ℝ => connMatrixAt {P with ε := ε} Φ D K r' r μ) (𝓝[>] 0)
      (𝓝 (solveIn (solveOut (fun j => chain P Φ D j r' r μ) Y₀) X₀ K)) := by
  have hH (j : ℕ) (hj : j ≤ 2 * b + 1) :
      Tendsto (fun ε : ℝ => countDysonSel {P with ε := ε} Φ D selH r' r j μ)
        (𝓝[>] 0) (𝓝 (solveOut (fun j => chain P Φ D j r' r μ) Y₀ j)) := by
    refine (tendsto_solveOut (fun j hj => selJ_tendsto hA hD hr hq hj μ) hY j hj).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (eq_solveOut (H := fun j => countDysonSel {P with ε := ε} Φ D selH r' r j μ)
      (countDysonY_eq_zero {P with ε := ε} Φ D r' (by norm_num) (by norm_num) (by norm_num))
      (fun j hj => peelOut_rec (P := {P with ε := ε}) hA.toBlocks hD hε r' r hj μ) j hj).symm
  refine (tendsto_solveIn hH hX K hK).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (eq_solveIn (G := fun j => countDysonSel {P with ε := ε} Φ D peelSelG r' r j μ)
    (countDysonX_eq_zero {P with ε := ε} Φ D r (by norm_num) (by norm_num) (by norm_num))
    (fun j hj => peelIn_rec (P := {P with ε := ε}) hA.toBlocks hD hε r' r hj μ)
    K hK).symm.trans ?_
  ext α β
  exact (peelTad_connectedPart {P with ε := ε} Φ D 1 K ![r'] ![r] ![r' - r]
    (by simp) ![α] ![β] ![μ]).symm

omit hD

/-- **The LSZ amplitude of every order `K ≤ 2b + 1`** of the open lepton: the on-shell 1PI vertex
with the vacuum-polarization chain on the external photon. -/
theorem amplitude_chain (hD : IsRenormalizedThrough P Φ D rep b)
    (ho : rep Φ.openLine = Φ.openLine) {p' p : Vec} (hp' : dot p' p' = -Φ.mass Φ.openLine ^ 2)
    (hpp : dot p p = -Φ.mass Φ.openLine ^ 2) (hq : 0 ≤ dot (p' - p) (p' - p))
    (hK : K ≤ 2 * b + 1) :
    IsLSZAmplitudePart P Φ D K p' p fun s' s μ =>
      (1 / I) * (Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' s') ⬝ᵥ
        (chain P Φ D K p' p μ *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p s)) := by
  have hreg : VertexCone P Φ p' p := hA.vertex_shell hp' hpp hq
  have hr0 := hA.lightRadius_pos
  have hB : BlockedBelow D rep b := hD.1
  set m := Φ.mass Φ.openLine with hmdef
  have : Nonempty (Matrix (Fin 4) (Fin 4) ℂ) := ⟨0⟩
  choose! Xi Y₁ Ti hXi hTi h₁ hui h₂ using fun j (hj : j ≤ 2 * b + 1) => leg_limit hA hD ho hpp hj
  choose! X₁ Yo To hYo h₃ hTo h₄ hwo using fun j (hj : j ≤ 2 * b + 1) => leg_limit hA hD ho hp' hj
  intro s' s μ η hη
  set u := Dirac.spinor m p s with hudef
  set w := Dirac.bar (Dirac.spinor m p' s') with hwdef
  have hu0 : Dirac.slash p *ᵥ u = -((m : ℂ) • u) := Dirac.slash_mulVec_spinor m p hpp s
  have hw0 : w ᵥ* Dirac.slash p' = -((m : ℂ) • w) :=
    Dirac.bar_vecMul_slash m p' _ (Dirac.slash_mulVec_spinor m p' hp' s')
  -- the `ε → 0⁺` limit at off-shell momenta, and its limit on shell
  set G₀ : Vec × Vec → Matrix (Fin 4) (Fin 4) ℂ := fun x =>
    solveIn (solveOut (fun j => chain P Φ D j x.1 x.2 μ) (fun j => Yo j x.1)) (fun j => Xi j x.2) K
    with hG₀
  set G₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    solveIn (solveOut (fun j => chain P Φ D j p' p μ) To) Ti K with hG₁
  have hall (Q : ℕ → Vec × Vec → Prop) (h : ∀ j ≤ 2 * b + 1, ∀ᶠ x in 𝓝 (p', p), Q j x) :
      ∀ᶠ x in 𝓝 (p', p), ∀ j ≤ 2 * b + 1, Q j x :=
    ((Set.finite_Iic (2 * b + 1)).eventually_all (p := Q)).2 h
  have hdiff : Continuous fun x : Vec × Vec => x.1 - x.2 := continuous_fst.sub continuous_snd
  have hE : ∀ᶠ x in 𝓝 (p', p), dot x.1 x.1 ≠ -m ^ 2 → dot x.2 x.2 ≠ -m ^ 2 →
      Tendsto (fun ε : ℝ => connMatrixAt {P with ε := ε} Φ D K x.1 x.2 μ) (𝓝[>] 0)
        (𝓝 (G₀ x)) := by
    have h1 := hall (fun j x => dot x.2 x.2 ≠ -m ^ 2 →
        Tendsto (fun ε : ℝ => countDysonX {P with ε := ε} Φ D x.2 j) (𝓝[>] 0)
          (𝓝 (Xi j x.2))) fun j hj =>
      (continuous_snd.tendsto (p', p)).eventually ((hXi j hj).mono fun r h ho => (h ho).1)
    have h2' := hall (fun j x => dot x.1 x.1 ≠ -m ^ 2 →
        Tendsto (fun ε : ℝ => countDysonY {P with ε := ε} Φ D x.1 j) (𝓝[>] 0)
          (𝓝 (Yo j x.1))) fun j hj =>
      (continuous_fst.tendsto (p', p)).eventually ((hYo j hj).mono fun r h ho => (h ho).2)
    have h3 := ((continuous_pairData).tendsto (p', p)).eventually
      (cone_open (P := P) (Φ := Φ) (x := ![p', p]) hreg)
    have h4 := (hdiff.tendsto (p', p)).eventually
      (X2.eventually_dot_gt_of_nonneg (q := p' - p) hq (sq_pos_of_pos hr0))
    filter_upwards [h1, h2', h3, h4] with x hx1 hx2 hx3 hx4 ho' ho
    exact connected_tendsto hA hB hx3 hx4 (fun j hj => hx1 j hj ho) (fun j hj => hx2 j hj ho') hK μ
  set off : Set (Vec × Vec) := {x | dot x.1 x.1 ≠ -m ^ 2 ∧ dot x.2 x.2 ≠ -m ^ 2} with hoff
  have hS : Tendsto G₀ (𝓝[off] (p', p)) (𝓝 G₁) := by
    have l1 : Tendsto (fun x : Vec × Vec => x.1) (𝓝[off] (p', p))
        (𝓝[{r | dot r r ≠ -m ^ 2}] p') :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (p', p)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ h => h.1⟩
    have l2 : Tendsto (fun x : Vec × Vec => x.2) (𝓝[off] (p', p)) (𝓝[{r | dot r r ≠ -m ^ 2}] p) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto (p', p)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ h => h.2⟩
    have hC (j : ℕ) (hj : j ≤ 2 * b + 1) :=
      (chain_continuous hA hB hreg hq hj μ).mono_left (nhdsWithin_le_nhds (s := off))
    exact tendsto_solveIn (tendsto_solveOut hC fun j hj => (hTo j hj).comp l1)
      (fun j hj => (hTi j hj).comp l2) K hK
  have hval : w ⬝ᵥ (G₁ *ᵥ u) = w ⬝ᵥ (chain P Φ D K p' p μ *ᵥ u) := by
    rw [hG₁, solveIn_mulVec fun j hj => hui j (hj.trans hK) u hu0, dotProduct_mulVec,
      vecMul_solveOut fun j hj => hwo j (hj.trans hK) w hw0, ← dotProduct_mulVec]
  -- the sandwich
  have hcont : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ => (1 / I) * (w ⬝ᵥ (M *ᵥ u)) :=
    continuous_const.mul
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  have hfin : ∀ᶠ x in 𝓝 (p', p), x ∈ off →
      dist ((1 / I) * (w ⬝ᵥ (G₀ x *ᵥ u))) ((1 / I) * (w ⬝ᵥ (G₁ *ᵥ u))) < η :=
    eventually_nhdsWithin_iff.1
      ((Metric.tendsto_nhds.1 ((hcont.tendsto G₁).comp hS)) η hη)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (hE.and hfin)
  refine ⟨δ, hδ, fun r' r ho' ho hr' hr => ?_⟩
  obtain ⟨hlim, hclose⟩ := H (y := (r', r)) (by rw [Prod.dist_eq]; exact max_lt hr' hr)
  refine ⟨(1 / I) * (w ⬝ᵥ (G₀ (r', r) *ᵥ u)), (hcont.tendsto _).comp (hlim ho' ho), ?_⟩
  have h := hclose ⟨ho', ho⟩
  rwa [dist_eq_norm, hval] at h

end

end QED.LeptonFamilies

end
