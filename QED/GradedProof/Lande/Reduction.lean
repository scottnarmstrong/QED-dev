/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.CutFamily
public import QED.Frozen.Graded.IsLSZAmplitudePart
public import QED.GradedProof.Lande.DysonRecursion
public import QED.GradedProof.Lande.LegLimits
public import QED.GradedProof.Lande.Unwind
public import QED.GradedProof.X2Photon

/-!
# The LSZ reduction at every order

`isLSZAmplitudePart_chain`: for the electron theory renormalized through order `e^(2b)`,
`2 ≤ b ≤ 4`, and on-shell momenta with spacelike transfer, the LSZ amplitude of order
`K ≤ 2b + 1` exists. It is the 1PI vertex with the vacuum-polarization chain on the external photon;
the insertions on the fermion legs vanish on shell.
-/

@[expose] public section

open Matrix Complex Filter Topology Finset
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop
open QED.OrderNine (Ct flavors Regulated)
open QED.PowerCounting (Uniform vertex0 lightRadius)
open QED.PowerCounting.Network (VertexRegion)

namespace QED.GradedProof.Lande

open QED.GradedProof.X1C

variable {P : Params} {D : Ct} {b : ℕ}

/-- The `ε → 0⁺` limit of the photon-leg insertion of order `K`. -/
noncomputable def photonAt (P : Params) (D : Ct) (K : ℕ) (q : Fin 4 → ℝ) (ν μ : Fin 4) : ℂ :=
  ∑ ρ, photonPropagator P.mγ P.Λ 0 q ν ρ * vacuumAt P D K q μ ρ

/-- The 1PI vertex of order `K` with the vacuum-polarization chain on the external photon, as
`ε → 0⁺`, times `i`. -/
noncomputable def chainAt (P : Params) (D : Ct) (K : ℕ) (r' r : Fin 4 → ℝ) : Fin 4 → Mat :=
  solvePhoton (fun j μ => I • vertex0 P D (fun C _ => IsOnePI C) j r' r μ)
    (fun j => photonAt P D j (r' - r)) K

theorem regulated_eps (hp : Regulated P) (ε : ℝ) : Regulated { P with ε := ε } :=
  ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩

theorem tendsto_photonAt (hp : Regulated P) (hu : Uniform (flavors P) D b) {K : ℕ}
    (hK : K ≤ 2 * b + 1) {q : Fin 4 → ℝ} (h : -(lightRadius P) ^ 2 < Minkowski.dot q q)
    (ν μ : Fin 4) :
    Tendsto (fun ε : ℝ => countDysonQ { P with ε := ε } (flavors P) D q K ν μ) (𝓝[>] 0)
      (𝓝 (photonAt P D K q ν μ)) := by
  have hr := PowerCounting.radius_pos hp
  have hne (M : ℝ) (hM : lightRadius P ≤ M) : Minkowski.dot q q ≠ -M ^ 2 := by
    intro h'
    have := pow_le_pow_left₀ hr.le hM 2
    linarith
  exact tendsto_finsetSum _ fun ρ _ =>
    (QED.WickModel.tendsto_photonPropagator_zero
      (hne _ ((min_le_right _ _).trans (min_le_left _ _)))
      (hne _ ((min_le_right _ _).trans (min_le_right _ _))) ν ρ).mul
      (tendsto_vacuumAt hp hu hK h μ ρ)

theorem continuousAt_photonAt (hp : Regulated P) (hu : Uniform (flavors P) D b) {K : ℕ}
    (hK : K ≤ 2 * b + 1) {q : Fin 4 → ℝ} (h : 0 ≤ Minkowski.dot q q) (ν μ : Fin 4) :
    ContinuousAt (fun k => photonAt P D K k ν μ) q := by
  have hr := PowerCounting.radius_pos hp
  exact tendsto_finsetSum _ fun ρ _ =>
    (X2.continuousAt_photonPropagator_spacelike h hp.hγ hp.hΛ ν ρ).mul
      (differentiableAt_vacuumAt hp hu hK (by nlinarith) μ ρ).continuousAt

variable (hp : Regulated P) (hD : IsRenormalizedThrough P (flavors P) D leptonRep b) (h2 : 2 ≤ b)
  (hb : b ≤ 4)
include hp hD h2 hb

/-- The peeled function `J_K` converges to the chain as `ε → 0⁺`. -/
theorem tendsto_selJ {r' r : Fin 4 → ℝ} (hr : VertexRegion P r' r)
    (hq : -(lightRadius P) ^ 2 < Minkowski.dot (r' - r) (r' - r)) {K : ℕ} (hK : K ≤ 2 * b + 1)
    (μ : Fin 4) :
    Tendsto (fun ε : ℝ => countDysonSel { P with ε := ε } (flavors P) D selJ r' r K μ) (𝓝[>] 0)
      (𝓝 (chainAt P D K r' r μ)) := by
  have hu := PowerCounting.uniform hD (flavors P)
  have hd : OrderNine.lower P D := ⟨fun f k hk => hD.1 f k (by omega),
    fun j h1 hj => hD.2 j h1 (by omega)⟩
  have hV (j : ℕ) (hj : j ≤ 2 * b + 1) (μ : Fin 4) :
      Tendsto (fun ε : ℝ => countDysonSel { P with ε := ε } (flavors P) D (fun C _ => IsOnePI C)
        r' r j μ) (𝓝[>] 0) (𝓝 (I • vertex0 P D (fun C _ => IsOnePI C) j r' r μ)) := by
    have h := PowerCounting.Network.family hp hd (fun C _ => IsOnePI C) (K := j) (by omega)
      (fun _ _ _ h => h) hr
    have h' : Tendsto (fun ε : ℝ => familyVertex { P with ε := ε } (flavors P) D
        (fun C _ => IsOnePI C) j r' r μ) (𝓝[>] 0)
        (𝓝 (vertex0 P D (fun C _ => IsOnePI C) j r' r μ)) :=
      tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => h μ α β
    refine (h'.const_smul I).congr fun ε => ?_
    ext α β
    simp only [familyVertex, countDysonSel, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      countDyson_fun_eq]
    rw [← mul_assoc, mul_one_div_cancel I_ne_zero, one_mul]
  refine (tendsto_solvePhoton hV (fun j hj ν μ => tendsto_photonAt hp hu hj hq ν μ) K hK
    μ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (congrFun (eq_solvePhoton
    (J := fun j => countDysonSel { P with ε := ε } (flavors P) D selJ r' r j) ?_
    (fun j hj μ => peelP_rec (P := { P with ε := ε }) (regulated_eps hp ε) hu hε r' r hj μ)
    K hK) μ).symm
  exact countDysonQ_eq_zero { P with ε := ε } (flavors P) D (r' - r) (by norm_num) (by norm_num)
    (by norm_num)

omit hp h2 hb hD in
/-- The two momenta as one point of the engine's data space. -/
theorem continuous_pairData : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
    (![x.1, x.2] : PowerCounting.Joint.Data 2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The 1PI vertex limits are continuous in the pair of momenta. -/
theorem tendsto_vertex0 {p' p : Fin 4 → ℝ} (hreg : VertexRegion P p' p) {K : ℕ}
    (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      vertex0 P D (fun C _ => IsOnePI C) K x.1 x.2 μ) (𝓝 (p', p))
      (𝓝 (vertex0 P D (fun C _ => IsOnePI C) K p' p μ)) := by
  have hd : OrderNine.lower P D := ⟨fun f k hk => hD.1 f k (by omega),
    fun j h1 hj => hD.2 j h1 (by omega)⟩
  refine tendsto_pi_nhds.2 fun α => tendsto_pi_nhds.2 fun β => ?_
  have h := (PowerCounting.Joint.pair hp hd (fun C _ => IsOnePI C) (K := K) (by omega)
    (fun _ _ _ h => h) (x := ![p', p]) hreg μ α β).continuousAt
  exact ContinuousAt.comp (x := ((p', p) : (Fin 4 → ℝ) × (Fin 4 → ℝ)))
    (f := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (![x.1, x.2] : PowerCounting.Joint.Data 2))
    (g := fun y : PowerCounting.Joint.Data 2 =>
      vertex0 P D (fun C _ => IsOnePI C) K (y 0) (y 1) μ α β) h
    (continuous_pairData).continuousAt

/-- The photon chain on the vertex is continuous in the pair of momenta. -/
theorem tendsto_chainAt {p' p : Fin 4 → ℝ} (hreg : VertexRegion P p' p)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) {K : ℕ} (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => chainAt P D K x.1 x.2 μ) (𝓝 (p', p))
      (𝓝 (chainAt P D K p' p μ)) :=
  tendsto_solvePhoton (N := 2 * b + 1)
    (fun _ hj μ => (tendsto_vertex0 hp hD h2 hb hreg hj μ).const_smul I)
    (fun _ hj ν μ => ContinuousAt.comp (x := ((p', p) : (Fin 4 → ℝ) × (Fin 4 → ℝ)))
      (f := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1 - x.2)
      (g := fun k => photonAt P D _ k ν μ)
      (continuousAt_photonAt hp (PowerCounting.uniform hD (flavors P)) hj hq ν μ)
      (continuous_fst.sub continuous_snd).continuousAt) K hK μ

/-- **The Dyson decomposition as `ε → 0⁺`** at one pair of momenta: if the leg insertions converge
there, the connected function converges to the solution of the three recursions. -/
theorem tendsto_connMatrixAt {r' r : Fin 4 → ℝ} (hr : VertexRegion P r' r)
    (hq : -(lightRadius P) ^ 2 < Minkowski.dot (r' - r) (r' - r)) {X₀ Y₀ : ℕ → Mat}
    (hX : ∀ j ≤ 2 * b + 1, Tendsto (fun ε : ℝ => countDysonX { P with ε := ε } (flavors P) D r j)
      (𝓝[>] 0) (𝓝 (X₀ j)))
    (hY : ∀ j ≤ 2 * b + 1, Tendsto (fun ε : ℝ => countDysonY { P with ε := ε } (flavors P) D r' j)
      (𝓝[>] 0) (𝓝 (Y₀ j))) {K : ℕ} (hK : K ≤ 2 * b + 1) (μ : Fin 4) :
    Tendsto (fun ε : ℝ => connMatrixAt { P with ε := ε } (flavors P) D K r' r μ) (𝓝[>] 0)
      (𝓝 (solveIn (solveOut (fun j => chainAt P D j r' r μ) Y₀) X₀ K)) := by
  have hu := PowerCounting.uniform hD (flavors P)
  have hH (j : ℕ) (hj : j ≤ 2 * b + 1) :
      Tendsto (fun ε : ℝ => countDysonSel { P with ε := ε } (flavors P) D selH r' r j μ)
        (𝓝[>] 0) (𝓝 (solveOut (fun j => chainAt P D j r' r μ) Y₀ j)) := by
    refine (tendsto_solveOut (fun j hj => tendsto_selJ hp hD h2 hb hr hq hj μ) hY j hj).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (eq_solveOut
      (H := fun j => countDysonSel { P with ε := ε } (flavors P) D selH r' r j μ)
      (countDysonY_eq_zero { P with ε := ε } (flavors P) D r' (by norm_num) (by norm_num)
        (by norm_num))
      (fun j hj => peelOut_rec (P := { P with ε := ε }) (regulated_eps hp ε) hu hε r' r hj μ)
      j hj).symm
  refine (tendsto_solveIn hH hX K hK).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (eq_solveIn
    (G := fun j => countDysonSel { P with ε := ε } (flavors P) D peelSelG r' r j μ)
    (countDysonX_eq_zero { P with ε := ε } (flavors P) D r (by norm_num) (by norm_num)
      (by norm_num))
    (fun j hj => peelIn_rec (P := { P with ε := ε }) (regulated_eps hp ε) hu hε r' r hj μ)
    K hK).symm.trans ?_
  ext α β
  exact (peelTad_connectedPart { P with ε := ε } (flavors P) D 1 K ![r'] ![r] ![r' - r]
    (by simp) ![α] ![β] ![μ]).symm

/-- **The LSZ amplitude of every order `K ≤ 2b + 1`**: the on-shell 1PI vertex with the
vacuum-polarization chain on the external photon. -/
theorem isLSZAmplitudePart_chain {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -P.m ^ 2)
    (hpp : Minkowski.dot p p = -P.m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) {K : ℕ}
    (hK : K ≤ 2 * b + 1) :
    IsLSZAmplitudePart P (flavors P) D K p' p fun s' s μ =>
      (1 / I) * (Dirac.bar (Dirac.spinor P.m p' s') ⬝ᵥ
        (chainAt P D K p' p μ *ᵥ Dirac.spinor P.m p s)) := by
  have hreg : VertexRegion P p' p := PowerCounting.Network.spacelike hp hp' hpp hq
  have hr0 := PowerCounting.radius_pos hp
  have : Nonempty (Matrix (Fin 4) (Fin 4) ℂ) := ⟨0⟩
  choose! Xi Y₁ Ti hXi hTi h₁ hui h₂ using fun j (hj : j ≤ 2 * b + 1) =>
    exists_leg_limit hp hD h2 hb hpp hj
  choose! X₁ Yo To hYo h₃ hTo h₄ hwo using fun j (hj : j ≤ 2 * b + 1) =>
    exists_leg_limit hp hD h2 hb hp' hj
  intro s' s μ η hη
  set u := Dirac.spinor P.m p s with hudef
  set w := Dirac.bar (Dirac.spinor P.m p' s') with hwdef
  have hu0 : Dirac.slash p *ᵥ u = -((P.m : ℂ) • u) := Dirac.slash_mulVec_spinor P.m p hpp s
  have hw0 : w ᵥ* Dirac.slash p' = -((P.m : ℂ) • w) :=
    Dirac.bar_vecMul_slash P.m p' _ (Dirac.slash_mulVec_spinor P.m p' hp' s')
  -- the `ε → 0⁺` limit at off-shell momenta, and its limit on shell
  set G₀ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Mat := fun x =>
    solveIn (solveOut (fun j => chainAt P D j x.1 x.2 μ) (fun j => Yo j x.1)) (fun j => Xi j x.2) K
    with hG₀
  set G₁ : Mat := solveIn (solveOut (fun j => chainAt P D j p' p μ) To) Ti K with hG₁
  have hall (Q : ℕ → (Fin 4 → ℝ) × (Fin 4 → ℝ) → Prop)
      (h : ∀ j ≤ 2 * b + 1, ∀ᶠ x in 𝓝 (p', p), Q j x) :
      ∀ᶠ x in 𝓝 (p', p), ∀ j ≤ 2 * b + 1, Q j x :=
    ((Set.finite_Iic (2 * b + 1)).eventually_all (p := Q)).2 h
  have hdiff : Continuous fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1 - x.2 :=
    continuous_fst.sub continuous_snd
  have hE : ∀ᶠ x in 𝓝 (p', p), Minkowski.dot x.1 x.1 ≠ -P.m ^ 2 →
      Minkowski.dot x.2 x.2 ≠ -P.m ^ 2 →
      Tendsto (fun ε : ℝ => connMatrixAt { P with ε := ε } (flavors P) D K x.1 x.2 μ) (𝓝[>] 0)
        (𝓝 (G₀ x)) := by
    have h1 := hall (fun j x => Minkowski.dot x.2 x.2 ≠ -P.m ^ 2 →
        Tendsto (fun ε : ℝ => countDysonX { P with ε := ε } (flavors P) D x.2 j) (𝓝[>] 0)
          (𝓝 (Xi j x.2))) fun j hj =>
      (continuous_snd.tendsto (p', p)).eventually ((hXi j hj).mono fun r h ho => (h ho).1)
    have h2' := hall (fun j x => Minkowski.dot x.1 x.1 ≠ -P.m ^ 2 →
        Tendsto (fun ε : ℝ => countDysonY { P with ε := ε } (flavors P) D x.1 j) (𝓝[>] 0)
          (𝓝 (Yo j x.1))) fun j hj =>
      (continuous_fst.tendsto (p', p)).eventually ((hYo j hj).mono fun r h ho => (h ho).2)
    have h3 := ((continuous_pairData).tendsto (p', p)).eventually
      (PowerCounting.Joint.open_region (x := ![p', p]) hreg)
    have h4 := (hdiff.tendsto (p', p)).eventually
      (X2.eventually_dot_gt_of_nonneg (q := p' - p) hq (sq_pos_of_pos hr0))
    filter_upwards [h1, h2', h3, h4] with x hx1 hx2 hx3 hx4 ho' ho
    exact tendsto_connMatrixAt hp hD h2 hb hx3 hx4 (fun j hj => hx1 j hj ho)
      (fun j hj => hx2 j hj ho') hK μ
  set off : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    {x | Minkowski.dot x.1 x.1 ≠ -P.m ^ 2 ∧ Minkowski.dot x.2 x.2 ≠ -P.m ^ 2} with hoff
  have hS : Tendsto G₀ (𝓝[off] (p', p)) (𝓝 G₁) := by
    have l1 : Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.1) (𝓝[off] (p', p))
        (𝓝[{r | Minkowski.dot r r ≠ -P.m ^ 2}] p') :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (p', p)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ h => h.1⟩
    have l2 : Tendsto (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => x.2) (𝓝[off] (p', p))
        (𝓝[{r | Minkowski.dot r r ≠ -P.m ^ 2}] p) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto (p', p)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ h => h.2⟩
    have hC (j : ℕ) (hj : j ≤ 2 * b + 1) :=
      (tendsto_chainAt hp hD h2 hb hreg hq hj μ).mono_left
        (nhdsWithin_le_nhds (s := off))
    exact tendsto_solveIn (tendsto_solveOut hC fun j hj => (hTo j hj).comp l1)
      (fun j hj => (hTi j hj).comp l2) K hK
  have hval : w ⬝ᵥ (G₁ *ᵥ u) = w ⬝ᵥ (chainAt P D K p' p μ *ᵥ u) := by
    rw [hG₁, solveIn_mulVec fun j hj => hui j (hj.trans hK) u hu0, dotProduct_mulVec,
      vecMul_solveOut fun j hj => hwo j (hj.trans hK) w hw0, ← dotProduct_mulVec]
  -- the sandwich
  have hcont : Continuous fun M : Mat => (1 / I) * (w ⬝ᵥ (M *ᵥ u)) :=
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

end QED.GradedProof.Lande

end
