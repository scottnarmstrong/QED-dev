/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtSmoothParam
public import QED.ChainProof.SetECtLineFamily
public import QED.ChainProof.SetECtNumLinkLimit

/-!
# The graphs with only `fermionCt`: limits differentiable at the rest pair

`SmoothVertex m X`: near the rest pair `(P, P)`, on and off the mass shell, the vertex `X ε p' p`
has an entrywise `ε → 0⁺` limit, and the limit is differentiable at `(P, P)` jointly in `p'`,
`p`. It gives the vertex function `A` required by
`SetECtNumLink.tendsto_pauliAtCanonical_linkProj`
(`SmoothVertex.exists_linkDiff`), hence the soft Pauli limit `e⁻¹ * linkProj m A`
(`SmoothVertex.exists_tendsto_pauli`).

`smoothVertex_seTwoF`, `smoothVertex_seOneFF`: this holds for the 24 graphs `seTwoF` and the three
graphs `seOneFF`, at fixed `m_γ, Λ > 0`. The integrals are those of the covariance proofs
(`pieceTwo`, `pieceOne`).
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtSmooth

open QED.ChainProof.SetEFixed QED.ChainProof.SetEEnum QED.ChainProof.SetECtLine
open QED.ChainProof.SetESplit QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetCPauli (AffMat clsVal)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.TwoLoop.CountertermLimit QED.TwoLoop.Insertion
open QED.TwoLoop.ClassIntegrable (openClasses)
open QED.GradedProof.X0 (AffPoly)
open QED.GradedProof.X1D
open QED.Integration.TwoLoop (class5LoopMatrixPV lineMomentum lineDenom IntNoSubdivergenceRefined)

/-! ### Vertices with a differentiable limit -/

/-- Near the rest pair the entries of `X ε p' p` have `ε → 0⁺` limits, differentiable at the rest
pair, jointly in `y = (p', p)`. -/
def SmoothVertex (m : ℝ) (X : ℝ → VertexFun) : Prop :=
  ∀ μ i j, SmoothLim (fun ε (y : Fin 2 → Fin 4 → ℝ) => X ε (y 0) (y 1) μ i j)
    (pairY (restMomentum m) (restMomentum m))

namespace SmoothVertex

variable {m : ℝ} {X Y : ℝ → VertexFun}

theorem add (hX : SmoothVertex m X) (hY : SmoothVertex m Y) :
    SmoothVertex m fun ε p' p μ => X ε p' p μ + Y ε p' p μ :=
  fun μ i j => (hX μ i j).add (hY μ i j)

theorem smul_tendsto (hX : SmoothVertex m X) {f : ℝ → ℂ} {f₀ : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) : SmoothVertex m fun ε p' p μ => f ε • X ε p' p μ :=
  fun μ i j => (hX μ i j).mul_left hf

theorem smul (hX : SmoothVertex m X) (c : ℂ) : SmoothVertex m fun ε p' p μ => c • X ε p' p μ :=
  hX.smul_tendsto tendsto_const_nhds

theorem congr (hX : SmoothVertex m X)
    (h : ∀ ε, 0 < ε → ∀ p' p μ, Y ε p' p μ = X ε p' p μ) : SmoothVertex m Y :=
  fun μ i j => (hX μ i j).congr fun y ε hε => by rw [h ε hε]

/-- **The vertex function of the limit**: jointly differentiable at the rest pair, and equal to the
`ε → 0⁺` limit at every pair near it. -/
theorem exists_linkDiff (hX : SmoothVertex m X) :
    ∃ A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, LinkDiff m A ∧
      ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim X x.1 x.2 (A x.1 x.2) := by
  choose G hG hGd using hX
  have hd : DifferentiableAt ℝ (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pairY x.1 x.2)
      (restMomentum m, restMomentum m) := by
    refine differentiableAt_pi.2 fun s => ?_
    fin_cases s
    · exact differentiableAt_fst
    · exact differentiableAt_snd
  refine ⟨fun p' p μ => Matrix.of fun i j => G μ i j (pairY p' p), fun μ i j => ?_, ?_⟩
  · exact DifferentiableAt.comp (g := G μ i j) (f := fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      pairY x.1 x.2) _ (hGd μ i j) hd
  · refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j => ?_
    exact hd.continuousAt.eventually (hG μ i j)

/-- **The soft Pauli limit** of a covariant family with a differentiable limit is
`e⁻¹ * linkProj m A`. -/
theorem exists_tendsto_pauli (hX : SmoothVertex m X) (H : CovFamily m (EntryLim X)) :
    ∃ A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, LinkDiff m A ∧
      (∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), EntryLim X x.1 x.2 (A x.1 x.2)) ∧
      ∀ e : ℝ, Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e m) (𝓝[>] 0)
        (𝓝 ((e : ℂ)⁻¹ * linkProj m A)) := by
  obtain ⟨A, hA, hL⟩ := hX.exists_linkDiff
  exact ⟨A, hA, hL, fun e => tendsto_pauliAtCanonical_linkProj H hA (hL.mono fun _ h _ => h)⟩

/-- A graded value that is `w` times a vertex with a differentiable limit. -/
theorem clsVal_of_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) {N N' : ℕ} {κ : Fin N → Wick.VertexKind}
    {κ' : Fin N' → Wick.VertexKind} (C : Contraction 1 1 κ) (R : Contraction 1 1 κ')
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (n : ℕ) (w : ℝ → ℂ)
    (hval : ∀ Q : Params, cv₂ Q C = w Q.δ₁ • cv₂ Q R)
    (hR : SmoothVertex (Φ.mass Φ.openLine)
      fun ε => cv₂ { ctParamsLevel P Φ D n with ε := ε } R) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D C (fun _ => n) :=
  (hR.smul (w (ctParamsLevel P Φ D n).δ₁)).congr fun ε _ p' p μ => by
    rw [clsVal_eq_cv₂ _ Φ D C hcyc n, hval]
    rfl

end SmoothVertex

theorem dot_rest_sub_rest (m : ℝ) :
    0 ≤ Minkowski.dot (restMomentum m - restMomentum m) (restMomentum m - restMomentum m) := by
  simp [Minkowski.dot]

/-! ### The two-loop pieces -/

theorem isLoopPolyMat_chainNum (Q : Params) (π : Equiv.Perm (Fin 5)) (μ : Fin 4) {L : ℕ}
    {E : Fin 4 → (Fin L → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i, IsLoopPolyMat L 1 (E i)) :
    IsLoopPolyMat L 4 fun y => chainNum Q π (fun i => E i y) μ := by
  intro i j
  simp only [chainNum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine IsLoopPoly.sum _ fun l _ => IsLoopPoly.const_mul _ ?_
  have g := fun t => IsLoopPolyMat.const (L := L) (Dirac.gamma (l t))
  exact (((((((((g 4).mul (h 3)).mul (g 3)).mul (h 2)).mul (g 2)).mul (h 1)).mul (g 1)).mul
    (h 0)).mul (g 0)) i j

/-- **The pieces with affine numerators on the electron lines and repeated lines.** -/
theorem smoothVertex_pieceTwo {c : Class5} {n : ℕ} (τ : Fin (n + 1) → Fin 8) (Q : Params)
    (π : Equiv.Perm (Fin 5)) {e : Fin 4 → Fin (n + 1)} (w : Fin 4 → ℂ × ℂ) (hc : c ∈ openClasses)
    (hn : 7 ≤ n) (he : Function.Injective e)
    (hcrit : IntNoSubdivergenceRefined 2 (Finset.univ.image e) fun i => class5LoopMatrixPV c (τ i))
    (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) :
    SmoothVertex Q.m (pieceTwo c τ Q π e w) := by
  intro μ i j
  let D := dataT τ Q hc hn hcrit hm hmγ hΛ (dot_restMomentum (m := Q.m))
    (dot_restMomentum (m := Q.m)) (dot_rest_sub_rest Q.m)
  have hmomc : ContinuousAt (fun y : Fin 2 → Fin 4 → ℝ => momT c τ (y 1) (y 0))
      (pairY (restMomentum Q.m) (restMomentum Q.m)) :=
    (continuous_pi fun r => continuous_ext c _).continuousAt
  have hV := eventually_symanzikV_ge (α := rowT c τ) hmomc (massT τ Q) D.hc D.hV
  have hN : ∀ ℓ : Fin 2 → Fin 4 → ℝ, IsLoopPolyMat 2 4 fun y : Fin 2 → Fin 4 → ℝ =>
      numT c τ Q π e w (y 1) (y 0) μ ℓ := fun ℓ => by
    refine isLoopPolyMat_chainNum Q π μ (E := fun r y => affNum Q.m (w r)
      (lineMomentum (rowT c τ) (momT c τ (y 1) (y 0)) (e r) ℓ)) fun r => ?_
    have ha : IsLoopAffine fun y : Fin 2 → Fin 4 → ℝ =>
        lineMomentum (rowT c τ) (momT c τ (y 1) (y 0)) (e r) ℓ := by
      refine (isLoopAffine_ext c (QED.Integration.TwoLoop.pvLines (τ (e r)))
        fun ν => ∑ s, rowT c τ (e r) s * ℓ s ν).imp fun a h => h.imp fun b h => fun y => ?_
      rw [← h y]
      rfl
    exact isLoopPolyMat_add (isLoopPolyMat_smul _ (ha.isLoopPolyMat_electronNumerator Q.m))
      (isLoopPolyMat_mono (isLoopPolyMat_smul _ (IsLoopPolyMat.const 1)) (Nat.zero_le 1))
  have hG := fun y : Fin 2 → Fin 4 → ℝ =>
    GoodMat.chainNum (α := rowT c τ) Q π (momT c τ (y 1) (y 0)) e he Q.m w μ i j
  exact exists_tendsto_diff (rowT c τ) (massT τ Q) hn D.hcrit
    (mom := fun y => momT c τ (y 1) (y 0)) (fun r ν => isLoopPoly_ext c _ ν)
    (fun ℓ => hN ℓ i j) (fun y => (hG y).1) (fun y => (hG y).2) (half_pos D.hc) hV

/-- **`seTwoF`** at fixed `m_γ, Λ > 0`. -/
theorem smoothVertex_cv₂_seTwoF (Q : Params) (s : Fin 2) (j : Fin 3) (l : Fin 4) (hm : 0 < Q.m)
    (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) :
    SmoothVertex Q.m fun ε => cv₂ { Q with ε := ε } (seTwoF s j l) := by
  have h9 := fun y => smoothVertex_pieceTwo (tau9 l) Q (piTwo s j) (wAt l y) (innerRep_mem s j)
    (by norm_num) (Fin.castLE_injective (by norm_num : 4 ≤ 9)) (crit9 l s j) hm hmγ hΛ
  have h8 := smoothVertex_pieceTwo (id : Fin 8 → Fin 8) Q (piTwo s j) (wAt l (wY Q))
    (innerRep_mem s j) le_rfl (Fin.castLE_injective (by norm_num : 4 ≤ 8)) (crit8 s j) hm hmγ hΛ
  exact (((h8.add (h9 (wC Q))).add ((h9 (wY Q)).smul_tendsto tendsto_eps_mul_I)).smul
    (kTwo Q)).congr fun ε hε p' p μ => cv₂_seTwoF Q s j l hε p' p μ

/-! ### The one-loop pieces -/

theorem isLoopPoly_affPoly {L d : ℕ} {N : (Fin 4 → ℝ) → ℂ} (h : AffPoly d N) (s : Fin L) :
    IsLoopPoly L d fun y => N (y s) := by
  induction h with
  | const z => exact IsLoopPoly.const z
  | aff u w => exact (IsLoopPoly.const u).add (IsLoopPoly.sum _ fun ν _ =>
      (IsLoopPoly.coord s ν le_rfl).const_mul (w ν))
  | mul _ _ ih ih' => exact ih.mul ih'
  | add _ _ ih ih' => exact ih.add ih'
  | mono hd _ ih => exact ih.mono hd

theorem isLoopPolyMat_covMat {L d : ℕ} {M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (h : CovMat d M) (s : Fin L) (k : Fin 4 → ℝ) : IsLoopPolyMat L d fun y => M (y s + k) :=
  fun i j => by
    simp only [add_comm _ k]
    exact isLoopPoly_affPoly (h.aff k i j) s

/-- **The one-loop products.** -/
theorem smoothVertex_pieceOne (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) {a b : ℕ}
    (hab : (a, b) ∈ ([(2, 1), (2, 2), (1, 2), (1, 3), (3, 1)] : List (ℕ × ℕ)))
    {M M' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {d d' : ℕ} (hM : CovMat d M)
    (hM' : CovMat d' M') (hd : d + d' ≤ 4) : SmoothVertex Q.m (pieceOne Q M M' a b) := by
  intro μ i j
  obtain ⟨n, hn, κ, Ms, hMe, hMp, hcrit, hcard, hE, hfac⟩ := exists_kinds Q hmγ hΛ hab
  exact smoothLim_of_kinds hn κ Ms hm (lt_min hmγ hΛ) (dot_restMomentum (m := Q.m))
    (dot_restMomentum (m := Q.m)) (dot_rest_sub_rest Q.m) hMe hMp hcrit hcard hE
    (fun y k => numOne Q M M' (y 1) (y 0) μ k i j)
    (fun k => isLoopPolyMat_vertexChain (L := 2) (a := d) (b := d') (d := 0) Q.e μ
      (A := fun y => M (y 0 + k)) (B := fun y => M' (y 1 + k))
      (D := fun _ => pvPhotonNum Q.mγ Q.Λ) (isLoopPolyMat_covMat hM 0 k)
      (isLoopPolyMat_covMat hM' 1 k) (fun _ _ => IsLoopPoly.const _) i j)
    (fun y => (affMat_numOne Q hM hM' hd (y 1) (y 0) μ i j).isLoopPoly)
    (fun ε y k => denOne Q a b (y 1) (y 0) ε k * numOne Q M M' (y 1) (y 0) μ k i j)
    fun ε _ y ℓ => by rw [hfac]; ring

/-- The value of `seOneFF` as the three products of `oneSplit`. -/
theorem cv₂_seOneFF_split (Q : Params) {ε : ℝ} (hε : 0 < ε) (r : Fin 3) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) : cv₂ { Q with ε := ε } (seOneFF r) p' p μ =
      (pieceOne Q (oneSplit Q r).2.2.1 (oneSplit Q r).2.2.2.1 (oneSplit Q r).1.1
          (oneSplit Q r).1.2 ε p' p μ +
        pieceOne Q (oneSplit Q r).2.2.2.2.1 (oneSplit Q r).2.2.2.2.2 (oneSplit Q r).2.1.1
          (oneSplit Q r).2.1.2 ε p' p μ) +
        ((ε : ℂ) * I) • pieceOne Q (oneSplit Q r).2.2.1 (oneSplit Q r).2.2.2.1
          (oneSplit Q r).2.1.1 (oneSplit Q r).2.1.2 ε p' p μ := by
  obtain ⟨h1, h2, d, d', hd, c1, c2, c3, c4⟩ := oneSplit_spec Q r
  ext i j
  have hv := value_seOneFF { Q with ε := ε } r p' p (fun _ => i) (fun _ => j) (fun _ => μ)
  have hi := fun k : Fin 4 → ℝ =>
    congrFun (congrFun (integrand_seOneFF Q hε.ne' r p' p μ k) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hi
  refine hv.trans ((QED.TwoLoop.jointEnergyFirstIntegral_one_eq fun k =>
    vertexChain Q.e μ (seg { Q with ε := ε } (p' + k) (nOut r))
      (seg { Q with ε := ε } (p + k) (nIn r)) (QED.OneLoop.photonPropagator Q.mγ Q.Λ ε k)
        i j).trans ((congrArg _ (funext hi)).trans ?_))
  exact SetCPauli.energyFirstIntegral_three _
    (integrable_pieceOne Q c1 c2 hd (three_le_of_mem h1) hε p p' μ i j)
    (integrable_pieceOne Q c3 c4 hd (three_le_of_mem h2) hε p p' μ i j)
    (integrable_pieceOne Q c1 c2 hd (three_le_of_mem h2) hε p p' μ i j)

/-- **`seOneFF`** at fixed `m_γ, Λ > 0`. -/
theorem smoothVertex_cv₂_seOneFF (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (r : Fin 3) : SmoothVertex Q.m fun ε => cv₂ { Q with ε := ε } (seOneFF r) := by
  obtain ⟨h1, h2, d, d', hd, c1, c2, c3, c4⟩ := oneSplit_spec Q r
  refine (((smoothVertex_pieceOne Q hm hmγ hΛ h1 c1 c2 hd).add
    (smoothVertex_pieceOne Q hm hmγ hΛ h2 c3 c4 hd)).add
    ((smoothVertex_pieceOne Q hm hmγ hΛ h2 c1 c2 hd).smul_tendsto tendsto_eps_mul_I)).congr
    fun ε hε p' p μ => ?_
  exact cv₂_seOneFF_split Q hε r p' p μ

/-! ### The graphs of a family -/

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
include hM hmγ hΛ

/-- **The 24 two-loop graphs with a level-`0` `fermionCt`.** -/
theorem smoothVertex_seTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D (seTwoF s j l) 0 :=
  SmoothVertex.clsVal_of_eq P Φ D (seTwoF s j l) (seTwoF s j l) (cycle_seTwoF s j l) 0
    (fun _ => 1) (fun _ => (one_smul ℂ _).symm)
    (smoothVertex_cv₂_seTwoF (ctParamsLevel P Φ D 0) s j l hM hmγ hΛ)

/-- **The 3 one-loop graphs with two level-`0` `fermionCt`.** -/
theorem smoothVertex_seOneFF (r : Fin 3) :
    SmoothVertex (Φ.mass Φ.openLine) fun ε => clsVal { P with ε := ε } Φ D (seOneFF r) 0 :=
  SmoothVertex.clsVal_of_eq P Φ D (seOneFF r) (seOneFF r) (cycle_seOneFF r) 0
    (fun _ => 1) (fun _ => (one_smul ℂ _).symm)
    (smoothVertex_cv₂_seOneFF (ctParamsLevel P Φ D 0) hM hmγ hΛ r)

end Main

end QED.ChainProof.SetECtSmooth

end
