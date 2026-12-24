/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedCov
public import QED.TwoLoop.ReflCovarianceClasses

/-!
# Two-loop integrals with affine numerators on the electron lines and repeated lines

For an open-line two-loop class `c`, let the electron line `i` carry the numerator
`u i (m - k̸_i) + v i` (`affNum`), and let the denominators be those of the eight
Pauli–Villars lines of the class, repeated along a map `τ` onto lines of the class. If the repeated
graph satisfies the convergence condition `IntNoSubdivergenceRefined`, the integral (`pieceTwo`) is
a covariant family as `ε → 0⁺` (`covFamily_pieceTwo`), and it is integrable at `ε > 0`.

The lower bound on `V` for on-shell external momenta passes to repeated lines, so a doubled electron
line costs nothing at fixed `m_γ, Λ > 0`.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtLine

open QED.ChainProof.SetEFixed
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.TwoLoop.ReflCovariance (extMomenta_map pvMomentaE_map)
open QED.TwoLoop.ClassIntegrable (RefinedBoundMat openClasses refinedBound_electronNumerator)
open QED.Integration.TwoLoop (class5LoopMatrixPV castLoopMatrix lineMomentum lineDenom RefinedBound
  jointEnergyFirstIntegrable_loopQuartic_mul_prod_inv_lineDenom_of_refined
  symanzikU symanzikV NoSubdivergenceRefined IntNoSubdivergenceRefined)

/-- The numerator `u (m - k̸) + v`. -/
noncomputable def affNum (m : ℝ) (w : ℂ × ℂ) (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  w.1 • electronNumerator m k + w.2 • 1

theorem mul_affNum_mul {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSpinLift L S T) (m : ℝ) (w : ℂ × ℂ) (k : Fin 4 → ℝ) :
    S * affNum m w (L *ᵥ k) * T = affNum m w k := by
  simp only [affNum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    h.mul_electronNumerator_mul, Matrix.mul_one, h.mul_eq_one]

/-- Polynomial of degree `d` and bounded by the weights of the lines in `E`, entrywise. -/
def GoodMat {m : ℕ} (α : Fin (m + 1) → Fin 2 → ℝ) (E : Finset (Fin (m + 1))) (d : ℕ)
    (A : (Fin 2 → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j, IsLoopPoly 2 d (fun ℓ => A ℓ i j) ∧ RefinedBound α E d fun ℓ => A ℓ i j

namespace GoodMat

variable {m : ℕ} {α : Fin (m + 1) → Fin 2 → ℝ} {E E' : Finset (Fin (m + 1))} {d d' : ℕ}
  {A B : (Fin 2 → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}

theorem const (X : Matrix (Fin 4) (Fin 4) ℂ) : GoodMat α ∅ 0 fun _ => X :=
  fun _ _ => ⟨IsLoopPoly.const _, RefinedBound.const _⟩

theorem mul (hA : GoodMat α E d A) (hB : GoodMat α E' d' B) (hd : Disjoint E E') :
    GoodMat α (E ∪ E') (d + d') fun ℓ => A ℓ * B ℓ := fun i j => by
  simp only [Matrix.mul_apply]
  exact ⟨IsLoopPoly.sum _ fun l _ => (hA i l).1.mul (hB l j).1,
    RefinedBound.sum _ fun l _ => (hA i l).2.mul (hB l j).2 hd⟩

theorem smul (z : ℂ) (hA : GoodMat α E d A) : GoodMat α E d fun ℓ => z • A ℓ := fun i j =>
  ⟨(hA i j).1.const_mul z, (hA i j).2.const_mul z⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 2 → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ r ∈ s, GoodMat α E d (F r)) : GoodMat α E d fun ℓ => ∑ r ∈ s, F r ℓ := fun i j => by
  simp only [Matrix.sum_apply]
  exact ⟨IsLoopPoly.sum _ fun r hr => (h r hr i j).1, RefinedBound.sum _ fun r hr => (h r hr i j).2⟩

theorem affNum (p : Fin (m + 1) → Fin 4 → ℝ) (e : Fin (m + 1)) (mass : ℝ) (w : ℂ × ℂ) :
    GoodMat α {e} 1 fun ℓ => SetECtLine.affNum mass w (lineMomentum α p e ℓ) := fun i j => by
  simp only [SetECtLine.affNum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ⟨(((isLoopAffine_lineMomentum α p e).isLoopPoly_electronNumerator _ _ _).const_mul _).add
      (IsLoopPoly.const _),
    ((refinedBound_electronNumerator α p e mass i j).const_mul _).add
      ((RefinedBound.const _).mono (Finset.empty_subset _) (Nat.zero_le 1))⟩

theorem chainNum (Q : Params) (π : Equiv.Perm (Fin 5)) (p : Fin (m + 1) → Fin 4 → ℝ)
    (e : Fin 4 → Fin (m + 1)) (he : Function.Injective e) (mass : ℝ) (w : Fin 4 → ℂ × ℂ)
    (μ : Fin 4) :
    GoodMat α (Finset.univ.image e) 4 fun ℓ => QED.TwoLoop.LimitCovariance.chainNum Q π
      (fun i => SetECtLine.affNum mass (w i) (lineMomentum α p (e i) ℓ)) μ := by
  have hd : ∀ i j, i ≠ j → e i ≠ e j := fun i j h h' => h (he h')
  unfold QED.TwoLoop.LimitCovariance.chainNum openChain
  refine GoodMat.sum _ fun L _ => GoodMat.smul _ ?_
  have a := fun i => GoodMat.affNum (α := α) p (e i) mass (w i)
  have g := fun t => GoodMat.const (α := α) (Dirac.gamma (L t))
  have h := ((((((((g 4).mul (a 3) (by simp)).mul (g 3) (by simp)).mul (a 2)
    (by simp [hd 3 2])).mul (g 2) (by simp)).mul (a 1) (by simp [hd 1 3, hd 1 2])).mul (g 1)
    (by simp)).mul (a 0) (by simp [hd 0 1, hd 0 2, hd 0 3])).mul (g 0) (by simp)
  have hs : ((((((((∅ ∪ {e 3}) ∪ ∅) ∪ {e 2}) ∪ ∅) ∪ {e 1}) ∪ ∅) ∪ {e 0}) ∪ ∅ :
      Finset (Fin (m + 1))) ⊆ Finset.univ.image e := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
      false_or] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hx with ((rfl | rfl) | rfl) | rfl <;> exact ⟨_, rfl⟩
  exact fun i j => ⟨(h i j).1, (h i j).2.mono hs le_rfl⟩

end GoodMat

/-! ### The integrals -/

section Piece

variable (c : Class5) {n : ℕ} (τ : Fin (n + 1) → Fin 8)

/-- The loop matrix of the repeated lines. -/
def rowT : Fin (n + 1) → Fin 2 → ℝ := castLoopMatrix fun i => class5LoopMatrixPV c (τ i)

/-- The external momenta of the repeated lines. -/
def momT (p p' : Fin 4 → ℝ) (i : Fin (n + 1)) : Fin 4 → ℝ := pvMomentaE c p p' (τ i)

/-- The masses of the repeated lines. -/
noncomputable def massT (Q : Params) (i : Fin (n + 1)) : ℝ := pvMasses Q (τ i)

variable (Q : Params) (π : Equiv.Perm (Fin 5)) (e : Fin 4 → Fin (n + 1)) (w : Fin 4 → ℂ × ℂ)

/-- The numerator: the chain with `affNum (w i)` at the momentum of the line `e i`. -/
noncomputable def numT (p p' : Fin 4 → ℝ) (μ : Fin 4) (ℓ : Fin 2 → Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  chainNum Q π (fun i => affNum Q.m (w i) (lineMomentum (rowT c τ) (momT c τ p p') (e i) ℓ)) μ

/-- The integrand at the entry `(i, j)`. -/
noncomputable def pieceInt (ε : ℝ) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) (ℓ : Fin 2 → Fin 4 → ℝ) :
    ℂ :=
  numT c τ Q π e w p p' μ ℓ i j *
    ∏ r, (lineDenom (rowT c τ) (momT c τ p p') (massT τ Q) ε r ℓ)⁻¹

/-- The integral as a vertex. -/
noncomputable def pieceTwo (ε : ℝ) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => QED.TwoLoop.jointEnergyFirstIntegral 2 (pieceInt c τ Q π e w ε p' p μ i j)

variable {c} {e}
variable (hc : c ∈ openClasses) (hn : 7 ≤ n) (he : Function.Injective e)
  (hcrit : IntNoSubdivergenceRefined 2 (Finset.univ.image e) fun i => class5LoopMatrixPV c (τ i))

include hn he hcrit in
theorem integrable_pieceInt {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    QED.TwoLoop.jointEnergyFirstIntegrable 2 (pieceInt c τ Q π e w ε p' p μ i j) := by
  obtain ⟨h1, h2⟩ := GoodMat.chainNum (α := rowT c τ) Q π (momT c τ p p') e he Q.m w μ i j
  obtain ⟨R, hR⟩ := h1.exists_loopQuartic
  have h := jointEnergyFirstIntegrable_loopQuartic_mul_prod_inv_lineDenom_of_refined
    R (rowT c τ) (momT c τ p p') (massT τ Q) hn hε
    ((QED.Integration.TwoLoop.noSubdivergenceRefined_castLoopMatrix_iff _ _ _).mpr hcrit)
    (by rw [hR]; exact h2)
  rw [hR] at h
  exact h

/-- The parametric data of the repeated lines. -/
noncomputable def dataT (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) {p p' : Fin 4 → ℝ}
    (hp : Minkowski.dot p p = -Q.m ^ 2) (hp' : Minkowski.dot p' p' = -Q.m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) : ParamData where
  m := n
  α := rowT c τ
  p := momT c τ p p'
  M := massT τ Q
  E := Finset.univ.image e
  hm := hn
  hcrit := (QED.Integration.TwoLoop.noSubdivergenceRefined_castLoopMatrix_iff _ _ _).mpr hcrit
  c := 3 / 4 * min (Q.m ^ 2 / 4) (min Q.mγ Q.Λ ^ 2)
  hc := mul_pos (by norm_num) (lt_min (by positivity) (pow_pos (lt_min hmγ hΛ) 2))
  hV := fun _ hz hz1 hU => QED.Integration.TwoLoop.le_symanzikV_comp_of (σ := τ)
    (α := castLoopMatrix (class5LoopMatrixPV c)) (p := pvMomentaE c p p') (M := pvMasses Q)
    (fun _ hw hw1 hU' => QED.TwoLoop.ClassLimit.symanzikV_open_ge hc Q hmγ hΛ hp hp' hq hw hw1 hU')
    (fun _ => le_rfl) hz hz1 hU

include hc hn he hcrit in
/-- **The integrals are covariant families.** -/
theorem covFamily_pieceTwo (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) :
    CovFamily Q.m (EntryLim (pieceTwo c τ Q π e w)) := by
  have hex : ∀ p' p, IsPairQ Q.m p' p → ∃ V, EntryLim (pieceTwo c τ Q π e w) p' p V ∧
      ∃ (hp : Minkowski.dot p p = -Q.m ^ 2) (hp' : Minkowski.dot p' p' = -Q.m ^ 2)
        (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)),
        ∀ μ i j, IsParamValue (dataT τ Q hc hn hcrit hm hmγ hΛ hp hp' hq)
          (fun ℓ => numT c τ Q π e w p p' μ ℓ i j) (V μ i j) := by
    intro p' p hpq
    have hp := hpq.2.1
    have hp' := hpq.1
    have hq := hpq.2.2.2.2.le
    have h : ∀ μ i j, ∃ v, IsParamValue (dataT τ Q hc hn hcrit hm hmγ hΛ hp hp' hq)
        (fun ℓ => numT c τ Q π e w p p' μ ℓ i j) v := by
      intro μ i j
      obtain ⟨h1, h2⟩ := GoodMat.chainNum (α := rowT c τ) Q π (momT c τ p p') e he Q.m w μ i j
      obtain ⟨R, hR⟩ := h1.exists_loopQuartic
      exact ⟨_, R, hR, h2, rfl⟩
    choose v hv using h
    exact ⟨fun μ => Matrix.of (v μ), fun μ i j => (hv μ i j).tendsto, hp, hp', hq, hv⟩
  refine covFamily_entryLim hm (fun p' p hpq => ?_) fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  · obtain ⟨V, hV, -⟩ := hex p' p hpq
    exact ⟨V, hV⟩
  · obtain ⟨V', hV', hp, hp', hq, hv⟩ := hex p' p hpq
    obtain ⟨W', hW', hpL, hpL', hqL, hw⟩ := hex _ _ (isPairQ_map h hpq h0 h1)
    rw [hV.unique hV', hW.unique hW']
    have hmom : momT c τ (L *ᵥ p) (L *ᵥ p') = fun i => L *ᵥ momT c τ p p' i :=
      funext fun i => extMomenta_map c p p' _
    refine QED.TwoLoop.ReflCovariance.conj_eq_vecAct_of_paramValue
      (dataT τ Q hc hn hcrit hm hmγ hΛ hp hp' hq) h
      (momT c τ (L *ᵥ p) (L *ᵥ p')) hmom (numT c τ Q π e w p p')
      (numT c τ Q π e w (L *ᵥ p) (L *ᵥ p')) (fun μ ℓ => ?_) V' W' hv (fun μ i j => ?_) μ
    · unfold numT
      rw [mul_chainNum_mul h, hmom]
      simp only [QED.TwoLoop.ReflCovariance.lineMomentum_map, mul_affNum_mul h]
    · obtain ⟨R, hR, hI, hv⟩ := QED.TwoLoop.ReflCovariance.IsParamValue.exists_integrableOn
        (hw μ i j)
      exact ⟨R, hR, hI, hv⟩

end Piece

/-! ### Factors converging with `ε` -/

/-- A covariant family times a factor with a limit is a covariant family. -/
theorem covFamily_smul_tendsto {m : ℝ} (hm : 0 < m) {X : ℝ → VertexFun}
    (H : CovFamily m (EntryLim X)) {f : ℝ → ℂ} {f₀ : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) :
    CovFamily m (EntryLim fun ε p' p μ => f ε • X ε p' p μ) := by
  have key : ∀ {p' p : Fin 4 → ℝ} {V}, EntryLim X p' p V →
      EntryLim (fun ε p' p μ => f ε • X ε p' p μ) p' p (f₀ • V) := by
    intro p' p V hV μ i j
    simpa only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] using hf.mul (hV μ i j)
  refine covFamily_entryLim hm (fun p' p hpq => ?_) fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  · obtain ⟨V, hV⟩ := H.exists' p' p hpq
    exact ⟨_, key hV⟩
  · obtain ⟨V', hV'⟩ := H.exists' p' p hpq
    obtain ⟨W', hW'⟩ := H.exists' _ _ (isPairQ_map h hpq h0 h1)
    rw [hV.unique (key hV'), hW.unique (key hW'), vecAct_smul, Pi.smul_apply, Matrix.mul_smul,
      Matrix.smul_mul, H.cov L S T h p' p hpq h0 h1 _ _ hV' hW' μ]

theorem tendsto_eps_mul_I : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h.mul_const I

end QED.ChainProof.SetECtLine

end
