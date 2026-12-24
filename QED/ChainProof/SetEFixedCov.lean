/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetAPauliLinkGen
public import QED.TwoLoop.UnitsRegulated
public import QED.ChainProof.HCValueLink

/-!
# Finite sums of covariant families of vertex limits

`QED.ChainProof.CovFamily` is a statement about an abstract limit relation. Here the relation is the
entrywise `ε → 0⁺` limit `EntryLim X` of a vertex `X ε p' p μ`; the frozen
`QED.Graded.IsFamilyVertexLimit` is of this form by definition.

* `EntryLim.sum`, `covFamily_sum`, `covFamily_smul`: finite sums and multiples.
* `pauliAtCanonical_sum`, `tendsto_pauliAtCanonical_sum`: at `Q > 0` the
  canonical Pauli projection of the sum is the sum of the projections, so their limits add.
* `entryLim_congr`: only the values at small `ε > 0` matter.
* `covFamily_gamma`, `pauliAtCanonical_gamma`: a constant multiple of `γ^μ` is a covariant family
  with zero canonical Pauli projection.
-/

@[expose] public section

open Complex Matrix Filter Topology

namespace QED.ChainProof.SetEFixed

open QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero

/-- A vertex: `p'`, `p`, `μ` to a matrix. -/
abbrev VertexFun : Type := (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ

/-- **The entrywise `ε → 0⁺` limit** of a vertex depending on `ε`. -/
def EntryLim (X : ℝ → VertexFun) (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    Prop :=
  ∀ μ i j, Tendsto (fun ε => X ε p' p μ i j) (𝓝[>] 0) (𝓝 (V μ i j))

theorem EntryLim.unique {X : ℝ → VertexFun} {p' p : Fin 4 → ℝ}
    {V W : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hV : EntryLim X p' p V) (hW : EntryLim X p' p W) :
    V = W := by
  funext μ
  ext i j
  exact tendsto_nhds_unique (hV μ i j) (hW μ i j)

theorem EntryLim.sum {ι : Type*} [Fintype ι] {X : ι → ℝ → VertexFun} {p' p : Fin 4 → ℝ}
    {V : ι → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ r, EntryLim (X r) p' p (V r)) :
    EntryLim (fun ε p' p μ => ∑ r, X r ε p' p μ) p' p (∑ r, V r) := by
  intro μ i j
  simpa only [Finset.sum_apply, Matrix.sum_apply] using
    tendsto_finsetSum Finset.univ fun r _ => h r μ i j

theorem EntryLim.const_smul {X : ℝ → VertexFun} {p' p : Fin 4 → ℝ}
    {V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (c : ℂ) (h : EntryLim X p' p V) :
    EntryLim (fun ε p' p μ => c • X ε p' p μ) p' p (c • V) := by
  intro μ i j
  simpa only [Pi.smul_apply, Matrix.smul_apply] using (h μ i j).const_smul c

/-- Vertices that agree for small `ε > 0` have the same limits. -/
theorem entryLim_congr {X Y : ℝ → VertexFun}
    (h : ∀ p' p μ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), X ε p' p μ = Y ε p' p μ) : EntryLim X = EntryLim Y := by
  funext p' p V
  refine propext (forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j => ?_)
  exact tendsto_congr' ((h p' p μ).mono fun ε hε => congrFun (congrFun hε i) j)

/-- `vecAct L` of a finite sum. -/
theorem vecAct_sum {ι : Type*} [Fintype ι] (L : Matrix (Fin 4) (Fin 4) ℝ)
    (V : ι → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) :
    vecAct L (∑ r, V r) μ = ∑ r, vecAct L (V r) μ := by
  simp only [vecAct, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- `vecAct L` of a multiple. -/
theorem vecAct_smul (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) :
    vecAct L (c • V) μ = c • vecAct L V μ := by
  simp only [vecAct, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

/-- An entrywise limit relation is a covariant family once limits exist and are covariant. -/
theorem covFamily_entryLim {m : ℝ} (hm : 0 < m) {X : ℝ → VertexFun}
    (hL : ∀ p' p, IsPairQ m p' p → ∃ V, EntryLim X p' p V)
    (hC : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (S T : Matrix (Fin 4) (Fin 4) ℂ), IsSpinLift L S T →
      ∀ p' p, IsPairQ m p' p → 0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 →
      ∀ V W, EntryLim X p' p V → EntryLim X (L *ᵥ p') (L *ᵥ p) W →
      ∀ μ, S * W μ * T = vecAct L V μ) : CovFamily m (EntryLim X) :=
  ⟨hm, hL, fun _ _ _ _ _ => EntryLim.unique, hC⟩

section Sum

variable {ι : Type*} [Fintype ι] {m : ℝ} {X : ι → ℝ → VertexFun}

/-- **A finite sum of covariant families is a covariant family.** -/
theorem covFamily_sum (hm : 0 < m) (H : ∀ r, CovFamily m (EntryLim (X r))) :
    CovFamily m (EntryLim fun ε p' p μ => ∑ r, X r ε p' p μ) := by
  refine covFamily_entryLim hm (fun p' p hpq => ?_) fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  · choose V hV using fun r => (H r).exists' p' p hpq
    exact ⟨_, EntryLim.sum hV⟩
  · choose A hA using fun r => (H r).exists' p' p hpq
    choose B hB using fun r => (H r).exists' _ _ (isPairQ_map h hpq h0 h1)
    rw [hV.unique (EntryLim.sum hA), hW.unique (EntryLim.sum hB), vecAct_sum, Finset.sum_apply,
      Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun r _ =>
      (H r).cov L S T h p' p hpq h0 h1 _ _ (hA r) (hB r) μ

/-- **Additivity of the canonical Pauli projection** on families with (unique) limits. -/
theorem pauliAtCanonical_sum (hm : 0 < m) (H : ∀ r, CovFamily m (EntryLim (X r))) (e : ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ => ∑ r, X r ε p' p μ) e m Q =
      ∑ r, CovFamily.pauliAtCanonical (EntryLim (X r)) e m Q := by
  unfold CovFamily.pauliAtCanonical
  rw [((covFamily_sum hm H).lim_canonicalLimit hQ).unique
    (EntryLim.sum fun r => (H r).lim_canonicalLimit hQ), HCValue.formFactorProj₂_sum]

/-- The canonical Pauli limits add. -/
theorem tendsto_pauliAtCanonical_sum (hm : 0 < m) (H : ∀ r, CovFamily m (EntryLim (X r)))
    {e : ℝ} {b : ι → ℂ}
    (hb : ∀ r, Tendsto (CovFamily.pauliAtCanonical (EntryLim (X r)) e m) (𝓝[>] 0) (𝓝 (b r))) :
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ => ∑ r, X r ε p' p μ) e m)
      (𝓝[>] 0) (𝓝 (∑ r, b r)) := by
  refine (tendsto_finsetSum Finset.univ fun r _ => hb r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  exact (pauliAtCanonical_sum hm H e hQ).symm

end Sum

/-! ### Multiples -/

/-- A multiple of a covariant family is a covariant family. -/
theorem covFamily_smul {m : ℝ} {X : ℝ → VertexFun} (H : CovFamily m (EntryLim X)) (c : ℂ) :
    CovFamily m (EntryLim fun ε p' p μ => c • X ε p' p μ) := by
  refine covFamily_entryLim H.pos (fun p' p hpq => ?_)
    fun L S T h p' p hpq h0 h1 V W hV hW μ => ?_
  · obtain ⟨V, hV⟩ := H.exists' p' p hpq
    exact ⟨_, hV.const_smul c⟩
  · obtain ⟨A, hA⟩ := H.exists' p' p hpq
    obtain ⟨B, hB⟩ := H.exists' _ _ (isPairQ_map h hpq h0 h1)
    rw [hV.unique (hA.const_smul c), hW.unique (hB.const_smul c), vecAct_smul, Pi.smul_apply,
      Matrix.mul_smul, Matrix.smul_mul, H.cov L S T h p' p hpq h0 h1 _ _ hA hB μ]

/-! ### Two terms -/

/-- The sum of two covariant families is a covariant family. -/
theorem covFamily_add {m : ℝ} {X Y : ℝ → VertexFun} (HX : CovFamily m (EntryLim X))
    (HY : CovFamily m (EntryLim Y)) :
    CovFamily m (EntryLim fun ε p' p μ => X ε p' p μ + Y ε p' p μ) := by
  have h := covFamily_sum (X := ![X, Y]) HX.pos (Fin.forall_fin_two.2 ⟨HX, HY⟩)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-! ### Multiples of `γ^μ` -/

/-- The vertex `c γ^μ`, independent of `ε` and of the momenta. -/
def gammaVertex (c : ℂ) : ℝ → VertexFun := fun _ _ _ μ => c • gamma μ

theorem entryLim_gamma (c : ℂ) (p' p : Fin 4 → ℝ) :
    EntryLim (gammaVertex c) p' p (c • gamma) := fun _ _ _ => tendsto_const_nhds

theorem covFamily_gamma {m : ℝ} (hm : 0 < m) (c : ℂ) : CovFamily m (EntryLim (gammaVertex c)) := by
  refine covFamily_entryLim hm (fun p' p _ => ⟨_, entryLim_gamma c p' p⟩)
    fun L S T h p' p _ _ _ V W hV hW μ => ?_
  rw [hV.unique (entryLim_gamma c p' p), hW.unique (entryLim_gamma c _ _), vecAct_smul,
    Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, h.cov μ]

/-- The zero vertex is a covariant family. -/
theorem covFamily_zero {m : ℝ} (hm : 0 < m) :
    CovFamily m (EntryLim fun _ _ _ _ => (0 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  have h : (fun _ _ _ _ => 0 : ℝ → VertexFun) = gammaVertex 0 := by
    funext ε p' p μ
    exact (zero_smul ℂ _).symm
  exact h ▸ covFamily_gamma hm 0

/-- A term present under a condition. -/
theorem covFamily_ite {m : ℝ} (hm : 0 < m) {X : ℝ → VertexFun} (c : Prop) [Decidable c]
    (H : c → CovFamily m (EntryLim X)) :
    CovFamily m (EntryLim fun ε p' p μ => if c then X ε p' p μ else 0) := by
  by_cases hc : c
  · simpa only [hc, ite_true] using H hc
  · simpa only [hc, ite_false] using covFamily_zero hm

/-- **`c γ^μ` has zero canonical Pauli projection.** -/
theorem pauliAtCanonical_gamma {m : ℝ} (hm : 0 < m) (c : ℂ) (e : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    CovFamily.pauliAtCanonical (EntryLim (gammaVertex c)) e m Q = 0 := by
  have H := covFamily_gamma hm c
  have hpq := H.isPairQ_canonical hQ
  unfold CovFamily.pauliAtCanonical
  rw [(H.lim_canonicalLimit hQ).unique (entryLim_gamma c _ _),
    show c • gamma = fun μ => c • gamma μ from rfl, QED.TwoLoop.UnitsRegulated.formFactorProj₂_smul]
  have h := (QED.OneLoop.formFactorProj_eq_of_mul_mul_eq one_ne_zero hpq.1 hpq.2.1 hpq.2.2.2.2
    (V := fun μ => gamma μ) (α := 1) (β := 0) (c := 0) fun μ => by simp).2.1
  rw [h]
  simp

end QED.ChainProof.SetEFixed

end
