/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedCov
public import QED.ChainProof.SetEEnumReps
public import QED.ChainProof.SetCLimCtS

/-!
# The level-`2` tree of set (e) is a multiple of `γ^μ`

The tree `seTree` of one `gaugeCt` vertex at level `2` has no loop and no line, so its graded value
(G₅) is the vertex factor `i e⁶ d₁(2) e γ^μ` at the open-line flavour, whatever the momenta and `ε`.

* `contractionValue_seTree`: that value.
* `treeVertex_eq`: with the `1/i` of the family vertex the tree is `e⁷ d₁(2) γ^μ`.
* `covFamily_treeVertex`, `pauliAtCanonical_treeVertex`: it is a covariant family with zero canonical
  Pauli projection (it contributes to `F₁` only).
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel

namespace QED.ChainProof.SetEFixed

open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli QED.ChainProof.SetCLink

theorem cycle_seTree : ∀ x, Equiv.Perm.SameCycle seTree.1.1 x (.inl 0) := by decide +kernel

/-- The fermion vertex of the tree. -/
def treeFv : Wick.FermionVertex seKTree := ⟨0, by decide⟩

theorem eq_treeFv (t : Wick.FermionVertex seKTree) : t = treeFv :=
  Subtype.ext (Subsingleton.elim _ _)

instance : Unique (Wick.FermionVertex seKTree) := ⟨⟨treeFv⟩, eq_treeFv⟩

/-- The photon field of the tree. -/
def treePs : Wick.PhotonSlot seKTree := ⟨0, ⟨0, by decide⟩⟩

theorem eq_treePs : ∀ a : Wick.PhotonSlot seKTree, a = treePs := by decide

instance : Unique (Wick.PhotonSlot seKTree) := ⟨⟨treePs⟩, eq_treePs⟩

theorem tree_perm : seTree.1.1 (.inl 0) = .inr treeFv ∧ seTree.1.1 (.inr treeFv) = .inl 0 ∧
    seTree.1.2 (.inl 0) = .inr treePs := by decide +kernel

instance : IsEmpty (FermionLine seTree) :=
  ⟨fun f => by
    obtain ⟨t, ht⟩ := f
    rw [eq_treeFv t, tree_perm.2.1] at ht
    simp at ht⟩

instance : IsEmpty (PhotonLine seTree) :=
  ⟨fun g => by
    obtain ⟨a, b, -, hlt⟩ := g
    rw [eq_treePs a, eq_treePs b] at hlt
    exact lt_irrefl _ hlt⟩

theorem loopCount_seTree : loopCount seTree = 0 := by decide +kernel

/-- **The graded value (G₅) of the level-`2` tree**: `i e⁶ d₁(2) e γ^μ` at the open-line flavour. -/
theorem contractionValue_seTree (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionValue P Φ D seTree (seLevelTwo _) pOut pIn kIn αOut βIn μ =
      I * ((P.e ^ 6 * D.d₁ Φ.openLine 2 * P.e : ℝ) : ℂ) *
        Dirac.gamma (μ 0) (αOut 0) (βIn 0) := by
  have hamp : ∀ k : Line seTree → Fin 4 → ℝ,
      Graded.regulatedAmplitude P Φ D seTree (seLevelTwo _) pIn kIn k αOut βIn μ =
        I * ((P.e ^ 6 * D.d₁ Φ.openLine 2 * P.e : ℝ) : ℂ) *
          Dirac.gamma (μ 0) (αOut 0) (βIn 0) := by
    intro k
    rw [show (seLevelTwo seKTree : Graded.Grading seKTree) = fun _ => 2 from rfl,
      regulatedAmplitude_eq_ctLevel P Φ D seTree cycle_seTree 2, contractionAmplitude₂]
    have hv : ∀ (α β : Wick.FermionVertex seKTree → Fin 4) (lor : Wick.PhotonSlot seKTree → Fin 4)
        (kψ : Wick.FermionVertex seKTree → Fin 4 → ℝ) (kA : Wick.PhotonSlot seKTree → Fin 4 → ℝ),
        Wick.vertexFactor (ctParamsLevel P Φ D 2).e (ctParamsLevel P Φ D 2).δ₁
          (ctParamsLevel P Φ D 2).δ₂ (ctParamsLevel P Φ D 2).δm (ctParamsLevel P Φ D 2).δ₃
          (ctParamsLevel P Φ D 2).m α β lor kψ kA 0 =
        I * ((P.e ^ 6 * D.d₁ Φ.openLine 2 * P.e : ℝ) : ℂ) *
          Dirac.gamma (lor treePs) (α treeFv) (β treeFv) := fun _ _ _ _ _ => rfl
    simp only [Fin.prod_univ_one, hv, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [sum_pi_eq_of_forall_eq eq_treeFv, sum_pi_eq_of_forall_eq eq_treePs]
    simp [tree_perm.1, tree_perm.2.1, tree_perm.2.2, Unique.forall_iff,
      ite_and, eq_treeFv, eq_treePs]
  unfold Graded.contractionValue
  simp only [hamp]
  generalize I * ((P.e ^ 6 * D.d₁ Φ.openLine 2 * P.e : ℝ) : ℂ) *
    Dirac.gamma (μ 0) (αOut 0) (βIn 0) = c
  rw [loopCount_seTree, QED.TwoLoop.jointEnergyFirstIntegral_zero]
  simp

/-- The tree as a vertex: `1/i` times its graded value. -/
noncomputable def treeVertex (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / I) • clsVal P Φ D seTree (seLevelTwo _) p' p μ

/-- The coefficient `e⁷ d₁(2)` of the tree. -/
noncomputable def treeCoeff (P : Params) {F : Type} (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) : ℂ :=
  ((P.e ^ 7 * D.d₁ Φ.openLine 2 : ℝ) : ℂ)

/-- **The level-`2` tree is `e⁷ d₁(2) γ^μ`**, at all parameters and momenta. -/
theorem treeVertex_eq (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    treeVertex P Φ D p' p μ = treeCoeff P Φ D • Dirac.gamma μ := by
  ext i j
  simp only [treeVertex, clsVal, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    contractionValue_seTree, treeCoeff]
  push_cast
  field_simp

/-- As a function of `ε` the tree is the constant vertex `gammaVertex`. -/
theorem treeVertex_eps (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) :
    (fun ε => treeVertex { P with ε := ε } Φ D) = gammaVertex (treeCoeff P Φ D) := by
  funext ε p' p μ
  exact treeVertex_eq _ Φ D p' p μ

/-- The tree is a covariant family at every mass shell. -/
theorem covFamily_treeVertex {m : ℝ} (hm : 0 < m) (P : Params) {F : Type} [Fintype F]
    [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) :
    CovFamily m (EntryLim fun ε => treeVertex { P with ε := ε } Φ D) := by
  rw [treeVertex_eps]
  exact covFamily_gamma hm _

/-- **The tree has zero canonical Pauli projection.** -/
theorem pauliAtCanonical_treeVertex {m : ℝ} (hm : 0 < m) (P : Params) {F : Type} [Fintype F]
    [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (e : ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    CovFamily.pauliAtCanonical (EntryLim fun ε => treeVertex { P with ε := ε } Φ D) e m Q = 0 := by
  rw [treeVertex_eps]
  exact pauliAtCanonical_gamma hm _ e hQ

end QED.ChainProof.SetEFixed

end
