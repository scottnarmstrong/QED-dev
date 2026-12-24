/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplit
import QED.ChainProof.SetESplitLimit
import QED.GradedProof.X0Link

/-!
# The split of the level-`1` counterterms does not read the closed-loop regulators

The inner classes of `SetESplit.IsInnerSplit` have no closed fermion line. Their values at the zero
grading therefore depend on the parameters, the flavour data and the counterterms only through `e`,
`m_γ`, `Λ`, `ε`, the mass of the open line and the level-`0` counterterms of the open line:

* `contractionValue_zero_congr_openLine`: the statement for one contraction, with two different
  parameter sets, flavour data and counterterms;
* `isInnerSplit_congr`: `IsInnerSplit` for one datum gives it for the other;
* **`innerSplit_unique`**: the splits of two such data are equal.
-/

public section

open Complex
open QED.WickModel (Params Contraction)
open QED.Lepton.Proof.HM

namespace QED.ChainProof.SetECtProj

open QED.Graded QED.GradedProof
open QED.ChainProof.SetESplit

/-- Two data with the same open line: charge, photon regulators, `ε`, mass and level-`0`
counterterms of the open line. -/
structure SameOpenLine (P P' : Params) {F F' : Type} (Φ : Lepton.Flavors F)
    (Φ' : Lepton.Flavors F') (D : Counterterms F) (D' : Counterterms F') : Prop where
  e : P'.e = P.e
  mγ : P'.mγ = P.mγ
  Λ : P'.Λ = P.Λ
  ε : P'.ε = P.ε
  m : Φ'.mass Φ'.openLine = Φ.mass Φ.openLine
  d₁ : D'.d₁ Φ'.openLine 0 = D.d₁ Φ.openLine 0
  d₂ : D'.d₂ Φ'.openLine 0 = D.d₂ Φ.openLine 0
  dm : D'.dm Φ'.openLine 0 = D.dm Φ.openLine 0

variable {P P' : Params} {F F' : Type} [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']
  {Φ : Lepton.Flavors F} {Φ' : Lepton.Flavors F'} {D : Counterterms F} {D' : Counterterms F'}

/-- **A contraction without closed fermion line and without `photonCt` reads only the open line**,
at the zero grading. -/
theorem contractionValue_zero_congr_openLine (h : SameOpenLine P P' Φ Φ' D D') {N nA : ℕ}
    {κ : Fin N → Wick.VertexKind} (C : Contraction 1 nA κ)
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (hκ : ∀ t, κ t ≠ .photonCt)
    (pOut pIn : Fin 1 → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin 1 → Fin 4)
    (μ : Fin nA → Fin 4) :
    contractionValue P' Φ' D' C 0 pOut pIn kIn αOut βIn μ =
      contractionValue P Φ D C 0 pOut pIn kIn αOut βIn μ := by
  classical
  have hct : CtReaches C := fun t _ => ⟨0, (hcyc _).symm⟩
  let Q : Params := { P with
    δ₁ := P.e ^ 2 * D.d₁ Φ.openLine 0
    δ₂ := P.e ^ 2 * D.d₂ Φ.openLine 0
    δm := P.e ^ 2 * D.dm Φ.openLine 0
    m := Φ.mass Φ.openLine }
  rw [contractionValue_zero_eq P Q Φ D C hct rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun t ht => absurd ht (hκ t)),
    contractionValue_zero_eq P' Q Φ' D' C hct h.e.symm h.mγ.symm h.Λ.symm h.ε.symm
      (fun _ _ => by rw [h.e, h.d₁])
      (fun _ _ => by rw [h.e, h.d₂, h.dm, h.m]; exact ⟨rfl, rfl, rfl⟩)
      (fun t ht => absurd ht (hκ t))]
  unfold Lepton.contractionValue₂
  simp only [regulatedAmplitude₂_of_not_hasLoop _ _ (X0.isSimple_of_cycle hcyc)
    (X0.not_hasLoop_of_cycle hcyc), h.m]

theorem cycle_innerSE :
    (∀ x, Equiv.Perm.SameCycle SE2.repX.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle SE2.repC1.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle SE2.repC2.1.1 x (.inl 0)) ∧
    (∀ x, Equiv.Perm.SameCycle SE2.repR.1.1 x (.inl 0)) ∧
    ∀ x, Equiv.Perm.SameCycle SE2.repF.1.1 x (.inl 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem cycle_innerRep : ∀ s j, ∀ x, Equiv.Perm.SameCycle (innerRep s j).rep.1.1 x (.inl 0) := by
  decide +kernel

theorem cycle_innerCt : ∀ s j, ∀ c ∈ innerCt s j,
    ∀ x, Equiv.Perm.SameCycle c.rep.1.1 x (.inl 0) := by
  decide +kernel

theorem innerSE_congr_openLine (h : SameOpenLine P P' Φ Φ' D D') (s : Fin 2) :
    innerSE P' Φ' D' s = innerSE P Φ D s := by
  obtain ⟨hX, h1, h2, hR, hF⟩ := cycle_innerSE
  funext p α β
  simp only [innerSE, seVal]
  rw [contractionValue_zero_congr_openLine h _ hX (by decide),
    contractionValue_zero_congr_openLine h _ h1 (by decide),
    contractionValue_zero_congr_openLine h _ h2 (by decide),
    contractionValue_zero_congr_openLine h _ hR (by decide),
    contractionValue_zero_congr_openLine h _ hF (by decide)]

theorem innerVtx_congr_openLine (h : SameOpenLine P P' Φ Φ' D D') (s : Fin 2) (j : Fin 3) :
    innerVtx P' Φ' D' s j = innerVtx P Φ D s j := by
  funext p' p μ
  ext α β
  simp only [innerVtx, vtxVal, Matrix.of_apply]
  rw [contractionValue_zero_congr_openLine h _ (cycle_innerRep s j) (by revert s j; decide)]
  congr 2
  cases hc : innerCt s j with
  | none => rfl
  | some c =>
    exact contractionValue_zero_congr_openLine h _ (cycle_innerCt s j c hc)
      (by revert c; clear h; revert s j; decide) _ _ _ _ _ _

/-- **`IsInnerSplit` reads only the open line.** -/
theorem isInnerSplit_congr (h : SameOpenLine P P' Φ Φ' D D') {x : InnerSplit}
    (hx : IsInnerSplit P Φ D x) : IsInnerSplit P' Φ' D' x := by
  have hε : ∀ ε, SameOpenLine { P with ε := ε } { P' with ε := ε } Φ Φ' D D' := fun ε =>
    ⟨h.e, h.mγ, h.Λ, rfl, h.m, h.d₁, h.d₂, h.dm⟩
  have e1 := fun ε s => innerSE_congr_openLine (hε ε) s
  have e2 := fun ε s j => innerVtx_congr_openLine (hε ε) s j
  constructor
  · intro s
    simp only [e1]
    simp only [h.e, h.m]
    exact hx.se s
  · intro s j
    simp only [e2]
    simp only [h.e, h.m]
    exact hx.vtx s j

/-- **The split is a function of the open line**: two data with the same open line have the same
split, under the hypotheses of `existsUnique_isInnerSplit` for one of them. -/
theorem innerSplit_unique (h : SameOpenLine P P' Φ Φ' D D') {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmass : ∀ g, m₀ ≤ Φ'.mass g) (hmγ : 0 < P'.mγ) (hΛ : 0 < P'.Λ)
    (hPV₁ : ∑ g, Φ'.coeff g = 0) (hPV₂ : ∑ g, Φ'.coeff g * Φ'.mass g ^ 2 = 0) (he : P'.e ≠ 0)
    {x x' : InnerSplit} (hx : IsInnerSplit P Φ D x) (hx' : IsInnerSplit P' Φ' D' x') : x = x' :=
  (existsUnique_isInnerSplit P' Φ' D' m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂ he).unique
    (isInnerSplit_congr h hx) hx'

end QED.ChainProof.SetECtProj

end
