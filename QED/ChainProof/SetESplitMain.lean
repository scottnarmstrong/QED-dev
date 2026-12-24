/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplitPartsV
public import QED.ChainProof.SetESplitLimit
public import QED.ChainProof.SetAPauliCond
public import QED.GradedProof.RPi4Reduce
public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.Frozen.ThreeLoop.NoLoopRemainder

/-!
# Set (e): the remainder without a closed loop is on shell, and splits by inner topology

The level-`1` input (B0) of (HE₆) (packet P8). Let `D` satisfy the order-`e⁴` conditions and let `s`
be its vacuum-polarization share (`IsVPShareOnShell`).

* `noLoop_onShell`: `noLoopRemainder D s` satisfies the on-shell condition (Gs₂) and the charge
  condition (Gs₃) of the 1PI graphs without a closed fermion loop. At fixed `ε > 0` the full part
  of `D` is the vacuum-polarization part at the share plus the part without a closed loop at the
  remainder (the Furry pair cancels), so the conditions subtract.
* `total_eq_noLoopRemainder`: for every split `x` with `IsInnerSplit P Φ D x`, the sum of the shares
  over the inner classes is the open-line entry of `noLoopRemainder D s` at level `1`.
* **`exists_split`**: both together, with the existence and uniqueness of `x`.
* **`splitExists_reg`**: the same for the regulator family of (HE₆).
-/

@[expose] public section

open Complex Filter Topology Matrix

namespace QED.ChainProof.SetESplit

open QED.Graded QED.GradedProof
open QED.WickModel (Params Contraction IsOnePI)
open QED.ChainProof.SetCLink (selSE selV)
open QED.ThreeLoop (noLoopRemainder IsVPShareOnShell)

section Data

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The inner self-energy classes read level `0` only. -/
theorem innerSE_congr {D D' : Counterterms F} (h₁ : ∀ f, D.d₁ f 0 = D'.d₁ f 0)
    (h₂ : ∀ f, D.d₂ f 0 = D'.d₂ f 0) (hm : ∀ f, D.dm f 0 = D'.dm f 0) (h₃ : D.d₃ 0 = D'.d₃ 0)
    (s : Fin 2) : innerSE P Φ D s = innerSE P Φ D' s := by
  funext p α β
  simp only [innerSE, seVal_congr P Φ h₁ h₂ hm h₃]

/-- The inner vertex classes read level `0` only. -/
theorem innerVtx_congr {D D' : Counterterms F} (h₁ : ∀ f, D.d₁ f 0 = D'.d₁ f 0)
    (h₂ : ∀ f, D.d₂ f 0 = D'.d₂ f 0) (hm : ∀ f, D.dm f 0 = D'.dm f 0) (h₃ : D.d₃ 0 = D'.d₃ 0)
    (s : Fin 2) (j : Fin 3) : innerVtx P Φ D s j = innerVtx P Φ D' s j := by
  funext p' p μ
  simp only [innerVtx, vtxVal_congr P Φ h₁ h₂ hm h₃]

/-- **The self-energy splits**: the full 1PI part at `D` is the vacuum-polarization part at the
share `s` plus the part without a closed loop at the remainder. -/
theorem selfEnergyPart_split (s : ℝ × ℝ × ℝ) (p : Fin 4 → ℝ) (α β : Fin 4) :
    selfEnergyPart P Φ D Φ.openLine 2 p α β =
      selfEnergySelPart P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) selSE Φ.openLine 2 p α β +
        selfEnergySelPart P Φ (noLoopRemainder D s) selSENoLoop Φ.openLine 2 p α β := by
  have e1 : vpSE P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) p α β = vpSE P Φ D p α β := by
    simp only [vpSE]
    rw [seVal_congr P Φ (D := D.withLevel 1 (fun _ => s) (D.d₃ 1)) (D' := D)
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel])
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel]),
      seVal_congr P Φ (D := D.withLevel 1 (fun _ => s) (D.d₃ 1)) (D' := D)
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel])
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel]),
      seVal_congr P Φ (D := D.withLevel 1 (fun _ => s) (D.d₃ 1)) (D' := D)
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel])
        (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel])]
  have e2 : ∀ i, innerSE P Φ (noLoopRemainder D s) i = innerSE P Φ D i :=
    innerSE_congr P Φ (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
  rw [selfEnergyPart_classes, selfEnergySelPart_vp, selfEnergySelPart_noLoop, e1]
  simp only [e2]
  simp only [GEx2.seTree, noLoopRemainder, Counterterms.withLevel, ite_true, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The vertex splits** (`ε > 0`, Pauli–Villars conditions, for the Furry pair). -/
theorem vertexPart_split (hε : 0 < P.ε) (h₁ : ∑ g, Φ.coeff g = 0)
    (h₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0) (s : ℝ × ℝ × ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    vertexPart P Φ D Φ.openLine 2 p' p μ =
      familyVertex P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) selV 5 p' p μ +
        familyVertex P Φ (noLoopRemainder D s) selVNoLoop 5 p' p μ := by
  have e0 : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      vtxVal P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) C = vtxVal P Φ D C := fun C =>
    vtxVal_congr P Φ (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel])
      (by simp [Counterterms.withLevel]) (by simp [Counterterms.withLevel]) C
  have e1 : vpVtx P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) p' p μ = vpVtx P Φ D p' p μ := by
    simp only [vpVtx, e0]
  have e2 : ∀ i j, innerVtx P Φ (noLoopRemainder D s) i j = innerVtx P Φ D i j :=
    innerVtx_congr P Φ (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
      (by simp [noLoopRemainder, Counterterms.withLevel])
  have e3 : vtxTree P Φ D μ = vtxTree P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) μ +
      vtxTree P Φ (noLoopRemainder D s) μ := by
    simp only [vtxTree, noLoopRemainder, Counterterms.withLevel, ite_true, ← add_smul]
    congr 1
    push_cast
    ring
  rw [vertexPart_classes P Φ D hε h₁ h₂, familyVertex_vp, familyVertex_noLoop, e1, e3]
  simp only [e2]
  abel

end Data

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F) {s : ℝ × ℝ × ℝ}

/-- **The remainder without a closed loop is on shell** (the first half of (B0)). -/
theorem noLoop_onShell (hM : 0 < Φ.mass Φ.openLine) (hPV₁ : ∑ g, Φ.coeff g = 0)
    (hPV₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0) (hD : IsOnShellAt P Φ D Φ.openLine 2)
    (hD' : IsChargeNormalizedAt P Φ D Φ.openLine 2) (hs : IsVPShareOnShell P Φ D s) :
    IsOnShellSelAt P Φ (noLoopRemainder D s) selSENoLoop Φ.openLine 2 ∧
      IsChargeNormalizedSelAt P Φ (noLoopRemainder D s) selVNoLoop Φ.openLine 2 := by
  constructor
  · have h1 : IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
      selfEnergyPart { P with ε := ε } Φ D Φ.openLine 2 p α β := hD
    have h2 : IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
      selfEnergySelPart { P with ε := ε } Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) selSE
        Φ.openLine 2 p α β := hs.1
    have h3 : IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
        selfEnergySelPart { P with ε := ε } Φ (noLoopRemainder D s) selSENoLoop Φ.openLine 2
          p α β := (h1.sub hM h2).congr fun p α β => Eventually.of_forall fun ε => by
      rw [selfEnergyPart_split { P with ε := ε } Φ D s p α β, add_sub_cancel_left]
    exact h3
  · have h1 : IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
      vertexPart { P with ε := ε } Φ D Φ.openLine 2 p p μ := hD'
    have h2 : IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
      familyVertex { P with ε := ε } Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1)) selV 5 p p μ := hs.2
    have h3 : IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
        familyVertex { P with ε := ε } Φ (noLoopRemainder D s) selVNoLoop 5 p p μ :=
      (h1.sub h2).congr fun p μ => by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [vertexPart_split { P with ε := ε } Φ D hε hPV₁ hPV₂ s p p μ, add_sub_cancel_left]
    exact h3

/-- **The split adds up to the remainder** (the second half of (B0)): the shares of the inner
classes sum to the open-line level-`1` entry of `noLoopRemainder D s`. -/
theorem total_eq_noLoopRemainder (he : P.e ≠ 0) (hM : 0 < Φ.mass Φ.openLine)
    (hPV₁ : ∑ g, Φ.coeff g = 0) (hPV₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0)
    (hD : IsOnShellAt P Φ D Φ.openLine 2) (hD' : IsChargeNormalizedAt P Φ D Φ.openLine 2)
    (hs : IsVPShareOnShell P Φ D s) {x : InnerSplit} (hx : IsInnerSplit P Φ D x) :
    x.total = ((noLoopRemainder D s).d₁ Φ.openLine 1, (noLoopRemainder D s).d₂ Φ.openLine 1,
      (noLoopRemainder D s).dm Φ.openLine 1) := by
  obtain ⟨k1, k2⟩ := noLoop_onShell P Φ D hM hPV₁ hPV₂ hD hD' hs
  set E := noLoopRemainder D s with hE
  have h4 : P.e ^ 4 ≠ 0 := pow_ne_zero _ he
  have h5 : P.e ^ 5 ≠ 0 := pow_ne_zero _ he
  have e2 : ∀ (Q : Params) i, innerSE Q Φ E i = innerSE Q Φ D i := fun Q =>
    innerSE_congr Q Φ (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
  have e3 : ∀ (Q : Params) i j, innerVtx Q Φ E i j = innerVtx Q Φ D i j := fun Q =>
    innerVtx_congr Q Φ (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
      (by simp [hE, noLoopRemainder, Counterterms.withLevel])
  have a1 : IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
      ∑ i, innerSE { P with ε := ε } Φ D i p α β -
        treeMat (Φ.mass Φ.openLine) (P.e ^ 4 * E.d₂ Φ.openLine 1) (P.e ^ 4 * E.dm Φ.openLine 1)
          p α β := by
    refine IsShellZero.congr (G := fun ε p α β =>
      selfEnergySelPart { P with ε := ε } Φ E selSENoLoop Φ.openLine 2 p α β) k1
      fun p α β => Eventually.of_forall fun ε => ?_
    rw [selfEnergySelPart_noLoop]
    simp only [e2, GEx2.seTree, treeMat]
  have a2 : IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
      ∑ i, innerSE { P with ε := ε } Φ D i p α β -
        treeMat (Φ.mass Φ.openLine) (P.e ^ 4 * ∑ i, x.d₂ i) (P.e ^ 4 * ∑ i, x.dm i) p α β :=
    ((hx.se 0).add hM (hx.se 1)).congr fun p α β => Eventually.of_forall fun ε => by
      simp only [treeMat, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
  have b1 : IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
      ∑ i, ∑ j, innerVtx { P with ε := ε } Φ D i j p p μ +
        ((P.e ^ 5 * E.d₁ Φ.openLine 1 : ℝ) : ℂ) • Dirac.gamma μ := by
    refine IsChargeZero.congr (V := fun ε p μ =>
      familyVertex { P with ε := ε } Φ E selVNoLoop 5 p p μ) k2
      fun p μ => Eventually.of_forall fun ε => ?_
    rw [familyVertex_noLoop]
    simp only [e3, vtxTree]
  have b2 : IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
      ∑ i, ∑ j, innerVtx { P with ε := ε } Φ D i j p p μ +
        ((P.e ^ 5 * ∑ i, ∑ j, x.d₁ i j : ℝ) : ℂ) • Dirac.gamma μ :=
    ((((hx.vtx 0 0).add (hx.vtx 0 1)).add (hx.vtx 0 2)).add
      (((hx.vtx 1 0).add (hx.vtx 1 1)).add (hx.vtx 1 2))).congr
      fun p μ => Eventually.of_forall fun ε => by
        simp only [Fin.sum_univ_two, Fin.sum_univ_three]
        push_cast
        module
  obtain ⟨u1, u2⟩ := a2.tree_unique hM a1
  have u3 := b2.tree_unique hM b1
  exact Prod.ext (mul_left_cancel₀ h5 u3)
    (Prod.ext (mul_left_cancel₀ h4 u1) (mul_left_cancel₀ h4 u2))

/-- **(B0)**: for `D` renormalized through order `e⁴` with vacuum-polarization share `s`, the
remainder `noLoopRemainder D s` is on shell for the graphs without a closed loop, and there is
exactly one split by inner topology; its shares add up to the remainder. -/
theorem exists_split (rep : F → F) (m₀ : ℝ) (he : P.e ≠ 0) (hm₀ : 0 < m₀)
    (hmass : ∀ g, m₀ ≤ Φ.mass g) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hPV₁ : ∑ g, Φ.coeff g = 0)
    (hPV₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0) (hrep : rep Φ.openLine = Φ.openLine)
    (hD : IsRenormalizedThrough P Φ D rep 2) (hs : IsVPShareOnShell P Φ D s) :
    IsOnShellSelAt P Φ (noLoopRemainder D s) selSENoLoop Φ.openLine 2 ∧
      IsChargeNormalizedSelAt P Φ (noLoopRemainder D s) selVNoLoop Φ.openLine 2 ∧
      ∃! x : InnerSplit, IsInnerSplit P Φ D x ∧
        x.total = ((noLoopRemainder D s).d₁ Φ.openLine 1, (noLoopRemainder D s).d₂ Φ.openLine 1,
          (noLoopRemainder D s).dm Φ.openLine 1) := by
  have hM : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  obtain ⟨k1, k2⟩ := (hD.2 2 (by norm_num) le_rfl).1 _ hrep
  obtain ⟨h1, h2⟩ := noLoop_onShell P Φ D hM hPV₁ hPV₂ k1 k2 hs
  obtain ⟨x, hx, hu⟩ := existsUnique_isInnerSplit P Φ D m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂ he
  exact ⟨h1, h2, x, ⟨hx, total_eq_noLoopRemainder P Φ D he hM hPV₁ hPV₂ k1 k2 hs hx⟩,
    fun y hy => hu y hy.1⟩

end Main

/-! ### The regulator family of (HE₆) -/

open QED.ChainProof.SetAPauli (regParams regFlavors)

/-- **(B0) at the regulator data of (HE₆)**: `D` renormalized through order `e⁴` with
vacuum-polarization share `s`. -/
theorem splitExists_reg {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {M₁ M₂ c₁ c₂ mγ Λ : ℝ}
    (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂) (hPV₁ : 1 + c₁ + c₂ = 0)
    (hPV₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) (hmγ : 0 < mγ) (hΛ : 0 < Λ)
    {D : Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)} {s : ℝ × ℝ × ℝ}
    (hD : IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2)
    (hs : IsVPShareOnShell (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
      s) :
    let P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
    let Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ
    IsOnShellSelAt P Φ (noLoopRemainder D s) selSENoLoop Φ.openLine 2 ∧
      IsChargeNormalizedSelAt P Φ (noLoopRemainder D s) selVNoLoop Φ.openLine 2 ∧
      ∃! x : InnerSplit, IsInnerSplit P Φ D x ∧
        x.total = ((noLoopRemainder D s).d₁ Φ.openLine 1, (noLoopRemainder D s).d₂ Φ.openLine 1,
          (noLoopRemainder D s).dm Φ.openLine 1) := by
  have hb₁ := QED.GradedProof.RPi4.leptonFlavors_blockPV₁ (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₁ (fun ℓ => ℓ.elim0)
  have hb₂ := QED.GradedProof.RPi4.leptonFlavors_blockPV₂ (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₂ (fun ℓ => ℓ.elim0)
  exact exists_split (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
    Graded.leptonRep P₀.m he hm
    (RPi4.le_leptonFlavors_mass (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) _ hM₁ hM₂
      (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)) hmγ hΛ
    (GEx2.sum_eq_zero_of_blocks Graded.leptonRep QED.GradedProof.RPi4.leptonRep_idem _ hb₁)
    (GEx2.sum_eq_zero_of_blocks Graded.leptonRep QED.GradedProof.RPi4.leptonRep_idem _ hb₂)
    rfl hD hs

end QED.ChainProof.SetESplit

end
