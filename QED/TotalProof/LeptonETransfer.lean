/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplitMain
public import QED.GradedProof.Embed
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.GradedProof.LevelZero
public import QED.Frozen.Graded.IsOnShellAtOneIff
public import QED.Frozen.Graded.IsChargeNormalizedAtOneIff

/-!
# Graphs without a closed loop read only the open-line flavour

Two sets of flavour data `(Φ, D)` and `(Φ', D')`, possibly with different numbers of heavy leptons,
give the same value to every contraction whose vertices all lie on the open line, when the
open-line masses and the open-line counterterm entries agree (`contractionValue_transfer`,
`selectedPart_transfer`). The photon counterterm is not read.

`noLoopRemainder_transfer`: if `D` and `D'` satisfy the on-shell and charge conditions of the
open-line flavour through order `e⁴` and `s`, `s'` are their vacuum-polarization shares, then the
open-line entries of the two remainders `noLoopRemainder D s` and `noLoopRemainder D' s'` agree at
the levels `0` and `1`.
-/

@[expose] public section

open Complex
open QED.Graded
open QED.WickModel (Params Contraction ClosedLoop Line FermionLine)
open QED.ChainProof.SetESplit
open QED.ThreeLoop (noLoopRemainder IsVPShareOnShell)

namespace QED.TotalProof.LeptonE

/-- The open-line entries of two sets of counterterm data agree at level `k`. -/
def EntriesEq {F F' : Type} (Φ : Lepton.Flavors F) (Φ' : Lepton.Flavors F') (D : Counterterms F)
    (D' : Counterterms F') (k : ℕ) : Prop :=
  D.d₁ Φ.openLine k = D'.d₁ Φ'.openLine k ∧ D.d₂ Φ.openLine k = D'.d₂ Φ'.openLine k ∧
    D.dm Φ.openLine k = D'.dm Φ'.openLine k

section Value

variable {nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 nA κ}

theorem sameCycle_of_onLine (hC : OnLine C) (v : Wick.FermionVertex κ) :
    C.1.1.SameCycle (.inl 0) (.inr v) := by
  obtain ⟨w, hw, h⟩ := hC v.1
  rwa [show w = v from Subtype.ext hw] at h

theorem isEmpty_closedLoop (hC : OnLine C) : IsEmpty (ClosedLoop C) := by
  refine ⟨fun ⟨q, hq⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rcases x with i | v
  · exact hq i rfl
  · exact hq 0 (Quotient.sound (sameCycle_of_onLine hC v))

theorem ne_photonCt (hC : OnLine C) (t : Fin N) : κ t ≠ .photonCt := by
  obtain ⟨v, rfl, -⟩ := hC t
  exact v.2

theorem preserves_iff {F : Type} (Φ : Lepton.Flavors F) (hC : OnLine C) (φ : Flavoring F κ) :
    Preserves Φ C φ ↔ φ = fun _ => Φ.openLine := by
  refine ⟨fun h => funext fun t =>
    (GradedProof.fermionFlavor_eq_of_sameCycle h (sameCycle_of_onLine hC t)).symm, ?_⟩
  rintro rfl a
  have key : ∀ b : Fin 1 ⊕ Wick.FermionVertex κ,
      fermionFlavor Φ (fun _ => Φ.openLine) b = Φ.openLine := by rintro (_ | _) <;> rfl
  rw [key, key]

variable {F F' : Type} [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']

/-- Without a closed loop only the constant flavouring contributes, with weight `1`. -/
theorem regulatedAmplitude_eq (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (hC : OnLine C) (g : Grading κ) (pIn : Fin 1 → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (k : Line C → Fin 4 → ℝ) (αOut βIn : Fin 1 → Fin 4) (μ : Fin nA → Fin 4) :
    regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      contractionAmplitude P Φ D C (fun _ => Φ.openLine) g pIn kIn k αOut βIn μ := by
  classical
  have := isEmpty_closedLoop hC
  unfold regulatedAmplitude
  rw [Finset.sum_eq_single (fun _ => Φ.openLine)]
  · simp [loopWeight]
  · intro φ hφ hne
    exact absurd ((preserves_iff Φ hC φ).1 (Finset.mem_filter.1 hφ).2) hne
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, (preserves_iff Φ hC _).2 rfl⟩) h

variable {Φ : Lepton.Flavors F} {Φ' : Lepton.Flavors F'} {D : Counterterms F}
  {D' : Counterterms F'}

/-- **Transfer of one value.** Only the levels that occur in the grading are compared. -/
theorem contractionValue_transfer (P : Params)
    (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine) (hC : OnLine C) (g : Grading κ)
    (hD : ∀ t, EntriesEq Φ Φ' D D' (g t)) (pOut pIn : Fin 1 → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin 1 → Fin 4) (μ : Fin nA → Fin 4) :
    contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      contractionValue P Φ' D' C g pOut pIn kIn αOut βIn μ := by
  have hr : ∀ k, regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      regulatedAmplitude P Φ' D' C g pIn kIn k αOut βIn μ := by
    intro k
    rw [regulatedAmplitude_eq P Φ D hC, regulatedAmplitude_eq P Φ' D' hC]
    unfold contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    refine congrArg _ (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun t _ => ?_)
      (Finset.prod_congr rfl fun f _ => by simp only [hm])) rfl)
    have hp := ne_photonCt hC t
    simp only [hp, ↓reduceDIte]
    refine GradedProof.vertexFactor_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun h => ?_) (fun h => ?_) (fun h => absurd h hp)
    · have hn : κ t ≠ .gauge := by simp [h]
      simp only [hn, ↓reduceDIte, (hD ⟨t, hn⟩).1]
    · have hn : κ t ≠ .gauge := by simp [h]
      simp only [hn, ↓reduceDIte, (hD ⟨t, hn⟩).2.1, (hD ⟨t, hn⟩).2.2, hm, and_self]
  unfold contractionValue
  simp only [hr]

open scoped Classical in
/-- **Transfer of a selected sum** whose graphs have no closed loop. -/
theorem selectedPart_transfer (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (hD : ∀ k, EntriesEq Φ Φ' D D' k)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 nA κ → Grading κ → Prop)
    (hSel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 nA κ) (g : Grading κ),
      Sel C g → OnLine C) (K : ℕ) (pOut pIn : Fin 1 → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin 1 → Fin 4) (μ : Fin nA → Fin 4) :
    selectedPart P Φ D 1 nA Sel K pOut pIn kIn αOut βIn μ =
      selectedPart P Φ' D' 1 nA Sel K pOut pIn kIn αOut βIn μ := by
  unfold selectedPart
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun C hC => congrArg _ ?_)
  exact contractionValue_transfer P hm (hSel C g (Finset.mem_filter.1 hC).2) g (fun _ => hD _)
    _ _ _ _ _ _

/-- **Transfer of the vertex without a closed loop.** -/
theorem familyVertex_transfer (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (hD : ∀ k, EntriesEq Φ Φ' D D' k) (K : ℕ) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex P Φ D selVNoLoop K p' p μ = familyVertex P Φ' D' selVNoLoop K p' p μ := by
  ext i j
  simp only [familyVertex, Matrix.of_apply]
  rw [selectedPart_transfer P hm hD selVNoLoop fun _ _ h => h.2]

/-- **Transfer of the limits of the vertex without a closed loop.** -/
theorem isFamilyVertexLimit_transfer (P : Params)
    (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine) (hD : ∀ k, EntriesEq Φ Φ' D D' k) (K : ℕ)
    (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    IsFamilyVertexLimit P Φ D
        (fun C _ => QED.WickModel.IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) K p' p V ↔
      IsFamilyVertexLimit P Φ' D'
        (fun C _ => QED.WickModel.IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) K p' p V := by
  have h := fun ε μ => familyVertex_transfer { P with ε := ε } hm hD K p' p μ
  simp only [IsFamilyVertexLimit, h]

/-! ### The split by inner topology -/

theorem innerSE_transfer (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (hD : EntriesEq Φ Φ' D D' 0) (s : Fin 2) : innerSE P Φ D s = innerSE P Φ' D' s := by
  have h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ), OnLine C →
      seVal P Φ D C = seVal P Φ' D' C := fun C hC => by
    funext p α β
    exact contractionValue_transfer P hm hC 0 (fun _ => hD) _ _ _ _ _ _
  funext p α β
  simp only [innerSE, h _ onLine_repX, h _ onLine_repC1, h _ onLine_repC2, h _ onLine_repR,
    h _ onLine_repF]

theorem onLine_innerRep (s : Fin 2) (j : Fin 3) : OnLine (innerRep s j).rep := by
  refine (onLine_class5 _).2 ?_
  revert s j
  decide

theorem innerVtx_transfer (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (hD : EntriesEq Φ Φ' D D' 0) (s : Fin 2) (j : Fin 3) :
    innerVtx P Φ D s j = innerVtx P Φ' D' s j := by
  have h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ), OnLine C →
      vtxVal P Φ D C = vtxVal P Φ' D' C := fun C hC => by
    funext p' p μ α β
    exact contractionValue_transfer P hm hC 0 (fun _ => hD) _ _ _ _ _ _
  have hc : (innerCt s j).elim (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℂ)
      (fun c => vtxVal P Φ D c.rep) = (innerCt s j).elim 0 fun c => vtxVal P Φ' D' c.rep := by
    fin_cases s <;> fin_cases j
    · exact h _ onLine_repD1At3
    · rfl
    · exact h _ onLine_repD1At1
    · exact h _ onLine_repD2Out
    · exact h _ onLine_repD1At2
    · exact h _ onLine_repD2In
  funext p' p μ
  ext α β
  simp only [innerVtx, Matrix.of_apply, h _ (onLine_innerRep s j)]
  congr 2
  have := congrFun (congrFun (congrFun (congrFun (congrFun hc p') p) μ) α) β
  revert this
  cases innerCt s j <;> exact id

/-- The split by inner topology reads only the open-line mass and level-`0` entries. -/
theorem isInnerSplit_transfer (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (hD : EntriesEq Φ Φ' D D' 0) {x : InnerSplit} (hx : IsInnerSplit P Φ D x) :
    IsInnerSplit P Φ' D' x where
  se s := by
    have := hx.se s
    simpa only [innerSE_transfer _ hm hD, hm] using this
  vtx s j := by
    have := hx.vtx s j
    simpa only [innerVtx_transfer _ hm hD, hm] using this

end Value

/-! ### The remainders agree -/

section Remainder

variable {F F' : Type} [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']
  {Φ : Lepton.Flavors F} {Φ' : Lepton.Flavors F'} {D : Counterterms F} {D' : Counterterms F'}

/-- **Level `0`**: the order-`e²` conditions of the open line fix its entries, whatever the other
flavours are. -/
theorem entriesEq_zero (P : Params) (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine)
    (he : P.e ≠ 0) (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (h : IsOnShellAt P Φ D Φ.openLine 1 ∧ IsChargeNormalizedAt P Φ D Φ.openLine 1)
    (h' : IsOnShellAt P Φ' D' Φ'.openLine 1 ∧ IsChargeNormalizedAt P Φ' D' Φ'.openLine 1) :
    EntriesEq Φ Φ' D D' 0 := by
  have key : ∀ {G : Type} [Fintype G] [DecidableEq G] (Ψ : Lepton.Flavors G)
      (E : Counterterms G) (hΨ : Ψ.mass Ψ.openLine = Φ.mass Φ.openLine),
      IsOnShellAt P Ψ E Ψ.openLine 1 ∧ IsChargeNormalizedAt P Ψ E Ψ.openLine 1 →
      GradedProof.LevelZeroCond P (Φ.mass Φ.openLine) hM hmγ hΛ
        (E.d₁ Ψ.openLine 0, E.d₂ Ψ.openLine 0, E.dm Ψ.openLine 0) := by
    intro G _ _ Ψ E hΨ hE
    have h1 := (isOnShellAt_one_iff P Ψ E Ψ.openLine (hΨ ▸ hM) hmγ hΛ).1 hE.1
    have h2 := (isChargeNormalizedAt_one_iff P Ψ E Ψ.openLine (hΨ ▸ hM) hmγ hΛ).1 hE.2
    simp only [hΨ] at h1 h2
    exact ⟨h1, h2⟩
  have := (GradedProof.existsUnique_levelZeroCond P he _ hM hmγ hΛ).unique (key Φ D rfl h)
    (key Φ' D' hm.symm h')
  simpa only [EntriesEq, Prod.mk.injEq] using this

/-- **The remainders without a closed loop agree** at the levels `0` and `1` of the open line. -/
theorem noLoopRemainder_transfer (P : Params) (m₀ : ℝ)
    (hm : Φ.mass Φ.openLine = Φ'.mass Φ'.openLine) (he : P.e ≠ 0) (hm₀ : 0 < m₀)
    (hmass : ∀ f, m₀ ≤ Φ.mass f) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hPV₁ : ∑ f, Φ.coeff f = 0) (hPV₂ : ∑ f, Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hPV₁' : ∑ f, Φ'.coeff f = 0) (hPV₂' : ∑ f, Φ'.coeff f * Φ'.mass f ^ 2 = 0)
    (h : ∀ j, 1 ≤ j → j ≤ 2 →
      IsOnShellAt P Φ D Φ.openLine j ∧ IsChargeNormalizedAt P Φ D Φ.openLine j)
    (h' : ∀ j, 1 ≤ j → j ≤ 2 →
      IsOnShellAt P Φ' D' Φ'.openLine j ∧ IsChargeNormalizedAt P Φ' D' Φ'.openLine j)
    {s s' : ℝ × ℝ × ℝ} (hs : IsVPShareOnShell P Φ D s) (hs' : IsVPShareOnShell P Φ' D' s') :
    ∀ k < 2, EntriesEq Φ Φ' (noLoopRemainder D s) (noLoopRemainder D' s') k := by
  have hM : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  have h0 := entriesEq_zero P hm he hM hmγ hΛ (h 1 le_rfl (by norm_num))
    (h' 1 le_rfl (by norm_num))
  obtain ⟨x, hx, -⟩ := existsUnique_isInnerSplit P Φ D m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂ he
  have h2 := h 2 (by norm_num) le_rfl
  have h2' := h' 2 (by norm_num) le_rfl
  have e := total_eq_noLoopRemainder P Φ D he hM hPV₁ hPV₂ h2.1 h2.2 hs hx
  have e' := total_eq_noLoopRemainder P Φ' D' he (hm ▸ hM) hPV₁' hPV₂' h2'.1 h2'.2 hs'
    (isInnerSplit_transfer P hm h0 hx)
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simpa [EntriesEq, noLoopRemainder, Counterterms.withLevel] using h0
  · simpa only [EntriesEq, Prod.mk.injEq] using e.symm.trans e'

end Remainder

end QED.TotalProof.LeptonE

end
