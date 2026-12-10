/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.SplitPartition
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
import QED.TwoLoop.ClassLimitVP

/-!
# Dependence on level-one counterterms

Congruence follows by comparing the vertex factors that a grading reads. For a contraction
with a single fermionic counterterm, the product of vertex factors is linear in that vertex's
counterterm data. The value inherits additivity when both summand integrands are integrable.
-/

public section

open QED.WickModel (Params Contraction Line psiMomentum₂ photonMomentum₂)

namespace QED.TotalProof

open QED.Graded

/-- `D` and `D'` differ at most in the level-`1` fermion entries. -/
@[expose] def AgreeOffLevelOne {F : Type} (D D' : Graded.Counterterms F) : Prop :=
  D.d₃ = D'.d₃ ∧ ∀ f k, k ≠ 1 → D.d₁ f k = D'.d₁ f k ∧ D.d₂ f k = D'.d₂ f k ∧
    D.dm f k = D'.dm f k

private noncomputable def splitVertex {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) {N : ℕ} {κ : Fin N → Wick.VertexKind} (φ : Flavoring F κ)
    (g : Grading κ) (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) : ℂ :=
  let lv : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩
  let fl : F := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
  let c : ℝ := P.e ^ (2 * (lv + 1))
  Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv)
    (c * D.d₃ lv) (Φ.mass fl) α β lor kψ kA t

private theorem splitVertex_congr {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    {D D' : Counterterms F} (hD : AgreeOffLevelOne D D')
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (φ : Flavoring F κ) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) (hg : ∀ ht : κ t ≠ .gauge, κ t ≠ .photonCt → g ⟨t, ht⟩ ≠ 1) :
    splitVertex P Φ D φ g α β lor kψ kA t = splitVertex P Φ D' φ g α β lor kψ kA t := by
  unfold splitVertex Wick.vertexFactor
  dsimp only
  split <;> rename_i h
  · rfl
  · have hlevel := hD.2 (φ ⟨t, by simp [h]⟩) _ (hg (by simp [h]) (by simp [h]))
    simp [h, hlevel.1]
  · have hlevel := hD.2 (φ ⟨t, by simp [h]⟩) _ (hg (by simp [h]) (by simp [h]))
    simp [h, hlevel.2.1, hlevel.2.2]
  · rw [hD.1]

/-- A contraction value uses only the counterterm data read by its vertices. -/
theorem contractionValue_congr_levelOne (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) {D D' : Graded.Counterterms F} (hD : AgreeOffLevelOne D D')
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (hg : ∀ t : Graded.CtVertex κ, κ t.1 ≠ .photonCt → g t ≠ 1)
    (pOut pIn : Fin 1 → Fin 4 → ℝ) (kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      Graded.contractionValue P Φ D' C g pOut pIn kIn αOut βIn μ := by
  have hr : ∀ k, regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      regulatedAmplitude P Φ D' C g pIn kIn k αOut βIn μ := by
    intro k
    unfold regulatedAmplitude
    refine Finset.sum_congr rfl fun φ _ => congrArg (_ * ·) ?_
    unfold contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    exact splitVertex_congr P Φ hD φ g α β lor _ _ t (fun ht => hg ⟨t, ht⟩)
  unfold contractionValue
  simp only [hr]

/-- The same congruence holds termwise in a selected family. -/
theorem familyVertex_congr_levelOne (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F)
    {D D' : Graded.Counterterms F} (hD : AgreeOffLevelOne D D')
    (Sel : Selection) (K : ℕ)
    (hg : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = K → Sel C g →
      ∀ t : Graded.CtVertex κ, κ t.1 ≠ .photonCt → g t ≠ 1)
    (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D Sel K p' p μ = Graded.familyVertex P Φ D' Sel K p' p μ := by
  classical
  ext i j
  simp only [Graded.familyVertex, Matrix.of_apply]
  apply congrArg ((1 / Complex.I) * ·)
  unfold Graded.selectedPart
  refine Finset.sum_congr rfl fun N _ => congrArg ((N.factorial : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g horder => ?_
  refine Finset.sum_congr rfl fun C hSel => congrArg (((WickModel.fermionSign C : ℤ) : ℂ) * ·) ?_
  exact contractionValue_congr_levelOne P Φ hD C g
    (hg C g (Finset.mem_filter.mp horder).2 (Finset.mem_filter.mp hSel).2) _ _ _ _ _ _

private theorem splitVertex_add {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    {D D₁ D₂ : Counterterms F}
    (hadd : ∀ f, D.d₁ f 1 = D₁.d₁ f 1 + D₂.d₁ f 1 ∧ D.d₂ f 1 = D₁.d₂ f 1 + D₂.d₂ f 1 ∧
      D.dm f 1 = D₁.dm f 1 + D₂.dm f 1)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (φ : Flavoring F κ) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : CtVertex κ) (ht : g t = 1) (hk : κ t.1 ≠ .photonCt) :
    splitVertex P Φ D φ g α β lor kψ kA t.1 =
      splitVertex P Φ D₁ φ g α β lor kψ kA t.1 +
        splitVertex P Φ D₂ φ g α β lor kψ kA t.1 := by
  have hn := t.2
  have hs := hadd (φ ⟨t.1, hk⟩)
  simp only [splitVertex, hn, hk, ↓reduceDIte, ht, hs.1, hs.2.1, hs.2.2]
  unfold Wick.vertexFactor
  split <;> rename_i h
  · exact (hn h).elim
  · push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact (hk h).elim

/-- The value is additive for a single level-one fermionic counterterm and integrable summands. -/
theorem contractionValue_add_levelOne (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) {D D₁ D₂ : Graded.Counterterms F}
    (h₁ : AgreeOffLevelOne D D₁) (h₂ : AgreeOffLevelOne D D₂)
    (hadd : ∀ f, D.d₁ f 1 = D₁.d₁ f 1 + D₂.d₁ f 1 ∧ D.d₂ f 1 = D₁.d₂ f 1 + D₂.d₂ f 1 ∧
      D.dm f 1 = D₁.dm f 1 + D₂.dm f 1)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (t₀ : Graded.CtVertex κ) (ht₀ : g t₀ = 1) (huniq : ∀ t : Graded.CtVertex κ, t = t₀)
    (hk : κ t₀.1 ≠ .photonCt)
    (pOut pIn : Fin 1 → Fin 4 → ℝ) (kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4)
    (hI₁ : QED.TwoLoop.jointEnergyFirstIntegrable (WickModel.loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * WickModel.loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P Φ D₁ C g pIn kIn (WickModel.lineMomentum₂ C pOut pIn kIn ℓ)
          αOut βIn μ)
    (hI₂ : QED.TwoLoop.jointEnergyFirstIntegrable (WickModel.loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * WickModel.loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P Φ D₂ C g pIn kIn (WickModel.lineMomentum₂ C pOut pIn kIn ℓ)
          αOut βIn μ) :
    Graded.contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      Graded.contractionValue P Φ D₁ C g pOut pIn kIn αOut βIn μ +
        Graded.contractionValue P Φ D₂ C g pOut pIn kIn αOut βIn μ := by
  have hr : ∀ k, regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      regulatedAmplitude P Φ D₁ C g pIn kIn k αOut βIn μ +
        regulatedAmplitude P Φ D₂ C g pIn kIn k αOut βIn μ := by
    intro k
    unfold regulatedAmplitude
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← mul_add]
    apply congrArg (_ * ·)
    unfold contractionAmplitude
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    let v := fun D' => splitVertex P Φ D' φ g α β lor
      (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k)
    have hprod : ∏ t, v D t = (∏ t, v D₁ t) + ∏ t, v D₂ t := by
      have hmem : t₀.1 ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.prod_erase_mul _ (v D) hmem, ← Finset.prod_erase_mul _ (v D₁) hmem,
        ← Finset.prod_erase_mul _ (v D₂) hmem]
      have hrest {D' : Counterterms F} (h : AgreeOffLevelOne D D') :
          ∏ t ∈ Finset.univ.erase t₀.1, v D t = ∏ t ∈ Finset.univ.erase t₀.1, v D' t := by
        refine Finset.prod_congr rfl fun t ht => splitVertex_congr P Φ h φ g α β lor _ _ t ?_
        intro htg _
        exact ((Finset.mem_erase.mp ht).1 (congrArg Subtype.val (huniq ⟨t, htg⟩))).elim
      rw [← hrest h₁, ← hrest h₂, ← mul_add]
      exact congrArg (_ * ·) (splitVertex_add P Φ hadd φ g α β lor _ _ t₀ ht₀ hk)
    simp only [← mul_add, ← add_mul]
    exact congrArg (fun x => _ * (x * _ * _)) hprod
  unfold contractionValue
  simp only [hr, mul_add]
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add hI₁ hI₂

/-- Additivity holds termwise when each selected contraction has integrable summands. -/
theorem familyVertex_add_levelOne (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F)
    {D D₁ D₂ : Graded.Counterterms F}
    (h₁ : AgreeOffLevelOne D D₁) (h₂ : AgreeOffLevelOne D D₂)
    (hadd : ∀ f, D.d₁ f 1 = D₁.d₁ f 1 + D₂.d₁ f 1 ∧ D.d₂ f 1 = D₁.d₂ f 1 + D₂.d₂ f 1 ∧
      D.dm f 1 = D₁.dm f 1 + D₂.dm f 1)
    (Sel : Selection) (K : ℕ) (p' p : Fin 4 → ℝ) (μ : Fin 4)
    (hvert : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ), Graded.gradedOrder κ g = K → Sel C g →
        ∃ t₀ : Graded.CtVertex κ,
          g t₀ = 1 ∧ (∀ t : Graded.CtVertex κ, t = t₀) ∧ κ t₀.1 ≠ .photonCt)
    (hI : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ), Graded.gradedOrder κ g = K → Sel C g → ∀ i j : Fin 4,
        (∀ D' ∈ ({D₁, D₂} : Set (Graded.Counterterms F)),
          QED.TwoLoop.jointEnergyFirstIntegrable (WickModel.loopCount C) fun ℓ =>
            (((2 * Real.pi) ^ (4 * WickModel.loopCount C) : ℝ) : ℂ)⁻¹ *
              Graded.regulatedAmplitude P Φ D' C g (fun _ => p) (fun _ => p' - p)
                (WickModel.lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p' - p) ℓ)
                (fun _ => i) (fun _ => j) (fun _ => μ))) :
    Graded.familyVertex P Φ D Sel K p' p μ =
      Graded.familyVertex P Φ D₁ Sel K p' p μ + Graded.familyVertex P Φ D₂ Sel K p' p μ := by
  classical
  ext i j
  simp only [Graded.familyVertex, Matrix.add_apply, Matrix.of_apply, ← mul_add]
  congr 1
  unfold Graded.selectedPart
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun N _ => congrArg ((N.factorial : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g horder => ?_
  refine Finset.sum_congr rfl fun C hSel => ?_
  have hK := (Finset.mem_filter.mp horder).2
  have hC := (Finset.mem_filter.mp hSel).2
  obtain ⟨t₀, ht₀, huniq, hk⟩ := hvert C g hK hC
  exact congrArg (((WickModel.fermionSign C : ℤ) : ℂ) * ·)
    (contractionValue_add_levelOne P Φ h₁ h₂ hadd C g t₀ ht₀ huniq hk
      _ _ _ _ _ _ (hI C g hK hC i j D₁ (by simp)) (hI C g hK hC i j D₂ (by simp)))

end QED.TotalProof

end
