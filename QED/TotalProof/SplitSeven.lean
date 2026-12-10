/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.SplitLevelOne
public import QED.TotalProof.FurryDef
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.IsSetD
import QED.Frozen.ThreeLoop.NotIsSetAAndIsVPChainTwo
import QED.Frozen.ThreeLoop.IsSetCDisjoint
import QED.Frozen.ThreeLoop.IsSetDDisjoint
import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetC
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

/-!
# The order-seven vertex at fixed regulator

Split the 1PI family by the five diagram selections and use level-one additivity on the
part shared by sets (c) and (e).
-/

public section

open QED.WickModel (Params IsOnePI Contraction)

namespace QED.TotalProof

open QED.Graded QED.ThreeLoop

private theorem split_share_agree {F : Type} (D : Counterterms F) (s : ℝ × ℝ × ℝ) :
    AgreeOffLevelOne D (noLoopRemainder D s) ∧
      AgreeOffLevelOne D (D.withLevel 1 (fun _ => s) (D.d₃ 1)) := by
  unfold AgreeOffLevelOne
  refine ⟨⟨?_, fun f k hk => ?_⟩, ⟨?_, fun f k hk => ?_⟩⟩
  · funext k
    simp only [noLoopRemainder, Counterterms.withLevel]
    split_ifs with h <;> simp [h]
  · simp [noLoopRemainder, Counterterms.withLevel, hk]
  · funext k
    simp only [Counterterms.withLevel]
    split_ifs with h <;> simp [h]
  · simp [Counterterms.withLevel, hk]

/-- At fixed positive regulator, the order-seven vertex splits into the five sets,
given the Furry cancellation, cover, and level-one classification. -/
theorem familyVertex_onePI_seven_split_of (P : Params) (hε : 0 < P.ε) {F : Type} [Fintype F]
    [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F)
    (hrep : ∀ f, rep (rep f) = rep f)
    (hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0)
    (hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0)
    (hD : ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧
      D.dm f 0 = D.dm (rep f) 0)
    (h_familyVertex_isFurry_eq_zero : ∀ (P : Params) {F : Type} [Fintype F] [DecidableEq F]
      (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (K : ℕ) (p' p : Fin 4 → ℝ)
      (μ : Fin 4),
      Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ IsFurry C) K p' p μ = 0)
    (h_isOnePI_seven_cover : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ) (_hg : Graded.gradedOrder κ g = 7) (_hC : IsOnePI C)
      (_hF : ¬ IsFurry C),
      ThreeLoop.IsSetA C ∨ VPChain.IsVPChain 2 C ∨ ThreeLoop.IsSetC C g ∨ ThreeLoop.IsSetD C ∨
        ThreeLoop.IsOpenLineOnly C)
    (h_not_isFurry_of_sets : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ)
      (_h : ThreeLoop.IsSetA C ∨ VPChain.IsVPChain 2 C ∨ ThreeLoop.IsSetC C g ∨
        ThreeLoop.IsSetD C ∨ ThreeLoop.IsOpenLineOnly C),
      ¬ IsFurry C)
    (h_isOpenLineOnly_disjoint_aux : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      ¬ (ThreeLoop.IsOpenLineOnly C ∧ ThreeLoop.IsSetA C) ∧
        ¬ (ThreeLoop.IsOpenLineOnly C ∧ VPChain.IsVPChain 2 C) ∧
        ¬ (ThreeLoop.IsOpenLineOnly C ∧ ThreeLoop.IsSetD C) ∧
        (ThreeLoop.IsOpenLineOnly C ∧ ThreeLoop.IsSetC C g ↔ ThreeLoop.IsOpenLineOnly C ∧
          ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀))
    (h_level_ne_one_of_isSetC : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ) (_hg : Graded.gradedOrder κ g = 7) (_hC : IsOnePI C)
      (_hc : ThreeLoop.IsSetC C g) (_he : ¬ ThreeLoop.IsOpenLineOnly C),
      ∀ t : Graded.CtVertex κ, κ t.1 ≠ .photonCt → g t ≠ 1)
    (h_level_ne_one_of_isOpenLineOnly : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction 1 1 κ) (g : Graded.Grading κ) (_hg : Graded.gradedOrder κ g = 7)
      (_hC : IsOnePI C) (_he : ThreeLoop.IsOpenLineOnly C)
      (_hne : ¬ ∃ t₀ : Graded.CtVertex κ, g t₀ = 1 ∧ ∀ t : Graded.CtVertex κ, t = t₀),
      ∀ t : Graded.CtVertex κ, g t ≠ 1)
    (s : ℝ × ℝ × ℝ) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C) 7 p' p μ =
      Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C) 7 p' p μ +
        Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p μ +
        Graded.familyVertex P Φ (D.withLevel 1 (fun _ => s) (D.d₃ 1))
          (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7 p' p μ +
        Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p μ +
        Graded.familyVertex P Φ (ThreeLoop.noLoopRemainder D s)
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p' p μ := by
  classical
  let Dc := D.withLevel 1 (fun _ => s) (D.d₃ 1)
  let De := noLoopRemainder D s
  obtain ⟨he, hc⟩ := split_share_agree D s
  let a : Selection := fun C _ => IsOnePI C ∧ IsSetA C
  let b : Selection := fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C
  let c : Selection := fun C g => IsOnePI C ∧ IsSetC C g
  let d : Selection := fun C _ => IsOnePI C ∧ IsSetD C
  let e : Selection := fun C _ => IsOnePI C ∧ IsOpenLineOnly C
  let cOnly : Selection := fun C g => c C g ∧ ¬ IsOpenLineOnly C
  let eOnly : Selection := fun C g => e C g ∧ ¬ IsSetC C g
  let both : Selection := fun C g => e C g ∧ IsSetC C g
  let clean : Selection := fun C _ => IsOnePI C ∧ ¬ IsFurry C
  let afterA : Selection := fun C g => b C g ∨ d C g ∨ cOnly C g ∨ e C g
  let afterB : Selection := fun C g => d C g ∨ cOnly C g ∨ e C g
  let afterD : Selection := fun C g => cOnly C g ∨ e C g
  let V := fun D' (sel : Selection) => familyVertex P Φ D' sel 7 p' p μ
  have partition (D' : Counterterms F) (sel left right : Selection)
      (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
        gradedOrder κ g = 7 →
        (sel C g ↔ left C g ∨ right C g) ∧ ¬ (left C g ∧ right C g)) :
      V D' sel = V D' left + V D' right :=
    familyVertex_add_of_partition P Φ D' sel left right 7 h p' p μ
  have hclean : V D (fun C _ => IsOnePI C) = V D clean := by
    have h := partition D (fun C _ => IsOnePI C) (fun C _ => IsOnePI C ∧ IsFurry C) clean
      (by intro N κ C g hK; dsimp only [clean]; tauto)
    have hzero : V D (fun C _ => IsOnePI C ∧ IsFurry C) = 0 :=
      h_familyVertex_isFurry_eq_zero P Φ D 7 p' p μ
    rw [hzero, zero_add] at h
    exact h
  have ha : V D clean = V D a + V D afterA := by
    apply partition
    intro N κ C g hK
    have hcover := h_isOnePI_seven_cover C g hK
    have hnF := h_not_isFurry_of_sets C g
    have hab := not_isSetA_and_isVPChain_two C
    have hac := (isSetC_disjoint C g hK).1
    have had := (isSetD_disjoint C g).1
    have hae := (h_isOpenLineOnly_disjoint_aux C g).1
    dsimp only [clean, a, afterA, b, d, cOnly, c, e]
    constructor
    · constructor
      · rintro ⟨hPI, hF⟩
        rcases hcover hPI hF with hA | hB | hC | hD | hE
        · exact Or.inl ⟨hPI, hA⟩
        · exact Or.inr (Or.inl ⟨hPI, hB⟩)
        · by_cases hE : IsOpenLineOnly C
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPI, hE⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hPI, hC⟩, hE⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hPI, hD⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPI, hE⟩)))
      · rintro (⟨hPI, hA⟩ | ⟨hPI, hB⟩ | ⟨hPI, hD⟩ | ⟨⟨hPI, hC⟩, _⟩ | ⟨hPI, hE⟩)
        · exact ⟨hPI, hnF (Or.inl hA)⟩
        · exact ⟨hPI, hnF (Or.inr (Or.inl hB))⟩
        · exact ⟨hPI, hnF (Or.inr (Or.inr (Or.inr (Or.inl hD))))⟩
        · exact ⟨hPI, hnF (Or.inr (Or.inr (Or.inl hC)))⟩
        · exact ⟨hPI, hnF (Or.inr (Or.inr (Or.inr (Or.inr hE))))⟩
    · rintro ⟨⟨_, hA⟩, (⟨_, hB⟩ | ⟨_, hD⟩ | ⟨⟨_, hC⟩, _⟩ | ⟨_, hE⟩)⟩
      · exact hab ⟨hA, hB⟩
      · exact had ⟨hD, hA⟩
      · exact hac ⟨hC, hA⟩
      · exact hae ⟨hE, hA⟩
  have hb : V D afterA = V D b + V D afterB := by
    apply partition
    intro N κ C g hK
    have hbc := (isSetC_disjoint C g hK).2
    have hbd := (isSetD_disjoint C g).2.1
    have hbe := (h_isOpenLineOnly_disjoint_aux C g).2.1
    dsimp only [afterA, afterB, b, d, cOnly, c, e]
    clear * - hbc hbd hbe
    tauto
  have hd : V D afterB = V D d + V D afterD := by
    apply partition
    intro N κ C g _
    have hdc := (isSetD_disjoint C g).2.2
    have hde := (h_isOpenLineOnly_disjoint_aux C g).2.2.1
    dsimp only [afterB, afterD, d, cOnly, c, e]
    clear * - hdc hde
    tauto
  have hafterD : V D afterD = V D cOnly + V D e := by
    apply partition
    intro N κ C g _
    dsimp only [afterD, cOnly, c, e]
    clear * - C g
    tauto
  have ePartition (D' : Counterterms F) : V D' e = V D' eOnly + V D' both := by
    apply partition
    intro N κ C g _
    dsimp only [eOnly, both, e]
    clear * - C g
    tauto
  have hcOnly : V D cOnly = V Dc cOnly := by
    apply familyVertex_congr_levelOne P Φ hc cOnly 7 _ p' p μ
    intro N κ C g hK hsel
    exact h_level_ne_one_of_isSetC C g hK hsel.1.1 hsel.1.2 hsel.2
  have heOnly : V D eOnly = V De eOnly := by
    apply familyVertex_congr_levelOne P Φ he eOnly 7 _ p' p μ
    intro N κ C g hK hsel t _
    have hne : ¬ ∃ t₀ : CtVertex κ, g t₀ = 1 ∧ ∀ t : CtVertex κ, t = t₀ := by
      intro h
      exact hsel.2 ((h_isOpenLineOnly_disjoint_aux C g).2.2.2.mpr ⟨hsel.1.2, h⟩).2
    exact h_level_ne_one_of_isOpenLineOnly C g hK hsel.1.1 hsel.1.2 hne t
  have hsplitC : V Dc c = V D cOnly + V Dc both := by
    rw [hcOnly]
    apply partition
    intro N κ C g _
    dsimp only [c, cOnly, both, e]
    clear * - C g
    tauto
  have hsplitE : V De e = V D eOnly + V De both := by
    rw [heOnly]
    exact ePartition De
  have hadd :
      ∀ f, D.d₁ f 1 = Dc.d₁ f 1 + De.d₁ f 1 ∧ D.d₂ f 1 = Dc.d₂ f 1 + De.d₂ f 1 ∧
        D.dm f 1 = Dc.dm f 1 + De.dm f 1 := by
    intro f
    simp [Dc, De, noLoopRemainder, Counterterms.withLevel]
  have hboth : V D both = V Dc both + V De both := by
    apply familyVertex_add_levelOne P Φ hc he hadd both 7 p' p μ
    · intro N κ C g _ hsel
      obtain ⟨t₀, hlevel, hunique⟩ :=
        ((h_isOpenLineOnly_disjoint_aux C g).2.2.2.mp ⟨hsel.1.2, hsel.2⟩).2
      obtain ⟨v, hv, _⟩ := hsel.1.2 t₀.1
      exact ⟨t₀, hlevel, hunique, hv ▸ v.2⟩
    · intro N κ C g hK hsel i j D' hmem
      have hD' : AgreeOffLevelOne D D' := by
        rcases Set.mem_insert_iff.mp hmem with hEq | hmem
        · exact hEq ▸ hc
        · exact (Set.mem_singleton_iff.mp hmem) ▸ he
      unfold AgreeOffLevelOne at hD'
      have h0 (f : F) := hD'.2 f 0 Nat.zero_ne_one
      have hconst (f : F) :
          D'.d₁ f 0 = D'.d₁ (rep f) 0 ∧ D'.d₂ f 0 = D'.d₂ (rep f) 0 ∧
          D'.dm f 0 = D'.dm (rep f) 0 := by
        rw [← (h0 f).1, ← (h0 (rep f)).1, ← (h0 f).2.1, ← (h0 (rep f)).2.1,
          ← (h0 f).2.2, ← (h0 (rep f)).2.2]
        exact hD f
      exact jointEnergyFirstIntegrable_setC P Φ D' rep hε hrep hPV₁ hPV₂ hconst g hK C
        hsel.1.1 hsel.2 (fun _ => p') (fun _ => p) (fun _ => p' - p) (by abel)
        (fun _ => i) (fun _ => j) (fun _ => μ)
  change V D (fun C _ => IsOnePI C) = V D a + V D b + V Dc c + V D d + V De e
  rw [hclean, ha, hb, hd, hafterD, ePartition D, hboth, hsplitC, hsplitE]
  abel

end QED.TotalProof

end
