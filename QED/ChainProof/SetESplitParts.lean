/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplitEnum
public import QED.ChainProof.SetCLinkVSplit

/-!
# Set (e): the order-`e⁴` self-energy as a sum of the inner classes

Helper for the level-`1` split (packet P8), at fixed `ε`:

* `selectedPart_se_eq`: a selected order-`4` self-energy is its zero-grading sum minus the
  level-`1` tree;
* `selfEnergySelPart_noLoop`: restricted to the graphs without a closed loop (`selSENoLoop`) it is
  the sum of the two classes `innerSE` minus the tree;
* `selfEnergySelPart_vp`, `selfEnergyPart_classes`: the vacuum-polarization family, and the full
  1PI part as the sum of both.

The vertex is in `SetESplitPartsV.lean`.
-/

@[expose] public section

open Complex

namespace QED.ChainProof.SetESplit

open QED.Graded QED.GradedProof QED.GradedProof.SE2 QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Lepton.Proof.HM (orderFiveSum)
open QED.ChainProof.SetCLink (selSE selV SEFam VPFam sum_filter_any)

/-- The self-energy graphs without a closed loop. -/
abbrev selSENoLoop : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Grading κ →
    Prop := fun {_ _} C _ => IsOnePI C ∧ IsOpenLineOnlySE C

/-- The vertex graphs without a closed loop, the selection of (Se₁). -/
abbrev selVNoLoop : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ →
    Prop := fun {_ _} C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

theorem seVal_congr {D D' : Counterterms F} (h₁ : ∀ f, D.d₁ f 0 = D'.d₁ f 0)
    (h₂ : ∀ f, D.d₂ f 0 = D'.d₂ f 0) (hm : ∀ f, D.dm f 0 = D'.dm f 0) (h₃ : D.d₃ 0 = D'.d₃ 0)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) :
    seVal P Φ D C = seVal P Φ D' C := by
  funext p α β
  exact contractionValue_zero_congr P Φ D D' h₁ h₂ hm h₃ C _ _ _ _ _ _

theorem vtxVal_congr {D D' : Counterterms F} (h₁ : ∀ f, D.d₁ f 0 = D'.d₁ f 0)
    (h₂ : ∀ f, D.d₂ f 0 = D'.d₂ f 0) (hm : ∀ f, D.dm f 0 = D'.dm f 0) (h₃ : D.d₃ 0 = D'.d₃ 0)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) :
    vtxVal P Φ D C = vtxVal P Φ D' C := by
  funext p' p μ α β
  exact contractionValue_zero_congr P Φ D D' h₁ h₂ hm h₃ C _ _ _ _ _ _

/-! ### The self-energy -/

/-- A 1PI one-fermion contraction with a nonzero grading of graded order `4` satisfies every
condition that holds on the `fermionCt` tree. -/
theorem of_grading_ne_zero_se
    (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop)
    (hS : ∀ C : Contraction 1 0 (fun _ : Fin 1 => .fermionCt), IsOnePI C → S C) {N : ℕ}
    {κ : Fin N → Wick.VertexKind} {g : Grading κ} (hg0 : g ≠ 0) (hg : gradedOrder κ g = 4)
    (C : Contraction 1 0 κ) (hC : IsOnePI C) : S C := by
  obtain rfl := GEx2.eq_one_of_grading_ne_zero_se hg0 hg
  obtain ⟨k, rfl⟩ : ∃ k, κ = QED.WickModel.oneVertex k := ⟨κ 0, QED.WickModel.eq_oneVertex κ⟩
  by_cases hk : k = .fermionCt
  · subst hk
    exact hS C hC
  · exact absurd hC (QED.WickModel.not_isOnePI_oneVertex_selfEnergy hk C)

open scoped Classical in
/-- **A selected order-`4` self-energy**: the zero-grading sum minus the level-`1` tree. -/
theorem selectedPart_se_eq
    (Sel S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop)
    (hSel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ),
      Sel C ↔ IsOnePI C ∧ S C)
    (hS : ∀ C : Contraction 1 0 (fun _ : Fin 1 => .fermionCt), IsOnePI C → S C)
    (p : Fin 4 → ℝ) (α β : Fin 4) :
    (1 / I) * selectedPart P Φ D 1 0 (fun C _ => Sel C) (2 * 2) ![p] ![p] ![] ![α] ![β] ![] =
      (1 / I) * (∑ N ∈ Finset.range (4 + 1), (N.factorial : ℂ)⁻¹ *
        ∑ κ ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
            (fun κ => ∑ t, (κ t).order = 4),
          ∑ C ∈ (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => IsOnePI C),
            ((fermionSign C : ℤ) : ℂ) * if S C then seVal P Φ D C p α β else 0) -
      GEx2.seTree P Φ D Φ.openLine p α β := by
  have h1 := GEx2.seTreeSum_eq P Φ D Φ.openLine p α β
  have hΦ : Lepton.Flavors.mk Φ.mass Φ.coeff Φ.openLine = Φ := rfl
  simp only [hΦ] at h1
  have h1' : (∑ N ∈ Finset.range (4 + 1), (N.factorial : ℂ)⁻¹ *
      ∑ κ : Fin N → Wick.VertexKind,
        ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (4 + 1)).filter
            (fun g => gradedOrder κ g = 4 ∧ g ≠ 0),
          ∑ C ∈ (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => IsOnePI C),
            ((fermionSign C : ℤ) : ℂ) *
              contractionValue P Φ D C g ![p] ![p] ![] ![α] ![β] ![]) =
      -I * GEx2.seTree P Φ D Φ.openLine p α β := by convert h1
  have h2 : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      ∀ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (4 + 1)).filter
          (fun g => gradedOrder κ g = 4 ∧ g ≠ 0),
        (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => Sel C) =
          (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => IsOnePI C) := by
    intro N κ g hg
    obtain ⟨-, h4, h0⟩ := Finset.mem_filter.1 hg
    refine Finset.filter_congr fun C _ => (hSel C).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    exact of_grading_ne_zero_se S hS h0 h4 C h
  have h3 : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      ∑ C ∈ (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => Sel C),
          ((fermionSign C : ℤ) : ℂ) *
            contractionValue P Φ D C 0 ![p] ![p] ![] ![α] ![β] ![] =
        ∑ C ∈ (Finset.univ : Finset (Contraction 1 0 κ)).filter (fun C => IsOnePI C),
          ((fermionSign C : ℤ) : ℂ) * if S C then seVal P Φ D C p α β else 0 := by
    intro N κ
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases a : IsOnePI C <;> by_cases b : S C <;> simp [hSel, a, b, seVal]
  rw [show 2 * 2 = 4 from rfl, VP2.selectedPart_split P Φ D 1 0 (fun C => Sel C) 4]
  rw [Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => by rw [h2 N κ g hg]), h1', mul_add]
  simp only [h3]
  have hI : (1 / I : ℂ) * (-I * GEx2.seTree P Φ D Φ.openLine p α β) =
      -GEx2.seTree P Φ D Φ.openLine p α β := by
    field_simp
  rw [hI]
  ring

/-- The value of a class representative on the relabellings of the representative. -/
theorem constOn_seVal_pos (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop)
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 0 κ), Decidable (S C)]
    (p : Fin 4 → ℝ) (α β : Fin 4) {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
    (hC : IsOnePI C) (h : ∀ {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t), S (relabelK π hκ C)) :
    ConstOn (fun C => if S C then seVal P Φ D C p α β else 0) C (seVal P Φ D C p α β) := by
  intro κ' π hκ
  simp only [h π hκ, ↓reduceIte]
  exact VP2.contractionValue_relabelK P Φ D π hκ hC 0 (by simp) _ _ _

theorem constOn_seVal_neg (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Prop)
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 0 κ), Decidable (S C)]
    (p : Fin 4 → ℝ) (α β : Fin 4) {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
    (h : ∀ {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t), ¬ S (relabelK π hκ C)) :
    ConstOn (fun C => if S C then seVal P Φ D C p α β else 0) C 0 := by
  intro κ' π hκ
  simp only [h π hκ, ↓reduceIte]

/-- **The self-energy without a closed loop is the sum of the two inner classes.** -/
theorem selfEnergySelPart_noLoop (p : Fin 4 → ℝ) (α β : Fin 4) :
    selfEnergySelPart P Φ D selSENoLoop Φ.openLine 2 p α β =
      ∑ s, innerSE P Φ D s p α β - GEx2.seTree P Φ D Φ.openLine p α β := by
  classical
  have key := selectedPart_se_eq P Φ D (fun C => IsOnePI C ∧ IsOpenLineOnlySE C)
    (fun C => OnLine C) (fun _ => Iff.rfl) onLine_tree_se p α β
  rw [selfEnergySelPart, Matrix.of_apply]
  refine key.trans ?_
  have pos : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}, IsOnePI C →
      OnLine C → ConstOn (fun C => if OnLine C then seVal P Φ D C p α β else 0) C
        (seVal P Φ D C p α β) := fun hC h =>
    constOn_seVal_pos P Φ D (fun C => OnLine C) p α β hC
      fun π hκ => (onLine_relabelK_iff π hκ _).2 h
  have neg : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ},
      ¬ OnLine C → ConstOn (fun C => if OnLine C then seVal P Φ D C p α β else 0) C 0 := fun h =>
    constOn_seVal_neg P Φ D (fun C => OnLine C) p α β
      fun π hκ h' => h ((onLine_relabelK_iff π hκ _).1 h')
  have hsum := sum_order_four_of_const (instD := fun _ _ => Classical.decPred _)
    (fun C => if OnLine C then seVal P Φ D C p α β else 0) (pos repR_isOnePI onLine_repR)
    (pos repX_isOnePI onLine_repX) (neg not_onLine_repV) (pos repF_isOnePI onLine_repF)
    (neg not_onLine_repP0) (neg not_onLine_repP1) (pos repC1_isOnePI onLine_repC1)
    (pos repC2_isOnePI onLine_repC2)
  congr 1
  refine (congrArg (fun x => 1 / I * x) ?_).trans
    ((congrArg (fun x => 1 / I * x) hsum).trans ?_)
  · refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr ?_ fun C _ => ?_)
    · ext C; simp
    · congr
  · simp only [Fin.sum_univ_two, innerSE, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The vacuum-polarization classes of the self-energy. -/
noncomputable def vpSE (p : Fin 4 → ℝ) (α β : Fin 4) : ℂ :=
  (1 / I) * (-seVal P Φ D repV p α β + seVal P Φ D repP0 p α β + seVal P Φ D repP1 p α β)

theorem selfEnergySelPart_vp (p : Fin 4 → ℝ) (α β : Fin 4) :
    selfEnergySelPart P Φ D selSE Φ.openLine 2 p α β =
      vpSE P Φ D p α β - GEx2.seTree P Φ D Φ.openLine p α β := by
  classical
  have key := selectedPart_se_eq P Φ D (fun C => IsOnePI C ∧ SEFam C) (fun C => SEFam C)
    (fun _ => Iff.rfl) (fun _ _ => Or.inr fun _ h => Wick.VertexKind.noConfusion h) p α β
  rw [selfEnergySelPart, Matrix.of_apply]
  refine key.trans ?_
  have pos : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}, IsOnePI C →
      SEFam C → ConstOn (fun C => if SEFam C then seVal P Φ D C p α β else 0) C
        (seVal P Φ D C p α β) := fun hC h =>
    constOn_seVal_pos P Φ D (fun C => SEFam C) p α β hC
      fun π hκ => SetCLink.seFam_relabelK π hκ h
  have neg : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ},
      ¬ SetCLink.OpenTwo C → ∀ t₀, κ t₀ = .gauge →
        ConstOn (fun C => if SEFam C then seVal P Φ D C p α β else 0) C 0 := fun h t₀ h₀ =>
    constOn_seVal_neg P Φ D (fun C => SEFam C) p α β
      fun π hκ => SetCLink.not_seFam_relabelK π hκ h t₀ h₀
  have hsum := sum_order_four_of_const (instD := fun _ _ => Classical.decPred _)
    (fun C => if SEFam C then seVal P Φ D C p α β else 0) (neg SetCLink.not_openTwo_repR 0 rfl)
    (neg SetCLink.not_openTwo_repX 0 rfl)
    (pos repV_isOnePI (Or.inl SetCLink.isVPSelfEnergy_repV))
    (neg SetCLink.not_openTwo_repF 0 rfl)
    (pos repP0_isOnePI (Or.inl SetCLink.isVPSelfEnergy_repP0))
    (pos repP1_isOnePI (Or.inl SetCLink.isVPSelfEnergy_repP1))
    (neg SetCLink.not_openTwo_repC1 0 rfl) (neg SetCLink.not_openTwo_repC2 0 rfl)
  congr 1
  refine (congrArg (fun x => 1 / I * x) ?_).trans
    ((congrArg (fun x => 1 / I * x) hsum).trans ?_)
  · refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr ?_ fun C _ => ?_)
    · ext C; simp
    · congr
  · simp only [vpSE]
    ring

theorem selfEnergyPart_classes (p : Fin 4 → ℝ) (α β : Fin 4) :
    selfEnergyPart P Φ D Φ.openLine 2 p α β =
      vpSE P Φ D p α β + ∑ s, innerSE P Φ D s p α β - GEx2.seTree P Φ D Φ.openLine p α β := by
  classical
  have key := selectedPart_se_eq P Φ D (fun C => IsOnePI C) (fun _ => True)
    (fun _ => (and_true _).to_iff.symm) (fun _ _ => trivial) p α β
  rw [selfEnergyPart, Matrix.of_apply]
  refine key.trans ?_
  have pos : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}, IsOnePI C →
      ConstOn (fun C => if True then seVal P Φ D C p α β else 0) C
        (seVal P Φ D C p α β) := fun hC =>
    constOn_seVal_pos P Φ D (fun _ => True) p α β hC fun _ _ => trivial
  have hsum := sum_order_four_of_const (instD := fun _ _ => Classical.decPred _)
    (fun C => if True then seVal P Φ D C p α β else 0) (pos repR_isOnePI) (pos repX_isOnePI)
    (pos repV_isOnePI) (pos repF_isOnePI) (pos repP0_isOnePI) (pos repP1_isOnePI)
    (pos repC1_isOnePI) (pos repC2_isOnePI)
  congr 1
  refine (congrArg (fun x => 1 / I * x) ?_).trans
    ((congrArg (fun x => 1 / I * x) hsum).trans ?_)
  · refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr ?_ fun C _ => ?_)
    · ext C; simp
    · congr
  · simp only [vpSE, Fin.sum_univ_two, innerSE, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end QED.ChainProof.SetESplit

end
