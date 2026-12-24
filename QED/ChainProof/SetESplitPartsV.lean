/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplitParts

/-!
# Set (e): the order-`e⁵` vertex as a sum of the inner classes

Helper for the level-`1` split (packet P8), at fixed `ε`:

* `selectedPart_vtx_eq`: a selected order-`5` vertex is its zero-grading sum plus the level-`1`
  tree;
* `familyVertex_noLoop`: restricted to the graphs without a closed loop (`selVNoLoop`) it is the
  sum of the six classes `innerVtx` plus the tree;
* `familyVertex_vp`, `vertexPart_classes`: the vacuum-polarization family, and the full 1PI part as
  the sum of both. The Furry pair cancels (`furry_graded`, for `ε > 0` and the Pauli–Villars
  conditions).
-/

@[expose] public section

open Complex

namespace QED.ChainProof.SetESplit

open QED.Graded QED.GradedProof QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.WickModel (Params Contraction IsOnePI fermionSign)
open QED.Lepton.Proof.HM (orderFiveSum)
open QED.ChainProof.SetCLink (selV VPFam)

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The level-`1` tree of the vertex. -/
noncomputable def vtxTree (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((P.e ^ 5 * D.d₁ Φ.openLine 1 : ℝ) : ℂ) • Dirac.gamma μ

theorem of_grading_ne_zero_vtx
    (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop)
    (hS : ∀ C : Contraction 1 1 (fun _ : Fin 1 => .gaugeCt), IsOnePI C → S C) {N : ℕ}
    {κ : Fin N → Wick.VertexKind} {g : Grading κ} (hg0 : g ≠ 0) (hg : gradedOrder κ g = 5)
    (C : Contraction 1 1 κ) (hC : IsOnePI C) : S C := by
  obtain rfl := eq_one_of_level hg0 hg C hC
  obtain rfl := eq_gaugeCt_of_level hg0 hg
  exact hS C hC

section Tree

/-- The nonzero-grading part of the order-`5` vertex is the level-`1` tree. -/
theorem vtxTreeSum_eq {instD : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      DecidablePred (IsOnePI (nf := 1) (nA := 1) (κ := κ))}
    (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    (1 / I) * (∑ N ∈ Finset.range (5 + 1), (N.factorial : ℂ)⁻¹ *
      ∑ κ : Fin N → Wick.VertexKind,
        ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (5 + 1)).filter
            (fun g => gradedOrder κ g = 5 ∧ g ≠ 0),
          ∑ C ∈ @Finset.filter (Contraction 1 1 κ) (fun C => IsOnePI C) (instD N κ) Finset.univ,
            ((fermionSign C : ℤ) : ℂ) * contractionValue P Φ D C g (fun _ => p') (fun _ => p)
              (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)) =
      vtxTree P Φ D μ i j := by
  obtain rfl : instD = fun _ _ C => Classical.propDecidable (IsOnePI C) := Subsingleton.elim _ _
  set D₁ := levelZero D with hD₁
  have hD : ∀ f k, 1 ≤ k → D₁.d₁ f k = 0 ∧ D₁.d₂ f k = 0 ∧ D₁.dm f k = 0 := fun f k hk => by
    simp [hD₁, levelZero, show k ≠ 0 by omega]
  have hD₃ : ∀ k, 1 ≤ k → D₁.d₃ k = 0 := fun k hk => by
    simp [hD₁, levelZero, show k ≠ 0 by omega]
  have h := congrFun (congrFun (GEx2.vertexPart_two_sub P Φ D D₁ Φ.openLine
    (by simp [hD₁, levelZero]) (by simp [hD₁, levelZero]) (by simp [hD₁, levelZero])
    (by simp [hD₁, levelZero]) p' p μ) i) j
  have hΦ : Lepton.Flavors.mk Φ.mass Φ.coeff Φ.openLine = Φ := rfl
  simp only [vertexPart, onePIPart, Matrix.add_apply, Matrix.of_apply, hΦ] at h
  rw [show 2 * 2 + 1 = 5 from rfl, VP2.selectedPart_split P Φ D 1 1 (fun C => IsOnePI C) 5,
    VP2.selectedPart_split P Φ D₁ 1 1 (fun C => IsOnePI C) 5] at h
  have hz : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      contractionValue P Φ D₁ C 0 (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => i)
        (fun _ => j) (fun _ => μ) = contractionValue P Φ D C 0 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) := fun C =>
    contractionValue_zero_congr P Φ D₁ D (fun _ => by simp [hD₁, levelZero])
      (fun _ => by simp [hD₁, levelZero]) (fun _ => by simp [hD₁, levelZero])
      (by simp [hD₁, levelZero]) C _ _ _ _ _ _
  have hn : (∑ N ∈ Finset.range (5 + 1), (N.factorial : ℂ)⁻¹ *
      ∑ κ : Fin N → Wick.VertexKind,
        ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (5 + 1)).filter
            (fun g => gradedOrder κ g = 5 ∧ g ≠ 0),
          ∑ C ∈ @Finset.filter (Contraction 1 1 κ) (fun C => IsOnePI C)
              (fun C => Classical.propDecidable _) Finset.univ,
            ((fermionSign C : ℤ) : ℂ) * contractionValue P Φ D₁ C g (fun _ => p') (fun _ => p)
              (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)) = 0 := by
    refine Finset.sum_eq_zero fun N _ => ?_
    rw [Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero fun g hg =>
      Finset.sum_eq_zero fun C _ => ?_, mul_zero]
    rw [contractionValue_eq_zero_of_level P Φ D₁ hD hD₃ C g (Finset.mem_filter.1 hg).2.2,
      mul_zero]
  simp only [hz] at h
  rw [hn] at h
  have hd : D₁.d₁ Φ.openLine 1 = 0 := (hD _ 1 le_rfl).1
  rw [hd] at h
  simp only [vtxTree, Matrix.smul_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  linear_combination h

/-- **A selected order-`5` vertex**: the zero-grading sum plus the level-`1` tree. -/
theorem selectedPart_vtx_eq
    (Sel S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop)
    (hSel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      Sel C ↔ IsOnePI C ∧ S C)
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 1 κ), Decidable (S C)]
    (hS : ∀ C : Contraction 1 1 (fun _ : Fin 1 => .gaugeCt), IsOnePI C → S C)
    (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    (1 / I) * selectedPart P Φ D 1 1 (fun C _ => Sel C) 5 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) =
      (1 / I) * orderFiveSum (fun _ _ C => if S C then vtxVal P Φ D C p' p μ i j else 0) +
        vtxTree P Φ D μ i j := by
  classical
  have h2 : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      ∀ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (5 + 1)).filter
          (fun g => gradedOrder κ g = 5 ∧ g ≠ 0),
        (Finset.univ : Finset (Contraction 1 1 κ)).filter (fun C => Sel C) =
          (Finset.univ : Finset (Contraction 1 1 κ)).filter (fun C => IsOnePI C) := by
    intro N κ g hg
    obtain ⟨-, h4, h0⟩ := Finset.mem_filter.1 hg
    refine Finset.filter_congr fun C _ => (hSel C).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    exact of_grading_ne_zero_vtx S hS h0 h4 C h
  have h3 : (∑ N ∈ Finset.range (5 + 1), (N.factorial : ℂ)⁻¹ *
        ∑ κ ∈ (Finset.univ : Finset (Fin N → Wick.VertexKind)).filter
            (fun κ => ∑ t, (κ t).order = 5),
          ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter (fun C => Sel C),
            ((fermionSign C : ℤ) : ℂ) * contractionValue P Φ D C 0 (fun _ => p') (fun _ => p)
              (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)) =
      orderFiveSum (fun _ _ C => if S C then vtxVal P Φ D C p' p μ i j else 0) := by
    unfold orderFiveSum
    refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ => ?_)
    rw [SetCLink.sum_filter_any, SetCLink.sum_filter_any]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases a : IsOnePI C <;> by_cases b : S C <;> simp [hSel, a, b, vtxVal]
  rw [VP2.selectedPart_split P Φ D 1 1 (fun C => Sel C) 5, h3,
    Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => by rw [h2 N κ g hg]), mul_add, vtxTreeSum_eq]
  ring

end Tree

theorem constOn_vtxVal_pos
    (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop)
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 1 κ), Decidable (S C)]
    (p' p : Fin 4 → ℝ) (μ i j : Fin 4) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} (hC : IsOnePI C)
    (h : ∀ {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t), S (relabelK π hκ C)) :
    ConstOn (fun C => if S C then vtxVal P Φ D C p' p μ i j else 0) C
      (vtxVal P Φ D C p' p μ i j) := by
  intro κ' π hκ
  simp only [h π hκ, ↓reduceIte]
  exact VP2.contractionValue_relabelK P Φ D π hκ hC 0 (by simp) _ _ _

theorem constOn_vtxVal_neg
    (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Prop)
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 1 κ), Decidable (S C)]
    (p' p : Fin 4 → ℝ) (μ i j : Fin 4) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} (h : ∀ {κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t), ¬ S (relabelK π hκ C)) :
    ConstOn (fun C => if S C then vtxVal P Φ D C p' p μ i j else 0) C 0 := by
  intro κ' π hκ
  simp only [h π hκ, ↓reduceIte]

/-- The sum over the nine classes of five gauge vertices. -/
theorem sum_class5 (g : Class5 → ℂ) : ∑ c : Class5, (c.sign : ℂ) * g c =
    ∑ s, ∑ j, g (innerRep s j) - g .VP - (g .Fp + g .Fm) := by
  rw [show (Finset.univ : Finset Class5) = {.L, .X, .Cp, .Cm, .Sp, .Sm, .VP, .Fp, .Fm} from rfl]
  simp [Class5.sign, innerRep, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- The sum over the seven counterterm classes. -/
theorem sum_ctClass' (g : CtClass → ℂ) : ∑ c : CtClass, g c =
    ∑ s, ∑ j, (innerCt s j).elim 0 g + (g .d3Slot0 + g .d3Slot1) := by
  rw [show (Finset.univ : Finset CtClass) =
    {.d2In, .d2Out, .d3Slot0, .d3Slot1, .d1At1, .d1At2, .d1At3} from rfl]
  simp [innerCt, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- The vacuum-polarization classes of the vertex. -/
noncomputable def vpVtx (p' p : Fin 4 → ℝ) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (1 / I) * (-vtxVal P Φ D Class5.VP.rep p' p μ i j +
    vtxVal P Φ D CtClass.d3Slot0.rep p' p μ i j + vtxVal P Φ D CtClass.d3Slot1.rep p' p μ i j)

/-- The zero-grading sum over the graphs without a closed loop. -/
theorem orderFiveSum_onLine (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    orderFiveSum (fun _ _ C => if OnLine C then vtxVal P Φ D C p' p μ a b else 0) =
    ∑ s, ∑ j, (vtxVal P Φ D (innerRep s j).rep p' p μ a b +
      (innerCt s j).elim 0 fun c => vtxVal P Φ D c.rep p' p μ a b) := by
  have pos : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}, IsOnePI C →
      OnLine C → ConstOn (fun C => if OnLine C then vtxVal P Φ D C p' p μ a b else 0) C
        (vtxVal P Φ D C p' p μ a b) := fun hC h =>
    constOn_vtxVal_pos P Φ D (fun C => OnLine C) p' p μ a b hC
      fun π hκ => (onLine_relabelK_iff π hκ _).2 h
  have neg : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ},
      ¬ OnLine C → ConstOn (fun C => if OnLine C then vtxVal P Φ D C p' p μ a b else 0) C 0 :=
    fun h => constOn_vtxVal_neg P Φ D (fun C => OnLine C) p' p μ a b
      fun π hκ h' => h ((onLine_relabelK_iff π hκ _).1 h')
  have hsum := orderFiveSum_of_const
    (fun C => if OnLine C then vtxVal P Φ D C p' p μ a b else 0)
    (g := fun c => if c ≠ .VP ∧ c ≠ .Fp ∧ c ≠ .Fm then vtxVal P Φ D c.rep p' p μ a b else 0)
    (g' := fun c => if c ≠ .d3Slot0 ∧ c ≠ .d3Slot1 then vtxVal P Φ D c.rep p' p μ a b else 0)
    (fun c => by
      by_cases hc : c ≠ .VP ∧ c ≠ .Fp ∧ c ≠ .Fm
      · rw [ite_eq_left hc]
        exact pos (rep_isOnePI c) ((onLine_class5 c).2 hc)
      · rw [ite_eq_right hc]
        exact neg fun h => hc ((onLine_class5 c).1 h))
    (fun c => by
      cases c
      · exact pos repD2In_isOnePI onLine_repD2In
      · exact pos repD2Out_isOnePI onLine_repD2Out
      · exact neg not_onLine_repD3Slot0
      · exact neg not_onLine_repD3Slot1
      · exact pos repD1At1_isOnePI onLine_repD1At1
      · exact pos repD1At2_isOnePI onLine_repD1At2
      · exact pos repD1At3_isOnePI onLine_repD1At3)
  rw [hsum, sum_class5, sum_ctClass']
  simp [innerRep, innerCt, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- The zero-grading sum over the vacuum-polarization family. -/
theorem orderFiveSum_vpFam
    [∀ (N : ℕ) (κ : Fin N → Wick.VertexKind) (C : Contraction 1 1 κ), Decidable (VPFam C)]
    (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    orderFiveSum (fun _ _ C => if VPFam C then vtxVal P Φ D C p' p μ a b else 0) =
    -vtxVal P Φ D Class5.VP.rep p' p μ a b + vtxVal P Φ D CtClass.d3Slot0.rep p' p μ a b +
      vtxVal P Φ D CtClass.d3Slot1.rep p' p μ a b := by
  have pos : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}, IsOnePI C →
      VPFam C → ConstOn (fun C => if VPFam C then vtxVal P Φ D C p' p μ a b else 0) C
        (vtxVal P Φ D C p' p μ a b) := fun hC h =>
    constOn_vtxVal_pos P Φ D (fun C => VPFam C) p' p μ a b hC
      fun π hκ => SetCLink.vpFam_relabelK π hκ h
  have neg : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ},
      ¬ SetCLink.OpenThree C → ∀ t₀, κ t₀ = .gauge →
        ConstOn (fun C => if VPFam C then vtxVal P Φ D C p' p μ a b else 0) C 0 :=
    fun h t₀ h₀ => constOn_vtxVal_neg P Φ D (fun C => VPFam C) p' p μ a b
      fun π hκ => SetCLink.not_vpFam_relabelK π hκ h t₀ h₀
  have hsum := orderFiveSum_of_const
    (fun C => if VPFam C then vtxVal P Φ D C p' p μ a b else 0)
    (g := fun c => if c = .VP then vtxVal P Φ D c.rep p' p μ a b else 0)
    (g' := fun c => if c = .d3Slot0 ∨ c = .d3Slot1 then vtxVal P Φ D c.rep p' p μ a b else 0)
    (fun c => by
      by_cases hc : c = .VP
      · subst hc
        exact pos (rep_isOnePI _) (Or.inl SetCLink.isVPChain_VP)
      · rw [ite_eq_right hc]
        exact neg (SetCLink.not_openThree_class5 c hc) 0 rfl)
    (fun c => by
      cases c
      · exact neg SetCLink.not_openThree_d2In 0 rfl
      · exact neg SetCLink.not_openThree_d2Out 0 rfl
      · exact pos repD3Slot0_isOnePI (Or.inl SetCLink.isVPChain_d3Slot0)
      · exact pos repD3Slot1_isOnePI (Or.inl SetCLink.isVPChain_d3Slot1)
      · exact neg SetCLink.not_openThree_d1At1 0 rfl
      · exact neg SetCLink.not_openThree_d1At2 0 rfl
      · exact neg SetCLink.not_openThree_d1At3 0 rfl)
  rw [hsum, sum_class5, sum_ctClass']
  simp [innerRep, innerCt, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

/-- **The vertex without a closed loop is the sum of the six inner classes.** -/
theorem familyVertex_noLoop (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex P Φ D selVNoLoop 5 p' p μ =
      ∑ s, ∑ j, innerVtx P Φ D s j p' p μ + vtxTree P Φ D μ := by
  classical
  ext a b
  have key := selectedPart_vtx_eq P Φ D (fun C => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C)
    (fun C => OnLine C) (fun _ => Iff.rfl) onLine_tree_vtx p' p μ a b
  rw [familyVertex, Matrix.of_apply]
  refine key.trans ?_
  rw [orderFiveSum_onLine, Matrix.add_apply]
  congr 1
  simp only [Matrix.sum_apply, innerVtx, Matrix.of_apply, Finset.mul_sum]

theorem familyVertex_vp (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex P Φ D selV 5 p' p μ = vpVtx P Φ D p' p μ + vtxTree P Φ D μ := by
  classical
  ext a b
  have key := selectedPart_vtx_eq P Φ D (fun C => IsOnePI C ∧ VPFam C) (fun C => VPFam C)
    (fun _ => Iff.rfl) (fun _ _ => Or.inr fun _ h => Wick.VertexKind.noConfusion h) p' p μ a b
  rw [familyVertex, Matrix.of_apply]
  refine key.trans ?_
  rw [orderFiveSum_vpFam, Matrix.add_apply]
  congr 1

/-- **The Furry pair cancels in the graded model.** -/
theorem furry_graded (hε : 0 < P.ε) (h₁ : ∑ g, Φ.coeff g = 0)
    (h₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0) (p' p : Fin 4 → ℝ) (μ i j : Fin 4) :
    vtxVal P Φ D Class5.Fp.rep p' p μ i j + vtxVal P Φ D Class5.Fm.rep p' p μ i j = 0 := by
  obtain ⟨X, -, -, -, -, -, hXm, hX⟩ :=
    V5Zero.Split.exists_aux (GEx2.vParams P Φ D Φ.openLine).m Φ.mass
  have hmom : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 + (fun _ : Fin 1 => p' - p) 0 :=
    (add_sub_cancel p p').symm
  have hκ : ∑ t, (gauges 5 t).order = 5 := by decide
  unfold vtxVal
  rw [SetCLink.contractionValue_zero_vSplit hε h₁ h₂ hXm hX hκ _ (rep_isOnePI .Fp) hmom,
    SetCLink.contractionValue_zero_vSplit hε h₁ h₂ hXm hX hκ _ (rep_isOnePI .Fm) hmom]
  have hF : ∀ S : Params, QED.WickModel.contractionValue₂ S Class5.Fm.rep (fun _ => p')
      (fun _ => p) (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) =
      -QED.WickModel.contractionValue₂ S Class5.Fp.rep (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ) := fun S =>
    QED.TwoLoop.Furry.contractionValue₂_Fm S hmom _ _ _
  simp only [hF, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **The full 1PI vertex** is the vacuum-polarization part, the six inner classes and the
tree. -/
theorem vertexPart_classes (hε : 0 < P.ε) (h₁ : ∑ g, Φ.coeff g = 0)
    (h₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    vertexPart P Φ D Φ.openLine 2 p' p μ =
      vpVtx P Φ D p' p μ + ∑ s, ∑ j, innerVtx P Φ D s j p' p μ + vtxTree P Φ D μ := by
  classical
  ext a b
  have key := selectedPart_vtx_eq P Φ D (fun C => IsOnePI C) (fun _ => True)
    (fun _ => (and_true _).to_iff.symm) (fun _ _ => trivial) p' p μ a b
  have hΦ : Lepton.Flavors.mk Φ.mass Φ.coeff Φ.openLine = Φ := rfl
  simp only [vertexPart, Matrix.of_apply, onePIPart, hΦ]
  rw [show 2 * 2 + 1 = 5 from rfl]
  rw [key]
  have hsum := orderFiveSum_of_const
    (fun C => if True then vtxVal P Φ D C p' p μ a b else 0)
    (g := fun c => vtxVal P Φ D c.rep p' p μ a b) (g' := fun c => vtxVal P Φ D c.rep p' p μ a b)
    (fun c => constOn_vtxVal_pos P Φ D (fun _ => True) p' p μ a b (rep_isOnePI c)
      fun _ _ => trivial)
    (fun c => constOn_vtxVal_pos P Φ D (fun _ => True) p' p μ a b c.rep_isOnePI
      fun _ _ => trivial)
  have e : orderFiveSum (fun _ _ C => if True then vtxVal P Φ D C p' p μ a b else 0) =
      -vtxVal P Φ D Class5.VP.rep p' p μ a b + vtxVal P Φ D CtClass.d3Slot0.rep p' p μ a b +
        vtxVal P Φ D CtClass.d3Slot1.rep p' p μ a b +
      ∑ s, ∑ j, (vtxVal P Φ D (innerRep s j).rep p' p μ a b +
        (innerCt s j).elim 0 fun c => vtxVal P Φ D c.rep p' p μ a b) := by
    rw [hsum, sum_class5, sum_ctClass', furry_graded P Φ D hε h₁ h₂]
    simp only [Finset.sum_add_distrib]
    ring
  rw [e]
  simp only [vpVtx, Matrix.add_apply, Matrix.sum_apply, innerVtx, Matrix.of_apply,
    Finset.mul_sum, mul_add]

end QED.ChainProof.SetESplit

end
