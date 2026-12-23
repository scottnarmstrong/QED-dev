/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedFamily
public import QED.ChainProof.SetEEnumVertex
import QED.ChainProof.SetEEnumLine
import QED.ChainProof.SetELinkIntegrable
import QED.TwoLoop.ClassLimitVP

/-!
# The set (e) vertex is the sum of the ten family vertices and the tree

The 122 orbit values of `SetEEnum.familyVertex_setE_eq_classes` are regrouped by family. A graph with
level-`0` counterterms goes to the family of its parent. The five level-`1` graphs are linear in the
level-`1` data they read, so each is the sum of its values at the ten family shares
(`SetESplit.InnerSplit.sum_share`).

* `contractionValue_congr_read`: a graded value depends only on the counterterm data its vertices
  read.
* `levelOneHom`: the value of a graph with one level-`1` counterterm is additive in the level-`1`
  data at `ε > 0`.
* **`familyVertex_setE_eq_families`**: the regrouping, for every split whose total is the level-`1`
  remainder.
-/

public section

open Complex Matrix
open QED.WickModel hiding contractionValue regulatedAmplitude contractionAmplitude

namespace QED.ChainProof.SetEFixed

open QED.Graded
open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli QED.ChainProof.SetESplit
open QED.ChainProof.SetCLink (repS0 repS1 repS2 repS3 repS4 kS0 kS1 kS2 kS3 kS4 gOne ctParamsLevel
  regulatedAmplitude_eq_ctLevel cycle_repS0 cycle_repS1 cycle_repS2 cycle_repS3 cycle_repS4)

section Congr

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)

/-- **A graded value depends only on the data its vertices read**: `d₁` at the level of each
`gaugeCt`, `d₂` and `d_m` at the level of each `fermionCt`, and `d₃`. -/
theorem contractionValue_congr_read {D D' : Counterterms F} {N : ℕ}
    {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ)
    (h₁ : ∀ t : CtVertex κ, κ t.1 = .gaugeCt → ∀ f, D.d₁ f (g t) = D'.d₁ f (g t))
    (h₂ : ∀ t : CtVertex κ, κ t.1 = .fermionCt → ∀ f,
      D.d₂ f (g t) = D'.d₂ f (g t) ∧ D.dm f (g t) = D'.dm f (g t))
    (h₃ : D.d₃ = D'.d₃) (pOut pIn kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionValue P Φ D C g pOut pIn kIn αOut βIn μ =
      contractionValue P Φ D' C g pOut pIn kIn αOut βIn μ := by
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
    unfold Wick.vertexFactor
    dsimp only
    split <;> rename_i h
    · rfl
    · have hn : κ t ≠ .gauge := by simp [h]
      simp [h, h₁ ⟨t, hn⟩ h]
    · have hn : κ t ≠ .gauge := by simp [h]
      simp [h, h₂ ⟨t, hn⟩ h]
    · rw [h₃]
  unfold contractionValue
  simp only [hr]

/-- At a constant grading an open-line value reads only the open-line flavour. -/
theorem contractionValue_congr_openLine {D D' : Counterterms F} {N : ℕ}
    {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (hcyc : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (n : ℕ)
    (h : ctParamsLevel P Φ D n = ctParamsLevel P Φ D' n)
    (pOut pIn kIn : Fin 1 → Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionValue P Φ D C (fun _ => n) pOut pIn kIn αOut βIn μ =
      contractionValue P Φ D' C (fun _ => n) pOut pIn kIn αOut βIn μ := by
  rw [contractionValue_eq_ctLevel P Φ D C hcyc n, contractionValue_eq_ctLevel P Φ D' C hcyc n, h]

end Congr

/-! ### Additivity in the level-`1` data -/

section Additive

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- `D` with the flavour-independent level-`1` fermion entries `x`. -/
@[expose] def atLevelOne (x : ℝ × ℝ × ℝ) : Counterterms F := D.withLevel 1 (fun _ => x) (D.d₃ 1)

/-- The factor of vertex `t` in the graded amplitude (G₃). -/
private noncomputable def vtxFactor {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) {N : ℕ} {κ : Fin N → Wick.VertexKind} (φ : Flavoring F κ)
    (g : Grading κ) (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) : ℂ :=
  let lv : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩
  let fl : F := if h : κ t = .photonCt then Φ.openLine else φ ⟨t, h⟩
  let c : ℝ := P.e ^ (2 * (lv + 1))
  Wick.vertexFactor P.e (c * D.d₁ fl lv) (c * D.d₂ fl lv) (c * D.dm fl lv)
    (c * D.d₃ lv) (Φ.mass fl) α β lor kψ kA t

private theorem vtxFactor_add {F : Type} (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F) {N : ℕ} {κ : Fin N → Wick.VertexKind} (φ : Flavoring F κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : CtVertex κ) (hk : κ t.1 ≠ .photonCt) (x y : ℝ × ℝ × ℝ) :
    vtxFactor P Φ (atLevelOne D (x + y)) φ (gOne κ) α β lor kψ kA t.1 =
      vtxFactor P Φ (atLevelOne D x) φ (gOne κ) α β lor kψ kA t.1 +
        vtxFactor P Φ (atLevelOne D y) φ (gOne κ) α β lor kψ kA t.1 := by
  have hn := t.2
  simp only [vtxFactor, hn, hk, ↓reduceDIte, gOne, atLevelOne, Counterterms.withLevel, ↓reduceIte,
    Prod.fst_add, Prod.snd_add]
  unfold Wick.vertexFactor
  split <;> rename_i h
  · exact (hn h).elim
  · push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact (hk h).elim

private theorem regulatedAmplitude_add {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (t₀ : CtVertex κ) (huniq : ∀ t : CtVertex κ, t = t₀)
    (hk : κ t₀.1 ≠ .photonCt) (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) (x y : ℝ × ℝ × ℝ) :
    regulatedAmplitude P Φ (atLevelOne D (x + y)) C (gOne κ) pIn kIn k αOut βIn μ =
      regulatedAmplitude P Φ (atLevelOne D x) C (gOne κ) pIn kIn k αOut βIn μ +
        regulatedAmplitude P Φ (atLevelOne D y) C (gOne κ) pIn kIn k αOut βIn μ := by
  unfold regulatedAmplitude
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_add]
  apply congrArg (_ * ·)
  unfold contractionAmplitude
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  let v := fun D' => vtxFactor P Φ D' φ (gOne κ) α β lor
    (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k)
  have hprod : ∏ t, v (atLevelOne D (x + y)) t =
      (∏ t, v (atLevelOne D x) t) + ∏ t, v (atLevelOne D y) t := by
    have hmem : t₀.1 ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.prod_erase_mul _ (v _) hmem, ← Finset.prod_erase_mul _ (v (atLevelOne D x)) hmem,
      ← Finset.prod_erase_mul _ (v (atLevelOne D y)) hmem]
    have hrest (D' D'' : Counterterms F) :
        ∏ t ∈ Finset.univ.erase t₀.1, v D' t = ∏ t ∈ Finset.univ.erase t₀.1, v D'' t := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have hg : κ t = .gauge := by
        by_contra hne
        exact (Finset.mem_erase.mp ht).1 (congrArg Subtype.val (huniq ⟨t, hne⟩))
      simp only [v, vtxFactor]
      rw [QED.GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t hg]
    rw [hrest (atLevelOne D (x + y)) (atLevelOne D x), hrest (atLevelOne D y) (atLevelOne D x),
      ← mul_add]
    exact congrArg (_ * ·) (vtxFactor_add P Φ D φ α β lor _ _ t₀ hk x y)
  simp only [← mul_add, ← add_mul]
  exact congrArg (fun z => _ * (z * _ * _)) hprod

/-- **The value of a graph with one level-`1` counterterm is additive in the level-`1` data.** -/
theorem clsVal_add_levelOne (hε : 0 < P.ε) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (h1 : IsOnePI C) (hE : QED.ThreeLoop.IsOpenLineOnly C)
    (t₀ : CtVertex κ) (huniq : ∀ t : CtVertex κ, t = t₀) (hk : κ t₀.1 ≠ .photonCt)
    (p' p : Fin 4 → ℝ) (μ : Fin 4) (x y : ℝ × ℝ × ℝ) :
    clsVal P Φ (atLevelOne D (x + y)) C (gOne _) p' p μ =
      clsVal P Φ (atLevelOne D x) C (gOne _) p' p μ +
        clsVal P Φ (atLevelOne D y) C (gOne _) p' p μ := by
  ext α β
  simp only [clsVal, Matrix.add_apply, Matrix.of_apply, contractionValue,
    regulatedAmplitude_add P Φ D C t₀ huniq hk, mul_add]
  exact TwoLoop.ClassLimit.jointEnergyFirstIntegral_add
    (SetELink.jointEnergyFirstIntegrable_openLine_graded P Φ _ _ hε hE h1.1 h1.2.1 _ _ _ _ _ _ _)
    (SetELink.jointEnergyFirstIntegrable_openLine_graded P Φ _ _ hε hE h1.1 h1.2.1 _ _ _ _ _ _ _)

/-- The value of the level-`1` graph `k` as an additive function of the level-`1` data. -/
@[expose] noncomputable def levelOneHom (hε : 0 < P.ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 5) :
    ℝ × ℝ × ℝ →+ Matrix (Fin 4) (Fin 4) ℂ :=
  AddMonoidHom.mk' (fun x => sVal P Φ (atLevelOne D x) p' p μ k) fun x y => by
    have h4 := fun R hR => repsE_props (N := 4) R hR
    have h3 := fun R hR => repsE_props (N := 3) R hR
    have e0 := h4 ⟨kS0, repS0, gOne _⟩ (by simp [repsE])
    have e1 := h4 ⟨kS1, repS1, gOne _⟩ (by simp [repsE])
    have e2 := h3 ⟨kS2, repS2, gOne _⟩ (by simp [repsE])
    have e3 := h3 ⟨kS3, repS3, gOne _⟩ (by simp [repsE])
    have e4 := h3 ⟨kS4, repS4, gOne _⟩ (by simp [repsE])
    fin_cases k
    · exact clsVal_add_levelOne P Φ D hε repS0 e0.1 e0.2.1 ⟨1, by decide⟩ (by decide) (by decide)
        p' p μ x y
    · exact clsVal_add_levelOne P Φ D hε repS1 e1.1 e1.2.1 ⟨2, by decide⟩ (by decide) (by decide)
        p' p μ x y
    · exact clsVal_add_levelOne P Φ D hε repS2 e2.1 e2.2.1 ⟨0, by decide⟩ (by decide) (by decide)
        p' p μ x y
    · exact clsVal_add_levelOne P Φ D hε repS3 e3.1 e3.2.1 ⟨1, by decide⟩ (by decide) (by decide)
        p' p μ x y
    · exact clsVal_add_levelOne P Φ D hε repS4 e4.1 e4.2.1 ⟨2, by decide⟩ (by decide) (by decide)
        p' p μ x y

theorem levelOneHom_apply (hε : 0 < P.ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 5)
    (x : ℝ × ℝ × ℝ) :
    levelOneHom P Φ D hε p' p μ k x = sVal P Φ (atLevelOne D x) p' p μ k := rfl

/-- The two line graphs read `(d₂, d_m)` and the three vertex graphs `d₁`. -/
theorem sVal_read (p' p : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 5) (x : ℝ × ℝ × ℝ) :
    sVal P Φ (atLevelOne D (if (k : ℕ) < 2 then (0, x.2) else (x.1, 0, 0))) p' p μ k =
      sVal P Φ (atLevelOne D x) p' p μ k := by
  have hF : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      (∀ t, κ t ≠ .gaugeCt) → clsVal P Φ (atLevelOne D (0, x.2)) C (gOne _) p' p μ =
        clsVal P Φ (atLevelOne D x) C (gOne _) p' p μ := by
    intro N κ C h
    ext α β
    simp only [clsVal, Matrix.of_apply]
    refine contractionValue_congr_read P Φ C _ (fun t ht => absurd ht (h t.1)) (fun t _ f => ?_) ?_
      _ _ _ _ _ _
    · simp [atLevelOne, Counterterms.withLevel, gOne]
    · rfl
  have hG : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      (∀ t, κ t ≠ .fermionCt) → clsVal P Φ (atLevelOne D (x.1, 0, 0)) C (gOne _) p' p μ =
        clsVal P Φ (atLevelOne D x) C (gOne _) p' p μ := by
    intro N κ C h
    ext α β
    simp only [clsVal, Matrix.of_apply]
    refine contractionValue_congr_read P Φ C _ (fun t _ f => ?_) (fun t ht => absurd ht (h t.1)) ?_
      _ _ _ _ _ _
    · simp [atLevelOne, Counterterms.withLevel, gOne]
    · rfl
  fin_cases k
  · exact hF repS0 (by decide)
  · exact hF repS1 (by decide)
  · exact hG repS2 (by decide)
  · exact hG repS3 (by decide)
  · exact hG repS4 (by decide)

/-- **A level-`1` graph is the sum of its values at the ten family shares.** -/
theorem sum_sVal_share (hε : 0 < P.ε) (x : InnerSplit) (p' p : Fin 4 → ℝ) (μ : Fin 4)
    (k : Fin 5) :
    ∑ f, sVal P Φ (atLevelOne D (x.share f k)) p' p μ k =
      sVal P Φ (atLevelOne D x.total) p' p μ k := by
  rw [← sVal_read P Φ D p' p μ k x.total, ← x.sum_share k]
  exact (map_sum (levelOneHom P Φ D hε p' p μ k) (fun f => x.share f k) Finset.univ).symm

end Additive

/-! ### The regrouping -/

/-- The level-`1` remainder read by the open line. -/
@[expose] def openRemainder {F : Type} (Φ : Lepton.Flavors F) (D : Counterterms F)
    (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (D.d₁ Φ.openLine 1 - s.1, D.d₂ Φ.openLine 1 - s.2.1, D.dm Φ.openLine 1 - s.2.2)

section Regroup

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F) (s : ℝ × ℝ × ℝ)

/-- Graphs without a level-`1` counterterm have the same value at `noLoopRemainder D s` and `D`. -/
theorem clsVal_noLoopRemainder {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Grading κ) (hg : ∀ t, g t ≠ 1) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    clsVal P Φ (QED.ThreeLoop.noLoopRemainder D s) C g p' p μ = clsVal P Φ D C g p' p μ := by
  ext α β
  simp only [clsVal, Matrix.of_apply]
  refine contractionValue_congr_read P Φ C g (fun t _ f => ?_) (fun t _ f => ?_) ?_ _ _ _ _ _ _
  · simp [QED.ThreeLoop.noLoopRemainder, Counterterms.withLevel, hg t]
  · simp [QED.ThreeLoop.noLoopRemainder, Counterterms.withLevel, hg t]
  · funext j
    simp only [QED.ThreeLoop.noLoopRemainder, Counterterms.withLevel]
    split_ifs with h
    · rw [h]
    · rfl

/-- The level-`1` graphs at `noLoopRemainder D s` read `openRemainder Φ D s`. -/
theorem sVal_noLoopRemainder (p' p : Fin 4 → ℝ) (μ : Fin 4) (k : Fin 5) :
    sVal P Φ (QED.ThreeLoop.noLoopRemainder D s) p' p μ k =
      sVal P Φ (atLevelOne D (openRemainder Φ D s)) p' p μ k := by
  have h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      (∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) →
      clsVal P Φ (QED.ThreeLoop.noLoopRemainder D s) C (gOne _) p' p μ =
        clsVal P Φ (atLevelOne D (openRemainder Φ D s)) C (gOne _) p' p μ := by
    intro N κ C hC
    ext α β
    simp only [clsVal, Matrix.of_apply]
    refine contractionValue_congr_openLine P Φ C hC 1 ?_ _ _ _ _ _ _
    simp [ctParamsLevel, QED.ThreeLoop.noLoopRemainder, atLevelOne, openRemainder,
      Counterterms.withLevel]
  fin_cases k
  · exact h repS0 cycle_repS0
  · exact h repS1 cycle_repS1
  · exact h repS2 cycle_repS2
  · exact h repS3 cycle_repS3
  · exact h repS4 cycle_repS4

/-- Summing the level-`0` counterterm graphs of the ten families gives each graph once. -/
theorem sum_famCt (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ f, famCt P Φ D f p' p μ =
      (∑ s, ∑ j, ∑ l, clsVal P Φ D (seTwoF s j l) 0 p' p μ) +
      (∑ s, ∑ j, ∑ v, clsVal P Φ D (seTwoG s j v) 0 p' p μ) +
      (∑ m, clsVal P Φ D (seOneFF m) 0 p' p μ) +
      (∑ v, ∑ l, clsVal P Φ D (seOneGF v l) 0 p' p μ) +
      ∑ v, clsVal P Φ D (seOneGG v) 0 p' p μ := by
  have h1 : ∀ {ι : Type} [Fintype ι] (a : ι → Fin 10) (X : ι → Matrix (Fin 4) (Fin 4) ℂ),
      ∑ f, ∑ i, (if a i = f then X i else 0) = ∑ i, X i := by
    intro ι _ a X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]; simp
  have h2 : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → ι' → Fin 10)
      (X : ι → ι' → Matrix (Fin 4) (Fin 4) ℂ),
      ∑ f, ∑ i, ∑ i', (if a i i' = f then X i i' else 0) = ∑ i, ∑ i', X i i' := by
    intro ι ι' _ _ a X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => h1 (a i) (X i)
  have h3 : ∀ {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
      (a : ι → ι' → ι'' → Fin 10) (X : ι → ι' → ι'' → Matrix (Fin 4) (Fin 4) ℂ),
      ∑ f, ∑ i, ∑ i', ∑ i'', (if a i i' i'' = f then X i i' i'' else 0) =
        ∑ i, ∑ i', ∑ i'', X i i' i'' := by
    intro ι ι' ι'' _ _ _ a X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => h2 (a i) (X i)
  simp only [famCt, Finset.sum_add_distrib]
  rw [h3 (fun s j l => (parTwoF s j l).1), h3 (fun s j v => (parTwoG s j v).1),
    h1 (fun m => (parOneFF m).1), h2 (fun v l => (parOneGF v l).1), h1 (fun v => (parOneGG v).1)]

/-- **(B1) The set (e) vertex is the sum of the ten family vertices and the level-`2` tree**, at
`ε > 0`, for every split `x` whose total is the level-`1` remainder of the open line. -/
theorem familyVertex_setE_eq_families (hε : 0 < P.ε) (x : InnerSplit)
    (hx : x.total = openRemainder Φ D s) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex P Φ (QED.ThreeLoop.noLoopRemainder D s)
        (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsOpenLineOnly C) 7 p' p μ =
      ∑ f, famVertex P Φ D x f p' p μ + treeVertex P Φ D p' p μ := by
  have hR : ∑ f, famVertex P Φ D x f p' p μ + treeVertex P Φ D p' p μ =
      (1 / I) • (∑ f, famDiag P Φ D f p' p μ + ∑ f, famCt P Φ D f p' p μ +
        ∑ k, sVal P Φ (QED.ThreeLoop.noLoopRemainder D s) p' p μ k +
        clsVal P Φ D seTree (seLevelTwo _) p' p μ) := by
    have hL : ∑ f, famLevelOne P Φ D x f p' p μ =
        ∑ k, sVal P Φ (QED.ThreeLoop.noLoopRemainder D s) p' p μ k := by
      simp only [famLevelOne]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sVal_noLoopRemainder, ← hx]
      exact sum_sVal_share P Φ D hε x p' p μ k
    simp only [famVertex, treeVertex, ← Finset.smul_sum, Finset.sum_add_distrib, hL, smul_add]
  rw [hR, sum_famCt, familyVertex_setE_eq_classes]
  have h0 : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ),
      clsVal P Φ D C 0 p' p μ = clsVal P Φ (QED.ThreeLoop.noLoopRemainder D s) C 0 p' p μ :=
    fun C => (clsVal_noLoopRemainder P Φ D s C 0 (fun _ => zero_ne_one) p' p μ).symm
  have h2 : clsVal P Φ D seTree (seLevelTwo _) p' p μ =
      clsVal P Φ (QED.ThreeLoop.noLoopRemainder D s) seTree (seLevelTwo _) p' p μ :=
    (clsVal_noLoopRemainder P Φ D s seTree _ (fun _ => by simp [seLevelTwo]) p' p μ).symm
  simp only [famDiag, h0, h2, sVal, Fin.sum_univ_five, Matrix.cons_val]
  ext α β
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    clsVal]
  ring

end Regroup

end QED.ChainProof.SetEFixed

end
