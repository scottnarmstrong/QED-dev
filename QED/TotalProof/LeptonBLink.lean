/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCFinal
public import QED.ChainProof.HCAssembly
public import QED.ChainProof.HCClasses
public import QED.ChainProof.HCCovConj
public import QED.ChainProof.HCLinks
public import QED.Frozen.VPChain.JointEnergyFirstIntegrableVertexChainTwo
public import QED.LeptonProof.HMAssemblyAux
public import QED.TotalProof.LeptonBAmp

/-!
# Set (b) with `n` heavy leptons: the fixed-regulator link

The chain vertex at the multi-lepton flavours is a finite linear combination of chain vertices of
the electron model at parameter sets with one regulator pair (`vertexChain_eq_sum`), so the
electron's fixed link (`chainFixedLink`) gives the fixed link of the multi-lepton vertex with the
same combination of values (`fixedLink_leptonFlavors`).
-/

@[expose] public section

open Complex Matrix Filter Topology
open scoped Real
open QED.WickModel (Params Contraction)
open QED.Lepton (Flavors HeavyLepton leptonFlavors contractionValue₂ regulatedAmplitude₂)
open QED.ChainProof (chainFlavors ChainAdmissible chainRegMass)
open QED.ChainProof.Enum

namespace QED.TotalProof.LeptonB

/-! ### The electron's fixed link -/

/-- **The fixed link of the electron's set (b) chain proof**, at every admissible parameter
set. -/
theorem chainFixedLink : QED.ChainProof.ChainFixedLink := by
  have hE := QED.ChainProof.chainExistsLink_of_classes QED.ChainProof.chainClassDecomposition
    QED.ChainProof.chainClassLinks.1
  have hC := QED.ChainProof.chainCovLink_of_classes QED.ChainProof.chainClassDecomposition
    QED.ChainProof.chainClassLinks.1 QED.ChainProof.chainClassLinks.2.1
  exact QED.ChainProof.chainFixedLink_of_links
    (QED.ChainProof.chainLimitLink_of hE hC
      (QED.ChainProof.Conj.chainMirrorLink_of_exists_cov hE hC))
    (QED.ChainProof.chainPauliLink_of hE hC QED.ChainProof.chainClassLinks.2.2)

/-! ### The combination of the chain vertices -/

variable {n : ℕ} {B : Params} {H : Fin n → HeavyLepton}

theorem base_with_ε (hB : Base B H) (ε : ℝ) : Base { B with ε := ε } H :=
  ⟨hB.hm, hB.hmγ, hB.hΛ, hB.he, hB.hmγΛ, hB.hmγm, hB.hM₁, hB.hM₂, hB.hPV₁, hB.hPV₂, hB.hH,
    hB.hH₁, hB.hH₂, hB.hHPV₁, hB.hHPV₂⟩

theorem setQ_with_ε (B : Params) (H : Fin n → HeavyLepton) (ε : ℝ) (i : Idx n) :
    setQ { B with ε := ε } H i = { setQ B H i with ε := ε } := by
  obtain ⟨a, b, k⟩ := i
  fin_cases k
  · change t1Set { B with ε := ε } (atomMass B H a)
      (if atomMass B H a = atomMass B H b then auxX B H else atomMass B H b) =
      { t1Set B (atomMass B H a)
          (if atomMass B H a = atomMass B H b then auxX B H else atomMass B H b) with ε := ε }
    rfl
  · rfl
  · rfl

theorem setLam_with_ε (B : Params) (H : Fin n → HeavyLepton) (ε : ℝ) (i : Idx n) :
    setLam { B with ε := ε } H i = setLam B H i := by
  have h1 : atomMass { B with ε := ε } H = atomMass B H := rfl
  have h2 : auxX { B with ε := ε } H = auxX B H := rfl
  have h3 : atomWeight { B with ε := ε } H = atomWeight B H := rfl
  simp only [setLam, h1, h2, h3]

/-- Every set of the combination is `B` with a regulator pair and its own counterterm. -/
theorem setQ_eq (B : Params) (H : Fin n → HeavyLepton) (i : Idx n) :
    ∃ M Y : ℝ, setQ B H i = t1Set B M Y := by
  obtain ⟨a, b, k⟩ := i
  fin_cases k <;> exact ⟨_, _, rfl⟩

theorem amp_setQ {F : Type} [Fintype F] [DecidableEq F] (Φ : Flavors F) (B : Params)
    (H : Fin n → HeavyLepton) (i : Idx n) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 1 κ) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : QED.WickModel.Line C → Fin 4 → ℝ) (α β μ : Fin 1 → Fin 4) :
    regulatedAmplitude₂ (setQ B H i) Φ C pIn kIn k α β μ =
      regulatedAmplitude₂ { B with δ₃ := (setQ B H i).δ₃ } Φ C pIn kIn k α β μ := by
  obtain ⟨M, Y, h⟩ := setQ_eq B H i
  rw [h]
  rfl

theorem setQ_fields (B : Params) (H : Fin n → HeavyLepton) (i : Idx n) :
    (setQ B H i).m = B.m ∧ (setQ B H i).e = B.e ∧ (setQ B H i).mγ = B.mγ ∧
      (setQ B H i).Λ = B.Λ ∧ (setQ B H i).ε = B.ε ∧
      (setQ B H i).δ₃ = dOf B.e (chainFlavors (setQ B H i)) := by
  obtain ⟨M, Y, h⟩ := setQ_eq B H i
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, t1Set_δ₃ B M Y⟩

theorem integrand_eq_sum (hB : Base B H) (hδ : B.δ₃ = dOf B.e (leptonFlavors B H))
    {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : QED.WickModel.Line C → Fin 4 → ℝ) (α β μ : Fin 1 → Fin 4)
    (hQ : IsQuad B C pIn kIn k α β μ) :
    regulatedAmplitude₂ B (leptonFlavors B H) C pIn kIn k α β μ =
      ∑ i, (setLam B H i : ℂ) *
        regulatedAmplitude₂ (setQ B H i) (chainFlavors (setQ B H i)) C pIn kIn k α β μ := by
  obtain ⟨K, hK⟩ := hQ
  have h0 : regulatedAmplitude₂ B (leptonFlavors B H) C pIn kIn k α β μ =
      loopBil (leptonFlavors B H) K := by
    have := hK _ (leptonFlavors B H) rfl
    rwa [← hδ] at this
  rw [h0, sum_loopBil hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, -, -, -, -, h2⟩ := setQ_fields B H i
  rw [Complex.real_smul, amp_setQ, h2, hK _ (chainFlavors (setQ B H i)) h1]

/-- The value of a chain representative is the combination of its values at the sets `setQ`. -/
theorem contractionValue₂_eq_sum (hB : Base B H) (hε : 0 < B.ε)
    (hδ : B.δ₃ = dOf B.e (leptonFlavors B H)) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 1 κ} (hC : QED.VPChain.IsVPChain 2 C)
    (hQ : ∀ pIn kIn k α β μ, IsQuad B C pIn kIn k α β μ) {pOut pIn kIn : Fin 1 → Fin 4 → ℝ}
    (hmom : pOut 0 = pIn 0 + kIn 0) (α β μ : Fin 1 → Fin 4) :
    contractionValue₂ B (leptonFlavors B H) C pOut pIn kIn α β μ =
      ∑ i, (setLam B H i : ℂ) *
        contractionValue₂ (setQ B H i) (chainFlavors (setQ B H i)) C pOut pIn kIn α β μ := by
  unfold contractionValue₂
  set c : ℂ := (((2 * Real.pi) ^ (4 * QED.WickModel.loopCount C) : ℝ) : ℂ)⁻¹
  have hint : ∀ i, QED.TwoLoop.jointEnergyFirstIntegrable (QED.WickModel.loopCount C) fun ℓ =>
      c * regulatedAmplitude₂ (setQ B H i) (chainFlavors (setQ B H i)) C pIn kIn
        (QED.WickModel.lineMomentum₂ C pOut pIn kIn ℓ) α β μ := by
    intro i
    have hA := admissible_setQ hB i
    have hε' : 0 < (setQ B H i).ε := by
      rw [(setQ_fields B H i).2.2.2.2.1]
      exact hε
    exact QED.VPChain.jointEnergyFirstIntegrable_vertexChain_two (setQ B H i) hε' hA.hPV₁
      hA.hPV₂ C hC hmom α β μ
  have e : (fun ℓ : Fin (QED.WickModel.loopCount C) → Fin 4 → ℝ =>
      c * regulatedAmplitude₂ B (leptonFlavors B H) C pIn kIn
        (QED.WickModel.lineMomentum₂ C pOut pIn kIn ℓ) α β μ) = fun ℓ =>
      ∑ i, (setLam B H i : ℂ) * (c * regulatedAmplitude₂ (setQ B H i)
        (chainFlavors (setQ B H i)) C pIn kIn
          (QED.WickModel.lineMomentum₂ C pOut pIn kIn ℓ) α β μ) := by
    funext ℓ
    rw [integrand_eq_sum hB hδ _ _ _ _ _ _ (hQ _ _ _ _ _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, QED.Lepton.Proof.HM.jointIntegral_sum _ fun i _ =>
    QED.Lepton.Proof.HM.jointIntegrable_const_mul _ (hint i)]
  exact Finset.sum_congr rfl fun i _ => QED.Lepton.Proof.HM.jointIntegral_const_mul _ _

theorem isVPChain_of_mem {N : ℕ} (R : Rep N) (hR : R ∈ repsOf N) :
    QED.VPChain.IsVPChain 2 R.rep := by
  have h := (repsOf_props R hR).2.1
  exact ⟨R.wit.a, R.wit.b, R.wit.c, R.wit.sb, R.wit.src, R.wit.dst, (chainBody_iff 2 _ _).1 h⟩

/-- **The chain vertex at the multi-lepton flavours is the combination of electron chain
vertices.** -/
theorem vertexChain_eq_sum (hB : Base B H) (hε : 0 < B.ε)
    (hδ : B.δ₃ = dOf B.e (leptonFlavors B H)) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    QED.VPChain.vertexChain 2 B (leptonFlavors B H) p' p μ =
      ∑ i, (setLam B H i : ℂ) •
        QED.VPChain.vertexChain 2 (setQ B H i) (chainFlavors (setQ B H i)) p' p μ := by
  have hBB : QED.VPChain.IsVPChain 2 repBB := by
    exact ⟨_, _, _, _, _, _, (chainBody_iff 2 _ _).1 chainBody_repBB⟩
  have hBD : ∀ s, QED.VPChain.IsVPChain 2 (repBD s) := fun s =>
    ⟨_, _, _, _, _, _, (chainBody_iff 2 _ _).1 (chainBody_repBD s)⟩
  have hDB : ∀ s, QED.VPChain.IsVPChain 2 (repDB s) := fun s =>
    ⟨_, _, _, _, _, _, (chainBody_iff 2 _ _).1 (chainBody_repDB s)⟩
  have hDD : ∀ s₀ s₁, QED.VPChain.IsVPChain 2 (repDD s₀ s₁) := fun s₀ s₁ =>
    ⟨_, _, _, _, _, _, (chainBody_iff 2 _ _).1 (chainBody_repDD s₀ s₁)⟩
  have hmom : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 + (fun _ : Fin 1 => p' - p) 0 := by
    simp
  ext α β
  have key := fun {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
      (hC : QED.VPChain.IsVPChain 2 C)
      (hQ : ∀ pIn kIn k a b c, IsQuad B C pIn kIn k a b c) =>
    contractionValue₂_eq_sum hB hε hδ hC hQ (pOut := fun _ => p') (pIn := fun _ => p)
      (kIn := fun _ => p' - p) hmom (fun _ => α) (fun _ => β) (fun _ => μ)
  have VBB := key hBB (fun pIn kIn k a b c =>
    isQuad_repBB B pIn kIn k a b c)
  have VBD := fun s => key (hBD s) (fun pIn kIn k a b c =>
    isQuad_of_hasLoop B pIn kIn k a b c (simple_repBD s).1 (simple_repBD s).2
      (by decide : ctCount kBD = 1))
  have VDB := fun s => key (hDB s) (fun pIn kIn k a b c =>
    isQuad_of_hasLoop B pIn kIn k a b c (simple_repDB s).1 (simple_repDB s).2
      (by decide : ctCount kDB = 1))
  have VDD := fun s₀ s₁ => key (hDD s₀ s₁)
    (fun pIn kIn k a b c => isQuad_of_not_hasLoop B pIn kIn k a b c (simple_repDD s₀ s₁).1
      (simple_repDD s₀ s₁).2 (by decide : ctCount kDD = 2))
  rw [vertexChain_two_eq_classes_flavors]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [vertexChain_two_eq_classes_flavors, Matrix.of_apply]
  rw [VBB, VBD 0, VBD 1, VDB 0, VDB 1, VDD 0 0, VDD 0 1, VDD 1 0, VDD 1 1]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The fixed link -/

/-- The combination of the electron values. -/
noncomputable def combValue (B : Params) (H : Fin n → HeavyLepton) : ℝ :=
  ∑ i, setLam B H i *
    chainRegMass B.m B.mγ B.Λ (setQ B H i).M₁ (setQ B H i).M₂

/-- **The fixed link of the multi-lepton chain vertex.** At fixed regulators, near `q² = 0⁺`
the chain vertex has a limit and the Pauli coefficient of every limit is within `η` of
`combValue`. -/
theorem fixedLink_leptonFlavors (hB : Base B H) (hδ : B.δ₃ = dOf B.e (leptonFlavors B H)) :
    ∀ η : ℝ, 0 < η → ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -B.m ^ 2 →
      Minkowski.dot p p = -B.m ^ 2 → 0 < p' 0 → 0 < p 0 →
      0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
      (∃ V, QED.VPChain.IsVertexChainLimit 2 B (leptonFlavors B H) p' p V) ∧
      ∀ V, QED.VPChain.IsVertexChainLimit 2 B (leptonFlavors B H) p' p V →
        (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair B.e B.m p' p V F) ∧
        ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair B.e B.m p' p V F →
          ‖64 * (π : ℂ) ^ 6 * F.2 / (B.e : ℂ) ^ 6 - (combValue B H : ℂ)‖ < η := by
  intro η hη
  set S : ℝ := ∑ i, |setLam B H i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  set η' := η / (S + 1) with hη'def
  have hη' : 0 < η' := div_pos hη (by linarith)
  have hfix := fun i => chainFixedLink (setQ B H i) (admissible_setQ hB i) η' hη'
  choose q hq hq' using hfix
  have hne : (Finset.univ : Finset (Idx n)).Nonempty := ⟨(.inl 0, .inl 0, 0), Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne q, (Finset.lt_inf'_iff _).2 fun i _ => hq i,
    fun p' p hp' hp hp0' hp0 hqq hsmall => ?_⟩
  have hi : ∀ i, (∃ V, QED.VPChain.IsVertexChainLimit 2 (setQ B H i)
      (chainFlavors (setQ B H i)) p' p V) ∧
      ∀ V, QED.VPChain.IsVertexChainLimit 2 (setQ B H i) (chainFlavors (setQ B H i)) p' p V →
        (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair (setQ B H i).e (setQ B H i).m p' p V F) ∧
        ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair (setQ B H i).e (setQ B H i).m p' p V F →
          ‖64 * (π : ℂ) ^ 6 * F.2 / ((setQ B H i).e : ℂ) ^ 6 -
            (chainRegMass (setQ B H i).m (setQ B H i).mγ (setQ B H i).Λ (setQ B H i).M₁
              (setQ B H i).M₂ : ℂ)‖ < η' := by
    intro i
    obtain ⟨hm, -⟩ := setQ_fields B H i
    refine hq' i p' p ?_ ?_ hp0' hp0 hqq (hsmall.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
    · rw [hm]; exact hp'
    · rw [hm]; exact hp
  choose W hW using fun i => (hi i).1
  have hF := fun i => ((hi i).2 (W i) (hW i)).1
  choose F hF using hF
  have hFm : ∀ i, QED.OneLoop.IsFormFactorPair B.e B.m p' p (W i) (F i) := fun i => by
    obtain ⟨hm, he, -⟩ := setQ_fields B H i
    have := hF i
    rwa [hm, he] at this
  have hbound : ∀ i, ‖64 * (π : ℂ) ^ 6 * (F i).2 / (B.e : ℂ) ^ 6 -
      (chainRegMass B.m B.mγ B.Λ (setQ B H i).M₁ (setQ B H i).M₂ : ℂ)‖ < η' := fun i => by
    obtain ⟨hm, he, hmγ, hΛ, -⟩ := setQ_fields B H i
    have := ((hi i).2 (W i) (hW i)).2 (F i) (hF i)
    rwa [hm, he, hmγ, hΛ] at this
  set V₀ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ∑ i, (setLam B H i : ℂ) • W i with hV₀
  have hlim : QED.VPChain.IsVertexChainLimit 2 B (leptonFlavors B H) p' p V₀ := by
    intro μ a b
    have hsum : Tendsto (fun ε => ∑ i, (setLam B H i : ℂ) *
        QED.VPChain.vertexChain 2 { setQ B H i with ε := ε } (chainFlavors (setQ B H i))
          p' p μ a b) (𝓝[>] 0) (𝓝 (V₀ μ a b)) := by
      have : V₀ μ a b = ∑ i, (setLam B H i : ℂ) * W i μ a b := by
        simp only [hV₀, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
      rw [this]
      exact tendsto_finsetSum _ fun i _ => (hW i μ a b).const_mul _
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h := vertexChain_eq_sum (base_with_ε hB ε) hε hδ p' p μ
    have hL : leptonFlavors { B with ε := ε } H = leptonFlavors B H := rfl
    rw [hL] at h
    rw [h]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF : chainFlavors (setQ { B with ε := ε } H i) = chainFlavors (setQ B H i) := by
      rw [setQ_with_ε B H ε]
    rw [hF, setLam_with_ε B H ε, setQ_with_ε B H ε]
  refine ⟨⟨V₀, hlim⟩, fun V hV => ?_⟩
  have hVeq : V = V₀ := by
    funext μ
    ext a b
    exact tendsto_nhds_unique (hV μ a b) (hlim μ a b)
  have hpair : QED.OneLoop.IsFormFactorPair B.e B.m p' p V (∑ i, (setLam B H i : ℂ) • F i) := by
    rw [hVeq]
    exact QED.Lepton.Proof.HM.isFormFactorPair_sum Finset.univ fun i _ =>
      QED.Lepton.Proof.HM.isFormFactorPair_smul _ (hFm i)
  refine ⟨⟨_, hpair⟩, fun G hG => ?_⟩
  have huniq : ∀ G : ℂ × ℂ, QED.OneLoop.IsFormFactorPair B.e B.m p' p V G →
      G.2 = QED.OneLoop.formFactorProj₂ B.e B.m p' p V := fun G hG => by
    rw [QED.OneLoop.eq_formFactorProj_of_isFormFactorPair hB.he hB.hm.ne' hp' hp hqq hG]
  have hG2 : G.2 = ∑ i, (setLam B H i : ℂ) * (F i).2 := by
    rw [huniq G hG, ← huniq _ hpair]
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  have e : 64 * (π : ℂ) ^ 6 * G.2 / (B.e : ℂ) ^ 6 - (combValue B H : ℂ) =
      ∑ i, (setLam B H i : ℂ) * (64 * (π : ℂ) ^ 6 * (F i).2 / (B.e : ℂ) ^ 6 -
        (chainRegMass B.m B.mγ B.Λ (setQ B H i).M₁ (setQ B H i).M₂ : ℂ)) := by
    rw [hG2, combValue, ofReal_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [e]
  have hle : ‖∑ i, (setLam B H i : ℂ) * (64 * (π : ℂ) ^ 6 * (F i).2 / (B.e : ℂ) ^ 6 -
      (chainRegMass B.m B.mγ B.Λ (setQ B H i).M₁ (setQ B H i).M₂ : ℂ))‖ ≤ S * η' := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound i).le (abs_nonneg _)
  refine hle.trans_lt ?_
  rw [hη'def, mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

end QED.TotalProof.LeptonB

end
