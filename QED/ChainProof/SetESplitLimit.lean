/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetESplitShell
public import QED.ChainProof.SetCLinkSEInput
public import QED.ChainProof.SetCLinkVInput

/-!
# Set (e): each inner class has its own `ε → 0⁺` limit and its own share

Helper for the level-`1` split (packet P8). The Stage 2 limits are proved contraction by
contraction, so no limit of an inner class has to be assumed:

* `exists_se`: the inner self-energy class `s` has a covariant, differentiable, real limit near the
  shell, hence one pair `(δ₂, δ_m)` puts it on shell;
* `exists_vtx`: the inner vertex class `(s, j)` at `p' = p` has a covariant, real limit, hence one
  `δ₁` normalizes its charge;
* **`existsUnique_isInnerSplit`**: the split `IsInnerSplit P Φ D x` exists and is unique, for every
  counterterm data `D`.
-/

@[expose] public section

open Complex Filter Topology Matrix

namespace QED.ChainProof.SetESplit

open QED.Graded QED.GradedProof
open QED.WickModel (Params Contraction IsOnePI)
open QED.TwoLoop.Enumeration QED.TwoLoop.Relabel
open QED.TwoLoop.LimitCovariance (IsSpinLift classLimitV ctLimitV)
open QED.Dirac (vecAct)

/-! ### The self-energy classes -/

/-- The three limit properties of a self-energy family used by `exists_isShellZero`, with `♯`-phase
`-1` (before the factor `1/i`). -/
def HasGoodLim (T : ℝ) (G : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ) : Prop :=
  SE2.HasSEForm T G ∧ SE2.HasSEFormD T G ∧ SE2Real.HasSharpLim T (-1) G

theorem HasGoodLim.add {T : ℝ} {G H : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ}
    (hG : HasGoodLim T G) (hH : HasGoodLim T H) :
    HasGoodLim T fun ε p α β => G ε p α β + H ε p α β :=
  ⟨hG.1.add hH.1, hG.2.1.add hH.2.1, hG.2.2.add hH.2.2⟩

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F) (m₀ : ℝ) (hm₀ : 0 < m₀) (hmass : ∀ g, m₀ ≤ Φ.mass g)
  (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hPV₁ : ∑ g, Φ.coeff g = 0)
  (hPV₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0)
include hm₀ hmass hmγ hΛ hPV₁ hPV₂

theorem hasGoodLim_seVal {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (h4 : ∑ t, (κ t).order = 4) (C : Contraction 1 0 κ) (hC : IsOnePI C) :
    HasGoodLim (Φ.mass Φ.openLine + min (min P.mγ P.Λ) (2 * m₀)) fun ε p α β =>
      seVal { P with ε := ε } Φ D C p α β :=
  ⟨SE2.hasSEForm_zero (fun C h4 hC => SE2.classForm_of_order_four SE2.classForm_repR
      SE2.classForm_repX SE2.classForm_repV SE2.classForm_repF SE2.classForm_repP0
      SE2.classForm_repP1 SE2.classForm_repC1 SE2.classForm_repC2 h4 C hC) P Φ D Φ.openLine m₀
      hm₀ hmass hmγ hΛ hPV₁ hPV₂ h4 C hC,
    SE2.hasSEFormD_zero (fun C h4 hC => SE2.classFormD_of_order_four SE2.classFormD_repR
      SE2.classFormD_repX SE2.classFormD_repV SE2.classFormD_repF SE2.classFormD_repP0
      SE2.classFormD_repP1 SE2.classFormD_repC1 SE2.classFormD_repC2 h4 C hC) P Φ D Φ.openLine
      m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂ h4 C hC,
    SE2Real.hasSharpLim_zero (fun C h4 hC => SE2Real.classSharp_of_order_four
      SE2Real.classSharp_repR SE2Real.classSharp_repX SE2Real.classSharp_repV
      SE2Real.classSharp_repF SE2Real.classSharp_repP0 SE2Real.classSharp_repP1
      SE2Real.classSharp_repC1 SE2Real.classSharp_repC2 h4 C hC) P Φ D Φ.openLine m₀ hm₀ hmass
      hmγ hΛ hPV₁ hPV₂ h4 C hC⟩

/-- **One real tree term puts the inner self-energy class `s` on shell.** -/
theorem exists_se (s : Fin 2) : ∃ a b : ℝ, IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
    innerSE { P with ε := ε } Φ D s p α β - treeMat (Φ.mass Φ.openLine) a b p α β := by
  have hM : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  have hr : 0 < min (min P.mγ P.Λ) (2 * m₀) := lt_min (lt_min hmγ hΛ) (by linarith)
  have hV := fun {N : ℕ} {κ : Fin N → Wick.VertexKind} (h4 : ∑ t, (κ t).order = 4)
    (C : Contraction 1 0 κ) (hC : IsOnePI C) =>
    hasGoodLim_seVal P Φ D m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂ h4 C hC
  have key : ∀ G : ℝ → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℂ,
      HasGoodLim (Φ.mass Φ.openLine + min (min P.mγ P.Λ) (2 * m₀)) G →
      ∃ a b : ℝ, IsShellZero (Φ.mass Φ.openLine) fun ε p α β =>
        (1 / I) * G ε p α β - treeMat (Φ.mass Φ.openLine) a b p α β := by
    intro G hG
    have h3 := hG.2.2.mul_inv_I
    rw [neg_neg] at h3
    exact exists_isShellZero hM hr (hG.1.const_mul _) (hG.2.1.const_mul _) h3
  fin_cases s
  · exact key _ (((hV (by decide) _ SE2.repX_isOnePI).add (hV (by decide) _ SE2.repC1_isOnePI)).add
      (hV (by decide) _ SE2.repC2_isOnePI))
  · exact key _ ((hV (by decide) _ SE2.repR_isOnePI).add (hV (by decide) _ SE2.repF_isOnePI))

end Main

/-! ### The vertex classes -/

/-- The limit of the vertex class `(s, j)` at `p' = p` and T1 parameters `S`. -/
noncomputable def vtxLim (s : Fin 2) (j : Fin 3) (S : Params) (p : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ => (1 / I) • (classLimitV (innerRep s j) S p p μ +
    (innerCt s j).elim 0 fun c => ctLimitV c S p p μ)

/-- The vertex class `(s, j)` at `p' = p` and T1 parameters `S`. -/
noncomputable def vtxT1 (s : Fin 2) (j : Fin 3) (S : Params) (p : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => (1 / I) *
    (QED.WickModel.contractionValue₂ S (innerRep s j).rep (fun _ => p) (fun _ => p)
        (fun _ => p - p) (fun _ => α) (fun _ => β) (fun _ => μ) +
      (innerCt s j).elim 0 fun c => QED.WickModel.contractionValue₂ S c.rep (fun _ => p)
        (fun _ => p) (fun _ => p - p) (fun _ => α) (fun _ => β) (fun _ => μ))

theorem innerRep_nonFurry : ∀ s j, innerRep s j ∈ TwoLoop.Furry.nonFurry := by decide

theorem innerRep_open : ∀ s j, innerRep s j ∈ TwoLoop.ClassIntegrable.openClasses := by decide

section Lim

variable {m₀ : ℝ} {S : Params} (h : V5Zero.Adm m₀ S) {p : Fin 4 → ℝ}
  (hp : Minkowski.dot p p = -S.m ^ 2) (hp0 : 0 < p 0) (s : Fin 2) (j : Fin 3)
include h hp hp0

theorem tendsto_vtxT1 (μ : Fin 4) :
    Tendsto (fun ε : ℝ => vtxT1 s j { S with ε := ε } p μ) (𝓝[>] 0) (𝓝 (vtxLim s j S p μ)) := by
  have hmom : (fun _ : Fin 1 => p) 0 = (fun _ : Fin 1 => p) 0 + (fun _ : Fin 1 => p - p) 0 := by
    simp
  have hq := (V5Zero.dot_sub_self p).ge
  have hm : 0 < S.m := h.hm₀.trans_le h.hm
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have h5 := tendsto_nhds_limUnder (V5Zero.Lim.exists_tendsto_contractionValue₂_nonFurry
    (innerRep_nonFurry s j) S h.hm₀ h.hm h.hmγ h.hΛ h.hM₁ h.hM₂ h.hc₁ h.hc₂
    (pOut := fun _ => p) (pIn := fun _ => p) (kIn := fun _ => p - p) hmom hp hp hq
    (fun _ => a) (fun _ => b) (fun _ => μ))
  have hc := fun c : CtClass => tendsto_nhds_limUnder
    (TwoLoop.CountertermLimit.exists_tendsto_contractionValue₂_ctClass
      c S hm h.hmγ h.hΛ (pOut := fun _ => p) (pIn := fun _ => p) (kIn := fun _ => p - p)
      hmom hp hp hp0 hp0 hq (fun _ => a) (fun _ => b) (fun _ => μ))
  unfold vtxT1 vtxLim
  cases innerCt s j with
  | none =>
    simp only [Option.elim_none, add_zero]
    exact h5.const_mul (1 / I)
  | some c =>
    simp only [Option.elim_some]
    exact (h5.add (hc c)).const_mul (1 / I)

theorem sharp_vtxLim (μ : Fin 4) : SE2Real.sharp (vtxLim s j S p μ) = vtxLim s j S p μ := by
  have hm : 0 < S.m := h.hm₀.trans_le h.hm
  have hq := (V5Zero.dot_sub_self p).ge
  have hconj : starRingEnd ℂ (1 / I) = -(1 / I) := by
    rw [map_div₀, map_one, Complex.conj_I, div_neg]
  have h5 := V5Zero.Sharp.sharp_classLimitV (innerRep_open s j) S hm h.hmγ h.hΛ hp hp hq μ
  unfold vtxLim
  cases innerCt s j with
  | none =>
    simp only [Option.elim_none, add_zero]
    rw [SE2Real.sharp_smul, hconj, h5, smul_neg, neg_smul, neg_neg]
  | some c =>
    simp only [Option.elim_some]
    rw [SE2Real.sharp_smul, hconj, SE2Real.sharp_add, h5,
      V5Zero.Sharp.sharp_ctLimitV _ S hm h.hmγ h.hΛ hp hp hp0 hp0 hq μ, ← neg_add, smul_neg,
      neg_smul, neg_neg]

theorem cov_vtxLim {L : Matrix (Fin 4) (Fin 4) ℝ} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hL : IsSpinLift L A B) (hLp0 : 0 < (L *ᵥ p) 0) (μ : Fin 4) :
    A * vtxLim s j S (L *ᵥ p) μ * B = vecAct L (vtxLim s j S p) μ := by
  have hm : 0 < S.m := h.hm₀.trans_le h.hm
  have hq := (V5Zero.dot_sub_self p).ge
  have h5 := QED.TwoLoop.ReflCovariance.classLimitV_map (innerRep_open s j) S hm h.hmγ h.hΛ hL hp hp
    hq μ
  unfold vtxLim
  cases innerCt s j with
  | none =>
    simp only [Option.elim_none, add_zero]
    rw [QED.Dirac.vecAct_smul, Matrix.mul_smul, Matrix.smul_mul, h5]
  | some c =>
    simp only [Option.elim_some]
    rw [QED.Dirac.vecAct_smul, QED.Dirac.vecAct_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, h5,
      TwoLoop.PauliZero.ctLimitV_map c S hm h.hmγ h.hΛ hL hp hp hp0 hp0 hLp0 hLp0 hq μ]

end Lim

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Counterterms F) (m₀ : ℝ) (hm₀ : 0 < m₀) (hmass : ∀ g, m₀ ≤ Φ.mass g)
  (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hPV₁ : ∑ g, Φ.coeff g = 0)
  (hPV₂ : ∑ g, Φ.coeff g * Φ.mass g ^ 2 = 0)
include hm₀ hmass hmγ hΛ hPV₁ hPV₂

/-- **One real tree term normalizes the charge of the inner vertex class `(s, j)`.** -/
theorem exists_vtx (s : Fin 2) (j : Fin 3) :
    ∃ a : ℝ, IsChargeZero (Φ.mass Φ.openLine) fun ε p μ =>
      innerVtx { P with ε := ε } Φ D s j p p μ + (a : ℂ) • Dirac.gamma μ := by
  classical
  set Q := GEx2.vParams P Φ D Φ.openLine with hQ
  obtain ⟨X, -, hmX, -, -, -, hXm, hX⟩ := V5Zero.Split.exists_aux Q.m Φ.mass
  let S : Option F → Params := fun k =>
    k.elim (V5Zero.Split.zParams Q X) (V5Zero.Split.gParams Q Φ X)
  let a : Option F → ℝ := fun k => k.elim 1 (V5Zero.Split.weight Q Φ X)
  have hmf : m₀ ≤ Q.m := hmass _
  have hadm : ∀ k, V5Zero.Adm m₀ (S k) := by
    rintro (_ | g)
    · exact ⟨hm₀, hmf, hmγ, hΛ, hmf, hmf.trans hmX.le, V5Zero.Split.zParams_PV₁ Q X,
        V5Zero.Split.zParams_PV₂ Q X⟩
    · exact ⟨hm₀, hmf, hmγ, hΛ, hmass g, hmf.trans hmX.le, V5Zero.Split.gParams_PV₁ Q Φ X g,
        V5Zero.Split.gParams_PV₂ Q Φ X g (hX g)⟩
  have hSm : ∀ k, (S k).m = Φ.mass Φ.openLine := by rintro (_ | _) <;> rfl
  have hM : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  set comb : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun p μ => ∑ k, (a k : ℂ) • vtxLim s j (S k) p μ with hcomb
  obtain ⟨c, hc⟩ := V5Zero.Dirac.exists_real_sandwich_eq_of_cov hM comb
    (fun L A B hL p hp hp0 hLp0 μ => by
      have e : comb p = fun ν => ∑ k ∈ Finset.univ, (a k : ℂ) • vtxLim s j (S k) p ν := rfl
      rw [e, QED.TwoLoop.VertexCovariance.vecAct_finset_sum]
      simp only [hcomb, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cov_vtxLim (hadm k) ((hSm k).symm ▸ hp) hp0 s j hL hLp0 μ])
    (fun p hp hp0 μ => by
      simp only [hcomb, SE2Real.sharp_sum, SE2Real.sharp_smul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sharp_vtxLim (hadm k) ((hSm k).symm ▸ hp) hp0 s j μ])
  refine ⟨-c, fun p hp hp0 μ u w hu hw => ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → innerVtx { P with ε := ε } Φ D s j p p μ =
      ∑ k, (a k : ℂ) • vtxT1 s j { S k with ε := ε } p μ := by
    intro ε hε
    have hv : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (_ : ∑ t, (κ t).order = 5)
        (C : Contraction 1 1 κ) (_ : IsOnePI C) (i i' : Fin 4),
        vtxVal { P with ε := ε } Φ D C p p μ i i' = ∑ k, (a k : ℂ) *
          QED.WickModel.contractionValue₂ { S k with ε := ε } C (fun _ => p) (fun _ => p)
            (fun _ => p - p) (fun _ => i) (fun _ => i') (fun _ => μ) := by
      intro N κ hκ C hC i i'
      rw [vtxVal, SetCLink.contractionValue_zero_vSplit (P := { P with ε := ε }) (X := X) hε hPV₁
        hPV₂ hXm hX hκ C hC (by simp), Fintype.sum_option]
      simp only [S, a, Option.elim, Complex.ofReal_one, one_mul]
      rfl
    ext i i'
    simp only [innerVtx, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vtxT1, smul_eq_mul]
    rw [hv (by decide) _ (rep_isOnePI _)]
    cases innerCt s j with
    | none =>
      simp only [Option.elim_none, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    | some c =>
      simp only [Option.elim_some]
      rw [hv (by cases c <;> decide) _ c.rep_isOnePI, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hE : ∀ k, Tendsto (fun ε : ℝ => vtxT1 s j { S k with ε := ε } p μ) (𝓝[>] 0)
      (𝓝 (vtxLim s j (S k) p μ)) := fun k =>
    tendsto_vtxT1 (hadm k) ((hSm k).symm ▸ hp) hp0 s j μ
  have hS : Tendsto (fun ε : ℝ => ∑ k, (a k : ℂ) • vtxT1 s j { S k with ε := ε } p μ) (𝓝[>] 0)
      (𝓝 (comb p μ)) :=
    tendsto_finsetSum _ fun k _ => (hE k).const_smul _
  have hcont : Continuous fun M : Matrix (Fin 4) (Fin 4) ℂ => w ⬝ᵥ (M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hT := (hcont.tendsto _).comp hS
  rw [Function.comp_def, hc p hp hp0 μ u w hu hw] at hT
  have hT' := hT.add_const (((-c : ℝ) : ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u)))
  rw [Complex.ofReal_neg, neg_mul, add_neg_cancel] at hT'
  refine hT'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [key ε hε, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.ofReal_neg, neg_mul]

/-- **The level-`1` split by inner topology exists and is unique**, for `e ≠ 0`, positive masses
and regulators, and the Pauli–Villars conditions. Nothing is assumed on limits. -/
theorem existsUnique_isInnerSplit (he : P.e ≠ 0) : ∃! x : InnerSplit, IsInnerSplit P Φ D x := by
  have hM : 0 < Φ.mass Φ.openLine := hm₀.trans_le (hmass _)
  choose a b hab using exists_se P Φ D m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂
  choose c hc using exists_vtx P Φ D m₀ hm₀ hmass hmγ hΛ hPV₁ hPV₂
  have h4 : P.e ^ 4 ≠ 0 := pow_ne_zero _ he
  have h5 : P.e ^ 5 ≠ 0 := pow_ne_zero _ he
  refine ⟨⟨fun s => a s / P.e ^ 4, fun s => b s / P.e ^ 4, fun s j => c s j / P.e ^ 5⟩,
    ⟨fun s => ?_, fun s j => ?_⟩, fun y hy => ?_⟩
  · simp only [mul_div_cancel₀ _ h4]
    exact hab s
  · simp only [mul_div_cancel₀ _ h5]
    exact hc s j
  · have e1 := fun s => (hy.se s).tree_unique hM (hab s)
    have e2 := fun s j => (hy.vtx s j).tree_unique hM (hc s j)
    ext s
    · exact (eq_div_iff h4).2 (by rw [mul_comm]; exact (e1 s).1)
    · exact (eq_div_iff h4).2 (by rw [mul_comm]; exact (e1 s).2)
    · rename_i j
      exact (eq_div_iff h5).2 (by rw [mul_comm]; exact e2 s j)

end Main

end QED.ChainProof.SetESplit

end
