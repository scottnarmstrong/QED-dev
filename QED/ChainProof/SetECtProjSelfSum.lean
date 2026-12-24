/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjSelfOne
public import QED.ChainProof.SetECtTotalMain
import all QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetECtTotalIndep
import QED.ChainProof.SetESplitLimit
import QED.GradedProof.RPi4Reduce
import QED.GradedProof.LevelOneCharge
import Mathlib.Tactic.LinearCombination

/-!
# The mass share of the level-`1` counterterms as contour values

The value part of the on-shell conditions of the inner self-energy classes gives the difference
`∑ δ_m - ∑ δ₂` of the level-`1` split as the trace with `1 + γ⁰` of the limits of the graphs `X`,
`R`, `C1`, `C2`, `F` at the rest momentum. The slope condition is not used.

* `ContourValue.lin`, `ContourValue.unique`: contour values are linear and unique.
* `exists_contourValue_innerSE`: the statement for the data `P, Φ, D`.
* `exists_isCtSplit`: a level-`1` split exists.
* **`exists_contourValue_ctSplit`**: `δ_m - δ₂` at level `0`, and `∑ δ_m - ∑ δ₂` at level `1`, in
  the two-loop values `v₂ s` and the one-loop values `v₀`, `v₁`.
-/

public section

open Complex MeasureTheory Filter Topology Matrix
open QED.WickModel QED.GradedProof.SE2 QED.TwoLoop.Enumeration
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ThreeLoopE.SetETrace QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetESplit
open QED.ChainProof.RegLink (regParams regFlavors)
open QED.GradedProof (ctParams)

namespace QED.ChainProof.SetECtProj

/-! ### Contour values are linear and unique -/

section Linear

variable {L : ℕ} {β : Fin L → ℝ} {R S : (Fin L → Fin 4 → ℝ) → ℂ} {v w : ℂ}

theorem ContourValue.lin (hR : ContourValue β R v) (hS : ContourValue β S w) (a b : ℂ) :
    ContourValue β (fun k => a * R k + b * S k) (a * v + b * w) := by
  obtain ⟨F, hF, hFR, hFi, hFv⟩ := hR
  obtain ⟨G, hG, hGS, hGi, hGw⟩ := hS
  refine ⟨fun k => a * F k + b * G k, fun ℓ => ?_, fun ℓ hℓ => ?_,
    (hFi.const_mul a).add (hGi.const_mul b), ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hF ℓ
    obtain ⟨δ', hδ', h'⟩ := hG ℓ
    exact ⟨min δ δ', lt_min hδ hδ', fun z hz =>
      (analyticAt_const.mul (h z (hz.trans_le (min_le_left _ _)))).add
        (analyticAt_const.mul (h' z (hz.trans_le (min_le_right _ _))))⟩
  · filter_upwards [hFR ℓ hℓ, hGS ℓ hℓ] with z h h'
    rw [h, h']
  · rw [integral_add (hFi.const_mul a) (hGi.const_mul b), integral_const_mul, integral_const_mul,
      hFv, hGw]
    ring

theorem ContourValue.unique (hR : ContourValue β R v) (hS : ContourValue β R w) : v = w := by
  obtain ⟨F, hF, hFR, -, hFv⟩ := hR
  obtain ⟨G, hG, hGS, -, hGw⟩ := hS
  rw [hFv, hGw]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_energy_ne_zero] with ℓ hℓ
  exact continuation_unique (hF ℓ) (hG ℓ) (by
    filter_upwards [hFR ℓ hℓ, hGS ℓ hℓ] with a h h' using h.trans h'.symm)

theorem ContourValue.congr (hR : ContourValue β R v) (h : ∀ k, R k = S k) (hv : v = w) :
    ContourValue β S w := by
  have : R = S := funext h
  exact hv ▸ this ▸ hR

end Linear

/-! ### Limits of the graphs -/

/-- The limits of the two-loop graphs exist at the rest momentum. -/
theorem exists_tendsto_self {Q : Params} {σ : ℝ} (hσ : Shift Q σ) (s : Fin 2) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ, ∀ α β, Tendsto (fun ε : ℝ =>
      contractionValue₂ { Q with ε := ε } (selfRep s) ![restMomentum Q.m] ![restMomentum Q.m] ![]
        ![α] ![β] ![]) (𝓝[>] 0) (𝓝 (A α β)) := by
  refine ⟨.of fun α β => I ^ 2 * ∫ ℓ, (selfS Q s).ratF 0 (selfP Q s α β) 0 0
    (shiftPt I (selfB Q σ) ℓ), fun α β => ?_⟩
  have h := (ProjLines.tendsto_ratF (numer_self Q s α β) (powerCount_self Q s)
    (gap_self hσ s)).self_of_nhds
  rw [ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (contractionValue₂_self Q s hε α β).symm

/-- The trace with `1 + γ⁰` at the rest momentum is `4` times the value at `p̸ = -m`. -/
theorem trace_rest (m : ℝ) (a b : ℂ) :
    ((1 + Dirac.gamma 0) * (a • Dirac.slash (restMomentum m) +
      b • (1 : Matrix (Fin 4) (Fin 4) ℂ))).trace = 4 * (b - a * m) := by
  have h : Dirac.slash (restMomentum m) = (m : ℂ) • QED.Algebra.DiracTrace.slashV
      QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum := by
    rw [slash_eq, ← Check.slashV_smul]
    congr 1
    funext μ
    exact rest_eq m μ
  have h1 : QED.Algebra.DiracTrace.slashV QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum =
      -Dirac.gamma 0 := by
    simp [QED.Algebra.DiracTrace.slashV, QED.ThreeLoopD.SetDTrace.sdUnitRestMomentum,
      Fin.sum_univ_four, Minkowski.metric]
  rw [h, h1]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Dirac.gamma, Matrix.one_apply]
  ring

/-! ### The inner self-energy classes -/

section Inner

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

/-- **The value part of the on-shell conditions of the inner self-energy classes.** -/
theorem exists_contourValue_innerSE {σ : ℝ} (hσ : Shift (ctParams P Φ D) σ) {x : InnerSplit}
    (hx : IsInnerSplit P Φ D x) : let Q := ctParams P Φ D
    ∃ (v₂ : Fin 2 → ℂ) (v₀ v₁ : ℂ),
      (∀ s, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1))) (v₂ s)) ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 0 (cx (k 0))) v₀ ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 1 (cx (k 0))) v₁ ∧
      (Q.m : ℂ) ^ 4 * v₀ =
        4 * I * Q.m * (selfEnergyLoopB Q (-Q.m ^ 2) - selfEnergyLoopA Q (-Q.m ^ 2)) ∧
      4 * I * Q.m * ((Q.e ^ 4 * (x.total.2.2 - x.total.2.1) : ℝ) : ℂ) =
        (Q.m : ℂ) ^ 8 * ∑ s, v₂ s + (Q.m : ℂ) ^ 4 *
          ((2 * (Q.δ₁ : ℂ) - Q.δ₂) * v₀ - ((Q.δm : ℂ) - Q.δ₂) * v₁) := by
  intro Q
  have hm : 0 < Q.m := hσ.hm
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hγ : 0 < Q.mγ := (mul_pos hm hσ.pos).trans hσ.lt_mγ
  have hΛ : 0 < Q.Λ := (mul_pos hm hσ.pos).trans hσ.lt_Λ
  have hdot : Minkowski.dot (restMomentum Q.m) (restMomentum Q.m) = -Q.m ^ 2 :=
    QED.TwoLoop.PauliZero.dot_restMomentum
  have hd : ∀ M : ℝ, 0 < M → -(Q.m + M) ^ 2 < Minkowski.dot (restMomentum Q.m)
      (restMomentum Q.m) := fun M hM => by rw [hdot]; nlinarith
  -- the limits
  choose A hA using exists_tendsto_self hσ
  have hv₂ := fun s => contourValue_self hσ s (hA s)
  have hv₀ := contourValue_selfOne_zero hσ
  obtain ⟨AF, hAF, hvF⟩ := contourValue_selfOne_ct hσ
  obtain ⟨B, -, hvB⟩ := contourValue_selfOne_ct (Q := { Q with δ₂ := 0, δm := 1 })
    (σ := σ) ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩
  have hC1 := tendsto_contractionValue₂_repC1 (Q := Q) hm hγ hΛ (hd _ hγ) (hd _ hΛ)
  have hC2 := tendsto_contractionValue₂_repC2 (Q := Q) hm hγ hΛ (hd _ hγ) (hd _ hΛ)
  set A₀ := seOneLoopLimit Q (restMomentum Q.m) with hA₀
  set T : Matrix (Fin 4) (Fin 4) ℂ → ℂ := fun X => ((1 + Dirac.gamma 0) * X).trace with hT
  have hTadd : ∀ X Y, T (X + Y) = T X + T Y := fun X Y => by
    simp only [hT, Matrix.mul_add, Matrix.trace_add]
  have hTsmul : ∀ (c : ℂ) X, T (c • X) = c * T X := fun c X => by
    simp only [hT, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hv₁ : ContourValue (L := 1) (fun _ => σ)
      (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 1 (cx (k 0)))
      (-(((Q.m : ℂ) ^ 4)⁻¹ * T B)) := by
    refine (hvB.lin hvB (-1) 0).congr (fun k => ?_) (by ring)
    change -1 * (linkSelfOneK Q (k 0) * (-((0 : ℝ) : ℂ) * seCtSelfOne 0 (cx (k 0)) -
      (((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) * seCtSelfOne 1 (cx (k 0)))) + 0 * _ = _
    push_cast
    ring
  set v₀ := ((Q.m : ℂ) ^ 4)⁻¹ * T A₀ with hv₀e
  set v₁ := -(((Q.m : ℂ) ^ 4)⁻¹ * T B) with hv₁e
  have hFv : ((Q.m : ℂ) ^ 4)⁻¹ * T AF = -(Q.δ₂ : ℂ) * v₀ + -((Q.δm : ℂ) - Q.δ₂) * v₁ :=
    hvF.unique ((hv₀.lin hv₁ _ _).congr (fun k => by ring) rfl)
  refine ⟨fun s => ((Q.m : ℂ) ^ 8)⁻¹ * T (A s), v₀, v₁, hv₂, hv₀, hv₁, ?_, ?_⟩
  · rw [hv₀e, mul_inv_cancel_left₀ (pow_ne_zero _ hm'), hA₀, seOneLoopLimit, hTsmul]
    simp only [hT, hdot]
    rw [trace_rest]
    ring
  -- the values of the graphs at the zero grading
  obtain ⟨cX, c1, c2, cR, cF⟩ := cycle_innerSE
  have hval : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ)
      (_ : ∀ x, Equiv.Perm.SameCycle C.1.1 x (.inl 0)) (ε : ℝ) (p : Fin 4 → ℝ) (α β : Fin 4),
      seVal { P with ε := ε } Φ D C p α β =
        contractionValue₂ { Q with ε := ε } C ![p] ![p] ![] ![α] ![β] ![] :=
    fun C hC ε p α β => QED.GradedProof.contractionValue_zero_eq_of_reaches _ _ _ C
      (fun t => ⟨0, (hC _).symm⟩) _ _ _ _ _ _
  set G : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![(1 / I) • (A 0 + (Q.δ₁ : ℂ) • A₀ +
    (Q.δ₁ : ℂ) • A₀), (1 / I) • (A 1 + AF)] with hG
  have hlim : ∀ s α β, Tendsto (fun ε : ℝ =>
      innerSE { P with ε := ε } Φ D s (restMomentum Q.m) α β) (𝓝[>] 0) (𝓝 (G s α β)) := by
    refine Fin.forall_fin_two.2 ⟨fun α β => ?_, fun α β => ?_⟩
    · have h := (((hA 0 α β).add (hC1 α β)).add (hC2 α β)).const_mul (1 / I)
      refine h.congr fun ε => ?_
      simp only [innerSE, Matrix.cons_val_zero]
      rw [hval _ cX, hval _ c1, hval _ c2]
      rfl
    · have h := ((hA 1 α β).add (hAF α β)).const_mul (1 / I)
      refine h.congr fun ε => ?_
      simp only [innerSE, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hval _ cR, hval _ cF]
      rfl
  -- the value part of the on-shell conditions
  have hshell : ∀ s, T (G s) = 4 * Q.m * ((Q.e ^ 4 * (x.dm s - x.d₂ s) : ℝ) : ℂ) := by
    intro s
    obtain ⟨r, hr, a, b, hab, h0, -⟩ := hx.se s
    change a (-Q.m ^ 2) * ((-Q.m : ℝ) : ℂ) + b (-Q.m ^ 2) * Q.m = 0 at h0
    have h1 : G s - (((Q.e ^ 4 * x.d₂ s : ℝ) : ℂ) • Dirac.slash (restMomentum Q.m) +
        ((Q.e ^ 4 * x.dm s * Q.m : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
        a (-Q.m ^ 2) • Dirac.slash (restMomentum Q.m) +
          (b (-Q.m ^ 2) * Q.m) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext α β
      have h2 := hab (restMomentum Q.m) (hd r hr) α β
      rw [hdot] at h2
      exact tendsto_nhds_unique ((hlim s α β).sub_const _) h2
    have h3 := congrArg T (sub_eq_iff_eq_add.1 h1)
    rw [hTadd] at h3
    simp only [hT] at h3 ⊢
    rw [h3, trace_rest, trace_rest]
    push_cast at h0 ⊢
    linear_combination 4 * h0
  have e0 := hshell 0
  have e1 := hshell 1
  simp only [hG, Matrix.cons_val_zero, Matrix.cons_val_one, hTsmul, hTadd] at e0 e1
  have hT0 : T A₀ = (Q.m : ℂ) ^ 4 * v₀ := by
    rw [hv₀e, mul_inv_cancel_left₀ (pow_ne_zero _ hm')]
  have hTF : T AF = (Q.m : ℂ) ^ 4 * (-(Q.δ₂ : ℂ) * v₀ + -((Q.δm : ℂ) - Q.δ₂) * v₁) := by
    rw [← hFv, mul_inv_cancel_left₀ (pow_ne_zero _ hm')]
  rw [hT0] at e0
  rw [hTF] at e1
  simp only [InnerSplit.total, Fin.sum_univ_two, mul_add,
    mul_inv_cancel_left₀ (pow_ne_zero 8 hm')]
  have hI : I * (1 / I) = 1 := mul_one_div_cancel I_ne_zero
  push_cast at e0 e1 ⊢
  linear_combination (-I) * e0 - I * e1 + (T (A 0) + T (A 1) + (Q.m : ℂ) ^ 4 *
    ((2 * (Q.δ₁ : ℂ) - Q.δ₂) * v₀ - ((Q.δm : ℂ) - Q.δ₂) * v₁)) * hI

end Inner

/-- **A split exists**, with the closed-loop masses `2 m`, `3 m`: `ctSplitTotal` is not a default
value. -/
theorem exists_isCtSplit {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : 0 < Λ) : ∃ x, IsCtSplit P₀ mγ Λ x := by
  have hM₁ : P₀.m < 2 * P₀.m := by linarith
  have hM₂ : P₀.m < 3 * P₀.m := by linarith
  have hPV₁ : 1 + (-8 / 5 : ℝ) + 3 / 5 = 0 := by norm_num
  have hPV₂ : P₀.m ^ 2 + (-8 / 5) * (2 * P₀.m) ^ 2 + 3 / 5 * (3 * P₀.m) ^ 2 = 0 := by ring
  set P := regParams P₀ (2 * P₀.m) (3 * P₀.m) (-8 / 5) (3 / 5) mγ Λ with hP
  obtain ⟨D, hD⟩ := QED.GradedProof.RPi4.exists_renormalized P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) he hm hmγ hΛ hM₁ hM₂ (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) hPV₁ hPV₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
  have h₁ := QED.GradedProof.RPi4.leptonFlavors_sum_coeff P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₁ (fun ℓ => ℓ.elim0)
  have h₂ := QED.GradedProof.RPi4.leptonFlavors_sum_coeff_mass P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₂ (fun ℓ => ℓ.elim0)
  have hmass := QED.GradedProof.RPi4.le_leptonFlavors_mass P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hM₁ hM₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0)
  obtain ⟨x, hx, -⟩ := existsUnique_isInnerSplit P (Lepton.leptonFlavors P Fin.elim0) D P₀.m hm
    hmass hmγ hΛ h₁ h₂ he
  exact ⟨x, _, _, _, _, hM₁, hM₂, hPV₁, hPV₂, D, hD, hx⟩

/-- **The mass share of the level-`1` counterterms.** `v₂ s` are the crossed and the rainbow graph,
`v₀` is the one-loop self-energy and `v₁` the same with a unit insertion, all on the shell. -/
theorem exists_contourValue_ctSplit {P₀ : Params} (he : P₀.e ≠ 0) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : 0 < Λ) (hm2 : mγ < 2 * P₀.m) {σ : ℝ}
    (hσ : Shift (photonParams P₀ mγ Λ) σ) : let Q := photonParams P₀ mγ Λ
    ∃ (v₂ : Fin 2 → ℂ) (v₀ v₁ : ℂ),
      (∀ s, ContourValue (L := 2) (fun _ => σ)
        (fun k => linkSelfK Q (k 0) (k 1) * seCtSelf s (cx (k 0)) (cx (k 1))) (v₂ s)) ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 0 (cx (k 0))) v₀ ∧
      ContourValue (L := 1) (fun _ => σ)
        (fun k => linkSelfOneK Q (k 0) * seCtSelfOne 1 (cx (k 0))) v₁ ∧
      (Q.m : ℂ) ^ 4 * v₀ = 4 * I * Q.m * ((onShellδm Q : ℂ) - onShellδ₂ Q) ∧
      4 * I * Q.m * ((Q.e ^ 4 * ((ctSplitTotal P₀ mγ Λ).2.2 - (ctSplitTotal P₀ mγ Λ).2.1) : ℝ) : ℂ)
        = (Q.m : ℂ) ^ 8 * ∑ s, v₂ s + (Q.m : ℂ) ^ 4 *
          ((onShellδ₂ Q : ℂ) * v₀ - ((onShellδm Q : ℂ) - onShellδ₂ Q) * v₁) := by
  intro Q
  have hm : 0 < Q.m := hσ.hm
  obtain ⟨x, hx⟩ := exists_isCtSplit he hm hmγ hΛ
  rw [ctSplitTotal_eq he hmγ hΛ hm2 hx]
  obtain ⟨M₁, M₂, c₁, c₂, hM₁, hM₂, -, -, D, hD, hx⟩ := hx
  obtain ⟨a1, a2, a3⟩ := level_zero he hM₁ hM₂ hmγ hΛ hm2 hD
  obtain ⟨v₂, v₀, v₁, h2, h0, h1, e0, e1⟩ := exists_contourValue_innerSE
    (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (σ := σ)
    ⟨hσ.hm, hσ.pos, hσ.lt_one, hσ.lt_mγ, hσ.lt_Λ⟩ hx
  refine ⟨v₂, v₀, v₁, h2, h0, h1, ?_, ?_⟩
  · rw [ofReal_onShellδ₂ hm hmγ hΛ, ofReal_onShellδm hm hmγ hΛ]
    refine Eq.trans e0 ?_
    change 4 * I * (Q.m : ℂ) * (selfEnergyLoopB Q (-Q.m ^ 2) - selfEnergyLoopA Q (-Q.m ^ 2)) = _
    ring
  · refine Eq.trans e1 ?_
    change _ + (Q.m : ℂ) ^ 4 * ((2 * ((P₀.e ^ 2 * D.d₁ (.inl 0) 0 : ℝ) : ℂ) -
      ((P₀.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * v₀ -
        (((P₀.e ^ 2 * D.dm (.inl 0) 0 : ℝ) : ℂ) - ((P₀.e ^ 2 * D.d₂ (.inl 0) 0 : ℝ) : ℂ)) * v₁) = _
    rw [a1, a2, a3]
    change (Q.m : ℂ) ^ 8 * _ + _ = _
    ring

end QED.ChainProof.SetECtProj

end
