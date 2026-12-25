/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonCClass
public import QED.TotalProof.LeptonCCt

import QED.ChainProof.SetCLinkFinal
import QED.ChainProof.SetCLinkIntD
import QED.GradedProof.SE2Final
import QED.GradedProof.X0Final

/-!
# The vacuum-polarization share of the lepton data is the combination of the block shares

At every `ε > 0` the order-`7` set (c) vertex (`familyVertex_blocks`), and the self-energy and the
vertex that fix the vacuum-polarization share, are the combinations of their electron blocks. The
on-shell conditions are linear, so the combined share satisfies them (`isVPShareOnShell_blocks`),
and the share is unique (`share_eq`).
-/

@[expose] public section

open Filter Topology Matrix
open scoped Real
open QED.WickModel (Params Contraction IsOnePI)
open QED.Graded
open QED.GradedProof.RPi4 (regP heavyH)
open QED.TotalProof.LeptonLink (regFlavors)
open QED.ChainProof.SetCPauli
open QED.ChainProof.SetCLink (selSE selV)

namespace QED.TotalProof.LeptonC

/-! ### Linearity of the on-shell conditions -/

section Linear

variable {F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  {S : Finset J} {w : J → ℝ} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
  {Q : J → Params} {Ψ : J → Lepton.Flavors G} {E : J → Counterterms G}

theorem isOnShellSelAt_sum (hpos : 0 < Φ.mass Φ.openLine)
    (hmass : ∀ j ∈ S, (Ψ j).mass (Ψ j).openLine = Φ.mass Φ.openLine) (k : ℕ)
    {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 0 κ → Grading κ → Prop}
    (hP : ∀ ε > 0, ∀ p, selfEnergySelPart { P with ε := ε } Φ D Sel Φ.openLine k p =
      ∑ j ∈ S, (w j : ℂ) •
        selfEnergySelPart { Q j with ε := ε } (Ψ j) (E j) Sel (Ψ j).openLine k p)
    (hj : ∀ j ∈ S, IsOnShellSelAt (Q j) (Ψ j) (E j) Sel (Ψ j).openLine k) :
    IsOnShellSelAt P Φ D Sel Φ.openLine k := by
  classical
  unfold IsOnShellSelAt at hj
  choose! r hr A B hlim hval hder using hj
  obtain ⟨r₀, hr₀, hle⟩ : ∃ r₀ > 0, ∀ j ∈ S, r₀ ≤ r j := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨i, hi, hmin⟩ := S.exists_min_image r hS
      exact ⟨r i, hr i hi, hmin⟩
  refine ⟨r₀, hr₀, fun x => ∑ j ∈ S, (w j : ℂ) * A j x, fun x => ∑ j ∈ S, (w j : ℂ) * B j x,
    fun p hp α β => ?_, ?_, ?_⟩
  · have h := tendsto_finsetSum S fun j hj => ((hlim j hj p (by
      rw [hmass j hj]
      have := hle j hj
      nlinarith) α β).const_mul (w j : ℂ))
    refine (h.congr' ?_).trans_eq (congrArg 𝓝 ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hP ε hε p, Matrix.sum_apply]
      rfl
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hmass j hj]
      ring
  · simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h := hval j hj
    rw [hmass j hj] at h
    linear_combination (w j : ℂ) * h
  · have h' := HasDerivAt.fun_sum (u := S) (x := -Φ.mass Φ.openLine)
      (A' := fun _ => (0 : ℂ))
      (A := fun j z => (w j : ℂ) * (A j (-z ^ 2) * (z : ℂ) + B j (-z ^ 2) * Φ.mass Φ.openLine))
      fun j hj => by
        have h1 := (hder j hj).const_mul (w j : ℂ)
        rw [hmass j hj, mul_zero] at h1
        exact h1
    rw [Finset.sum_const_zero] at h'
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem isChargeNormalizedSelAt_sum
    (hmass : ∀ j ∈ S, (Ψ j).mass (Ψ j).openLine = Φ.mass Φ.openLine) (k : ℕ)
    {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop}
    (hP : ∀ ε > 0, ∀ p μ, familyVertex { P with ε := ε } Φ D Sel (2 * k + 1) p p μ =
      ∑ j ∈ S, (w j : ℂ) • familyVertex { Q j with ε := ε } (Ψ j) (E j) Sel (2 * k + 1) p p μ)
    (hj : ∀ j ∈ S, IsChargeNormalizedSelAt (Q j) (Ψ j) (E j) Sel (Ψ j).openLine k) :
    IsChargeNormalizedSelAt P Φ D Sel Φ.openLine k := by
  intro p hp hp0 μ u v hu hv
  have h := tendsto_finsetSum S fun j hj' => ((hj j hj' p (by rw [hmass j hj']; exact hp) hp0 μ u v
    (by rw [hmass j hj']; exact hu) (by rw [hmass j hj']; exact hv)).const_mul (w j : ℂ))
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have e := hP ε hε p μ
  change _ = v ⬝ᵥ (familyVertex { P with ε := ε } Φ D Sel (2 * k + 1) p p μ *ᵥ u)
  rw [e, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul]
  rfl

end Linear

/-! ### The parameters read by a vertex -/

/-- The graded amplitudes do not read the regulator fermions of the parameters, only those of the
flavour data. -/
theorem selectedPart_regP {F : Type} [Fintype F] [DecidableEq F] (P₀ : Params)
    (M₁ M₂ c₁ c₂ M₁' M₂' c₁' c₂' mγ Λ ε : ℝ) (Φ : Lepton.Flavors F) (D : Counterterms F)
    (nf nA : ℕ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf nA κ → Grading κ → Prop)
    (K : ℕ) (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    selectedPart { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε } Φ D nf nA Sel K pOut pIn kIn αOut βIn μ =
      selectedPart { regP P₀ M₁' M₂' c₁' c₂' mγ Λ with ε := ε } Φ D nf nA Sel K pOut pIn kIn
        αOut βIn μ :=
  rfl

/-! ### The block combination at `ε > 0` -/

section Blocks

variable {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} {M₁ M₂ c₁ c₂ mγ Λ : ℝ}
  {MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ}

/-- The parameters of the electron block `g`. -/
noncomputable abbrev blockP (P₀ : Params) (Φ : Lepton.Flavors (Fl n)) (mγ Λ : ℝ) (g : Fl n) :
    Params :=
  ChainProof.SetAPauli.regParams P₀ (Φ.mass g) (auxX Φ) (bc₁ Φ P₀.m g) (bc₂ Φ P₀.m g) mγ Λ

variable {Φ : Lepton.Flavors (Fl n)} {g : Fl n} {E : RegCt} {s : ℝ × ℝ × ℝ}

theorem BlockCt.pv₁ (hE : BlockCt P₀ Φ mγ Λ g E s) : ∀ b, leptonRep b = b →
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b), (blockFlavors P₀ Φ mγ Λ g).coeff f = 0 :=
  GradedProof.RPi4.leptonFlavors_blockPV₁ (blockP P₀ Φ mγ Λ g)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hE.2.2.1 (fun ℓ => ℓ.elim0)

theorem BlockCt.pv₂ (hE : BlockCt P₀ Φ mγ Λ g E s) : ∀ b, leptonRep b = b →
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b), (blockFlavors P₀ Φ mγ Λ g).coeff f *
      (blockFlavors P₀ Φ mγ Λ g).mass f ^ 2 = 0 :=
  GradedProof.RPi4.leptonFlavors_blockPV₂ (blockP P₀ Φ mγ Λ g)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hE.2.2.2.1 (fun ℓ => ℓ.elim0)

theorem BlockCt.level_zero (hE : BlockCt P₀ Φ mγ Λ g E s) (f : Fl 0) :
    (shareCt E s).d₁ f 0 = (shareCt E s).d₁ (leptonRep f) 0 ∧
      (shareCt E s).d₂ f 0 = (shareCt E s).d₂ (leptonRep f) 0 ∧
        (shareCt E s).dm f 0 = (shareCt E s).dm (leptonRep f) 0 :=
  hE.2.2.2.2.2.2.2.2.1.1 f 0 (by norm_num)

theorem BlockCt.mass_ge (hE : BlockCt P₀ Φ mγ Λ g E s) (f : Fl 0) :
    P₀.m ≤ (blockFlavors P₀ Φ mγ Λ g).mass f :=
  GradedProof.RPi4.le_leptonFlavors_mass (blockP P₀ Φ mγ Λ g)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hE.1 hE.2.1 (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) f

variable (he : P₀.e ≠ 0) (hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂) {D : LeptonCt n}
  (hD : Ren P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ D) {E : Fl n → RegCt} {s : Fl n → ℝ × ℝ × ℝ}
  (hE : ∀ g ∈ others n,
    BlockCt P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g (E g) (s g))

/-- The share of the lepton data combined from the block shares. -/
noncomputable abbrev sumShare (P₀ : Params) (Φ : Lepton.Flavors (Fl n)) (s : Fl n → ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  ∑ g ∈ others n, wt Φ P₀.m g • s g

include he hB hD hE

/-- **The set (c) vertex at `ε > 0` is the combination of its electron blocks.** -/
theorem familyVertex_blocks {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂)
        (D.withLevel 1 (fun _ => sumShare P₀
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) s) (D.d₃ 1))
        (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7 p' p μ =
      ∑ g ∈ others n, (wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g : ℂ) •
        familyVertex
          { blockP P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g with ε := ε }
          (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g)
          (shareCt (E g) (s g)) (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7 p' p μ := by
  ext i j
  have h := selectedPart_comb { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
    (combData_blocks he hB hD hE) (fun C g => IsOnePI C ∧ ThreeLoop.IsSetC C g) 7
    (fun _ : Fin 1 => p') (fun _ => p) (fun _ : Fin 1 => p' - p) (fun _ => i) (fun _ => j)
    (fun _ => μ) fun g hg C hC => ⟨combClass_setC hg hC.1 hC.2, fun b hb =>
      ChainProof.SetCLink.jointEnergyFirstIntegrable_setC_final _ _ _ leptonRep hε
        GradedProof.RPi4.leptonRep_idem (hE b hb).pv₁ (hE b hb).pv₂ (hE b hb).level_zero g hg C
        hC.1 hC.2 _ _ _ (by simp) _ _ _⟩
  rw [Matrix.sum_apply]
  simp only [familyVertex, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- The self-energy that fixes the share, at `ε > 0`. -/
theorem selfEnergySelPart_blocks {ε : ℝ} (hε : 0 < ε) (hmγ : 0 < mγ) (hΛ : 0 < Λ)
    (p : Fin 4 → ℝ) :
    selfEnergySelPart { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂)
        (D.withLevel 1 (fun _ => sumShare P₀
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) s) (D.d₃ 1)) selSE
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).openLine 2 p =
      ∑ g ∈ others n, (wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g : ℂ) •
        selfEnergySelPart
          { blockP P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g with ε := ε }
          (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g)
          (shareCt (E g) (s g)) selSE
          (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g).openLine
          2 p := by
  ext i j
  have h := selectedPart_comb { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
    (combData_blocks he hB hD hE) selSE 4 ![p] ![p] ![] ![i] ![j] ![]
    fun g hg C hC => ⟨combClass_selSE hg hC, fun b hb =>
      (GradedProof.SE2.selfEnergyPart_two_existsUnique'
        (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ b)
        (shareCt (E b) (s b)) (.inl 0) P₀.m hB.hm (hE b hb).mass_ge hmγ hΛ
        (GradedProof.GEx2.sum_eq_zero_of_blocks _ GradedProof.RPi4.leptonRep_idem _ (hE b hb).pv₁)
        (GradedProof.GEx2.sum_eq_zero_of_blocks _ GradedProof.RPi4.leptonRep_idem _
          (hE b hb).pv₂)).1 ε hε _ _ g hg C hC.1 p i j⟩
  rw [Matrix.sum_apply]
  simp only [selfEnergySelPart, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  refine (congrArg _ h).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- The vertex that fixes the share, at `ε > 0`. -/
theorem familyVertex_selV_blocks {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂)
        (D.withLevel 1 (fun _ => sumShare P₀
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) s) (D.d₃ 1)) selV 5 p' p μ =
      ∑ g ∈ others n, (wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g : ℂ) •
        familyVertex
          { blockP P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g with ε := ε }
          (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g)
          (shareCt (E g) (s g)) selV 5 p' p μ := by
  ext i j
  have h := selectedPart_comb { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
    (combData_blocks he hB hD hE) selV 5
    (fun _ : Fin 1 => p') (fun _ => p) (fun _ : Fin 1 => p' - p) (fun _ => i) (fun _ => j)
    (fun _ => μ) fun g hg C hC => ⟨combClass_selV hg hC, fun b hb =>
      GradedProof.X0.jointEnergyFirstIntegrable_connectedPart_five' _ _ _ leptonRep hε
        GradedProof.RPi4.leptonRep_idem (hE b hb).pv₁ (hE b hb).pv₂ (hE b hb).level_zero g hg C
        ⟨hC.1.1, hC.1.2.1⟩ _ _ _ (by simp) _ _ _⟩
  rw [Matrix.sum_apply]
  simp only [familyVertex, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-! ### The share -/

/-- **The combined share satisfies the on-shell conditions of the lepton data.** -/
theorem isVPShareOnShell_blocks (hmγ : 0 < mγ) (hΛ : 0 < Λ) :
    ThreeLoop.IsVPShareOnShell (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D
      (sumShare P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) s) := by
  set Φ := regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ with hΦ
  have h1 : IsOnShellSelAt (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) Φ
      (D.withLevel 1 (fun _ => sumShare P₀ Φ s) (D.d₃ 1)) selSE Φ.openLine 2 :=
    isOnShellSelAt_sum (S := others n) (w := wt Φ P₀.m) (Q := blockP P₀ Φ mγ Λ)
      (Ψ := blockFlavors P₀ Φ mγ Λ) (E := fun g => shareCt (E g) (s g)) hB.hm (fun _ _ => rfl) 2
      (fun ε hε p => selfEnergySelPart_blocks he hB hD hE hε hmγ hΛ p)
      fun g hg => (hE g hg).2.2.2.2.2.2.2.2.2.1
  have h2 : IsChargeNormalizedSelAt (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) Φ
      (D.withLevel 1 (fun _ => sumShare P₀ Φ s) (D.d₃ 1)) selV Φ.openLine 2 :=
    isChargeNormalizedSelAt_sum (S := others n) (w := wt Φ P₀.m) (Q := blockP P₀ Φ mγ Λ)
      (Ψ := blockFlavors P₀ Φ mγ Λ) (E := fun g => shareCt (E g) (s g)) (fun _ _ => rfl) 2
      (fun ε hε p μ => familyVertex_selV_blocks he hB hD hE hε p p μ)
      fun g hg => (hE g hg).2.2.2.2.2.2.2.2.2.2
  exact ⟨h1, h2⟩

/-- **The share of the lepton data is the combined share.** -/
theorem share_eq (hmγ : 0 < mγ) (hΛ : 0 < Λ) {t : ℝ × ℝ × ℝ}
    (ht : ThreeLoop.IsVPShareOnShell (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D t) :
    t = sumShare P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) s :=
  (ChainProof.SetCLink.existsUnique_isVPShareOnShell_c (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D leptonRep P₀.m he hB.hm
    (hB.mass_ge mγ Λ) hmγ hΛ GradedProof.RPi4.leptonRep_idem (hB.blockPV₁ mγ Λ) (hB.blockPV₂ mγ Λ)
    ⟨fun f k hk => hD.1 f k (by omega), fun j hj _ => hD.2 j hj (by omega)⟩).unique ht
    (isVPShareOnShell_blocks he hB hD hE hmγ hΛ)

end Blocks

end QED.TotalProof.LeptonC

end
