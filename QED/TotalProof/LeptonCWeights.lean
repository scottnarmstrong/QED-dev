/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetAPauliCond
public import QED.TotalProof.LeptonLink
public import QED.GradedProof.V5ZeroSplit
public import QED.GradedProof.GEx2Affine

/-!
# Set (c) with heavy leptons: the loop measure as a combination of electron blocks

At fixed regulators the loop measure `∑_f c_f δ_{M_f}` of the electron, the `n` heavy leptons and
their regulators is a combination, over the flavours `g` other than the electron, of the measures
of an electron block whose regulator fermions have the masses `M_g` and `X`, where `X` is an
auxiliary mass above all others:
`∑_f c_f G(M_f) = ∑_{g ≠ e} w_g (G(m) + c₁(g) G(M_g) + c₂(g) G(X))` for every `G`
(`sum_wt_smul`). Every `M_g` and `X` exceeds `m`, so each block is an admissible electron datum
(`BlockAdm.lt_mass`, `BlockAdm.pv₁`, `BlockAdm.pv₂`). The weights are those of
`QED.GradedProof.V5Zero.Split`; the electron itself drops out, since its block is
`δ_m - δ_m = 0`.
-/

@[expose] public section

open Finset
open QED.WickModel (Params)
open QED.GradedProof.RPi4 (regP heavyH)
open QED.GradedProof.V5Zero.Split (weight gParams zParams)
open QED.Lepton.Proof.HM (auxC₁)
open QED.TotalProof.LeptonLink (regFlavors)

namespace QED.TotalProof.LeptonC

variable {n : ℕ}

/-- The flavours of the electron, `n` heavy leptons and their regulators. -/
abbrev Fl (n : ℕ) : Type := Fin 3 ⊕ Fin n × Fin 3

/-- The admissible regulator masses and coefficients at fixed physical masses. -/
structure BlockAdm (P₀ : Params) (mH : Fin n → ℝ) (M₁ M₂ c₁ c₂ : ℝ)
    (MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ) : Prop where
  hm : 0 < P₀.m
  hmH : ∀ ℓ, P₀.m < mH ℓ
  hM₁ : P₀.m < M₁
  hM₂ : P₀.m < M₂
  hc : 1 + c₁ + c₂ = 0
  hc' : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0
  hMH₁ : ∀ ℓ, mH ℓ < MH₁ ℓ
  hMH₂ : ∀ ℓ, mH ℓ < MH₂ ℓ
  hcH : ∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0
  hcH' : ∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0

/-- The flavours other than the electron. -/
def others (n : ℕ) : Finset (Fl n) := univ.erase (.inl 0)

section Aux

variable (Φ : Lepton.Flavors (Fl n)) (m : ℝ) (g : Fl n)

/-- **The auxiliary mass**, above every mass of `Φ`. -/
def auxX : ℝ := 1 + ∑ g, |Φ.mass g|

/-- The weight `c_g (M_g² - X²)/(X² - m²)` of the block of `g`. -/
noncomputable def wt : ℝ :=
  Φ.coeff g * (Φ.mass g ^ 2 - auxX Φ ^ 2) / (auxX Φ ^ 2 - m ^ 2)

/-- The first loop coefficient of the block of `g`. -/
noncomputable def bc₁ : ℝ := auxC₁ m (auxX Φ) (Φ.mass g)

/-- The second loop coefficient of the block of `g`. -/
noncomputable def bc₂ : ℝ := -1 - bc₁ Φ m g

theorem lt_auxX : Φ.mass g < auxX Φ := by
  have h := single_le_sum (f := fun g' => |Φ.mass g'|) (fun _ _ => abs_nonneg _) (mem_univ g)
  have h' := le_abs_self (Φ.mass g)
  unfold auxX
  linarith

end Aux

section Blocks

variable {P₀ : Params} {mH : Fin n → ℝ} {M₁ M₂ c₁ c₂ : ℝ} {MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ}
  (hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂) (mγ Λ : ℝ)

/-- The electron block with regulator fermions of masses `M_g` and `X`. -/
noncomputable abbrev blockFlavors (P₀ : Params) (Φ : Lepton.Flavors (Fl n)) (mγ Λ : ℝ)
    (g : Fl n) : Lepton.Flavors (Fl 0) :=
  ChainProof.SetAPauli.regFlavors P₀ (Φ.mass g) (auxX Φ) (bc₁ Φ P₀.m g) (bc₂ Φ P₀.m g) mγ Λ

namespace BlockAdm

include hB

theorem mass_ge (g : Fl n) :
    P₀.m ≤ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass g :=
  GradedProof.RPi4.le_leptonFlavors_mass (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (heavyH mH MH₁ MH₂ cH₁ cH₂) hB.hM₁ hB.hM₂ hB.hmH hB.hMH₁ hB.hMH₂ g

theorem lt_mass {g : Fl n} (hg : g ∈ others n) :
    P₀.m < (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass g := by
  rcases g with i | ⟨ℓ, j⟩
  · fin_cases i
    · simp [others] at hg
    · exact hB.hM₁
    · exact hB.hM₂
  · fin_cases j
    · exact hB.hmH ℓ
    · exact (hB.hmH ℓ).trans (hB.hMH₁ ℓ)
    · exact (hB.hmH ℓ).trans (hB.hMH₂ ℓ)

theorem lt_X : P₀.m < auxX (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) :=
  (hB.mass_ge mγ Λ (.inl 0)).trans_lt (lt_auxX _ _)

theorem blockPV₁ : ∀ b, Graded.leptonRep b = b →
    ∑ f ∈ univ.filter (fun f => Graded.leptonRep f = b),
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f = 0 :=
  GradedProof.RPi4.leptonFlavors_blockPV₁ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (heavyH mH MH₁ MH₂ cH₁ cH₂) hB.hc hB.hcH

theorem blockPV₂ : ∀ b, Graded.leptonRep b = b →
    ∑ f ∈ univ.filter (fun f => Graded.leptonRep f = b),
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f *
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass f ^ 2 = 0 :=
  GradedProof.RPi4.leptonFlavors_blockPV₂ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (heavyH mH MH₁ MH₂ cH₁ cH₂) hB.hc' hB.hcH'

theorem sum_coeff : ∑ f, (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f = 0 :=
  GradedProof.GEx2.sum_eq_zero_of_blocks _ GradedProof.RPi4.leptonRep_idem _ (hB.blockPV₁ mγ Λ)

theorem sum_coeff_mass : ∑ f, (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f *
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass f ^ 2 = 0 :=
  GradedProof.GEx2.sum_eq_zero_of_blocks _ GradedProof.RPi4.leptonRep_idem _ (hB.blockPV₂ mγ Λ)

theorem sq_X_ne : auxX (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) ^ 2 ≠ P₀.m ^ 2 :=
  (pow_lt_pow_left₀ (hB.lt_X mγ Λ) hB.hm.le two_ne_zero).ne'

theorem sq_mass_ne (g : Fl n) : (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass g ^ 2 ≠
    auxX (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) ^ 2 :=
  (pow_lt_pow_left₀ (lt_auxX _ g) (hB.hm.le.trans (hB.mass_ge mγ Λ g)) two_ne_zero).ne

omit hB in
theorem pv₁ (g : Fl n) : 1 + bc₁ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g +
    bc₂ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g = 0 := by
  unfold bc₂
  ring

theorem pv₂ (g : Fl n) : P₀.m ^ 2 +
    bc₁ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g *
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass g ^ 2 +
    bc₂ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g *
      auxX (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) ^ 2 = 0 :=
  GradedProof.V5Zero.Split.gParams_PV₂ P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) _ g
    (hB.sq_mass_ne mγ Λ g)

/-- **The loop measure is a combination of electron blocks.** -/
theorem sum_wt_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (G : ℝ → V) :
    ∑ g ∈ others n, wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g •
        ∑ f, (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g).coeff f •
          G ((blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g).mass f) =
      ∑ f, (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f •
        G ((regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass f) := by
  set Φ := regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ with hΦ
  have hXm := hB.sq_X_ne mγ Λ
  have h := GradedProof.V5Zero.Split.loop_split (Q := P₀) (Φ := Φ) (X := auxX Φ)
    (hB.sum_coeff mγ Λ) (hB.sum_coeff_mass mγ Λ) hXm (hB.sq_mass_ne mγ Λ) G
  rw [← h]
  have hz : ∑ i, (zParams P₀ (auxX Φ)).loopCoeff i • G ((zParams P₀ (auxX Φ)).mass i) = 0 := by
    simp [Fin.sum_univ_three, Params.loopCoeff, Params.mass, zParams]
  have hm0 : Φ.mass (.inl 0) = P₀.m := rfl
  have h0 : ∑ i, (gParams P₀ Φ (auxX Φ) (.inl 0)).loopCoeff i •
      G ((gParams P₀ Φ (auxX Φ) (.inl 0)).mass i) = 0 := by
    have hx : P₀.m ^ 2 - auxX Φ ^ 2 ≠ 0 := sub_ne_zero.2 hXm.symm
    have e : auxC₁ P₀.m (auxX Φ) P₀.m = -1 := by
      unfold auxC₁
      field_simp
      ring
    simp [Fin.sum_univ_three, Params.loopCoeff, Params.mass, gParams, hm0, e]
  rw [hz, zero_add, ← add_sum_erase univ _ (mem_univ (.inl 0 : Fl n)), h0, smul_zero, zero_add]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, sum_empty, add_zero]
  rfl

end BlockAdm

end Blocks

end QED.TotalProof.LeptonC

end
