/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalLink
public import QED.ChainProof.SetECtProjTwoPv
public import QED.ChainProof.SetEFixedSplit
import Mathlib.Tactic.LinearCombination

/-!
# The limit of the counterterm total of set (e)

`ctVertex P Φ D x` is `1/i` times the sum of all counterterm graphs of the ten families: 66 graphs
with level-`0` counterterms and the five level-`1` graphs at the shares of the split `x`.

* `ctVertex_eq`: for `ε > 0` it is `1/i` times the sum of the seven classes of `SetECtProjOnePv`,
  `SetECtProjTwoPv`, the level-`1` classes being taken at the total of `x`;
* `covFamily_ctVertex`, **`tendsto_ctVertex`**: it is a covariant family, and its canonical Pauli
  projection tends to `e⁻¹ (1/i) ctW` at zero transfer, for positive masses and `Λ`;
* `ctW_of_ward`: `ctW` when `δ₁ = δ₂` at both levels.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.WickModel
open QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtLine
open QED.ChainProof.SetEEnum QED.ChainProof.SetESplit
open QED.ChainProof.SetCPauli (clsVal sVal)
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetECtProj

/-! ### Two tools -/

theorem PauliValue.exists_add {L : ℕ} {m : ℝ} {β : Fin L → ℝ} (hm : 0 < m)
    {X Y : ℝ → VertexFun} {R S : (Fin L → Fin 4 → ℝ) → ℂ} (hX : ∃ v, PauliValue m X β R v)
    (hY : ∃ v, PauliValue m Y β S v) :
    ∃ v, PauliValue m (fun ε p' p μ => X ε p' p μ + Y ε p' p μ) β (fun k => R k + S k) v := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    PauliValue.exists_sum hm (X := ![X, Y]) (R := ![R, S]) (Fin.forall_fin_two.2 ⟨hX, hY⟩)

/-- The canonical Pauli limit of a multiple. -/
theorem tendsto_pauliAtCanonical_smul {m : ℝ} {X : ℝ → VertexFun} (H : CovFamily m (EntryLim X))
    (c : ℂ) {e : ℝ} {b : ℂ}
    (hb : Tendsto (CovFamily.pauliAtCanonical (EntryLim X) e m) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (CovFamily.pauliAtCanonical (EntryLim fun ε p' p μ => c • X ε p' p μ) e m)
      (𝓝[>] 0) (𝓝 (c * b)) := by
  refine (hb.const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  have h1 := QED.TwoLoop.UnitsRegulated.formFactorProj₂_smul e m
    (QED.TwoLoop.PauliZero.boostMomentum m Q) (QED.TwoLoop.PauliZero.restMomentum m) 1
    (CovFamily.canonicalLimit (EntryLim X) m Q)
  simp only [one_smul] at h1
  unfold CovFamily.pauliAtCanonical
  rw [((covFamily_smul H c).lim_canonicalLimit hQ).unique ((H.lim_canonicalLimit hQ).const_smul c),
    show c • CovFamily.canonicalLimit (EntryLim X) m Q =
      fun μ => c • CovFamily.canonicalLimit (EntryLim X) m Q μ from rfl,
    QED.TwoLoop.UnitsRegulated.formFactorProj₂_smul, h1]
  ring

/-! ### The limit value -/

/-- The sum of the seven limits, times the charge: `Q₀` has the level-`0` counterterms and `Q₁` the
level-`1` counterterms. -/
noncomputable def ctW (Q₀ Q₁ : Params) : ℂ :=
  (Q₀.m : ℂ) ^ 8 * ∑ s, twoPv Q₀ s ![5 * Q₀.δ₁ - 4 * Q₀.δ₂, Q₀.δm - Q₀.δ₂] +
    (Q₀.m : ℂ) ^ 4 * onePv Q₀ ![3 * (Q₀.δ₁ - Q₀.δ₂) ^ 2, 3 * (Q₀.δ₁ - Q₀.δ₂) * (Q₀.δm - Q₀.δ₂),
      (Q₀.δm - Q₀.δ₂) ^ 2] +
    (Q₁.m : ℂ) ^ 4 * onePv Q₁ ![3 * Q₁.δ₁ - 2 * Q₁.δ₂, Q₁.δm - Q₁.δ₂, 0]

/-- **The sum when `δ₁ = δ₂` at both levels**: the terms `δ²` and `δ (δ_m - δ)` of the one-loop
skeleton cancel. -/
theorem ctW_of_ward {Q₀ Q₁ : Params} (h₀ : Q₀.δ₁ = Q₀.δ₂) (h₁ : Q₁.δ₁ = Q₁.δ₂) :
    ctW Q₀ Q₁ = (Q₀.m : ℂ) ^ 8 * ∑ s, twoPv Q₀ s ![(Q₀.δ₂ : ℂ), Q₀.δm - Q₀.δ₂] +
      (Q₀.m : ℂ) ^ 4 * onePv Q₀ ![0, 0, (Q₀.δm - Q₀.δ₂ : ℂ) ^ 2] +
      (Q₁.m : ℂ) ^ 4 * onePv Q₁ ![(Q₁.δ₂ : ℂ), Q₁.δm - Q₁.δ₂, 0] := by
  rw [ctW, h₀, h₁]
  congr 4
  · funext s
    congr 2
    ring
  · congr 1 <;> ring_nf
  · ring

section Main

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
  (D : Graded.Counterterms F)

/-- The level-`0` classes on the two-loop skeleton `s`. -/
noncomputable def ctTwo (s : Fin 2) (ε : ℝ) : VertexFun := fun p' p μ =>
  ∑ j, ∑ v, valE P Φ D (seTwoG s j v) 0 ε p' p μ + ∑ j, ∑ l, valE P Φ D (seTwoF s j l) 0 ε p' p μ

/-- The level-`0` classes on the one-loop skeleton. -/
noncomputable def ctOne (ε : ℝ) : VertexFun := fun p' p μ =>
  ∑ v, valE P Φ D (seOneGG v) 0 ε p' p μ + (∑ v, ∑ l, valE P Φ D (seOneGF v l) 0 ε p' p μ +
    ∑ r, valE P Φ D (seOneFF r) 0 ε p' p μ)

/-- The level-`1` classes. -/
noncomputable def ctLvl (ε : ℝ) : VertexFun := fun p' p μ =>
  ∑ v, valE P Φ D (oneG v) 1 ε p' p μ + ∑ l, valE P Φ D (oneF l) 1 ε p' p μ

/-- **The counterterm total is the sum of the classes**, the level-`1` classes being taken at the
total of the split. -/
theorem ctVertex_eq (x : InnerSplit) {ε : ℝ} (hε : 0 < ε) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    ctVertex P Φ D x ε p' p μ = (1 / I) • ∑ i, (![ctTwo P Φ D 0, ctTwo P Φ D 1, ctOne P Φ D,
      ctLvl P Φ (atLevelOne D x.total)] : Fin 4 → ℝ → VertexFun) i ε p' p μ := by
  have hL : ∑ f, famLevelOne { P with ε := ε } Φ D x f p' p μ =
      ∑ k, sVal { P with ε := ε } Φ (atLevelOne D x.total) p' p μ k := by
    simp only [famLevelOne]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      sum_sVal_share { P with ε := ε } Φ D hε x p' p μ k
  have h5 : ∀ a b c d e : Matrix (Fin 4) (Fin 4) ℂ, a + b + c + d + e = e + d + c + (b + a) := by
    intros; abel
  have h7 : ∀ a b c d e f g : Matrix (Fin 4) (Fin 4) ℂ,
      a + b + (c + d) + e + f + g = c + a + (d + b) + (g + (f + e)) := by
    intros; abel
  have h1 : ∑ k, sVal { P with ε := ε } Φ (atLevelOne D x.total) p' p μ k =
      ctLvl P Φ (atLevelOne D x.total) ε p' p μ := by
    simp only [ctLvl, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two]
    exact h5 _ _ _ _ _
  have h0 : ∑ f, famCt { P with ε := ε } Φ D f p' p μ =
      ctTwo P Φ D 0 ε p' p μ + ctTwo P Φ D 1 ε p' p μ + ctOne P Φ D ε p' p μ := by
    rw [sum_famCt, Fin.sum_univ_two, Fin.sum_univ_two]
    exact h7 _ _ _ _ _ _ _
  unfold ctVertex
  rw [Finset.sum_add_distrib, hL, h1, h0]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

variable (hM : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (e : ℝ)
include hM hmγ hΛ

theorem pauli_ctTwo (s : Fin 2) : let Q := ctParamsLevel P Φ D 0
    CovFamily Q.m (EntryLim (ctTwo P Φ D s)) ∧
      Tendsto (CovFamily.pauliAtCanonical (EntryLim (ctTwo P Φ D s)) e Q.m) (𝓝[>] 0)
        (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 8 *
          twoPv Q s ![5 * (Q.δ₁ : ℂ) - 4 * Q.δ₂, Q.δm - Q.δ₂]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  have h := PauliValue.congr (PauliValue.exists_add hM (pauliValue_twoG P Φ D hmγ hΛ hσ s)
    (pauliValue_twoF P Φ D hmγ hΛ hσ s)) fun k => (mul_add _ _ _).symm
  refine ⟨h.choose_spec.cov, PauliValue.tendsto_two hσ s (G := fun k₁ k₂ =>
    ∑ j, ∑ v, seCtTwoG s j v Q.δ₁ k₁ k₂ + ∑ j, ∑ l, seCtTwoF s j l Q.δ₂ Q.δm k₁ k₂) h _
    (fun k₁ k₂ hk => ?_) e⟩
  rw [mul_add, seCtTwoG_sum s hk, seCtTwoF_sum s hk, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem pauli_ctOne : let Q := ctParamsLevel P Φ D 0
    CovFamily Q.m (EntryLim (ctOne P Φ D)) ∧
      Tendsto (CovFamily.pauliAtCanonical (EntryLim (ctOne P Φ D)) e Q.m) (𝓝[>] 0)
        (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 * onePv Q ![3 * (Q.δ₁ - Q.δ₂ : ℂ) ^ 2,
          3 * (Q.δ₁ - Q.δ₂) * (Q.δm - Q.δ₂), (Q.δm - Q.δ₂ : ℂ) ^ 2]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  have h := PauliValue.congr (PauliValue.exists_add hM (pauliValue_oneGG P Φ D hmγ hΛ hσ)
    (PauliValue.exists_add hM (pauliValue_oneGF P Φ D hmγ hΛ hσ)
      (pauliValue_oneFF P Φ D hmγ hΛ hσ))) fun k => by rw [← mul_add, ← mul_add]
  refine ⟨h.choose_spec.cov, PauliValue.tendsto_one hσ (G := fun k => ∑ v, seCtOneGG v Q.δ₁ k +
    (∑ v, ∑ l, seCtOneGF v l Q.δ₁ Q.δ₂ Q.δm k + ∑ r, seCtOneFF r Q.δ₂ Q.δm k)) h _
    (fun k hk => ?_) e⟩
  rw [mul_add, mul_add, seCtOneGG_sum hk, seCtOneGF_sum hk, seCtOneFF_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem pauli_ctLvl : let Q := ctParamsLevel P Φ D 1
    CovFamily Q.m (EntryLim (ctLvl P Φ D)) ∧
      Tendsto (CovFamily.pauliAtCanonical (EntryLim (ctLvl P Φ D)) e Q.m) (𝓝[>] 0)
        (𝓝 ((e : ℂ)⁻¹ * ((Q.m : ℂ) ^ 4 *
          onePv Q ![3 * (Q.δ₁ : ℂ) - 2 * Q.δ₂, Q.δm - Q.δ₂, 0]))) := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_shift (Q := Q) hM hmγ hΛ
  have h := PauliValue.congr (PauliValue.exists_add hM (pauliValue_levelOneG P Φ D hmγ hΛ hσ)
    (pauliValue_levelOneF P Φ D hmγ hΛ hσ)) fun k => (mul_add _ _ _).symm
  refine ⟨h.choose_spec.cov, PauliValue.tendsto_one hσ (G := fun k => ∑ v, seCtOneG v Q.δ₁ k +
    ∑ l, seCtOneF l Q.δ₂ Q.δm k) h _ (fun k hk => ?_) e⟩
  rw [mul_add, seCtOneG_sum hk, seCtOneF_sum hk, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **The counterterm total is a covariant family, and the limit of its canonical Pauli projection
at zero transfer** is `(1/i) e⁻¹ ctW`, with the level-`0` counterterms of `D` and the level-`1`
counterterms `x.total`. -/
theorem tendsto_ctVertex (x : InnerSplit) :
    CovFamily (Φ.mass Φ.openLine) (EntryLim (ctVertex P Φ D x)) ∧
      Tendsto (CovFamily.pauliAtCanonical (EntryLim (ctVertex P Φ D x)) e (Φ.mass Φ.openLine))
        (𝓝[>] 0) (𝓝 (1 / I * ((e : ℂ)⁻¹ * ctW (ctParamsLevel P Φ D 0)
          (ctParamsLevel P Φ (atLevelOne D x.total) 1)))) := by
  have hE : EntryLim (ctVertex P Φ D x) = _ :=
    entryLim_congr fun p' p μ => by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ctVertex_eq P Φ D x hε p' p μ
  have h0 := pauli_ctTwo P Φ D hM hmγ hΛ e 0
  have h1 := pauli_ctTwo P Φ D hM hmγ hΛ e 1
  have h2 := pauli_ctOne P Φ D hM hmγ hΛ e
  have h3 := pauli_ctLvl P Φ (atLevelOne D x.total) hM hmγ hΛ e
  have hc : ∀ i, CovFamily (Φ.mass Φ.openLine) (EntryLim ((![ctTwo P Φ D 0, ctTwo P Φ D 1,
      ctOne P Φ D, ctLvl P Φ (atLevelOne D x.total)] : Fin 4 → ℝ → VertexFun) i)) := by
    intro i
    fin_cases i
    exacts [h0.1, h1.1, h2.1, h3.1]
  have hs := covFamily_sum hM hc
  rw [hE]
  refine ⟨covFamily_smul hs _, tendsto_pauliAtCanonical_smul hs _ ?_⟩
  have ht := tendsto_pauliAtCanonical_sum hM hc (e := e) (b := ![_, _, _, _]) (by
    intro i
    fin_cases i
    exacts [h0.2, h1.2, h2.2, h3.2])
  convert ht using 2
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ctW,
    Fin.sum_univ_two]
  ring

end Main

end QED.ChainProof.SetECtProj

end
