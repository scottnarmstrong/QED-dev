/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelRow

/-!
# Comparing the order-2n and order-4 variations

The selected contractions in this comparison are exactly the 1PI ones.
The result also applies when the open flavour and the external data vary.
-/

@[expose] public section

open Complex Filter Topology Matrix
open QED.Graded QED.GradedProof QED.GradedProof.GEx2
open QED.WickModel (Params Contraction IsOnePI fermionSign)
namespace QED.Numerical.Level
noncomputable section

open scoped Classical
variable {F : Type} [Fintype F] [DecidableEq F] {nf nA N : ℕ}
variable (P : Params) (Φ : Lepton.Flavors F) (D E : Counterterms F)
variable (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin nA → Fin 4 → ℝ)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4)

def cell (κ : Fin N → Wick.VertexKind) (g : Grading κ) : ℂ :=
  ∑ C ∈ (Finset.univ : Finset (Contraction nf nA κ)).filter (fun C => IsOnePI C),
    ((fermionSign C : ℤ) : ℂ) * contractionValue P Φ D C g pOut pIn kIn αOut βIn μ

def variation (κ : Fin N → Wick.VertexKind) (K : ℕ) : ℂ :=
  ∑ g ∈ (Fintype.piFinset fun _ : CtVertex κ => Finset.range (K+1)).filter
    (fun g => gradedOrder κ g = K),
      (cell P Φ D pOut pIn kIn αOut βIn μ κ g - cell P Φ E pOut pIn kIn αOut βIn μ κ g)

theorem variation_eq (κ : Fin N → Wick.VertexKind) {k j : ℕ} (hj : j ≤ 1)
    (h : Agree D E k) :
    variation P Φ D E pOut pIn kIn αOut βIn μ κ (2*(k+1)+j) =
      if Active κ j then
        cell P Φ D pOut pIn kIn αOut βIn μ κ (fun _ => k) -
        cell P Φ E pOut pIn kIn αOut βIn μ κ (fun _ => k)
      else 0 := by
  have erase : ∀ g : Grading κ, gradedOrder κ g = 2*(k+1)+j →
      ¬(Active κ j ∧ g = fun _ => k) →
      cell P Φ D pOut pIn kIn αOut βIn μ κ g - cell P Φ E pOut pIn kIn αOut βIn μ κ g = 0 := by
    intro g ho hg
    have hl : ∀ t, g t < k := fun t => lt_of_not_ge fun ht => hg (top hj ho t ht)
    unfold cell
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun C _ => ?_)
    rw [row_low P Φ D E C pOut pIn kIn αOut βIn μ h g hl]
  unfold variation
  split
  · rename_i ha
    rw [Finset.sum_eq_single (fun _ => k)]
    · intro g hg hne
      exact erase g (Finset.mem_filter.mp hg).2 (fun hh => hne hh.2)
    · intro hn
      obtain ⟨⟨t⟩,hκ⟩ := ha
      exfalso
      apply hn
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (by omega),?_⟩
      rw [one_sum (by omega) t]
      omega
  · rename_i ha
    exact Finset.sum_eq_zero fun g hg => erase g (Finset.mem_filter.mp hg).2 (fun hh => ha hh.1)

theorem cell_shift (κ : Fin N → Wick.VertexKind) (k : ℕ) :
    cell P Φ D pOut pIn kIn αOut βIn μ κ (fun _ => k+1) =
    cell P Φ (shift P.e D k) pOut pIn kIn αOut βIn μ κ (fun _ => 1) := by
  unfold cell
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [row_shift]

theorem sub_eq (K : ℕ) :
    onePIPart P Φ D nf nA K pOut pIn kIn αOut βIn μ -
    onePIPart P Φ E nf nA K pOut pIn kIn αOut βIn μ =
    ∑ N ∈ Finset.range (K+1), (N.factorial : ℂ)⁻¹ *
      ∑ κ : Fin N → Wick.VertexKind, variation P Φ D E pOut pIn kIn αOut βIn μ κ K := by
  simp only [onePIPart, selectedPart, variation, cell, Finset.sum_sub_distrib, mul_sub]

/-- The exact variation at the top grade is the order-four or order-five
variation with the top counterterms rescaled and moved to level one. -/
theorem onePI_shift {k j : ℕ} (hj : j ≤ 1) (h : Agree D E (k+1)) :
    onePIPart P Φ D nf nA (2*(k+2)+j) pOut pIn kIn αOut βIn μ -
    onePIPart P Φ E nf nA (2*(k+2)+j) pOut pIn kIn αOut βIn μ =
    onePIPart P Φ (shift P.e D k) nf nA (4+j) pOut pIn kIn αOut βIn μ -
    onePIPart P Φ (shift P.e E k) nf nA (4+j) pOut pIn kIn αOut βIn μ := by
  rw [sub_eq, sub_eq]
  have hv : ∀ (N : ℕ) (κ : Fin N → Wick.VertexKind),
      variation P Φ D E pOut pIn kIn αOut βIn μ κ (2*(k+2)+j) =
      variation P Φ (shift P.e D k) (shift P.e E k) pOut pIn kIn αOut βIn μ κ (4+j) := by
    intro N κ
    rw [variation_eq _ _ _ _ _ _ _ _ _ _ κ hj h,
      variation_eq _ _ _ _ _ _ _ _ _ _ κ hj (agree_shift P.e D E k), cell_shift P Φ D, cell_shift P Φ E]
  simp only [hv]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro N _ hn
  rw [Finset.mem_range] at hn
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ _ => ?_)
  have ha : ¬ Active κ j := by
    intro hact
    have h₁ := ChainProof.Quick.le_sum_order κ
    have h₂ := hact.2
    omega
  rw [variation_eq _ _ _ _ _ _ _ _ _ _ κ hj (agree_shift P.e D E k), ite_eq_right ha]

end
end QED.Numerical.Level
end
