/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.LeptonSplit

/-!
# The vacuum polarization of order `e⁶` vanishes at zero momentum, with muon and tau loops

`vacuumPolarization_zero`: in the theory of the electron and any number of heavier leptons, with
fermion counterterms that agree within the block of each lepton, the full vacuum polarization of
order `e⁶` tends to zero at zero photon momentum. No photon mass counterterm is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.Graded QED.PowerCounting
open QED.TwoLoop QED.Numerical.Level
open QED.OrderNine QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.TwoLoop.Enumeration QED.ChainProof.SetCLink

namespace QED.LeptonFamilies

noncomputable section

section Rows

variable {F : Type} [Fintype F] [DecidableEq F] (P : Params) (Φ : Lepton.Flavors F)
  (D : Counterterms F)

/-- The sum over the rows of a table, for any family of flavours. -/
theorem sum_rows {nf na k : ℕ} (T : Table nf na k) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin na → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    ((rows T).map fun r => Table.value P Φ D pOut pIn kIn αOut βIn μ r.2).sum =
      T.inputSum P Φ D pOut pIn kIn αOut βIn μ := by
  rw [rows, Table.inputSum, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  generalize List.range (k + 1) = xs
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      List.map_map]
    rfl

/-- The 39 graphs without vertex counterterms and without counterterms of level one. -/
def mainPart (ε : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  (1 / Complex.I) * ((mainRows Pi.table).map fun r => Table.value {P with ε} Φ (cleared D 2)
    ![] ![] ![p, -p] ![] ![] ![μ, ν] r.2).sum

/-- The vacuum polarization of order `e⁶`, without its tree graph, is the sum over 39 + 21
graphs. -/
theorem polarization_eq (ε : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationPart {P with ε} Φ (cleared D 2) 3 p μ ν =
      mainPart P Φ D ε p μ ν + extraPart P Φ D ε p μ ν := by
  unfold vacuumPolarizationPart mainPart extraPart
  rw [← mul_add]
  congr 1
  refine (Pi.table.lower {P with ε} Φ D ![] ![] ![p, -p] (QED.GradedProof.VP2.mom_two p)
    ![] ![] ![μ, ν]
    QED.OrderNine.Campaign.Source.Pi.complete QED.OrderNine.Campaign.Source.Pi.clears).trans ?_
  rw [← sum_rows, mainRows, extraRows, add_comm]
  exact OrderNine.Campaign.Charge.cases_list (rows Pi.table) plain _

end Rows

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton}
  {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

theorem main_zero {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}
    {E : Counterterms F} (hA : Admissible P Φ rep) (hD : BlockedBelow E rep 2) :
    Tendsto (fun ε => mainPart P Φ E ε 0 2 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (photon_mass_zero (D := cleared E 2) hA
    fun f => hD.cleared f 0 (by decide)).const_mul (1 / Complex.I)
  rw [mul_zero] at h
  refine h.congr fun ε => ?_
  unfold mainPart rowSum
  refine congrArg (fun z => 1 / Complex.I * List.sum z) (List.map_congr_left fun r _ => ?_)
  unfold rowValue Table.value
  congr 2
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · funext j
    fin_cases j <;> simp
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · funext j
    fin_cases j <;> rfl

/-- **The full vacuum polarization of order `e⁶` vanishes at zero momentum**, with any number of
heavier leptons on the closed loops. -/
theorem vacuumPolarization_zero (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep)
    (hp : ∀ b, Regulated (own P H b)) (hD : BlockedBelow D leptonRep 2) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (Lepton.leptonFlavors P H)
      (cleared D 2) 3 0 2 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨w, hw⟩ := extra_limit hp hD
  have h := (main_zero hA hD).add (hw 0 (by simp [Minkowski.dot_eq]) 2 2)
  simp only [Pi.zero_apply, mul_zero, Complex.ofReal_zero, add_zero] at h
  exact h.congr fun ε => (polarization_eq P _ D ε 0 2 2).symm

end

end QED.LeptonFamilies

end
