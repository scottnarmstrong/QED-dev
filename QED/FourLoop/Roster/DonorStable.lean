/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All remaining open rows are unchanged at the integrand level
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}

/-- The two schemes may differ at level two and agree everywhere else. -/
def Only (D E : Ct) :=
  ∀ n, n ≠ 2 → (∀ f, D.d₁ f n = E.d₁ f n ∧ D.d₂ f n = E.d₂ f n ∧ D.dm f n = E.dm f n) ∧
    D.d₃ n = E.d₃ n

theorem low {w : Fin N → ℕ} (h : high w = false) (t : {t // kinds w t ≠ .gauge}) :
    grad w t ≠ 2 := by
  simp only [high,decide_eq_false_iff_not,not_exists,not_or] at h
  have hw := h t.val
  change w t.val / 2 - 1 ≠ 2
  omega

open QED.Graded

theorem congr (P : Params) (ho : Only D E) (C : Contraction 1 1 κ) (g : Grading κ)
    (hg : ∀ t, g t ≠ 2) (p' p : Momentum) (μ i j : Fin 4) :
    Routing.original P (flavors P) D p' p μ i j ⟨κ,C,g⟩ =
      Routing.original P (flavors P) E p' p μ i j ⟨κ,C,g⟩ := by
  have hr (φ : Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude P (flavors P) D C φ g (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      Graded.contractionAmplitude P (flavors P) E C φ g (fun _ => p) (fun _ => p'-p) k
        (fun _ => i) (fun _ => j) (fun _ => μ) := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases h : κ t = .gauge
    · exact QED.GradedProof.vertexFactor_of_gauge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t h
    · have hx := ho _ (hg ⟨t,h⟩)
      simp only [h,↓reduceDIte]
      rw [(hx.1 _).1,(hx.1 _).2.1,(hx.1 _).2.2,hx.2]
  simp only [Routing.original,Graded.contractionValue,Graded.regulatedAmplitude,hr]
end
end QED.OrderNine.Campaign.Donor
end
