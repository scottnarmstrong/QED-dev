module

public import QED.FourLoop.MuonTau.ShellShares.Selected
public import QED.FourLoop.Shares.Limits

/-! The actual selected sums at cleared level two expressed using the existing
certified row catalogues. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params Contraction IsOnePI fermionSign)
open Graded (Grading Counterterms selectedPart contractionValue)
open LeptonFamilies (limitValue)
open Numerical.Level (cleared)
open TwoLoop.Relabel (relabelK)
open ChainProof.RepsIntBB
open OrderNine.Campaign.Source
open Shares

noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]
variable {nf na K : ℕ} {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F}
variable {po pi : Fin nf → Momentum} {q : Fin na → Momentum}
variable {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- The certified row formula remains valid on taking the graphwise limits. -/
theorem selectedLimit_rows [OrderNine.Campaign.Rooted nf na] (T : Table nf na K) (hT : T.Complete)
    (p : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Prop)
    [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, DecidablePred (p (N := N) (κ := κ))]
    (hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction nf na κ), p C → p (relabelK π hκ C))
    (hmom : ∑ i, po i = ∑ i, pi i + ∑ j, q j)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      Graded.gradedOrder κ g = K → IsOnePI C → p C →
      Tendsto (fun ε : ℝ => contractionValue {P with ε} Φ D C g po pi q a b μ)
        (𝓝[>] 0) (𝓝 (limitValue P Φ D C g po pi q a b μ))) :
    selectedLimit P Φ D (fun C _ => IsOnePI C ∧ p C) K po pi q a b μ =
      ∑ N ∈ Finset.range (K + 1), ((chosen T p N).map fun e => (fermionSign e.rep : ℂ) *
        limitValue P Φ D e.rep e.grad po pi q a b μ).sum := by
  have hs := selectedLimit_tendsto (fun C _ => IsOnePI C ∧ p C)
    (fun C g hg hc => h C g hg hc.1 hc.2)
  refine tendsto_nhds_unique hs ?_
  have ht : ∀ ε : ℝ, selectedPart {P with ε} Φ D nf na (fun C _ => IsOnePI C ∧ p C) K
      po pi q a b μ = ∑ N ∈ Finset.range (K + 1), ((chosen T p N).map fun e => (fermionSign e.rep : ℂ) *
        contractionValue {P with ε} Φ D e.rep e.grad po pi q a b μ).sum := fun ε =>
    chosen_formula T p hT hinv {P with ε} Φ D po pi q hmom a b μ
  simp only [ht]
  refine tendsto_finsetSum _ fun N _ => ?_
  have hl (l : List (Entry nf na K N)) (hl : ∀ e ∈ l, p e.rep) :
      Tendsto (fun ε : ℝ => (l.map fun e => (fermionSign e.rep : ℂ) *
        contractionValue {P with ε} Φ D e.rep e.grad po pi q a b μ).sum) (𝓝[>] 0)
        (𝓝 ((l.map fun e => (fermionSign e.rep : ℂ) * limitValue P Φ D e.rep e.grad po pi q a b μ).sum)) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h e.rep e.grad e.degree e.irreducible (hl e List.mem_cons_self)).const_mul _ |>.add
        (ih fun e he => hl e (List.mem_cons_of_mem _ he))
  exact hl _ fun e he => of_decide_eq_true (List.mem_filter.mp he).2

end
end QED.FourLoop.MuonTau

end
