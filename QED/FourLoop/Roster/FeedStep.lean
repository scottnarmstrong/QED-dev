/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact value of a source contraction with marked vertices and a common residual level
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


def patch (e : ℝ) (D : Ct) (j : ℕ) := (Charge.Change.mk j j).patch e D

def pure (z : Skeleton nf na) := ∀ t, z.kinds t = .gauge
instance (z : Skeleton nf na) : Decidable (pure z) := by unfold pure; infer_instance

variable (P : Params) (Φ : Lepton.Flavors Fields) (D : Ct) (X : External nf na)

theorem independent {z : Skeleton nf na} (h : pure z) (E : Ct) :
    amount P Φ D X z = amount P Φ E X z := by
  have ha : Agree D E 0 := ⟨fun _ _ h0 => (Nat.not_lt_zero _ h0).elim,
    fun _ h0 => (Nat.not_lt_zero _ h0).elim⟩
  rw [amount,amount,row_low P Φ D E _ _ _ _ _ _ _ ha _ (fun t => (t.2 (h t.1)).elim)]

theorem forget (u : ℕ) (h : ∀ i, κ i ≠ .gaugeCt) :
    Graded.contractionValue P Φ D C (fun _ => u) X.pOut X.pIn X.kIn X.α X.β X.μ =
    Graded.contractionValue P Φ (patch P.e D u) C 0 X.pOut X.pIn X.kIn X.α X.β X.μ := by
  let c : Charge.Change := ⟨u,u⟩
  have hg : (fun _ : CtVertex κ => u) = c.grade κ := by
    funext v
    simp [c,Charge.Change.grade]
  rw [hg]
  unfold Graded.contractionValue
  simp only [c.regulated P Φ D C _ _ _ _ _ _ h]
  rfl

theorem step {r : Row nf na k} (hk : k ≤ 7) (hd : Common D 3) (j : ℕ)
    (hj : ∀ i, erase r.2.grad i = j) :
    value P Φ D X r = scalar P.e D Φ.openLine (labels r.2.grad) *
      amount P Φ (patch P.e D j) X (skeleton r) := by
  have hu : Constant Φ D r.2.rep r.2.grad :=
    uniform hd (by rw [r.2.degree]; omega) Φ
  have hr := (reduction P Φ D X.α X.β X.μ r.2.irreducible hu X.balanced).1
  rw [show erase r.2.grad = fun _ => j from funext hj,
    forget P Φ D X j (VertexReduction.plain _)] at hr
  rw [value,Table.value,hr,labels_product,← r.2.actual]
  unfold amount
  simp only [skeleton,sign]
  exact mul_left_comm _ _ _

theorem simple {r : Row nf na k} (hk : k ≤ 7) (hd : Common D 3)
    (hz : pure (skeleton r)) (E : Ct) :
    value P Φ D X r = scalar P.e D Φ.openLine (labels r.2.grad) *
      amount P Φ E X (skeleton r) := by
  rw [step P Φ D X hk hd 0 (fun i => (i.2 (hz i.1)).elim),independent P Φ _ X hz E]

end
end QED.OrderNine.Campaign.Source.Reduction
end
