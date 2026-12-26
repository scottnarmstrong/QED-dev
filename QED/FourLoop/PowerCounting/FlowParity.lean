/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowDistribution
public import QED.GradedProof.X0ClosedTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mass degree on each closed circuit is even
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.TwoLoop.FurryIntegrable (sgn)
open scoped Classical
variable (α β : Wick.FermionVertex κ → Fin 4)

def blockMass (a b : Fin 4) : ℕ := if blk a = blk b then 1 else 0
def massCount (f : FermionLine C) :=
  blockMass (α f.1) (β f.1) + blockMass (β f.1) (α f.tail)

theorem block_sign (a b : Fin 4) :
    (-1:ℂ)^blockMass a b = -(sgn a * sgn b) := by
  rw [sgn_mul_sgn,blockMass]
  split <;> simp

theorem line_sign (f : FermionLine C) :
    (-1:ℂ)^massCount α β f = sgn (α f.1) * sgn (α f.tail) := by
  rw [massCount,pow_add,block_sign,block_sign,neg_mul_neg,mul_assoc,← mul_assoc (sgn (β f.1)),
    sgn_sq,one_mul]

def hop (z : ClosedLoop C) (i : Circuit z) : Circuit z :=
  ⟨⟨i.1.tail, tag_line ((tag_tail i.1).trans i.2)⟩, (tag_tail i.1).trans i.2⟩

theorem hop_bijective (z : ClosedLoop C) : Function.Bijective (hop z) := by
  have hi : Function.Injective (hop z) :=
    fun _ _ h => Subtype.ext (tail_inj (congrArg (fun i : Circuit z => i.1.1) h))
  exact ⟨hi,Finite.surjective_of_injective hi⟩

theorem parity (z : ClosedLoop C) : Even (degree (massCount α β) z) := by
  have h : (-1:ℂ) ^ degree (massCount α β) z = 1 := by
    rw [degree,← Finset.prod_pow_eq_pow_sum]
    simp only [line_sign,Finset.prod_mul_distrib]
    rw [Fintype.prod_bijective (hop z) (hop_bijective z)
      (fun i => sgn (α i.1.tail)) (fun i => sgn (α i.1.1)) (fun _ => rfl),
      ← Finset.prod_mul_distrib]
    simp [sgn_sq]
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at h
  norm_num at h

end
end QED.PowerCounting
end
