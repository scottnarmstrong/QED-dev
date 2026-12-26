/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform slack from the finitely many external cut invariants
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}

def rest (P : Params) (C : Contraction nf na κ) (S : Finset (Fin N)) :=
  capacity Line.ends (threshold P : Line C → ℝ) Finset.univ S

def outward (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (S : Finset (Fin N)) :=
  -(∑ v ∈ S, externalMomentum C po pi q v)

/-- Every nonzero net external momentum lies below the sum of the
mass thresholds of the lines crossing the same cut. -/
def Below (P : Params) (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec) :=
  ∀ S : Finset (Fin N), let w := outward C po pi q S
    w = 0 ∨ -(rest P C S)^2 < dot w w

theorem energy_cut (P : Params) (C : Contraction nf na κ)
    (S : Finset (Fin N)) (y : Line C → Space) :
    energy (rest P C S) (∑ i, sign Line.ends S i • y i) ≤
      capacity Line.ends (fun i => energy (threshold P i) (y i)) Finset.univ S := by
  apply (energy_sum _ (fun i : Line C => |sign Line.ends S i| * threshold P i)
    (fun i => sign Line.ends S i • y i)).trans
  exact Finset.sum_le_sum fun i _ => le_of_eq
    (energy_scale (cases_sign Line.ends S i) _ _)

theorem Below.uniform (h : Below P C po pi q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ S : Finset (Fin N),
      |outward C po pi q S 0| ≤ t * energy (rest P C S) (Fin.tail (outward C po pi q S)) := by
  have hall (S : Finset (Fin N)) : ∀ᶠ t in 𝓝[<] (1:ℝ),
      |outward C po pi q S 0| ≤ t * energy (rest P C S) (Fin.tail (outward C po pi q S)) := by
    rcases h S with hz|hs
    · rw [hz]
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)] with t ht
      simpa using mul_nonneg ht.le (energy_nonneg (rest P C S) (Fin.tail (0:Vec)))
    · have hh := energy_strict _ hs
      let z := energy (rest P C S) (Fin.tail (outward C po pi q S))
      have hh' : |outward C po pi q S 0| < 1 * z := by simpa [z] using hh
      have ht : Tendsto (fun t => t * z) (𝓝[<] (1:ℝ)) (𝓝 (1*z)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const z
      exact (ht.eventually (lt_mem_nhds hh')).mono fun _ hx => le_of_lt hx
  have hlt : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  exact ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    (hlt.and (eventually_all.mpr hall))).exists

end
end QED.PowerCounting.Network
end
