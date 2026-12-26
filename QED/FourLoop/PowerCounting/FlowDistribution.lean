/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reassembly of the subtracted cycles into a finite sum over the original fermion lines
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded
open scoped Classical
variable {F : Type} (Φ : Lepton.Flavors F)

def merge (m : F) (s : (z : ClosedLoop C) → Labels (Circuit z) F) : Labels (FermionLine C) F :=
  fun f => if h : (cycleOf f).isSome then s ((cycleOf f).get h) ⟨f,Option.some_get h |>.symm⟩
    else [m]

theorem on_loop (m : F) (s : (z : ClosedLoop C) → Labels (Circuit z) F) (z : ClosedLoop C)
    (i : Circuit z) : merge m s i.1 = s z i := by
  have hs : (cycleOf i.1).isSome := by rw [i.2];rfl
  unfold merge
  rw [dite_eq_left hs]
  have he := Option.some.inj ((Option.some_get hs).trans i.2)
  have h (y : ClosedLoop C) (h : cycleOf i.1 = some y) (hy : y = z) :
      s y ⟨i.1,h⟩ = s z i := by subst y; rfl
  exact h _ _ he

theorem on_open (m : F) (s : (z : ClosedLoop C) → Labels (Circuit z) F) (i : Path C) :
    merge m s i.1 = [m] := by
  unfold merge
  rw [dite_eq_right (by simp [i.2])]

def paid {X : Type} (e : FermionLine C → ℕ) (a : Labels (FermionLine C) X) :=
  (∀ f, 1 ≤ (a f).length) ∧
  ∀ z : ClosedLoop C, Gain (degree e z) (fun i : Circuit z => a i.1)

theorem cover (e : FermionLine C → ℕ) (m : F) (s : (z : ClosedLoop C) → Labels (Circuit z) F)
    (h : ∀ z, Gain (degree e z) (s z)) : paid e (merge m s) := by
  constructor
  · intro f
    unfold merge
    split
    · exact (h _).1 _
    · simp
  · intro z
    simp only [on_loop]
    exact h z

def openWeight (m : ℝ) (e : FermionLine C → ℕ) := ∏ i : Path C, (m:ℂ) ^ (e i.1)

theorem multiply (e : FermionLine C → ℕ) (s : (z : ClosedLoop C) → Labels (Circuit z) F)
    (w : ClosedLoop C → ℂ) (k : Kernels (FermionLine C) F) :
    fixed Φ e k * (∏ z, w z * listed (s z) (fun i : Circuit z => k i.1)) =
      (openWeight (Φ.mass Φ.openLine) e * ∏ z, w z) *
        listed (merge Φ.openLine s) k := by
  unfold listed
  rw [split_prod (C:=C)]
  simp only [openWeight,fixed,labelFactor,on_loop,on_open,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Finset.prod_mul_distrib]
  ring

variable [Fintype F]
theorem closed (h : PV Φ.mass Φ.coeff) (e : FermionLine C → ℕ)
    (he : ∀ z, Even (degree e z)) :
    Nonempty (Expansion Φ.mass (paid e) (pool Φ e)) := by
  let W (z : ClosedLoop C) := Classical.choice (gained (ι:=Circuit z) Φ.openLine h (he z))
  let K := (z : ClosedLoop C) → (W z).ι'
  let s (r : K) (z : ClosedLoop C) := (W z).den (r z)
  let w (r : K) (z : ClosedLoop C) := (W z).weight (r z)
  refine ⟨{ ι' := K, den := fun r => merge Φ.openLine (s r),
            weight := fun r => openWeight (Φ.mass Φ.openLine) e * ∏ z, w r z,
            pass := fun r => cover e _ _ (fun z => (W z).pass _), value := ?_ }⟩
  intro k hk
  rw [cycles]
  have hi (z : ClosedLoop C) := (W z).value (fun i : Circuit z => k i.1)
    (fun i x y => hk i.1 x y)
  simp only [hi,Fintype.prod_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => multiply Φ e (s r) (w r) k

end
end QED.PowerCounting
end
