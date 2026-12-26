/-
Released under Apache 2.0.
Portions adapted from QED/Frozen/Graded/ContractionAmplitude.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.FlowParity
public import QED.GradedProof.X0OneCtVertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the mass in propagator and spin-vertex entries
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Bridge
open Complex (I)
open scoped Classical
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)

def level (t : Fin N) : ℕ := if h : κ t = .gauge then 0 else g ⟨t, h⟩

def vertex (x : F) (M : ℝ) (t : Fin N) (p : Wick.FermionVertex κ → Vec)
    (q : Wick.PhotonSlot κ → Vec) :=
  let l := level g t
  let w := P.e ^ (2 * (l+1))
  Wick.vertexFactor P.e (w * D.d₁ x l) (w * D.d₂ x l) (w * D.dm x l) (w * D.d₃ l)
    M α β lor p q t

def spinVertex (t : Wick.FermionVertex κ) (k : Vec) :=
  vertex P D g α β lor Φ.openLine 1 t.1 (fun _ => k) 0

def spinDegree (t : Wick.FermionVertex κ) :=
  if κ t.1 = .fermionCt then 1 - blockMass (α t) (β t) else 0

/-- At the two-fermion counterterm the diagonal blocks carry mass and the
off-diagonal blocks are linear. Gauge vertices are constant in both momenta. -/
theorem spin_poly (t : Wick.FermionVertex κ) :
    AffPoly (spinDegree α β t) (spinVertex P Φ D g α β lor t) := by
  unfold spinDegree spinVertex vertex
  dsimp only
  by_cases hb : blk (α t) = blk (β t)
  · simp only [vertexFactor_pure (s:=t) (M:=1), hb, blockMass, ite_true, Nat.sub_self, ite_self]
    exact AffPoly.const _
  · simp only [vertexFactor_pure (s:=t) (M:=1), hb, blockMass, ite_false, Nat.sub_zero]
    by_cases hf : κ t.1 = .fermionCt
    · simp only [hf, ite_true]
      unfold Wick.vertexFactor
      split
      next h => simp [h] at hf
      next h => simp [h] at hf
      · exact affPoly_of_affine (affine_fermionCt _ _ _ _)
      next h => simp [h] at hf
    · simp only [hf, ite_false]
      unfold Wick.vertexFactor
      split
      · exact AffPoly.const _
      · exact AffPoly.const _
      next h => simp [h] at hf
      next h => exact absurd h t.2

theorem at_vertex_eq (x : F) (M : ℝ) (t : Wick.FermionVertex κ)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    vertex P D g α β lor x M t.1 p q =
      vertex P D g α β lor x M t.1 (fun _ => p t) 0 := by
  unfold vertex Wick.vertexFactor
  split
  · rfl
  · rfl
  · rfl
  next h => exact absurd h t.2

theorem split_vertex (t : Wick.FermionVertex κ) (M : ℝ)
    (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    vertex P D g α β lor Φ.openLine M t.1 p q =
      (M:ℂ) ^ blockMass (α t) (β t) * spinVertex P Φ D g α β lor t (p t) := by
  rw [at_vertex_eq]
  unfold spinVertex vertex
  dsimp only
  rw [vertexFactor_pure (s:=t),vertexFactor_pure (s:=t) (M:=1)]
  unfold blockMass
  split <;> simp

def electronEntry (a b : Fin 4) (k : Vec) := (1 / I) * electronNumerator 1 k a b

theorem electron_poly (a b : Fin 4) :
    AffPoly (1 - blockMass a b) (electronEntry a b) := by
  by_cases hb : blk a = blk b
  · unfold electronEntry
    simp only [blockMass,hb,ite_true,Nat.sub_self,electronNumerator_eq_ite]
    exact AffPoly.const _
  · simp only [blockMass,hb,ite_false,Nat.sub_zero]
    exact (affPoly_of_affine (electronNumerator_affine 1 a b)).const_mul _

theorem split_electron (M ε : ℝ) (k : Vec) (a b : Fin 4) :
    (1 / I) * QED.OneLoop.electronPropagator M ε k a b =
      electronEntry a b k * ((M:ℂ)^blockMass a b * dProd ε [M] k) := by
  rw [electronPropagator_apply,electronEntry,electronNumerator_eq_ite,electronNumerator_eq_ite]
  simp only [blockMass,dProd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  split <;> simp <;> ring

end
end QED.PowerCounting
end
