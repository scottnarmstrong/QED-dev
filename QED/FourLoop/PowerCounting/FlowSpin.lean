/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowEntry
public import QED.FourLoop.PowerCounting.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact degree and flavor dependence of a complete internal spin line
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
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec) (k : Line C → Vec)

/-- Equality is required only at counterterm vertices starting an internal line.
For open chains this follows directly from preservation. -/
def Shared (C : Contraction nf na κ) : Prop :=
  ∀ φ, Preserves Φ C φ → ∀ f : FermionLine C, κ f.1.1 ≠ .gauge →
    let l := level g f.1.1
    D.d₁ (φ f.1) l = D.d₁ Φ.openLine l ∧
    D.d₂ (φ f.1) l = D.d₂ Φ.openLine l ∧ D.dm (φ f.1) l = D.dm Φ.openLine l

def Permitted (C : Contraction nf na κ) :=
  ∀ f : FermionLine C, κ f.1.1 ≠ .fermionCt → blk (α f.1) ≠ blk (β f.1)

def spinNum (f : FermionLine C) (x : Vec) := spinVertex P Φ D g α β lor f.1 x *
  electronEntry (β f.1) (α f.tail) x

def spinOrder (f : FermionLine C) :=
  spinDegree α β f.1 + (1 - blockMass (β f.1) (α f.tail))

theorem spinNum_poly (f : FermionLine C) :
    AffPoly (spinOrder α β f) (spinNum P Φ D g α β lor f) :=
  (spin_poly P Φ D g α β lor _).mul (electron_poly _ _)

theorem spin_exact (h : Permitted α β C) (f : FermionLine C) :
    spinOrder α β f + massCount α β f + atSpin f = 2 := by
  unfold spinOrder spinDegree massCount atSpin blockMass
  by_cases hf : κ f.1.1 = .fermionCt
  · simp only [hf,ite_true]
    split_ifs <;> decide
  · simp only [hf,h f hf,ite_false]
    split <;> decide

theorem forbidden (h : ¬ Permitted α β C) (k : FermionLine C → Vec) :
    ∏ f, spinNum P Φ D g α β lor f (k f) = 0 := by
  unfold Permitted at h
  push Not at h
  obtain ⟨f,hf,hb⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ f) ?_
  unfold spinNum spinVertex vertex
  dsimp only
  rw [vertexFactor_pure (s:=f.1),ite_eq_left hb,ite_eq_right hf,mul_zero,zero_mul]

theorem internal_psi (f : FermionLine C) :
    psiMomentum₂ C pIn k f.1 = k (.inl f) := by
  unfold psiMomentum₂
  split
  next i h => exact absurd ((sigma f).symm.trans h) (by simp)
  · rfl

theorem share (hs : Shared Φ D g C) {φ : Flavoring F κ} (hp : Preserves Φ C φ)
    (f : FermionLine C) (M : ℝ) (p : Wick.FermionVertex κ → Vec) (q : Wick.PhotonSlot κ → Vec) :
    vertex P D g α β lor (φ f.1) M f.1.1 p q =
      vertex P D g α β lor Φ.openLine M f.1.1 p q := by
  by_cases hf : κ f.1.1 = .gauge
  · unfold vertex Wick.vertexFactor
    split
    · rfl
    all_goals rename_i h; simp [hf] at h
  · obtain ⟨h₁,h₂,hm⟩ := hs φ hp f hf
    unfold vertex
    dsimp only
    rw [h₁,h₂,hm]

def spinAt (φ : Flavoring F κ) (t : Wick.FermionVertex κ) :=
  vertex P D g α β lor (φ t) (Φ.mass (φ t)) t.1 (psiMomentum₂ C pIn k) (photonMomentum₂ C kIn k)

def electronAt (φ : Flavoring F κ) (f : FermionLine C) :=
  (1 / I) * QED.OneLoop.electronPropagator (Φ.mass (φ f.1)) P.ε (k (.inl f)) (β f.1) (α f.tail)

theorem spin_line (hs : Shared Φ D g C) {φ : Flavoring F κ} (hp : Preserves Φ C φ)
    (f : FermionLine C) :
    spinAt P Φ D g α β lor pIn kIn k φ f.1 * electronAt P Φ α β k φ f =
      spinNum P Φ D g α β lor f (k (.inl f)) *
        massFactor Φ P.ε (massCount α β f) (φ f.1) (k (.inl f)) := by
  unfold spinAt electronAt spinNum massFactor massCount
  rw [share P Φ D g α β lor hs hp,split_vertex,internal_psi,split_electron,pow_add]
  ring

end
end QED.PowerCounting
end
