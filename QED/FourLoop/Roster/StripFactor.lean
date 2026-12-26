/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripOrder
public import QED.FourLoop.Roster.StripFlavor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact charge multiplier of a graded local vertex
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)

def source (φ : Graded.Flavoring F κ) (t : Fin N) : F :=
  if h : κ t = .photonCt then Φ.openLine else φ ⟨t,h⟩

theorem source_eq (φ : Graded.Flavoring F κ) (t : Fin N) :
    source Φ (flavors φ) t = source Φ φ t := by
  unfold source
  have hh : gKinds κ t ≠ .photonCt ↔ κ t ≠ .photonCt :=
    (gKind_ne_photonCt_iff (κ t)).symm
  split <;> split <;> first | rfl | grind

def delta (e : ℝ) (D : Counterterms F) (f : F) (k : ℕ) : ℝ := e ^ (2*(k+1)) * D.d₁ f k

def multiple (e : ℝ) (D : Counterterms F) (f : F) (g : Grading κ) (t : Fin N) :=
  if κ t = .gaugeCt then (delta e D f (level g t) : ℂ) else 1

def part (φ : Graded.Flavoring F κ) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) :=
  let j := level g t
  let f := source Φ φ t
  let c := P.e ^ (2*(j+1))
  Wick.vertexFactor P.e (c * D.d₁ f j) (c * D.d₂ f j) (c * D.dm f j) (c * D.d₃ j)
    (Φ.mass f) α β lor kψ kA t

theorem factor (φ : Graded.Flavoring F κ) (g : Grading κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) :
    part P Φ D φ g α β lor kψ kA t =
      multiple P.e D (source Φ φ t) g t *
        part P Φ D (flavors φ) (erase g) (α ∘ fvGK.symm) (β ∘ fvGK.symm)
          (lor ∘ psGK.symm) (kψ ∘ fvGK.symm) (kA ∘ psGK.symm) t := by
  simp only [part,source_eq,multiple,delta]
  rw [vertexFactor_gKinds]
  by_cases h : κ t = .gaugeCt
  · have ht : gKinds κ t = .gauge := by rw [gKinds,h];rfl
    rw [vertexFactor_eq_of_gauge (h:=ht),vertexFactor_eq_of_gauge (h:=ht)]
  · rw [levels g h]

end
end QED.OrderNine.VertexReduction
end
