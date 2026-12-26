/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCodes

/-! # Enumerating standard contractions along the directed fermion line -/

@[expose] public section
namespace QED.OpenCatalogue
open WickModel ChainProof.SetCLink ChainProof.SetEEnum

variable {N K : ℕ} {κ : Fin N → Wick.VertexKind}

def standard (κ : Fin N → Wick.VertexKind) :=
  (stdContractions κ N false).filter fun C => decide (SeCovered C)

def pack (w : Fin N → ℕ) (C : Contraction 1 1 (kinds w)) : RepC N := ⟨kinds w,C,grad w⟩

def entries (K N : ℕ) : List (RepC N) :=
  (codes N K).flatMap fun w => (standard (kinds w)).map (pack w)

def ordinary (R : RepC N) : ℕ :=
  ((List.finRange N).filter fun i => decide (R.kinds i = .gauge ∨ R.kinds i = .gaugeCt)).length

def tally (K N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let a := entries K N
  let c (n : ℕ) := (a.filter fun r => decide (ordinary r = n)).length
  (a.length,c 1,c 3,c 5,c 7,c 9)

theorem nine_gauges {R : RepC 9} (h : R ∈ entries 9 9) : ∀ i, R.kinds i = .gauge := by
  unfold entries at h
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
  obtain ⟨C,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨hp,hs⟩ := (mem_codes _).mp hw
  intro i
  rw [Fin.sum_univ_succAbove w i] at hs
  change w i + (∑ j : Fin 8, w (i.succAbove j)) = 9 at hs
  have h8 : 8 ≤ ∑ j, w (i.succAbove j) :=
    calc
      8 = ∑ _j : Fin 8, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hp _
  have hpi := hp i
  have he : w i = 1 := by omega
  change kind (w i) = .gauge
  rw [he]; rfl

end QED.OpenCatalogue
end
