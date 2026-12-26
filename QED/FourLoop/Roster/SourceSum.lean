/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceSheet
public import QED.FourLoop.Roster.OrbitSum
public import QED.FourLoop.Roster.CycleRevValue
public import QED.Frozen.Graded.OnePIPart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact finite sums for the two- and three-point inputs at fixed regulator values
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

def Entry.sample (r : Entry nf na k N) : Orbit.Sample nf na N := ⟨r.kinds,r.rep,r.grad⟩

namespace Table

variable (T : Table nf na k)

def packed : Orbit.ListAt nf na k where
  rows N := (T.even N).map Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible,s.degree,s.grades⟩
  distinct N := by
    rw [List.map_map]
    exact T.even_nodup N

theorem specified [Rooted nf na] (h : T.Complete) (hg : Graded.gradedOrder κ g = k) :
    T.packed.selected C g ↔ IsOnePI C ∧ ¬ HasOddCycle C := by
  constructor
  · rintro ⟨r,hr,π,hκ,rfl,rfl⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    rw [isOnePI_relabelK_iff,← even_iff,even_map]
    exact ⟨e.irreducible,e.parity.mp (by simpa using (List.mem_filter.mp he).2)⟩
  · rintro ⟨hi,ho⟩
    obtain ⟨e,he,ht⟩ := List.mem_map.mp (h _ _ hi hg).2
    have he' : e ∈ T.even N :=
      List.mem_filter.mpr ⟨he,by simp [(data hi ht).2.2.mpr ho]⟩
    exact ⟨e.sample,List.mem_map_of_mem he',(identifies e.irreducible hi).mp ht⟩

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

def value (e : Entry nf na k N) :=
  (e.sign : ℂ) * Graded.contractionValue P Φ D e.rep e.grad pOut pIn kIn αOut βIn μ

def keptSum :=
  ∑ n ∈ Finset.range (k+1), ((T.even n).map (value P Φ D pOut pIn kIn αOut βIn μ)).sum

def inputSum :=
  ∑ n ∈ Finset.range (k+1), ((T.inputs n).map (value P Φ D pOut pIn kIn αOut βIn μ)).sum

variable [Rooted nf na]
include hmom

theorem after_reversal (h : T.Complete) :
    Graded.onePIPart P Φ D nf na k pOut pIn kIn αOut βIn μ =
    Graded.selectedPart P Φ D nf na T.packed.selected k pOut pIn kIn αOut βIn μ := by
  classical
  unfold Graded.onePIPart Graded.selectedPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  have hg := (Finset.mem_filter.mp hv).2
  have he : (Finset.univ : Finset (Contraction nf na u)).filter (fun L =>
      T.packed.selected L v) = (Finset.univ.filter (fun L => IsOnePI L)).filter
      (fun L => ¬ HasOddCycle L) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun _ _ => T.specified h hg)
  rw [he,← Finset.sum_filter_add_sum_filter_not _ HasOddCycle]
  rw [Finset.filter_filter,sum_furry_revOne P Φ D v pOut pIn kIn hmom,zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp

theorem signed (h : T.Complete) :
    Graded.onePIPart P Φ D nf na k pOut pIn kIn αOut βIn μ =
      T.keptSum P Φ D pOut pIn kIn αOut βIn μ := by
  rw [T.after_reversal P Φ D pOut pIn kIn hmom αOut βIn μ h,
    Orbit.ListAt.formula _ _ _ _ _ _ _ hmom]
  simp only [keptSum,packed,List.map_map,Function.comp_def,Entry.sample,Entry.actual]
  rfl

end Table

end Campaign.Source

end
end QED.OrderNine
end
