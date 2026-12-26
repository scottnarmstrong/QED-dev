/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenMatrix

/-!
# The 518 bare values, including the exact Lorentz and spin sums
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open Families OpenPilot OpenPilot.Examples
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)

theorem multiset : ((entries 9 9).map key).Perm (Index.catalogue.map Index.key) := by
  rw [Index.orders]
  exact Families.permutation

theorem parent_match {a : Index} (ha : a ∈ Index.catalogue) : ∃ R, Match R a := by
  obtain ⟨R,hr,e⟩ := List.mem_map.mp (multiset.mem_iff.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  exact ⟨R,hr,ha,e⟩

theorem wick_match {R : RepC 9} (hr : R ∈ entries 9 9) : ∃ a, Match R a := by
  obtain ⟨a,ha,e⟩ := List.mem_map.mp (multiset.mem_iff.mp (List.mem_map.mpr ⟨R,hr,rfl⟩))
  exact ⟨a,hr,ha,e.symm⟩

variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor)

def bare (Q : Params) (p' p : Vec) (μ i j : Lor) :=
  (Index.catalogue.map fun a => a.value Q p' p μ i j).sum

theorem bare_eq : tranche P Φ D p' p μ i j 8 = bare (Index.physical P Φ) p' p μ i j := by
  classical
  let Y := original (N:=9) P Φ D p' p μ i j
  let Z := fun a : Index => a.value (Index.physical P Φ) p' p μ i j
  let f := fun k : List ℕ =>
    if h : ∃ a ∈ Index.catalogue, a.key = k then Z (Classical.choose h) else 0
  have hy (R : RepC 9) (hr : R ∈ entries 9 9) : Y R = f (key R) := by
    obtain ⟨a,ha⟩ := wick_match hr
    have ht : ∃ b ∈ Index.catalogue, b.key = key R := ⟨a,ha.ha,ha.word.symm⟩
    have hm : Match R (Classical.choose ht) :=
      ⟨hr,(Classical.choose_spec ht).1,(Classical.choose_spec ht).2.symm⟩
    rw [show f (key R) = Z (Classical.choose ht) by simp only [f,dite_eq_left ht]]
    exact hm.routed P Φ D p' p μ i j
  have hz (a : Index) (ha : a ∈ Index.catalogue) : Z a = f a.key := by
    obtain ⟨R,m⟩ := parent_match ha
    rw [← m.word,← hy R m.hr]
    exact (m.routed P Φ D p' p μ i j).symm
  rw [tranche_eq]
  change ((entries 9 9).map Y).sum = (Index.catalogue.map Z).sum
  rw [List.map_congr_left (g:=f ∘ key) hy,List.map_congr_left (g:=f ∘ Index.key) hz,
    ← List.map_map,← List.map_map]
  exact (multiset.map f).sum_eq

theorem integral_exists (hε : 0 < P.ε) (a : Index) (ha : a ∈ Index.catalogue) :
    jointEnergyFirstIntegrable 4
      (fun ℓ => a.amplitude (Index.physical P Φ) ℓ p' p μ i j) := by
  obtain ⟨R,m⟩ := parent_match ha
  exact m.joint P Φ ⟨0,0,0,0⟩ p' p μ i j hε

theorem in_parents :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p μ =
      Matrix.of fun i j => (1/I) *
        ((∑ n ∈ Finset.range 8, tranche P Φ D p' p μ i j n) +
        bare (Index.physical P Φ) p' p μ i j) := by
  rw [in_photon_coordinates]
  ext i j
  rw [Matrix.of_apply,Matrix.of_apply,show 9 = 8+1 from rfl,Finset.sum_range_succ,bare_eq]

end
end QED.OpenCatalogue.Routing
end
