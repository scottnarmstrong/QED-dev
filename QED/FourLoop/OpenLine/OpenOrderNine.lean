/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenRouted

/-!
# The full graded four-loop open-line sum in independent photon coordinates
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

variable {F : Type} [Fintype F] [DecidableEq F]

def tranche (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor) (n : ℕ) : ℂ :=
  ((entries 9 (n+1)).attach.map (loaded (by decide : 0 < 9) P Φ D p' p μ i j)).sum

def original (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor) (R : RepC N) : ℂ :=
  Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p'-p)
    (fun _ => i) (fun _ => j) (fun _ => μ)

variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (p' p : Vec) (μ i j : Lor)

theorem tranche_eq (n : ℕ) :
    tranche P Φ D p' p μ i j n =
    ((entries 9 (n+1)).map (original P Φ D p' p μ i j)).sum := by
  rw [tranche,← List.attach_map_val (l:=entries 9 (n+1))]
  apply congrArg List.sum
  refine List.map_congr_left fun r _ => ?_
  let h := standard_of_entry (by decide : 0 < 9) _ r.2
  exact (h.value h.numbering P Φ D _ p' p μ i j).symm

theorem in_photon_coordinates :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p μ =
      Matrix.of fun i j => (1/I) * ∑ n ∈ Finset.range 9, tranche P Φ D p' p μ i j n := by
  have he : entries 9 0 = [] := List.length_eq_zero_iff.mp (congrArg Prod.fst count0)
  rw [order_nine]
  ext i j
  simp only [Matrix.of_apply,tranche_eq]
  conv_lhs => rw [show 10 = 9+1 from rfl,Finset.sum_range_succ',he,List.map_nil,List.sum_nil,add_zero]
  rfl

theorem integrable_open (hε : 0 < P.ε) {n : ℕ} (r : {R // R ∈ entries 9 (n+1)}) :
    let h := standard_of_entry (by decide : 0 < 9) r.1 r.2
    jointEnergyFirstIntegrable (loopCount r.1.rep)
      (fun ℓ => entry (h.routing h.numbering) P Φ D r.1.grad ℓ p' p μ i j) :=
  (every_term (by decide) P Φ D p' p μ i j hε r).1

theorem four_loop_open (hε : 0 < P.ε) :
    (census 9 = (1512,1,49,294,650,518)) ∧
    (Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p μ =
      Matrix.of fun i j => (1/I) * ∑ n ∈ Finset.range 9, tranche P Φ D p' p μ i j n) ∧
    ∀ n < 9, ∀ r : {R // R ∈ entries 9 (n+1)}, ∀ i j,
      let h := standard_of_entry (by decide : 0 < 9) r.1 r.2
      jointEnergyFirstIntegrable (loopCount r.1.rep)
        (fun ℓ => entry (h.routing h.numbering) P Φ D r.1.grad ℓ p' p μ i j) :=
  ⟨census_nine,in_photon_coordinates P Φ D p' p μ,
    fun _ _ r i j => integrable_open P Φ D p' p μ i j hε r⟩

end
end QED.OpenCatalogue.Routing
end
