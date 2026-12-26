/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSum

/-!
# Transport of signed representative values to the product index set
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open Complex OrderNine

variable (T : Table)

def tags := (List.range (9+1)).flatMap fun n => (T.rows n).map Entry.tag

def Covered (T : Table) := (tags T).Nodup ∧ (tags T).length = 54

noncomputable def part : Amplitude := fun P D p' p ε =>
  Graded.familyVertex { P with ε } (flavors P) D (selects T) 9 p' p

noncomputable def complement : Amplitude := fun P D p' p ε =>
  Graded.familyVertex { P with ε } (flavors P) D
    (fun C g => restSel C g ∧ ¬ selects T C g) 9 p' p

theorem decompose : rest = part T + complement T := by
  classical
  funext P D p' p ε μ
  ext i j
  have he : (fun {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ) =>
      restSel C g ∧ selects T C g) = @selects T := by
    funext N κ C g
    exact propext ⟨fun h => h.2,fun h => ⟨subset T h,h⟩⟩
  unfold part
  rw [← he]
  simp only [rest,complement,Pi.add_apply,Graded.familyVertex,Matrix.add_apply,
    Matrix.of_apply,← mul_add]
  apply congrArg ((1/I) * ·)
  unfold Graded.selectedPart
  simp only [← mul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.filter_filter,← Finset.filter_filter,Finset.sum_filter_add_sum_filter_not]

theorem sum_tags (h : Covered T) (f : Label → ℂ) :
    (∑ n ∈ Finset.range (9+1), ((T.rows n).map fun e => f e.tag).sum) = ∑ t, f t := by
  have he : (tags T).toFinset = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [List.toFinset_card_of_nodup h.1,h.2]
    decide
  rw [← he,List.sum_toFinset _ h.1]
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  simp only [tags,List.flatMap_def,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def]

noncomputable def signed (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4)
    (R : RepC N) :=
  (fermionSign R.rep : ℂ) *
  Graded.contractionValue P (flavors P) D R.rep R.grad (fun _ => p') (fun _ => p)
    (fun _ => p' - p) (fun _ => i) (fun _ => j) (fun _ => μ)

theorem eval (h : Covered T) (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4)
    (f : Label → ℂ) (hv : ∀ n, ∀ E ∈ T.rows n, signed P D p' p μ i j E.row = f E.tag) :
    part T P D p' p P.ε μ i j = (1/I) * ∑ t, f t := by
  change Graded.familyVertex P (flavors P) D _ _ p' p μ i j = _
  rw [signed_vertex,Matrix.of_apply,← sum_tags T h]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [repList,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun E he => hv n E he)

end QED.ChainPilot.Mixed
end
