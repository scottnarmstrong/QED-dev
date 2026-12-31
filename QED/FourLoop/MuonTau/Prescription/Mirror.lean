module

public import QED.FourLoop.MuonTau.Links
import QED.ChainProof.SetEMirror
import QED.ChainProof.GradedMirrorConj

/-! Reversal invariance of the selected graph families. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Classical Matrix

namespace QED.FourLoop

open WickModel (Contraction)
open Graded (Grading)
open ChainProof.Conj (ccC)

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Grading κ}

theorem onOpenLine_ccC (t : Fin N) : OnOpenLine (ccC C) t ↔ OnOpenLine C t := by
  simp only [OnOpenLine, ChainProof.Conj.ccC_fst, Equiv.Perm.sameCycle_inv]

theorem sameElement_ccC (s t : Fin N) : SameElement (ccC C) s t ↔ SameElement C s t := by
  simp only [SameElement, ChainProof.Conj.ccC_fst, Equiv.Perm.sameCycle_inv]

theorem isVPElement_ccC (k : ℕ) (x y : Wick.PhotonSlot κ) :
    IsVPElement (ccC C) g k x y ↔ IsVPElement C g k x y := by
  simp only [IsVPElement, onOpenLine_ccC, sameElement_ccC, ChainProof.Conj.ccC_snd]

theorem isSetIIa_ccC : IsSetIIa (ccC C) g ↔ IsSetIIa C g := by
  simp only [IsSetIIa, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isSetIIc_ccC : IsSetIIc (ccC C) g ↔ IsSetIIc C g := by
  simp only [IsSetIIc, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isSetIb_ccC : IsSetIb (ccC C) g ↔ IsSetIb C g := by
  simp only [IsSetIb, onOpenLine_ccC, sameElement_ccC, isVPElement_ccC,
    ChainProof.Conj.ccC_snd]

theorem isLevelTwoInsertion_ccC : IsLevelTwoInsertion (ccC C) g ↔ IsLevelTwoInsertion C g := by
  simp only [IsLevelTwoInsertion, ChainProof.SetEMirror.isOpenLineOnly_ccC_iff]

namespace MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open ChainProof (IsMirrorRel chargeConj_lim_eq_of_eventually)

/-- Charge conjugation preserves the selection, at every grading. -/
theorem Family.select_ccC (G : Family) : G.select (ccC C) g ↔ G.select C g := by
  cases G <;>
    simp only [Family.select, ChainProof.GradedMirror.isOnePI_ccC_iff,
      ChainProof.Conj.isVPChain_ccC_iff, isSetIb_ccC, isSetIIa_ccC, isSetIIc_ccC,
      isLevelTwoInsertion_ccC]

/-- The fixed-prescription mirror identity passes to the selected limits. -/
theorem Family.mirror (G : Family) {n : ℕ} (P : Params) (H : Fin n → HeavyLepton)
    (D : Terms n) : IsMirrorRel P.m (G.limit P H D) := by
  intro p' p _ V W hv hw μ
  refine chargeConj_lim_eq_of_eventually
    (X := fun ε => Graded.familyVertex {P with ε} (leptonFlavors P H) D G.select 9 p' p μ)
    (Y := fun ε => Graded.familyVertex {P with ε} (leptonFlavors P H) D G.select 9 p p' μ)
    (hv μ) (hw μ) (.of_forall fun ε => ?_)
  exact ChainProof.GradedMirror.chargeConj_familyVertex {P with ε} (leptonFlavors P H) D _
    (fun _ _ h => (G.select_ccC).mpr h) (fun _ _ h => h.1) _ _ _ _

end MuonTau
end QED.FourLoop

end
