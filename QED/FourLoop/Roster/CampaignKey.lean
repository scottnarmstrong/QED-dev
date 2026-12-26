/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCodes
public import QED.ChainProof.SetALinkSum
public import QED.ChainProof.EnumWitness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A graded incidence code rooted at an exterior fermion or a distinguished photon
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

/-- Externally rooted sectors used by the vertex and the two source equations. -/
class Rooted (nf na : ℕ) : Prop where
  fermion : nf ≤ 1
  exists_field : 0 < nf + na

instance : Rooted 1 1 := ⟨by decide,by decide⟩
instance : Rooted 1 0 := ⟨by decide,by decide⟩
instance : Rooted 0 2 := ⟨by decide,by decide⟩

def destination : Fin nf ⊕ Wick.FermionVertex κ → List (Fin N) :=
  Sum.elim (fun _ => []) (fun v => [v.1])

def forward (C : Contraction nf na κ) (t : Fin N) : List (Fin N) :=
  if h : κ t = .photonCt then [] else destination (C.1.1 (.inr ⟨t,h⟩))

/-- As in the three-point code, [] marks exit through photon zero.
An additional exterior leg is named by the current vertex and an
index outside the internal slot range. -/
def portAt (t : Fin N) : Fin na ⊕ Wick.PhotonSlot κ → List (Fin N × ℕ) :=
  Sum.elim (fun i => if i.val = 0 then [] else [(t,i.val+1)])
    (fun s => [(s.1,s.2.val)])

def contact (C : Contraction nf na κ) (t : Fin N) (i : ℕ) : List (Fin N × ℕ) :=
  if h : i < (κ t).photonSlots then
    portAt t (C.1.2 (.inr ⟨t,⟨i,h⟩⟩))
  else []

def neighbors (C : Contraction nf na κ) (t : Fin N) :=
  forward C t ++ (contact C t 0).map Prod.fst ++ (contact C t 1).map Prod.fst

def grow (C : Contraction nf na κ) (v : List (Fin N)) :=
  (v ++ v.flatMap (neighbors C)).reverse.dedup.reverse

def roots (C : Contraction nf na κ) : List (Fin N) :=
  if h : 0 < nf then destination (C.1.1 (.inl ⟨0,h⟩)) else
    if p : 0 < na then Sum.elim (fun _ => []) (fun s => [s.1]) (C.1.2 (.inl ⟨0,p⟩))
    else []

def visit (C : Contraction nf na κ) := (grow C)^[N] (roots C)

abbrev Digit := Wick.VertexKind × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
abbrev Code := List Digit

scoped instance digitEq : DecidableEq Digit := by
  letI : DecidableEq (List (ℕ × ℕ) × List (ℕ × ℕ)) := inferInstance
  infer_instance

def digit (C : Contraction nf na κ) (g : Graded.Grading κ)
    (v : List (Fin N)) (i : Fin N) : Digit :=
  let ι := fun t => v.idxOf t
  (κ i, OpenCatalogue.cost g i, (forward C i).map ι,
    (contact C i 0).map (Prod.map ι id), (contact C i 1).map (Prod.map ι id))

def signature (C : Contraction nf na κ) (g : Graded.Grading κ) :=
  (visit C).map (digit C g (visit C))

/-- This integer speeds up comparisons. Only inequalities between it and
other integers are used to distinguish graphs. Equality alone is never
used to identify a graph. -/
def number (c : Code) : ℕ :=
  let kind : Wick.VertexKind → ℕ
    | .gauge => 0
    | .gaugeCt => 1
    | .fermionCt => 2
    | .photonCt => 3
  let fp : List ℕ → ℕ := fun x => (x.head?.map Nat.succ).getD 0
  let pp : List (ℕ × ℕ) → ℕ := fun x => (x.head?.map fun y => if y.2 ≥ 2 then 1 else (y.1+1)*2+y.2).getD 0
  c.foldl (fun a d => a * 200000 + (((kind d.1 * 10 + d.2.1) * 10 + fp d.2.2.1) * 20
    + pp d.2.2.2.1) * 20 + pp d.2.2.2.2) 0

def code (R : RepC N) : Code := signature R.rep R.grad

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction nf na κ)

theorem forward_relabel (t : Fin N) :
    forward (relabelK π hκ C) (π t) = (forward C t).map π := by
  unfold forward
  by_cases h : κ t = .photonCt
  · rw [dite_eq_left h,dite_eq_left ((hκ t).trans h)]
    rfl
  rw [dite_eq_right h,dite_eq_right (by rwa [hκ])]
  have e := relabelK_fst_apply π hκ C (.inr ⟨t,h⟩)
  rw [extFK_inr] at e
  have hd (x : Fin nf ⊕ Wick.FermionVertex κ) :
      destination (extFK π hκ x) = (destination x).map π := by cases x <;> rfl
  rw [← hd,← e]
  rfl

theorem contact_relabel (t : Fin N) (i : ℕ) :
    contact (relabelK π hκ C) (π t) i = (contact C t i).map (Prod.map π id) := by
  unfold contact
  by_cases h : i < (κ t).photonSlots
  · have h' : i < (κ' (π t)).photonSlots := by rwa [hκ]
    rw [dite_eq_left h,dite_eq_left h']
    have e := relabelK_snd_apply π hκ C (.inr ⟨t,⟨i,h⟩⟩)
    rw [extPK_inr] at e
    have hs : psMap π hκ ⟨t,⟨i,h⟩⟩ = ⟨π t,⟨i,h'⟩⟩ := ps_ext rfl rfl
    rw [hs] at e
    rw [e]
    rcases C.1.2 (.inr ⟨t,⟨i,h⟩⟩) with j | s
    · simp only [extPK_inl,portAt,Sum.elim_inl]
      split <;> rfl
    · rfl
  · rw [dite_eq_right h,dite_eq_right (by rwa [hκ])]
    rfl

theorem neighbors_relabel (t : Fin N) :
    neighbors (relabelK π hκ C) (π t) = (neighbors C t).map π := by
  simp only [neighbors,forward_relabel,contact_relabel,List.map_append,List.map_map]
  rfl

theorem grow_relabel (v : List (Fin N)) :
    grow (relabelK π hκ C) (v.map π) = (grow C v).map π := by
  rw [grow,grow,flatMap_map_map π (neighbors_relabel π hκ C),← List.map_append,
    ← List.map_reverse,List.dedup_map_of_injective π.injective,List.map_reverse]

theorem visit_relabel : visit (relabelK π hκ C) = (visit C).map π := by
  unfold visit
  suffices ∀ n : ℕ, (grow (relabelK π hκ C))^[n] (roots (relabelK π hκ C)) =
      ((grow C)^[n] (roots C)).map π from this N
  intro n
  induction n with
  | zero =>
    change roots (relabelK π hκ C) = (roots C).map π
    unfold roots
    by_cases h : 0 < nf
    · rw [dite_eq_left h,dite_eq_left h,relabelK_fst_inl]
      cases C.1.1 (.inl ⟨0,h⟩) <;> rfl
    rw [dite_eq_right h,dite_eq_right h]
    by_cases p : 0 < na
    · rw [dite_eq_left p,dite_eq_left p,relabelK_snd_inl]
      cases C.1.2 (.inl ⟨0,p⟩) <;> rfl
    rw [dite_eq_right p,dite_eq_right p]
    rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,grow_relabel,Function.iterate_succ_apply']

theorem index_map (v : List (Fin N)) (t : Fin N) :
    (v.map π).idxOf (π t) = v.idxOf t := by
  induction v with
  | nil => rfl
  | cons a v ih => by_cases h : a = t <;> simp [h,π.injective.eq_iff,ih]

theorem digit_relabel (g : Graded.Grading κ) (v : List (Fin N)) (t : Fin N) :
    digit (relabelK π hκ C) (gradMap π hκ g) (v.map π) (π t) = digit C g v t := by
  simp only [digit,hκ,OpenCatalogue.cost_map,forward_relabel,contact_relabel,List.map_map]
  simp only [Function.comp_def,Prod.map,index_map]
  rfl

theorem signature_relabel (g : Graded.Grading κ) :
    signature (relabelK π hκ C) (gradMap π hκ g) = signature C g := by
  rw [signature,signature,visit_relabel,List.map_map]
  exact List.map_inj_left.mpr fun t _ => digit_relabel π hκ C g _ t


end Campaign

end
end QED.OrderNine
end
