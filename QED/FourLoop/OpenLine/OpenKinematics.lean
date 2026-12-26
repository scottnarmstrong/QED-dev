/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenKey

/-!
# The four-loop denominator rows in both descriptions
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

namespace Index

def shift (a : Index) (i : Fin 8) (ℓ : Fin 4 → Vec) : Vec := ∑ j, a.bit i j • ℓ j

def fromSide (a : Index) (p' p : Vec) (i : Fin 8) := if a.incoming i then p else p'

def mom (a : Index) (ℓ : Fin 4 → Vec) (p' p : Vec) (i : Fin 8) :=
  a.shift i.rev ℓ + a.fromSide p' p i.rev

def q (a : Index) (ℓ : Fin 4 → Vec) (i : Fin 8) := restU + a.shift i.rev ℓ

def side (a : Index) (i : Fin 8) : Bool := !(a.incoming i.rev)

def label (a : Index) (μ : Lor) (r : Fin 4 → Lor) (v : Fin 9) : Lor :=
  if v = a.probe then μ else r (a.tag v)

theorem graph_vertex (a : Index) (i : Fin 8) (j : Fin 4) :
    (graph (crosses a.w)).v (e 4 (a.slot i)) j = a.bit i j := by simp [graph,e,bit]

theorem graph_photon (a : Index) (j k : Fin 4) :
    (graph (crosses a.w)).v (p 7 j) k = if k = j then 1 else 0 := by
  simp [graph,p,Pi.single_apply]

theorem shift_eq (a : Index) (i : Fin 8) (ℓ : Fin 4 → Vec) :
    a.shift i ℓ = ∑ j, (graph (crosses a.w)).v (e 4 (a.slot i)) j • ℓ j := by
  simp only [shift,graph_vertex]

theorem slot_count (s : Fin 7) (j : Fin 7) :
    (Finset.univ.filter (fun i => (Index.mk [] s).slot i = j)).card =
      if j = s then 2 else 1 := by revert s j; decide +kernel

theorem multiplicities (a : Index) (j : Fin 7) :
    (Finset.univ.filter (fun i => a.slot i = j)).card =
      if j = a.s then 2 else 1 := slot_count a.s j

end Index

namespace Match
variable {R : RepC 9} {a : Index}
variable (m : Match R a)
include m

theorem el_row (i : Fin 8) (j : Fin 4) :
    row m.labels (.inl (m.data.line i)) j = a.bit i.rev j := by
  change tube (m.phot j).1.1 (m.phot j).head.1 (m.std.strand i.rev).1.1 = _
  rw [m.std.head_at,m.phot_tail,m.phot_head]
  exact m.ok.2.2.2 i.rev j

theorem side_el (i : Fin 8) :
    external m.std (.inl (m.data.line i)) = if a.side i then ![0,1] else ![1,0] := by
  change (if (m.std.strand i.rev).1.1 < m.std.x0.1 then ![0,1] else ![1,0]) = _
  rw [m.std.head_at,m.probe]
  simp only [Index.side,Index.incoming,Bool.not_eq_true',decide_eq_false_iff_not,
    not_lt,Index.probe,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Nat.lt_succ_iff]

theorem pho_mom (p p' : Vec) (ℓ : Fin 4 → Vec) (c : Fin 4) :
    rowMom (row m.labels) (external m.std) p p' ℓ (.inr (m.data.phot c)) = ℓ c := by
  change rowMom (row m.labels) (external m.std) p p' ℓ (.inr (m.labels c)) = _
  simp only [rowMom,photon_row,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,external,Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]

theorem el_mom (p p' : Vec) (ℓ : Fin 4 → Vec) (i : Fin 8) :
    rowMom (row m.labels) (external m.std) p p' ℓ (.inl (m.data.line i)) = a.mom ℓ p' p i := by
  simp only [rowMom,m.el_row,m.side_el,Index.mom,Index.shift,Index.fromSide,Index.side]
  by_cases ht : a.incoming i.rev = true
  · simp [ht]
  · simp [Bool.eq_false_iff.mpr ht]

theorem el_q (ℓ : Fin 4 → Vec) (i : Fin 8) :
    a.q ℓ i = restU + ∑ s, row m.labels (.inl (m.data.line i)) s • ℓ s := by
  simp only [m.el_row,Index.q,Index.shift]

theorem pho_q (ℓ : Fin 4 → Vec) (c : Fin 4) :
    ℓ c = ∑ s, row m.labels (.inr (m.data.phot c)) s • ℓ s := by
  change ℓ c = ∑ s, row m.labels (.inr (m.labels c)) s • ℓ s
  simp [photon_row]

theorem order (v : Fin 9) : m.data.ord v = v.rev := rfl

theorem label (μ : Lor) (r : Fin 4 → Lor) (v : Fin 9) :
    m.data.lab μ r v = a.label μ r v := by
  change (if v = m.std.x0.1 then μ else r (a.tag v)) = _
  rw [m.probe]
  rfl

end Match

end
end QED.OpenCatalogue.Routing
end
