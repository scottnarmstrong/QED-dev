/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleChords

/-!
# Conservation at every internal vertex

A bubble carries q and q+k. Hence it contributes exactly a difference of
two incidences of k, cancelled by the two adjacent photon lines. A photon
counterterm identifies the two incidences at one vertex.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}

def pF (p' p : Vec) (ℓ : Fin (n+1) → Vec) : Edge n → Vec
  | .inl j => (if j = 0 then p else p') - ℓ 0
  | .inr (i,false) => ℓ i.succ
  | .inr (i,true) => ℓ i.succ + ℓ 0

def pG (k : Vec) (i : Fin 4) := if i = 0 then k else -k

def atV (v u : Fin N) (p : Vec) : Vec := if u = v then p else 0

theorem atV_add (v u : Fin N) (p q : Vec) : atV v u (p+q) = atV v u p + atV v u q := by
  unfold atV
  split <;> simp

theorem atV_sub (v u : Fin N) (p q : Vec) : atV v u (p-q) = atV v u p - atV v u q := by
  unfold atV
  split <;> simp

theorem atV_neg (v u : Fin N) (p : Vec) : atV v u (-p) = -atV v u p := by
  unfold atV
  split <;> simp

def residue (X : Data C n d) (v : Fin N) (k : Vec) (j : Fin 3) :=
  atV v (X.a (.inr (j,true))).1 k - atV v (X.a (.inr (j,false))).1 k

theorem split_pos (S : Shape n d) (f : Fin 3 → Vec) :
    (∑ i, f i) = (∑ i, f (S.bubble i)) + ∑ i, f (S.ct i) := by
  simpa only [List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,Function.comp_def,id]
    using (S.cover.map f).sum_eq.symm

namespace Valid

variable (h : Valid X S)
include h

def mom (p' p : Vec) (ℓ : Fin (n+1) → Vec) : Line C → Vec
  | .inl e => pF p' p ℓ (h.lines.symm e)
  | .inr g => pG (ℓ 0) (h.photonsEquiv.symm g)

theorem mom_e (p' p : Vec) (ℓ : Fin (n+1) → Vec) (j : Edge n) :
    h.mom p' p ℓ (.inl (X.e j)) = pF p' p ℓ j := by rw [mom,h.pre_e]

theorem mom_g (p' p : Vec) (ℓ : Fin (n+1) → Vec) (j : Fin 4) :
    h.mom p' p ℓ (.inr (X.g j)) = pG (ℓ 0) j := by rw [mom,h.pre_g]

theorem input_iff (t : Wick.FermionVertex κ) :
    C.1.1 (.inr t) = .inl 0 ↔ t = X.v (.inl 0) := by
  exact ⟨fun e => Sum.inr.inj (C.1.1.injective (e.trans h.input.symm)), fun e => e ▸ h.input⟩

theorem external (p' p : Vec) (v : Fin N) :
    externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p'-p) v =
      atV v (X.v (.inl 0)).1 p + atV v (X.v (.inl 1)).1 (p'-p) - atV v (X.v (.inl 2)).1 p' := by
  have ex : (X.a (.inl 1)).1 = (X.v (.inl 1)).1 := h.attach (.inl 1)
  rw [externalMomentum_one_one]
  simp only [h.input_iff,h.output,h.probe,Sum.inr.injEq,exists_eq_right,exists_eq_right',ex,atV]

theorem bubble_flow (p' p : Vec) (ℓ : Fin (n+1) → Vec) (v : Fin N) (i : Fin n) :
    (∑ b, (atV v (X.v (near (.inr (i,b)))).1 (pF p' p ℓ (.inr (i,b))) -
      atV v (X.v (far (.inr (i,b)))).1 (pF p' p ℓ (.inr (i,b))))) =
    residue X v (ℓ 0) (S.bubble i) := by
  have ea (b : Bool) : (X.a (.inr (S.bubble i,b))).1 = (X.v (.inr (i,b))).1 :=
    h.attach (.inr (i,b))
  rw [Fintype.sum_bool,residue,ea,ea]
  simp only [near,far,pF,Bool.not_true,Bool.not_false,atV_add]
  abel

theorem fermion_flow (p' p : Vec) (ℓ : Fin (n+1) → Vec) (v : Fin N)
    [Fintype (FermionLine C)] :
    (∑ e : FermionLine C, (atV v e.1.1 (h.mom p' p ℓ (.inl e)) -
        atV v e.tail.1 (h.mom p' p ℓ (.inl e)))) =
      atV v (X.v (.inl 0)).1 (ℓ 0) - atV v (X.v (.inl 2)).1 (ℓ 0) +
      (∑ j, residue X v (ℓ 0) j) -
      externalMomentum C (fun _ => p') (fun _ => p) (fun _ => p'-p) v := by
  rw [h.sum_e,Fintype.sum_sum_type,Fintype.sum_prod_type,h.external,split_pos S]
  have hz (i : Fin d) : residue X v (ℓ 0) (S.ct i) = 0 := by
    rw [residue,h.attachCt,h.attachCt,sub_self]
  simp only [h.head,h.tail,h.mom_e,h.bubble_flow,hz,Finset.sum_const_zero,add_zero]
  rw [Fin.sum_univ_two]
  simp only [near,far,pF,Fin.succ_zero_eq_one,Fin.castSucc_zero,Fin.castSucc_one,
    one_ne_zero,ite_false,ite_true,atV_sub]
  rw [show (1 : Fin 2).succ = 2 from rfl]
  abel

theorem photon_flow (p' p : Vec) (ℓ : Fin (n+1) → Vec) (v : Fin N)
    [Fintype (PhotonLine C)] :
    (∑ g : PhotonLine C, (atV v g.head.1 (h.mom p' p ℓ (.inr g)) -
        atV v g.1.1 (h.mom p' p ℓ (.inr g)))) =
      atV v (X.v (.inl 2)).1 (ℓ 0) - atV v (X.v (.inl 0)).1 (ℓ 0) -
      ∑ j, residue X v (ℓ 0) j := by
  have ea (i : Fin 3) : (X.a (.inl i)).1 = (X.v (.inl i)).1 := h.attach (.inl i)
  rw [h.sum_g,Fin.sum_univ_four,Fin.sum_univ_three]
  simp [h.dst,h.src,h.mom_g,start,finish,pG,atV_neg,ea,residue]
  abel

theorem conserved (p' p : Vec) (ℓ : Fin (n+1) → Vec) :
    IsConserved C (fun _ => p') (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ) := by
  classical
  intro v
  rw [inflow,Fintype.sum_sum_type]
  simp only [Line.ends]
  change (∑ e : FermionLine C, (atV v e.1.1 (h.mom p' p ℓ (.inl e)) -
      atV v e.tail.1 (h.mom p' p ℓ (.inl e)))) +
    (∑ g : PhotonLine C, (atV v g.head.1 (h.mom p' p ℓ (.inr g)) -
      atV v g.1.1 (h.mom p' p ℓ (.inr g)))) + _ = _
  rw [h.fermion_flow,h.photon_flow]
  abel

theorem forced (p' p : Vec) (r : Fin (n+1) → Vec) :
    lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) r = h.mom p' p (transform p r) := by
  funext f
  refine (eq_lineMomentum₂_of_isConserved (h.conserved _ _ _) (fun g hg => ?_) f).symm
  obtain ⟨i,rfl⟩ := (h.cycle _).mp hg
  rw [h.chord_momentum]
  cases i using Fin.cases with
  | zero =>
    simp [Data.chord,h.mom_e,pF,transform_zero]
  | succ j =>
    simp [Data.chord,h.mom_e,pF,transform_zero,transform_succ]

end Valid

end Path

end
end QED.ChainPilot.Spectral
end
