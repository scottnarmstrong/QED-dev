/-
Released under Apache 2.0.
Portions adapted from QED/GradedProof/X0OneCtVertex.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.FlowCollect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assigning a photon counterterm once, at its first slot
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Bridge
open Complex (I)
open scoped Classical
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec) (k : Line C → Vec)

def lightVertex (a : Wick.PhotonSlot κ) (x : Vec) :=
  if a.2.val = 0 ∧ κ a.1 = .photonCt then
    vertex P D g α β lor Φ.openLine (Φ.mass Φ.openLine) a.1 0 (fun _ => x)
  else 1

theorem assigned_slot (t : Fin N) (ht : κ t = .photonCt) (p : Wick.FermionVertex κ → Vec)
    (q : Wick.PhotonSlot κ → Vec) :
    ∏ i : Fin (κ t).photonSlots, lightVertex P Φ D g α β lor ⟨t,i⟩ (q ⟨t,i⟩) =
      vertex P D g α β lor Φ.openLine (Φ.mass Φ.openLine) t p q := by
  rw [pair_product ht (fun a => lightVertex P Φ D g α β lor a (q a))]
  simp only [lightVertex,first,second,ht, and_self, ite_true, one_ne_zero, false_and,
    ite_false, mul_one]
  unfold vertex Wick.vertexFactor
  split
  · rfl
  · rfl
  next h => simp [ht] at h
  · rfl

def allAt (φ : Flavoring F κ) (t : Fin N) :=
  vertex P D g α β lor (flOf Φ φ t) (Φ.mass (flOf Φ φ t)) t (psiMomentum₂ C pIn k)
    (photonMomentum₂ C kIn k)

def lightAt (a : Wick.PhotonSlot κ) :=
  lightVertex P Φ D g α β lor a (photonMomentum₂ C kIn k a)

theorem split_vertices (φ : Flavoring F κ) :
    ∏ t, allAt P Φ D g α β lor pIn kIn k φ t =
      (∏ t, spinAt P Φ D g α β lor pIn kIn k φ t) * ∏ a, lightAt P Φ D g α β lor kIn k a := by
  let A := allAt P Φ D g α β lor pIn kIn k φ
  let B := lightAt P Φ D g α β lor kIn k
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => κ t ≠ .photonCt) A,
    Fintype.prod_sigma]
  congr 1
  · exact Finset.prod_congr rfl fun t _ => by
      simp only [A,allAt,flOf,dite_eq_right t.2];rfl
  · rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => κ t ≠ .photonCt)
      (fun t => ∏ i, B ⟨t,i⟩)]
    have he : ∏ t : Wick.FermionVertex κ, ∏ i, B ⟨t.1,i⟩ = 1 := by
      refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun i _ => ?_
      simp [B, lightAt, lightVertex, t.2]
    rw [he,one_mul]
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht : κ t.1 = .photonCt := not_not.mp t.2
    simp only [A,allAt,flOf,dite_eq_left ht]
    exact (assigned_slot P Φ D g α β lor _ ht _ _).symm

def lightDegree (a : Wick.PhotonSlot κ) := 2 - atSlot a

theorem slot_poly (a : Wick.PhotonSlot κ) (s : ℝ) :
    AffPoly (lightDegree a) (fun x => lightVertex P Φ D g α β lor a (s • x)) := by
  unfold lightVertex
  split
  next h =>
    have ht := h.2
    rw [show lightDegree a = 2 by simp [lightDegree,atSlot,ht]]
    unfold vertex Wick.vertexFactor
    split
    next h' => simp [ht] at h'
    next h' => simp [ht] at h'
    next h' => simp [ht] at h'
    next h' =>
      let u := lor (first a.1 ht)
      let v := lor (second a.1 ht)
      let d := P.e ^ (2*(level g a.1 + 1)) * D.d₃ (level g a.1)
      have hq := (((AffPoly.dot s 0).mul (AffPoly.const (Minkowski.metric u v:ℂ))).add
        (((AffPoly.coord s 0 u).mul (AffPoly.coord s 0 v)).const_mul (-1))).const_mul
        (-(I / 2) * (d : ℂ))
      refine (congrArg (AffPoly 2) (funext fun ℓ => ?_)).mp hq
      simp only [add_zero,u,v,d,first,second]
      push_cast
      ring
  · exact AffPoly.const' _ _

end
end QED.PowerCounting
end
