/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenClassify
public import QED.FourLoop.Statement.OrderNineSplit
public import QED.ChainProof.SetALinkSum

/-!
# The two insertion positions determine a canonical vertex order
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

open SetALink

def walk (C : Contraction 1 1 κ) : List (Fin N) :=
  let a := fvt (C.1.1 (.inl 0))
  let b := a.flatMap (fstep C)
  let c := b.flatMap (fstep C)
  let trail := fun z : List (Fin N) =>
    let u := z.flatMap (pstep C)
    let w := u.flatMap (fstep C)
    let x := w.flatMap (fstep C)
    u ++ w ++ x ++ x.flatMap (fstep C)
  c ++ b ++ a ++ trail c ++ trail a

def order (C : Contraction 1 1 κ) := (walk C).reverse.dedup.reverse

scoped instance keyDecidable (n : ℕ) :
    DecidableEq (Wick.VertexKind × ℕ × List (Fin n) × List (Fin n) × List ℕ) := by
  letI : DecidableEq (List (Fin n) × List ℕ) := inferInstance
  infer_instance

def key (R : RepC N) :=
  (List.finRange N).map fun i =>
    (R.kinds i, OpenCatalogue.cost R.grad i, fstep R.rep i, pstep R.rep i, pidx R.rep i)

theorem order_relabel (π : Equiv.Perm (Fin N)) (h : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) : order (relabelK π h C) = (order C).map π := by
  have hf := flatMap_map_map π (fstep_relabelK π h C)
  have hp := flatMap_map_map π (pstep_relabelK π h C)
  have he : walk (relabelK π h C) = (walk C).map π := by
    simp only [walk,fvt_relabelK_inl,hf,hp,List.map_append]
  rw [order,order,he,← List.map_reverse,List.dedup_map_of_injective π.injective,List.map_reverse]

theorem equal_orbit {R T : RepC N} {π π' : Equiv.Perm (Fin N)}
    (hr : order R.rep = List.finRange N) (ht : order T.rep = List.finRange N)
    (h : ∀ t, κ (π t) = R.kinds t) (h' : ∀ t, κ (π' t) = T.kinds t)
    (hc : relabelK π h R.rep = relabelK π' h' T.rep)
    (hg : gradMap π h R.grad = gradMap π' h' T.grad) : R = T ∧ π = π' := by
  have he := congrArg order hc
  rw [order_relabel,order_relabel,hr,ht] at he
  have hp : π = π' := Equiv.ext fun t => List.map_inj_left.mp he t (List.mem_finRange t)
  subst π'
  exact ⟨OpenCatalogue.same π h h' hc hg,rfl⟩

end QED.ChainPilot.Mixed
end
