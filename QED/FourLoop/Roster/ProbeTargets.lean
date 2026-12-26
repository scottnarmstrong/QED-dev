/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regrouping the vertex sum by the marked self-energies
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open Layout QED.ChainProof.SetCLink
namespace Probe

variable {k n : ℕ}

def output (e : Entry 1 1 k n) : Child :=
  ⟨n,⟨e.kinds,e.rep,e.grad⟩,e.discard⟩

def children (T : Table 1 1 k) :=
  (List.range (k+1)).flatMap fun r => (T.rows r).map output

theorem outputs (T : Table 1 1 k) :
    (children T).map Child.key = T.allKeys := by
  simp only [children,List.map_flatMap,List.map_map,Table.allKeys]
  rfl

abbrev Pair := Trial × Child

def rescued (x : Pair) := x.1.query.odd && !x.2.discarded

def byParent (f : Child → ℂ) (L : List Trial) (R : List Child) (i : ℕ) :=
  (((L.zip R).filter fun x => x.1.query.serial == i).map fun x => f x.2).sum

def active (g : Child → ℂ) (x : Child) := if x.discarded then 0 else g x

namespace Paired
variable {T : Table 1 0 k} {L : List Trial} {R : List Child}
variable (h : Paired T L R)
include h

theorem sum (g : Child → ℂ) : (R.map g).sum =
    ((L.zip R).map fun x => g x.2).sum := by
  have he := congrArg (List.map g) h.output
  rw [List.map_map] at he
  exact congrArg List.sum he.symm

theorem split (g : Child → ℂ) (p : Request → Bool) :
    (R.map g).sum = (((L.zip R).filter fun x => p x.1.query).map fun x => g x.2).sum +
      (((L.zip R).filter fun x => !p x.1.query).map fun x => g x.2).sum := by
  rw [h.sum g]
  suffices ∀ xs : List Pair, (xs.map fun x => g x.2).sum =
      ((xs.filter fun x => p x.1.query).map fun x => g x.2).sum +
      ((xs.filter fun x => !p x.1.query).map fun x => g x.2).sum from this _
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih => cases he : p x.1.query <;> simp [he,ih,add_left_comm,add_assoc]

theorem groups (g : Child → ℂ) {I : Finset ℕ}
    (hi : ∀ q ∈ expected T, q.serial ∈ I) :
    (R.map g).sum = ∑ i ∈ I, byParent g L R i := by
  rw [h.sum g]
  have hi' (x) (hx : x ∈ L.zip R) : x.1.query.serial ∈ I :=
    hi _ (h.requests_eq.mem_iff.mp (List.mem_map_of_mem hx))
  unfold byParent
  generalize L.zip R = xs at hi' ⊢
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hi' x List.mem_cons_self
    have hh := ih (fun y hy => hi' y (List.mem_cons_of_mem x hy))
    have he (i : ℕ) :
        (((x::xs).filter fun y => y.1.query.serial == i).map fun y => g y.2).sum =
        (if x.1.query.serial = i then g x.2 else 0) +
          ((xs.filter fun y => y.1.query.serial == i).map fun y => g y.2).sum := by
      by_cases ha : x.1.query.serial = i <;> simp [ha]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,hx,ite_true,List.map_cons,
      List.sum_cons,hh]

end Paired

end Probe
end Campaign.Source

end
end QED.OrderNine
end
