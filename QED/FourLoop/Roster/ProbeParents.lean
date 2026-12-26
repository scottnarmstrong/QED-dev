/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeWeight
public import QED.Frozen.Graded.SelfEnergyPart
public import QED.Frozen.Graded.VertexPart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite signed pairing of a self-energy and all its vertex children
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

def serials (T : Table 1 0 k) : Finset ℕ := (T.labels (fun _ => true)).toFinset

theorem registered (T : Table 1 0 k) {e : Parent k n} (hn : n ≤ k) (he : e ∈ T.rows n) :
    e.serial ∈ serials T := by
  refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr
    (Nat.lt_succ_of_le hn),List.mem_map_of_mem ?_⟩)
  exact List.mem_filter.mpr ⟨he,rfl⟩

theorem ids (T : Table 1 0 k) : ∀ x ∈ expected T, x.serial ∈ serials T := by
  intro x hx
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hx
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
  exact registered T (Nat.le_of_lt_succ (List.mem_range.mp hj)) he

def named (T : Table 1 0 k) (g : ∀ {n}, Parent k n → ℂ) (i : ℕ) :=
  ∑ n ∈ Finset.range (k+1),
    ((T.rows n).map fun e => if e.serial = i then g e else 0).sum

theorem distribute {α : Type} (I : Finset ℕ) (f : α → ℕ) (g : α → ℂ)
    (l : List α) (h : ∀ x ∈ l, f x ∈ I) :
    (l.map g).sum = ∑ i ∈ I, (l.map fun x => if f x = i then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,Finset.sum_ite_eq,hx,ite_true,hh]

theorem named_sum (T : Table 1 0 k) (g : ∀ {n}, Parent k n → ℂ) :
    (∑ n ∈ Finset.range (k+1), ((T.rows n).map g).sum) =
      ∑ i ∈ serials T, named T g i := by
  unfold named
  rw [Finset.sum_comm (s:=serials T)]
  refine Finset.sum_congr rfl fun n hn => distribute _ Entry.serial g _ ?_
  exact fun _ he => registered T (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) he

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (f : F) (p' p : Fin 4 → ℝ) (μ : Fin 4)

def selfTerm (T : Table 1 0 k) (i : ℕ) :=
  Matrix.of fun α β : Fin 4 => (1/I) * named T
    (Table.value P {Φ with openLine := f} D ![p] ![p] ![] ![α] ![β] ![]) i

def childTerm (L : List Trial) (R : List Child) (i : ℕ) :=
  Matrix.of fun α β : Fin 4 => (1/I) * byParent
    (weight P {Φ with openLine := f} D p' p μ α β) L R i

theorem self_part (T : Table 1 0 (2*k)) (ht : T.Complete) :
    Graded.selfEnergyPart P Φ D f k p =
      ∑ i ∈ serials T, selfTerm P Φ D f p T i := by
  ext α β
  simp only [Graded.selfEnergyPart,selfTerm,Matrix.sum_apply,Matrix.of_apply,← Finset.mul_sum]
  rw [T.raw ht P _ _ _ _ _ (by simp),Table.rawSum]
  exact congrArg ((1/I) * ·) (named_sum T (Table.value P {Φ with openLine := f}
    D ![p] ![p] ![] ![α] ![β] ![]))

theorem vertex_part {S : Table 1 0 (2*k)} {T : Table 1 1 (2*k+1)}
    (h : T.Complete) {L : List Trial} (hL : Paired S L (children T)) :
    Graded.vertexPart P Φ D f k p' p μ =
      ∑ i ∈ serials S, childTerm P Φ D f p' p μ L (children T) i := by
  ext α β
  simp only [childTerm,Matrix.sum_apply,Matrix.of_apply,← Finset.mul_sum]
  exact marked_sum P {Φ with openLine := f} D p' p μ α β h hL (ids S)

end Probe
end Campaign.Source

end
end QED.OrderNine
end
