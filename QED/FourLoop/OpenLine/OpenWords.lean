/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCensus
public import QED.FourLoop.OpenLine.OpenExamples

/-!
# Check the 47 bare parent families against the actual Wick search

A key is the nine partner positions, numbered 0 through 8, with 9 for the
external photon. We compare lists directly, without hashing. The fermion
pairing is in standard order. No identity of reflected amplitudes is used.
-/

@[expose] public section
namespace QED.OpenCatalogue.Families
open WickModel ChainProof.SetCLink OpenPilot.Examples

def readAt (R : RepC 9) (t : Fin 9) : ℕ :=
  if h : 0 < (R.kinds t).photonSlots then
    Sum.elim (fun _ => 9) (fun s => s.1.val) (R.rep.1.2 (.inr ⟨t,⟨0,h⟩⟩))
  else 10

def key (R : RepC 9) := (List.finRange 9).map (readAt R)
def wick := (entries 9 9).map key

/-- Find the other occurrence of each letter, returning the length if absent. -/
def partners (w : List ℕ) : List ℕ :=
  (List.range w.length).map fun i =>
    ((List.range w.length).find? fun j => j != i && w[j]? == w[i]?).getD w.length

def directions (w : List ℕ) :=
  if partners w == partners w.reverse then [w] else [w, w.reverse]

def parents := words.flatMap directions

/-- Put a distinct fifth letter at an internal gap. -/
def child (w : List ℕ) (s : ℕ) := partners (w.insertIdx (s+1) 4)
def children := parents.flatMap (fun w => (List.range 7).map (child w))
-- Only the permutation property matters. All comparisons are exact.
def bit (n : ℕ) (a : List ℕ) : Bool := ((a[8 - n/4]?.getD 0) / 2^(n%4)) % 2 == 0

def radix : ℕ → List (List ℕ) → List (List ℕ)
  | 0, l => l
  | n+1, l => if l.length < 2 then l else
    radix n (l.filter (bit n)) ++ radix n (l.filter fun x => !bit n x)

def ordered := radix 36

theorem radix_perm (n : ℕ) (l : List (List ℕ)) : (radix n l).Perm l := by
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih =>
    rw [radix]
    split
    · exact .refl _
    · exact ((ih _).append (ih _)).trans (List.filter_append_perm (bit n) l)

theorem parent_data :
    words.length = 47 ∧ parents.length = 74 ∧
    (words.filter fun w => partners w == partners w.reverse).length = 20 ∧
    parents.all good = true := by decide +kernel

theorem analytic (w : List ℕ) (hw : w ∈ parents) :
    Nonempty (OpenPilot.Cover (crosses w)) := by
  have h := List.all_eq_true.mp parent_data.2.2.2 w hw
  simp only [good,decide_eq_true_eq] at h
  exact has_cover _ h.2.2.1 h.2.2.2

end QED.OpenCatalogue.Families
end
