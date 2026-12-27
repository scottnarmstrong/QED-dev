/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardList

/-!
# Words with one longitudinal photon

An `Atom c` is a factor of an electron line with one longitudinal photon and `c` other photons. A
line knows its side of the external photon, whether it is under the longitudinal photon, and the
other photons above it. A `Dia` is a word of atoms together with the number `c`.

Both sides of `LongRows` are finite lists of such words, up to the names of the photons:
* `cutList B`: every graph of the list `B` with each of its photons in turn as the longitudinal one;
* `placeList n`: the two ends of the longitudinal photon at all places of the chains of irreducible
  graphs with `n` photons, in the order of the terms of `Blocks.graphs`.

`rename` exchanges the photons of a word with two photons if they do not occur in the order of their
names. The equality of the two lists after `rename`, up to the order, is a finite computation.

`check` is a decidable test for the power counting of a word.
-/

@[expose] public section

open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

/-- A factor of the electron line in a graph with one longitudinal photon and `c` other photons. In
a line and in a counterterm of the line, `o` is `true` on the outgoing side of the external photon,
`v` is `true` under the longitudinal photon, and `S` contains the other photons above the line.
`slash` is an end of the longitudinal photon, and `slashCt l` is an end at a vertex counterterm of
level `l`. -/
inductive Atom (c : ℕ)
  | line (o v : Bool) (S : Fin c → Bool)
  | gauge (a : Option (Fin c × Fin 2))
  | current (l : ℕ) (a : Option (Fin c × Fin 2))
  | kinetic (l : ℕ) (o v : Bool) (S : Fin c → Bool)
  | slash
  | slashCt (l : ℕ)

/-- A word of atoms with `c` photons beside the longitudinal one. -/
abbrev Dia := Σ c, List (Atom c)

variable {c : ℕ}

/-! ### Equality of words -/

/-- The test for equality of two atoms. -/
def Atom.same : Atom c → Atom c → Bool
  | .line o v S, .line o' v' S' => o == o' && (v == v' && decide (∀ i, S i = S' i))
  | .gauge a, .gauge a' => decide (a = a')
  | .current l a, .current l' a' => l == l' && decide (a = a')
  | .kinetic l o v S, .kinetic l' o' v' S' =>
    l == l' && (o == o' && (v == v' && decide (∀ i, S i = S' i)))
  | .slash, .slash => true
  | .slashCt l, .slashCt l' => l == l'
  | _, _ => false

theorem Atom.same_iff (a b : Atom c) : a.same b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Atom.same, funext_iff]

/-- The test for equality of two lists of atoms. -/
def sameList : List (Atom c) → List (Atom c) → Bool
  | [], [] => true
  | a :: L, b :: M => a.same b && sameList L M
  | _, _ => false

theorem sameList_iff : ∀ L M : List (Atom c), sameList L M = true ↔ L = M
  | [], [] => by simp [sameList]
  | [], _ :: _ => by simp [sameList]
  | _ :: _, [] => by simp [sameList]
  | a :: L, b :: M => by simp [sameList, Atom.same_iff, sameList_iff L M]

/-- The test for equality of two words. -/
def Dia.same (a b : Dia) : Bool := if h : b.1 = a.1 then sameList a.2 (h ▸ b.2) else false

theorem Dia.same_iff (a b : Dia) : a.same b = true ↔ a = b := by
  obtain ⟨c, L⟩ := a
  obtain ⟨d, M⟩ := b
  by_cases h : d = c
  · subst h; simp [Dia.same, sameList_iff]
  · simp [Dia.same, h, Ne.symm h]

instance (priority := high) decDia : DecidableEq Dia :=
  fun a b => decidable_of_iff _ (Dia.same_iff a b)

/-! ### The places of the longitudinal photon -/

/-- No photon. -/
def bare : Fin c → Bool := fun _ => false

namespace Atom

/-- The atom under the longitudinal photon. -/
def move : Atom c → Atom c
  | .line o _ S => .line o true S
  | .kinetic l o _ S => .kinetic l o true S
  | a => a

/-- The atom on the side `b` of the external photon. -/
def onSide (b : Bool) : Atom c → Atom c
  | .line _ v S => .line b v S
  | .kinetic l _ v S => .kinetic l b v S
  | a => a

/-- The atom with the outgoing end of the longitudinal photon. -/
def leave : Atom c → List (List (Atom c))
  | .line o v S => [[.line o v S, .slash, .line o true S]]
  | .kinetic l _ _ _ => [[.slashCt l]]
  | _ => []

/-- The atom with the incoming end of the longitudinal photon. -/
def enter : Atom c → List (List (Atom c))
  | .line o v S => [[.line o true S, .slash, .line o v S]]
  | .kinetic l _ _ _ => [[.slashCt l]]
  | _ => []

/-- The atom with both ends of the longitudinal photon. -/
def both : Atom c → List (List (Atom c))
  | .line o v S => [[.line o v S, .slash, .line o true S, .slash, .line o v S]]
  | _ => []

/-- Other names for the photons: `g` is the new name, `f` the old one if there is one. -/
def relabel {d : ℕ} (f : Fin d → Option (Fin c)) (g : Fin c → Fin d) : Atom c → Atom d
  | .line o v S => .line o v fun j => (f j).elim false S
  | .kinetic l o v S => .kinetic l o v fun j => (f j).elim false S
  | .gauge a => .gauge (a.map fun p => (g p.1, p.2))
  | .current l a => .current l (a.map fun p => (g p.1, p.2))
  | .slash => .slash
  | .slashCt l => .slashCt l

end Atom

/-- The incoming end at all places of a word. The outgoing end is on its left. -/
def enterAll : List (Atom c) → List (List (Atom c))
  | [] => []
  | a :: L => a.enter.map (· ++ L) ++ (enterAll L).map (a.move :: ·)

/-- The outgoing end at all places of a word. The incoming end is on its right. -/
def leaveAll : List (Atom c) → List (List (Atom c))
  | [] => []
  | a :: L => a.leave.map (· ++ L.map Atom.move) ++ (leaveAll L).map (a :: ·)

/-- Both ends at all places of a word. -/
def bothAll : List (Atom c) → List (List (Atom c))
  | [] => []
  | a :: L => a.leave.flatMap (fun s => (enterAll L).map (s ++ ·)) ++ a.both.map (· ++ L) ++
      (bothAll L).map (a :: ·)

/-- An end on the external line on the left of a word. -/
def headEnd (o : Bool) : List (Atom c) := [.slash, .line o true bare]

/-- An end on the external line on the right of a word. -/
def tailEnd (o : Bool) : List (Atom c) := [.line o true bare, .slash]

/-- The outgoing end on a word or on the external line on its left. -/
def leaveLeg (o : Bool) (L : List (Atom c)) : List (List (Atom c)) :=
  (headEnd o ++ L.map Atom.move) :: leaveAll L

/-- The incoming end on a word or on the external line on its right. -/
def enterLeg (o : Bool) (L : List (Atom c)) : List (List (Atom c)) :=
  (L.map Atom.move ++ tailEnd o) :: enterAll L

/-- Both ends on a word or on the external lines. -/
def bothLeg (L : List (Atom c)) : List (List (Atom c)) :=
  (enterLeg false L).map (headEnd true ++ ·) ++ bothAll L ++
    (leaveAll L).map (· ++ tailEnd false)

/-! ### Words of graphs, products and chains -/

/-- The atom of a vertex; `s` is the side and `S` the photons of the line that enters it. -/
def stepAtom (o : Bool) (S : Fin c → Bool) : Rows.Step c → Atom c
  | .gauge a => .gauge a
  | .current l a => .current l a
  | .kinetic l => .kinetic l o false S

/-- The word of a graph, from the outgoing to the incoming end. -/
def atoms (x : LineGraph) : List (Atom x.c) :=
  alt x.m (fun i => stepAtom
      (Fin.cons (α := fun _ => Bool) false (fun j => x.passed j none) i)
      (Fin.cons (α := fun _ => Fin x.c → Bool) bare (fun j => x.under j) i) (x.step i))
    fun j => .line (x.passed j none) false (x.under j)

/-- The product of two words, with the photons of the first one before those of the second one. -/
def Dia.mul (a b : Dia) : Dia := ⟨a.1 + b.1,
  a.2.map (Atom.relabel (Fin.addCases some fun _ => none) (Fin.castAdd b.1)) ++
  b.2.map (Atom.relabel (Fin.addCases (fun _ => none) some) (Fin.natAdd a.1))⟩

/-- All products of two words. -/
def mulAll (A B : List Dia) : List Dia := A.flatMap fun a => B.map a.mul

/-- The words which `F` gives for the graphs of a list. -/
def lift (F : ∀ {c}, List (Atom c) → List (List (Atom c))) (B : List LineGraph) : List Dia :=
  B.flatMap fun x => (F (atoms x)).map fun L => ⟨x.c, L⟩

/-- The propagator between two self-energies, under the longitudinal photon. -/
def link (o : Bool) : List Dia := [⟨0, [.line o true bare]⟩]

/-- The self-energies under the longitudinal photon. -/
def selfMoved (o : Bool) (n : ℕ) : List Dia :=
  lift (fun L => [(L.map (Atom.onSide o)).map Atom.move]) (selfList n)

/-- The chains of self-energies with at most two photons, under the longitudinal photon. -/
def chainAll (o : Bool) : ℕ → List Dia
  | 0 => link o
  | 1 => mulAll (mulAll (link o) (selfMoved o 1)) (link o)
  | 2 => mulAll (mulAll (link o) (selfMoved o 2)) (link o) ++
      mulAll (mulAll (mulAll (mulAll (link o) (selfMoved o 1)) (link o)) (selfMoved o 1)) (link o)
  | _ => []

/-- The outgoing end on an irreducible vertex graph or before it. -/
def vertLeave (n : ℕ) : List Dia := lift (leaveLeg true) (vertList n)

/-- The incoming end on an irreducible vertex graph or behind it. -/
def vertEnter (n : ℕ) : List Dia := lift (enterLeg false) (vertList n)

/-- The irreducible vertex graphs under the longitudinal photon. -/
def vertMoved (n : ℕ) : List Dia := lift (fun L => [L.map Atom.move]) (vertList n)

/-- Both ends on an irreducible vertex graph or on the external lines. -/
def vertBoth (n : ℕ) : List Dia := lift bothLeg (vertList n)

/-- The outgoing end on the last self-energy or before it. -/
def selfLeave (n : ℕ) : List Dia :=
  lift (fun L => leaveLeg true (L.map (Atom.onSide true))) (selfList n)

/-- The incoming end on the first self-energy or behind it. -/
def selfEnter (n : ℕ) : List Dia :=
  lift (fun L => enterLeg false (L.map (Atom.onSide false))) (selfList n)

/-- The products with `n` photons in the two factors. -/
def orders (n : ℕ) (F G : ℕ → List Dia) : List Dia :=
  (List.Nat.antidiagonal n).flatMap fun p => mulAll (F p.1) (G p.2)

/-- **The longitudinal photon at all places of the graphs with `n` other photons.** -/
def placeList (n : ℕ) : List Dia := vertBoth n ++
  orders n (fun a => orders a vertLeave (chainAll false)) selfEnter ++
  orders n (fun a => orders a selfLeave (chainAll true)) vertEnter ++
  orders n (fun a => orders a (fun v => orders v (fun s => orders s selfLeave (chainAll true))
    vertMoved) (chainAll false)) selfEnter

/-! ### A photon of a graph as the longitudinal one -/

/-- The name of the photon `j` when `k` is removed. -/
def rest (k j : Fin (c + 1)) : Option (Fin c) := (List.finRange c).find? fun i => k.succAbove i = j

/-- The atom when the photon `k` is the longitudinal one. -/
def Atom.cut (k : Fin (c + 1)) : Atom (c + 1) → Atom c
  | .line o _ S => .line o (S k) fun i => S (k.succAbove i)
  | .kinetic l o _ S => .kinetic l o (S k) fun i => S (k.succAbove i)
  | .gauge none => .gauge none
  | .gauge (some p) => (rest k p.1).elim .slash fun i => .gauge (some (i, p.2))
  | .current l none => .current l none
  | .current l (some p) => (rest k p.1).elim (.slashCt l) fun i => .current l (some (i, p.2))
  | .slash => .slash
  | .slashCt l => .slashCt l

/-- The words of a word with one of its photons as the longitudinal one. -/
def cuts : Dia → List Dia
  | ⟨0, _⟩ => []
  | ⟨c + 1, L⟩ => (List.finRange (c + 1)).map fun k => ⟨c, L.map (Atom.cut k)⟩

/-- **The graphs of a list with each photon in turn as the longitudinal one.** -/
def cutList (B : List LineGraph) : List Dia := B.flatMap fun x => cuts ⟨x.c, atoms x⟩

/-! ### The names of the photons -/

/-- The photon that occurs first in the word. -/
def firstPhoton : List (Atom c) → Option (Fin c)
  | [] => none
  | .gauge (some p) :: _ => some p.1
  | .current _ (some p) :: _ => some p.1
  | _ :: L => firstPhoton L

/-- The word with the names of the photons in the opposite order. -/
def Dia.reverse (d : Dia) : Dia :=
  ⟨d.1, d.2.map (Atom.relabel (fun i => some i.rev) Fin.rev)⟩

/-- The word in which the photon that occurs first has the name `0`, for at most two photons. -/
def Dia.rename (d : Dia) : Dia :=
  if (firstPhoton d.2).all fun j => j.val = 0 then d else d.reverse

/-! ### The conditions on a word -/

/-- The level of a counterterm of the electron line is at most `1`, and there is no end of the
longitudinal photon. -/
def Atom.plain : Atom c → Bool
  | .line _ v _ => !v
  | .kinetic l _ v _ => !v && decide (l ≤ 1)
  | .slash => false
  | .slashCt _ => false
  | _ => true

/-- The atom does not depend on the loop momenta. -/
def Atom.static : Atom c → Bool
  | .line _ _ _ => false
  | .kinetic _ _ _ _ => false
  | _ => true

/-- The line is under a photon, and under at most two photons beside the longitudinal one. -/
def Atom.roomy : Atom c → Bool
  | .line _ v S => decide ((v = true ∨ 1 ≤ (Finset.univ.filter fun j => S j = true).card) ∧
      (Finset.univ.filter fun j => S j = true).card ≤ 2)
  | _ => true

/-- The power counting of a word by its order: each photon of `T` has a line of its own which is
under this photon and under earlier ones only, and each counterterm of the electron line has a line
of the same momentum on its left or a constant momentum. -/
inductive Pays : List (Atom c) → Finset (Fin c) → Prop
  | nil : Pays [] ∅
  | static {L T} (a : Atom c) (ha : a.static = true) (h : Pays L T) : Pays (a :: L) T
  | line {L T} (o v : Bool) (S : Fin c → Bool) (h : Pays L T) : Pays (.line o v S :: L) T
  | pay {L T} (o v : Bool) (S : Fin c → Bool) (k : Fin c) (h : Pays L T)
      (hS : ∀ j, S j = true → j ≤ k) (hk : S k = true) (hT : k ∉ T) :
      Pays (.line o v S :: L) (insert k T)
  | absorb {L T} (l : ℕ) (o v : Bool) (S : Fin c → Bool) (h : Pays L T) :
      Pays (.line o v S :: .kinetic l o v S :: L) T
  | tree {L T} (l : ℕ) (o v : Bool) (S : Fin c → Bool) (hS : ∀ j, S j = false) (h : Pays L T) :
      Pays (.kinetic l o v S :: L) T

/-- A test for `Pays`. -/
def pays : List (Atom c) → Finset (Fin c) → Bool
  | [], T => decide (T = ∅)
  | .kinetic _ _ _ S :: L, T => decide (∀ j, S j = false) && pays L T
  | .line o v S :: .kinetic _ o' v' S' :: L, T =>
    decide (o = o' ∧ v = v' ∧ ∀ j, S j = S' j) && pays L T
  | .line _ _ S :: L, T => (List.finRange c).any (fun k =>
      decide (S k = true ∧ k ∈ T ∧ ∀ j, S j = true → j ≤ k) && pays L (T.erase k)) || pays L T
  | _ :: L, T => pays L T

theorem pays_line {o v : Bool} {S : Fin c → Bool} {L : List (Atom c)} {T : Finset (Fin c)}
    (ih : ∀ T, pays L T = true → Pays L T)
    (h : ((List.finRange c).any (fun k => decide (S k = true ∧ k ∈ T ∧ ∀ j, S j = true → j ≤ k) &&
      pays L (T.erase k)) || pays L T) = true) : Pays (.line o v S :: L) T := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hk
    obtain ⟨a, b, d⟩ := of_decide_eq_true h1
    have := (ih _ h2).pay o v S k d a (Finset.notMem_erase k T)
    rwa [Finset.insert_erase b] at this
  · exact (ih _ h).line o v S

/-- **The test is sound.** -/
theorem pays_sound : ∀ (L : List (Atom c)) (T : Finset (Fin c)), pays L T = true → Pays L T
  | [], T, h => by
    obtain rfl : T = ∅ := of_decide_eq_true h
    exact .nil
  | .gauge a :: L, T, h => (pays_sound L T h).static _ rfl
  | .current l a :: L, T, h => (pays_sound L T h).static _ rfl
  | .slash :: L, T, h => (pays_sound L T h).static _ rfl
  | .slashCt l :: L, T, h => (pays_sound L T h).static _ rfl
  | .kinetic l o v S :: L, T, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact (pays_sound L T h2).tree l o v S (of_decide_eq_true h1)
  | .line o v S :: .kinetic l o' v' S' :: L, T, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl, rfl, h3⟩ := of_decide_eq_true h1
    obtain rfl : S = S' := funext h3
    exact (pays_sound L T h2).absorb l o v S
  | [.line o v S], T, h => pays_line (fun T h => pays_sound [] T h) h
  | .line o v S :: .gauge a :: L, T, h => pays_line (fun T h => pays_sound (.gauge a :: L) T h) h
  | .line o v S :: .current l a :: L, T, h =>
    pays_line (fun T h => pays_sound (.current l a :: L) T h) h
  | .line o v S :: .slash :: L, T, h => pays_line (fun T h => pays_sound (.slash :: L) T h) h
  | .line o v S :: .slashCt l :: L, T, h =>
    pays_line (fun T h => pays_sound (.slashCt l :: L) T h) h
  | .line o v S :: .line o' v' S' :: L, T, h =>
    pays_line (fun T h => pays_sound (.line o' v' S' :: L) T h) h

/-- The conditions under which a word is integrable over the momenta of its photons. -/
def Dia.check (d : Dia) : Bool := d.2.all Atom.roomy && pays d.2 Finset.univ

end QED.FourLoop.SetThree.Ward.Long

end
