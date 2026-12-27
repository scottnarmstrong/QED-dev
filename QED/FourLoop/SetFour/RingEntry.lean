/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingAmplitude
public import QED.FourLoop.SetTwo.MarkedPack

/-!
# The hosts of group IV(a)

`insertHost (i, j, a)` is the three-loop light-by-light diagram `i` (the numbering of `repSD`) with
the insertion `a` on the photon that ends at the open vertex `j`. The insertion is the electron
bubble or the photon counterterm with one of its two pairings of the photon fields
(`Mixed.first`). The loop momenta `0, 1, 2` are those of the common routing `SetDNest.sdMom` of the
six diagrams; the bubble has the loop momentum `3`.

`Pack` compares a list of rows of the campaign table with a list of such hosts.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Ends Linear basis)
open QED.ChainPilot.Marked (Rule Tip)
open QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open Complex QED.Dirac

namespace QED.FourLoop.Ring

/-- The loop vertex, among the loop sites `1, 2, 3`, that the photon of the open vertex `j` reaches
in the diagram `i`. This is `SetDLink.partnersSD` with the loop vertices counted from `0`. -/
def partner (i : Fin 6) (j : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] :
    Fin 6 → Fin 3 → Fin 3) i j

/-- The photon that ends at the loop site `s + 1` in the diagram `i`. -/
def source (i : Fin 6) (s : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]] :
    Fin 6 → Fin 3 → Fin 3) i s

theorem partner_source : ∀ i s, partner i (source i s) = s := by decide

theorem partner_eq : ∀ i j, SetDLink.partnersSD i j = (partner i j).natAdd 4 := by decide

theorem source_eq : ∀ i s, SetDNest.sdOrder i s = source i s := by decide

/-- The momentum that the photon `j` brings to the open line. -/
def absorbed (d : ℕ) : Fin 3 → Linear (3 + d) :=
  ![basis (.inl (Fin.castAdd d 0)), basis (.inl (Fin.castAdd d 1)),
    basis (.inr true) - basis (.inr false) - basis (.inl (Fin.castAdd d 0)) -
      basis (.inl (Fin.castAdd d 1))]

/-- The light-by-light diagram `i` with the piece `A` on the photon `j`. The ports `0, 1, 2` are at
the open vertices and the ports `3, 4, 5` at the loop sites `1, 2, 3`; the external photon is at the
loop site `0`. The open vertex `0` is at the output. The photon line `k < 3` starts at the port `k`,
and the photon line `3` leads from the insertion to the loop. -/
abbrev pieceHost (i : Fin 6) (j : Fin 3) (A : Piece) : Host where
  m := 2
  c := 3
  b := 6
  w := 4
  r := 1
  s := 3
  l := 3 + A.d
  A := fun _ => A
  rule := ![.gauge (some 2), .gauge (some 1), .gauge (some 0)]
  ringRule := ![.gauge none, .gauge (some 3), .gauge (some 4), .gauge (some 5)]
  probe := .inr 0
  start := ![.inl 0, .inl 1, .inl 2, .inr (0, 1)]
  stop := Fin.snoc (fun k : Fin 3 => if k = j then .inr (0, 0) else .inl ((partner i k).natAdd 3))
    (.inl ((partner i j).natAdd 3))
  electron := ![basis (.inr false) + absorbed A.d 2,
    basis (.inr false) + absorbed A.d 2 + absorbed A.d 1]
  ring := ![basis (.inl (Fin.castAdd _ 2)) - basis (.inr true) + basis (.inr false),
    basis (.inl (Fin.castAdd _ 2)) - absorbed A.d (source i 2) - absorbed A.d (source i 1),
    basis (.inl (Fin.castAdd _ 2)) - absorbed A.d (source i 2),
    basis (.inl (Fin.castAdd _ 2))]
  light := Fin.snoc (fun k : Fin 3 => -absorbed A.d k) (-absorbed A.d j)
  feed := fun _ => absorbed A.d j
  mainLoop := Fin.castAdd _
  localLoop := fun _ => Fin.natAdd 3

/-- A light-by-light diagram, one of its photons, and one of the three insertions. -/
abbrev Place := Fin 6 × Fin 3 × Fin 3

abbrev insertHost (x : Place) : Host := pieceHost x.1 x.2.1 (Mixed.first x.2.2)

variable {N : ℕ}

/-- The row `e` is the graph of the host `H`, and the momenta of the host are a routing of it. -/
def Routed (e : Entry N) (H : Host) :=
  ∃ X : Data e.row.rep H, Valid X e.row.grad ∧ Wired H ∧ Conserved X ∧ Invertible X

theorem Routed.value {e : Entry N} {H : Host} (h : Routed e H) (P : Params) (D : Ct)
    (p' p : Momentum) (t : Ends) :
    (e.sign : ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      jointEnergyFirstIntegral H.l (raw P D H p' p t) := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  rw [← e.actual]
  exact h.value hw hc hi P D p' p t

/-- The rows of `es` with the label IV(a) are the graphs of the listed hosts, in order. -/
def Pack (es : List (Entry N)) (xs : List Place) : Prop :=
  List.Forall₂ (fun e x => Routed e (insertHost x))
    (es.filter (fun r => decide (r.job = .IVa))) xs

private theorem concat {α β : Type*} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (p : List.Forall₂ R a b) (q : List.Forall₂ R a' b') :
    List.Forall₂ R (a ++ a') (b ++ b') := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

theorem Pack.append {es es' : List (Entry N)} {xs xs' : List Place}
    (p : Pack es xs) (q : Pack es' xs') : Pack (es ++ es') (xs ++ xs') := by
  unfold Pack
  rw [List.filter_append]
  exact concat p q

/-- The energy-first integral of the diagram of one host. -/
noncomputable def term (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) (x : Place) : ℂ :=
  jointEnergyFirstIntegral (insertHost x).l (raw P D (insertHost x) p' p t)

theorem Pack.values {es : List (Entry N)} {xs : List Place} (h : Pack es xs)
    (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    ((es.filter (fun r => decide (r.job = .IVa))).map fun e =>
      (e.sign : ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) = xs.map (term P D p' p t) := by
  unfold Pack at h
  generalize es.filter (fun r => decide (r.job = .IVa)) = l at h ⊢
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a.value P D p' p t]; rfl

end QED.FourLoop.Ring

end
