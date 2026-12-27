/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsModel
public import QED.FourLoop.SetThree.RowsTable
public import QED.FourLoop.SetTwo.MarkedPack
public import QED.FourLoop.Shares.Hosts

/-!
# Rows of the tables as open-line graphs

* `Placed e x k a`: the row `e` of the campaign table is the graph `x` with the insertion `a` on the
  photon `k`. The insertion is the electron bubble or the photon counterterm with one of its two
  pairings of the photon fields (`Mixed.first`);
* `Pack` compares a list of rows with the label III with a list of such places;
* `VertexPlaced` and `SelfPlaced` are the same for the tables of the vertex of order `e⁷` and of the
  self-energy of order `e⁶`;
* `Drawn r x`: the contraction `r` is the graph `x` without an insertion.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends)
open QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open Complex

namespace QED.FourLoop.Rows

/-- The energy-first integral of the graph `x` with the insertion `a` on the photon `k`. -/
noncomputable def term (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) (x : LineGraph)
    (k : Fin x.c) (a : Fin 3) : ℂ :=
  jointEnergyFirstIntegral (x.host k (Mixed.first a)).l
    (rawAt P D (x.host k (Mixed.first a)) (fun i => down P D (x.step i).level) p' p t)

variable {N : ℕ}

/-- The row `e` is the graph `x` with the insertion `a` on the photon `k`, with the levels of the
counterterms, and the momenta of the host are a routing of it. -/
def Placed (e : Entry N) (x : LineGraph) (k : Fin x.c) (a : Fin 3) : Prop :=
  ∃ X : Data e.row.rep (x.host k (Mixed.first a)),
    Levelled X e.row.grad (fun i => (x.step i).level) ∧
      Wired (x.host k (Mixed.first a)) ∧ Conserved X ∧ Invertible X

theorem Placed.value {e : Entry N} {x : LineGraph} {k : Fin x.c} {a : Fin 3} (h : Placed e x k a)
    (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    (e.sign : ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = term P D p' p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  rw [← e.actual]
  exact h.value P D p' p t hw hc hi

/-- A graph of `graphThree`, one of its photons and one of the three insertions. -/
abbrev Place := (i : Fin 121) × Fin (graphThree i).c × Fin 3

/-- The place of the insertion `a` on the photon `k` of the graph `i`. -/
abbrev spot (i : Fin 121) (k : ℕ) (a : Fin 3) (h : k < (graphThree i).c := by decide +kernel) :
    Place := ⟨i, ⟨k, h⟩, a⟩

/-- The rows of `es` with the label III are the listed graphs with insertion, in order. -/
def Pack (es : List (Entry N)) (xs : List Place) : Prop :=
  List.Forall₂ (fun e x => Placed e (graphThree x.1) x.2.1 x.2.2)
    (es.filter (fun r => decide (r.job = .III))) xs

theorem concat {α β : Type*} {R : α → β → Prop} {a a' : List α} {b b' : List β}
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

theorem Pack.values {es : List (Entry N)} {xs : List Place} (h : Pack es xs)
    (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    ((es.filter (fun r => decide (r.job = .III))).map fun e =>
      (e.sign : ℂ) * Graded.contractionValue P (flavors P) D e.row.rep e.row.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)) =
      xs.map fun x => term P D p' p t (graphThree x.1) x.2.1 x.2.2 := by
  unfold Pack at h
  generalize es.filter (fun r => decide (r.job = .III)) = l at h ⊢
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a.value P D p' p t]

/-! ### The tables of the shares -/

/-- As `Placed`, for a row of the vertex table of order `e⁷`. -/
def VertexPlaced (e : Source.Entry 1 1 7 N) (x : LineGraph) (k : Fin x.c) (a : Fin 3) : Prop :=
  ∃ X : Data e.rep (x.host k (Mixed.first a)),
    Levelled X e.grad (fun i => (x.step i).level) ∧
      Wired (x.host k (Mixed.first a)) ∧ Conserved X ∧ Invertible X

theorem VertexPlaced.value {e : Source.Entry 1 1 7 N} {x : LineGraph} {k : Fin x.c} {a : Fin 3}
    (h : VertexPlaced e x k a) (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    (fermionSign e.rep : ℂ) * Graded.contractionValue P (flavors P) D e.rep e.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = term P D p' p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.value P D p' p t hw hc hi

/-- As `Placed`, for a row of the self-energy table of order `e⁶`. -/
def SelfPlaced (e : Source.Entry 1 0 6 N) (x : LineGraph) (k : Fin x.c) (a : Fin 3) : Prop :=
  ∃ X : Shares.Line.Data e.rep (x.host k (Mixed.first a)),
    Line.Levelled X e.grad (fun i => (x.step i).level) ∧
      Wired (x.host k (Mixed.first a)) ∧ Shares.Line.Conserved X ∧ Shares.Line.Invertible X

theorem SelfPlaced.value {e : Source.Entry 1 0 6 N} {x : LineGraph} {k : Fin x.c} {a : Fin 3}
    (h : SelfPlaced e x k a) (P : Params) (D : Ct) (p : Momentum) (t : Ends) :
    (fermionSign e.rep : ℂ) * Graded.contractionValue P (flavors P) D e.rep e.grad ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![] = term P D p p t x k a := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.value P D p t hw hc hi

/-! ### Graphs without an insertion -/

/-- The contraction `C` with the levels `g` is the graph `x`. -/
def Drawn {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ)
    (x : LineGraph) : Prop :=
  ∃ X : Data C x.plain, Levelled X g (fun i => (x.step i).level) ∧ Conserved X ∧ Invertible X

/-- As `Drawn`, without external photon. -/
def SelfDrawn {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) (g : Graded.Grading κ)
    (x : LineGraph) : Prop :=
  ∃ X : Shares.Line.Data C x.plain, Line.Levelled X g (fun i => (x.step i).level) ∧
    Shares.Line.Conserved X ∧ Shares.Line.Invertible X

theorem value_plain (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) (x : LineGraph) :
    jointEnergyFirstIntegral x.plain.l
        (rawAt P D x.plain (fun i => down P D (x.step i).level) p' p t) =
      x.value P D (fun _ => Mixed.light P) p' p t :=
  congrArg (jointEnergyFirstIntegral _) (funext fun ℓ => x.rawAt_plain P D p' p t ℓ)

theorem Drawn.value {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}
    {x : LineGraph} (h : Drawn C g x) (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) * Graded.contractionValue P (flavors P) D C g
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) =
      x.value P D (fun _ => Mixed.light P) p' p t := by
  obtain ⟨X, h, hc, hi⟩ := h
  exact (h.value P D p' p t (fun i => i.1.elim0) hc hi).trans (value_plain P D p' p t x)

theorem SelfDrawn.value {κ : Fin N → Wick.VertexKind} {C : Contraction 1 0 κ}
    {g : Graded.Grading κ} {x : LineGraph} (h : SelfDrawn C g x) (P : Params) (D : Ct)
    (p : Momentum) (t : Ends) :
    (fermionSign C : ℂ) * Graded.contractionValue P (flavors P) D C g ![p] ![p] ![]
        (fun _ => t.1) (fun _ => t.2.1) ![] =
      x.value P D (fun _ => Mixed.light P) p p t := by
  obtain ⟨X, h, hc, hi⟩ := h
  exact (h.value P D p t (fun i => i.1.elim0) hc hi).trans (value_plain P D p p t x)

end QED.FourLoop.Rows

end
