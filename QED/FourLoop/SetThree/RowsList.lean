/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsPhoton
public import QED.FourLoop.Shares.DressedLine

/-!
# Lists of rows and the first-order change of a line graph

Let `G` be a list of line graphs. A `Spot G` is a graph with an insertion on one of its photons
(`PlaceOf G`), or a graph with one of its counterterms raised by one level (`LiftOf G`). `Fits`
compares a row of a table with a spot, and `fits_sum` says that rows which fit all spots, each once,
have the sum `∑ i, (G i).varied`.

`LineGraph.varied` is the first-order change of a graph: each photon in turn is replaced by
`renormalizedPhoton`, and each counterterm in turn by the counterterm of the next level.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.ChainProof
open scoped QED.TwoLoop.Enumeration
open QED.ChainPilot QED.ChainPilot.Marked
open QED.ChainPilot.Mixed (Ends light)
open QED.ChainPilot.KS (Physical)
open QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop QED.PowerCounting
open QED.FourLoop.Ring (renormalizedPhoton)
open Complex

namespace QED.FourLoop.Rows

/-! ### The first-order change -/

namespace LineGraph

variable (x : LineGraph) (P : Params) (E U D : Ct) (p' p : Momentum) (t : Ends)

/-- The graph with `renormalizedPhoton P D` on the photon `k`, and with the counterterms `E`. -/
noncomputable def marked (k : Fin x.c) : ℂ :=
  x.value P E (x.onPhoton P k (renormalizedPhoton P D)) p' p t

/-- The graph with the counterterm at `j` raised by one level, with the counterterms `U`. -/
noncomputable def lifted (j : Fin (x.m + 1)) : ℂ :=
  (x.raise j).value P U (fun _ => light P) p' p t

/-- **The first-order change of a graph**: each photon in turn is replaced by the photon with one
renormalized vacuum polarization, with the counterterms `E` at the vertices, and each counterterm in
turn is raised by one level, with the counterterms `U`. -/
noncomputable def varied : ℂ :=
  ∑ k, x.marked P E D p' p t k + ∑ j ∈ x.ctSites, x.lifted P U p' p t j

end LineGraph

/-! ### Spots -/

variable {n : ℕ} (G : Fin n → LineGraph)

/-- A graph of the list, one of its photons and one of the three insertions. -/
abbrev PlaceOf := (i : Fin n) × Fin (G i).c × Fin 3

/-- A graph of the list and one of its counterterms. -/
abbrev LiftOf := (i : Fin n) × {j : Fin ((G i).m + 1) // ((G i).step j).isCt}

/-- A graph with an insertion on a photon, or with a raised counterterm. -/
abbrev Spot := PlaceOf G ⊕ LiftOf G

variable {G}

/-- The insertion `a` on the photon `k` of the graph `i`. -/
abbrev mark (i : Fin n) (k : ℕ) (a : Fin 3) (h : k < (G i).c := by decide +kernel) : Spot G :=
  .inl ⟨i, ⟨k, h⟩, a⟩

/-- The raised counterterm at the vertex `j` of the graph `i`. -/
abbrev lift (i : Fin n) (j : ℕ) (h : j < (G i).m + 1 := by decide +kernel)
    (h' : ((G i).step ⟨j, h⟩).isCt := by decide +kernel) : Spot G := .inr ⟨i, ⟨j, h⟩, h'⟩

/-- The value of a spot. -/
noncomputable def Spot.value (P : Params) (E : Ct) (p' p : Momentum) (t : Ends) : Spot G → ℂ
  | .inl x => term P E p' p t (G x.1) x.2.1 x.2.2
  | .inr y => (G y.1).lifted P E p' p t y.2

variable {N K : ℕ}

/-- A vertex row is the graph of the spot. -/
def Fits (e : Source.Entry 1 1 K N) : Spot G → Prop
  | .inl x => ∃ X : Data e.rep ((G x.1).host x.2.1 (Mixed.first x.2.2)),
      Levelled X e.grad (fun i => ((G x.1).step i).level) ∧
        Wired ((G x.1).host x.2.1 (Mixed.first x.2.2)) ∧ Conserved X ∧ Invertible X
  | .inr y => Drawn e.rep e.grad ((G y.1).raise y.2)

/-- A self-energy row is the graph of the spot. -/
def SelfFits (e : Source.Entry 1 0 K N) : Spot G → Prop
  | .inl x => ∃ X : Shares.Line.Data e.rep ((G x.1).host x.2.1 (Mixed.first x.2.2)),
      Line.Levelled X e.grad (fun i => ((G x.1).step i).level) ∧
        Wired ((G x.1).host x.2.1 (Mixed.first x.2.2)) ∧ Shares.Line.Conserved X ∧
        Shares.Line.Invertible X
  | .inr y => SelfDrawn e.rep e.grad ((G y.1).raise y.2)

theorem Drawn.raised {e : Source.Entry 1 1 K N} {x : LineGraph} (h : Drawn e.rep e.grad x)
    {i : Fin n} {j : {j : Fin ((G i).m + 1) // ((G i).step j).isCt}} (hx : x = (G i).raise j) :
    Fits e (.inr ⟨i, j⟩ : Spot G) := by
  subst hx
  exact h

theorem SelfDrawn.raised {e : Source.Entry 1 0 K N} {x : LineGraph}
    (h : SelfDrawn e.rep e.grad x) {i : Fin n}
    {j : {j : Fin ((G i).m + 1) // ((G i).step j).isCt}} (hx : x = (G i).raise j) :
    SelfFits e (.inr ⟨i, j⟩ : Spot G) := by
  subst hx
  exact h

theorem Fits.value {e : Source.Entry 1 1 K N} {s : Spot G} (h : Fits e s) (P : Params) (E : Ct)
    (p' p : Momentum) (t : Ends) :
    ((fermionSign e.rep : ℤ) : ℂ) * Graded.contractionValue P (flavors P) E e.rep e.grad
        (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2) = s.value P E p' p t := by
  cases s with
  | inl x =>
    obtain ⟨X, h, hw, hc, hi⟩ := h
    exact h.value P E p' p t hw hc hi
  | inr y => exact Drawn.value h P E p' p t

theorem SelfFits.value {e : Source.Entry 1 0 K N} {s : Spot G} (h : SelfFits e s) (P : Params)
    (E : Ct) (p : Momentum) (t : Ends) :
    ((fermionSign e.rep : ℤ) : ℂ) * Graded.contractionValue P (flavors P) E e.rep e.grad
        ![p] ![p] ![] (fun _ => t.1) (fun _ => t.2.1) ![] = s.value P E p p t := by
  cases s with
  | inl x =>
    obtain ⟨X, h, hw, hc, hi⟩ := h
    exact h.value P E p t hw hc hi
  | inr y => exact SelfDrawn.value h P E p t

theorem Fits.regular {e : Source.Entry 1 1 K N} {x : PlaceOf G} (h : Fits e (.inl x : Spot G))
    (hK : K ≤ 9) {P : Params} {E : Ct} (hp : Regulated P) (hE : Uniform (flavors P) E 2)
    (hε : 0 < P.ε) (p' p : Momentum) (t : Ends) : Regular P E p' p t (G x.1) x.2.1 x.2.2 := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.regular hw hc hi e.irreducible (e.degree.le.trans hK) hp hE hε p' p t

theorem SelfFits.regular {e : Source.Entry 1 0 K N} {x : PlaceOf G}
    (h : SelfFits e (.inl x : Spot G)) (hK : K ≤ 9) {P : Params} {E : Ct} (hp : Regulated P)
    (hE : Uniform (flavors P) E 2) (hε : 0 < P.ε) (p : Momentum) (t : Ends) :
    Regular P E p p t (G x.1) x.2.1 x.2.2 := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.regular hw hc hi e.irreducible (e.degree.le.trans hK) hp hE hε p t

/-! ### Sums over lists -/

theorem forall₂_map {α β γ : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) (f : α → γ) (g : β → γ) (hf : ∀ x y, R x y → f x = g y) :
    a.map f = b.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, hf _ _ h]

theorem forall₂_exists {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {y : β} (hy : y ∈ b) : ∃ x, R x y := by
  induction h with
  | nil => exact absurd hy List.not_mem_nil
  | cons h _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, h⟩
    · exact ih hy

/-- A list without repetition that is as long as the type has elements is the whole type. -/
theorem complete_list {α : Type*} [Fintype α] [DecidableEq α] {l : List α} (h : l.Nodup)
    (hc : l.length = Fintype.card α) (x : α) : x ∈ l := by
  have := Finset.eq_univ_of_card l.toFinset (by rw [List.toFinset_card_of_nodup h, hc])
  exact List.mem_toFinset.mp (this ▸ Finset.mem_univ x)

theorem sum_list {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] {l : List α}
    (h : l.Nodup) (hc : l.length = Fintype.card α) (f : α → M) : (l.map f).sum = ∑ x, f x := by
  rw [← List.sum_toFinset f h]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun x =>
    List.mem_toFinset.mpr (complete_list h hc x)) fun _ _ => rfl

variable {P : Params} {D E U : Ct}

/-- **The insertions on all photons of all graphs.** -/
theorem sum_places (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (h₃ : E.d₃ 0 = D.d₃ 0) (h₀ : ∀ i, ((G i).step 0).port ≠ none) (p' p : Momentum) (t : Ends)
    (hF : ∀ x : PlaceOf G, Regular P E p' p t (G x.1) x.2.1 x.2.2) :
    ∑ x : PlaceOf G, term P E p' p t (G x.1) x.2.1 x.2.2 =
      ∑ i, ∑ k, (G i).marked P E D p' p t k := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ =>
    (sum_term p' p t (G i) k h hd he h1 h₃ (h₀ i) fun a => hF ⟨i, k, a⟩).2

/-- The raised counterterms of all graphs. -/
theorem sum_lifts (p' p : Momentum) (t : Ends) :
    ∑ y : LiftOf G, (G y.1).lifted P U p' p t y.2 =
      ∑ i, ∑ j ∈ (G i).ctSites, (G i).lifted P U p' p t j := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subtype (G i).ctSites (fun j => by simp [LineGraph.ctSites])
    fun j => (G i).lifted P U p' p t j).symm

/-- Insertions and raised counterterms with the same counterterms `E`. -/
theorem sum_spots (h : Physical P) (hd : lower P D) (he : 0 < P.ε) (h1 : P.ε ≤ 1)
    (h₃ : E.d₃ 0 = D.d₃ 0) (h₀ : ∀ i, ((G i).step 0).port ≠ none) (p' p : Momentum) (t : Ends)
    (hF : ∀ x : PlaceOf G, Regular P E p' p t (G x.1) x.2.1 x.2.2) :
    ∑ s : Spot G, s.value P E p' p t = ∑ i, (G i).varied P E E D p' p t := by
  rw [Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (sum_places h hd he h1 h₃ h₀ p' p t hF)
    (sum_lifts (P := P) (U := E) p' p t)).trans ?_
  rw [← Finset.sum_add_distrib]
  rfl

/-! ### Selected parts of a table -/

/-- A selection that is the list `T` at the order `K` is the sum of the rows of `T`. -/
theorem listed_formula {nf na : ℕ} [Rooted nf na] (T : Orbit.ListAt nf na K)
    (S : Shares.Selection nf na)
    (hS : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → (S C g ↔ T.selected C g))
    (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ D nf na S K pOut pIn kIn αOut βIn μ =
      ∑ N ∈ Finset.range (K + 1), ((T.rows N).map fun r => ((fermionSign r.rep : ℤ) : ℂ) *
        contractionValue P Φ D r.rep r.grad pOut pIn kIn αOut βIn μ).sum := by
  classical
  rw [← T.formula P Φ D pOut pIn kIn hmom αOut βIn μ]
  unfold selectedPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS C g (Finset.mem_filter.mp hg).2

/-- The rows of a table that satisfy `q`. -/
def sieve {nf na : ℕ} (T : Source.Table nf na K) (q : ∀ {N}, Source.Entry nf na K N → Bool)
    [Rooted nf na] : Orbit.ListAt nf na K where
  rows N := ((T.rows N).filter q).map Source.Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible, s.degree, s.grades⟩
  distinct n := by
    rw [List.map_map]
    exact (T.checked n).sublist (List.filter_sublist.map _)

end QED.FourLoop.Rows

end
