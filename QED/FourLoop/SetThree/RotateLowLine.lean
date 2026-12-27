/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RotateLimit
public import QED.FourLoop.SetThree.RowsTable

/-!
# Open-line graphs with one or two photons and free photon functions

For a graph `x : LineGraph` with one or two photons, and one covariant function per photon
(`PhotonFun`), the integrand is written at complex loop momenta.

* `LineGraph.ker x P D A ε w`: the integrand at the photon momenta `w`, as a function of the two
  external momenta; `LineGraph.amp` is its energy-first integral. `ker_real` identifies it, at real
  momenta, with `LineGraph.integrand`.
* `LineGraph.Fit`: the conditions on the word that are used for the rotation. They are decidable and
  hold for all self-energy and vertex graphs of the tables with one or two photons (`fit_two`,
  `fit_self`, `fit_three`).
* `Turns`: the statement that an integrand can be rotated, with the limit `ε → 0` and the
  first derivative in the external momenta.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtLine (lineProd)
open QED.TwoLoop (jointEnergyFirstIntegral jointEnergyFirstIntegrable)
open QED.TwoLoop.Insertion (fermionCtMatrix)
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

namespace LineGraph

variable (x : LineGraph)

/-- The complex momentum of the electron line after the vertex `j`. -/
noncomputable def momentumC (p' p : Fin 4 → ℝ) (w : Fin x.c → Fin 4 → ℂ) (j : Fin x.m) :
    Fin 4 → ℂ :=
  cv (if x.passed j none then p' else p) + ∑ k, if x.under j k then w k else 0

/-- The complex momentum of the electron line before the vertex `i`. -/
noncomputable def incomingC (p' p : Fin 4 → ℝ) (w : Fin x.c → Fin 4 → ℂ) :
    Fin (x.m + 1) → Fin 4 → ℂ := Fin.cons (cv p) (x.momentumC p' p w)

/-- The matrix of a vertex at the complex momentum `κ` of the incoming line. -/
noncomputable def vertexC {c : ℕ} (P : Params) (D : Ct) (l : Option (Fin c × Fin 2) → Id)
    (κ : Fin 4 → ℂ) : Step c → Matrix (Fin 4) (Fin 4) ℂ
  | .gauge a => (I * P.e) • gamma (l a)
  | .current n a => (I * ((P.e ^ (2 * (n + 1)) * D.d₁ electron n * P.e : ℝ) : ℂ)) • gamma (l a)
  | .kinetic n => (-I) • (((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ) • slashC κ +
      ((P.e ^ (2 * (n + 1)) * D.dm electron n * P.m : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))

/-- The open line at complex loop momenta. -/
noncomputable def wordC (P : Params) (D : Ct) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (w : Fin x.c → Fin 4 → ℂ) (μ : Id) (d : Fin x.c → Duo) : Matrix (Fin 4) (Fin 4) ℂ :=
  lineProd x.m (fun i => vertexC P D (x.index μ d) (x.incomingC p' p w i) (x.step i))
    fun j => (1 / I) • epC P.m ε (x.momentumC p' p w j)

/-- **The integrand of the graph** at the complex photon momenta `w`, with the function `A k` for
the photon `k`. The prescription is `ε`; the prescription in `P` is not used. -/
noncomputable def ker (P : Params) (D : Ct) (A : Fin x.c → PhotonFun) (ε : ℝ)
    (w : Fin x.c → Fin 4 → ℂ) : VertexFun := fun p' p μ =>
  Mixed.norm x.c • ∑ d : Fin x.c → Duo,
    (∏ k, (A k).tensor ε (w k) (d k).1 (d k).2) • x.wordC P D ε p' p w μ d

/-- The energy-first integral of `ker`. -/
noncomputable def amp (P : Params) (D : Ct) (A : Fin x.c → PhotonFun) : ℝ → VertexFun :=
  fun ε p' p μ => Matrix.of fun s t =>
    jointEnergyFirstIntegral x.c fun ℓ => x.ker P D A ε (fun k => cv (ℓ k)) p' p μ s t

/-- The conditions on the word: one or two photons, no counterterm of the electron line at the first
vertex, every electron line is under a photon, and one of the lines that are under all photons does
not end at a counterterm of the electron line. -/
structure Fit : Prop where
  photons : x.c = 1 ∨ x.c = 2
  first : (x.step 0).port ≠ none
  covered : ∀ j : Fin x.m, ∃ k, x.under j k = true
  deep : ∃ j : Fin x.m, (∀ k, x.under j k = true) ∧ (x.step j.succ).port ≠ none

theorem fit_iff : x.Fit ↔ (x.c = 1 ∨ x.c = 2) ∧ (x.step 0).port ≠ none ∧
    (∀ j : Fin x.m, ∃ k, x.under j k = true) ∧
    ∃ j : Fin x.m, (∀ k, x.under j k = true) ∧ (x.step j.succ).port ≠ none :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

instance : Decidable x.Fit := decidable_of_iff _ x.fit_iff.symm

theorem _root_.QED.FourLoop.Rows.Step.port_raise {c : ℕ} (s : Step c) : s.raise.port = s.port := by
  cases s <;> rfl

theorem port_raise (i j : Fin (x.m + 1)) :
    Step.port (c := x.c) ((x.raise i).step j) = (x.step j).port := by
  change (Function.update x.step i (x.step i).raise j).port = _
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self, Step.port_raise]
  · rw [Function.update_of_ne h]

/-- The levels of the counterterms do not enter the conditions. -/
theorem Fit.raise {x : LineGraph} (h : x.Fit) (i : Fin (x.m + 1)) : (x.raise i).Fit := by
  have hu (j : Fin x.m) (k : Fin x.c) : (x.raise i).under j k = x.under j k := by
    have hp (a : Option (Fin x.c × Fin 2)) : (x.raise i).passed j a = x.passed j a := by
      refine congrArg (List.any (List.finRange (x.m + 1))) (funext fun l => ?_)
      exact congrArg (fun q => decide (l.val ≤ j.val) && decide (q = some a)) (x.port_raise i l)
    exact congrArg₂ (fun p q => p && !q) (hp _) (hp _)
  exact ⟨h.photons, (x.port_raise i 0).trans_ne h.first,
    fun j => (h.covered j).imp fun k hk => (hu j k).trans hk,
    h.deep.imp fun j hj => ⟨fun k => (hu j k).trans (hj.1 k),
      (x.port_raise i j.succ).trans_ne hj.2⟩⟩

end LineGraph

/-- The vertex graphs of order `e⁵`. -/
theorem fit_two : ∀ i, (graphTwo i).Fit := by decide +kernel

/-- The self-energy graphs of order `e⁴`. -/
theorem fit_self : ∀ i, (graphSelf i).Fit := by decide +kernel

/-- The vertex graphs of order `e⁷` with at least one counterterm. -/
theorem fit_three : ∀ i : Fin 121, 50 ≤ i.val → (graphThree i).Fit := by decide +kernel

/-! ### Real momenta -/

namespace LineGraph

variable (x : LineGraph)

theorem momentumC_cv (p' p : Fin 4 → ℝ) (ℓ : Fin x.c → Fin 4 → ℝ) (j : Fin x.m) :
    x.momentumC p' p (fun k => cv (ℓ k)) j = cv (x.momentum p' p ℓ j) := by
  funext μ
  simp only [momentumC, momentum, Pi.add_apply, Finset.sum_apply, cv, ofReal_add, ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [cv]

theorem incomingC_cv (p' p : Fin 4 → ℝ) (ℓ : Fin x.c → Fin 4 → ℝ) (i : Fin (x.m + 1)) :
    x.incomingC p' p (fun k => cv (ℓ k)) i = cv (x.incoming p' p ℓ i) := by
  refine Fin.cases rfl (fun j => ?_) i
  simp only [incomingC, incoming, Fin.cons_succ]
  exact x.momentumC_cv p' p ℓ j

theorem vertexC_cv {c : ℕ} (P : Params) (D : Ct) (l : Option (Fin c × Fin 2) → Id)
    (k : Fin 4 → ℝ) (s : Step c) : vertexC P D l (cv k) s = vertex P D l k s := by
  cases s with
  | gauge a => rfl
  | current n a => rfl
  | kinetic n =>
    simp only [vertexC, vertex, fermionCtMatrix, slashC_cv]

/-- **At real momenta `ker` is the integrand of the graph**, with the function of the photon `k`
given by `A k`. -/
theorem ker_real (P : Params) (D : Ct) (A : Fin x.c → PhotonFun) (ε : ℝ) (p' p : Fin 4 → ℝ)
    (μ : Id) (ℓ : Fin x.c → Fin 4 → ℝ) :
    x.ker P D A ε (fun k => cv (ℓ k)) p' p μ =
      x.integrand { P with ε := ε } D (fun k q a b => (A k).tensor ε (cv q) a b) p' p μ ℓ := by
  simp only [ker, integrand, wordC, word, incomingC_cv, momentumC_cv, vertexC_cv, epC_cv]
  rfl

/-- The value of the graph, for photon functions which are given by `A` at each prescription. -/
theorem amp_eq (P : Params) (D : Ct) (A : Fin x.c → PhotonFun) (ε : ℝ)
    {G : Fin x.c → (Fin 4 → ℝ) → Id → Id → ℂ}
    (hG : ∀ k q a b, G k q a b = (A k).tensor ε (cv q) a b) (p' p : Fin 4 → ℝ) (t : Ends) :
    x.amp P D A ε p' p t.2.2 t.1 t.2.1 = x.value { P with ε := ε } D G p' p t := by
  obtain rfl : G = fun k q a b => (A k).tensor ε (cv q) a b := by
    funext k q a b
    exact hG k q a b
  simp only [amp, value, Matrix.of_apply, ker_real]

end LineGraph

end QED.FourLoop.Rows

end
