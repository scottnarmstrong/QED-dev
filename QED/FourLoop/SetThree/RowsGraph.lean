/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwo.PortsSpin
public import QED.FourLoop.SetTwo.MarkedEntry

/-!
# Open-line graphs as words

A `LineGraph` is a word of vertices on one open electron line, from the incoming to the outgoing
end, with its photons and the levels of its electron counterterms. Its loop momenta are the momenta
of its photons, and each photon has its own function `G k` of its momentum and of the two Lorentz
indices. So the propagator of one photon can be replaced without a change in the others.

* `LineGraph.integrand` is the integrand as a matrix in the spinor indices, `LineGraph.value` its
  energy-first integral;
* `LineGraph.host` is the same graph with an insertion on the photon `k`, and `LineGraph.plain`
  without an insertion, in the form of `ChainPilot.Marked.Host`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.TwoLoop QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.ChainPilot
open QED.ChainPilot.Mixed (Piece Id Duo Ends Linear basis light)
open QED.ChainPilot.Marked (Host Rule Tip)
open QED.ChainProof.SetECtLine (lineProd)
open Complex

namespace QED.FourLoop.Rows

/-- A vertex of the open line with `c` photons. The end `(k, 0)` of the photon `k` is the one that
comes first on the line, `(k, 1)` the other, and `none` is the external photon. `gauge` is the
ordinary vertex, `current l` the vertex counterterm and `kinetic l` the counterterm of the electron
line, both of level `l`. -/
inductive Step (c : ℕ) where
  | gauge (a : Option (Fin c × Fin 2))
  | current (l : ℕ) (a : Option (Fin c × Fin 2))
  | kinetic (l : ℕ)
  deriving DecidableEq

namespace Step

variable {c : ℕ}

/-- The photon end at the vertex, if there is one. -/
def port : Step c → Option (Option (Fin c × Fin 2))
  | gauge a => some a
  | current _ a => some a
  | kinetic _ => none

/-- The level of a counterterm, and `0` at an ordinary vertex. -/
def level : Step c → ℕ
  | gauge _ => 0
  | current l _ => l
  | kinetic l => l

/-- The vertex is a counterterm. -/
def isCt : Step c → Bool
  | gauge _ => false
  | _ => true

/-- The same vertex with the level of a counterterm raised by one. -/
def raise : Step c → Step c
  | gauge a => gauge a
  | current l a => current (l + 1) a
  | kinetic l => kinetic (l + 1)

/-- The number of a photon end among the `c * 2` ends. -/
def slot (a : Fin c × Fin 2) : Fin (c * 2) := finProdFinEquiv a

/-- The vertex without its level. -/
def rule : Step c → Rule (c * 2)
  | gauge a => .gauge (a.map slot)
  | current _ a => .current (a.map slot)
  | kinetic _ => .kinetic

end Step

/-- An open-line graph: the word of its `m + 1` vertices, with `c` photons. -/
structure LineGraph where
  m : ℕ
  c : ℕ
  step : Fin (m + 1) → Step c
  deriving DecidableEq

namespace LineGraph

variable (x : LineGraph)

/-- The photon end `a` is at or before the vertex `j`. -/
def passed (j : Fin x.m) (a : Option (Fin x.c × Fin 2)) : Bool :=
  (List.finRange (x.m + 1)).any fun i => decide (i.val ≤ j.val) && decide ((x.step i).port = some a)

/-- The electron line after the vertex `j` is under the photon `k`. -/
def under (j : Fin x.m) (k : Fin x.c) : Bool :=
  x.passed j (some (k, 0)) && !x.passed j (some (k, 1))

/-- The vertex with the external photon. A graph without external photon gets its last vertex. -/
def probe : Fin (x.m + 1) :=
  ((List.finRange (x.m + 1)).find? fun i => decide ((x.step i).port = some none)).getD (Fin.last _)

/-- The momentum of the electron line after the vertex `j`: the external momentum and the momenta of
the photons above the line. -/
noncomputable def momentum (p' p : Momentum) (ℓ : Fin x.c → Momentum) (j : Fin x.m) : Momentum :=
  (if x.passed j none then p' else p) + ∑ k, if x.under j k then ℓ k else 0

/-- The momentum of the electron line before the vertex `i`. -/
noncomputable def incoming (p' p : Momentum) (ℓ : Fin x.c → Momentum) :
    Fin (x.m + 1) → Momentum := Fin.cons p (x.momentum p' p ℓ)

/-- The Lorentz index of a photon end. -/
def index (μ : Id) (d : Fin x.c → Duo) : Option (Fin x.c × Fin 2) → Id
  | none => μ
  | some (k, e) => if e = 0 then (d k).1 else (d k).2

/-- The matrix of a vertex. The counterterms of level `l` are the coefficients `D.d₁`, `D.d₂`,
`D.dm` of the electron at level `l`, with the power `P.e ^ (2 * (l + 1))`. -/
noncomputable def vertex {c : ℕ} (P : Params) (D : Ct) (l : Option (Fin c × Fin 2) → Id)
    (k : Momentum) : Step c → Matrix Id Id ℂ
  | .gauge a => (I * P.e) • gamma (l a)
  | .current n a => (I * ((P.e ^ (2 * (n + 1)) * D.d₁ electron n * P.e : ℝ) : ℂ)) • gamma (l a)
  | .kinetic n => (-I) • fermionCtMatrix (P.e ^ (2 * (n + 1)) * D.d₂ electron n)
      (P.e ^ (2 * (n + 1)) * D.dm electron n) P.m k

/-- The open line `V m * S (m - 1) * V (m - 1) * ⋯ * S 0 * V 0`, for the Lorentz indices `d` of the
photons and `μ` of the external photon. -/
noncomputable def word (P : Params) (D : Ct) (p' p : Momentum) (ℓ : Fin x.c → Momentum) (μ : Id)
    (d : Fin x.c → Duo) : Matrix Id Id ℂ :=
  lineProd x.m (fun i => vertex P D (x.index μ d) (x.incoming p' p ℓ i) (x.step i))
    fun j => (1 / I) • electronPropagator P.m P.ε (x.momentum p' p ℓ j)

/-- **The integrand of the graph** with the function `G k` in place of the propagator of the photon
`k`, whose momentum is `ℓ k`. -/
noncomputable def integrand (P : Params) (D : Ct) (G : Fin x.c → Momentum → Id → Id → ℂ)
    (p' p : Momentum) (μ : Id) (ℓ : Fin x.c → Momentum) : Matrix Id Id ℂ :=
  Mixed.norm x.c • ∑ d : Fin x.c → Duo, (∏ k, G k (ℓ k) (d k).1 (d k).2) • x.word P D p' p ℓ μ d

/-- **The value of the graph** at the prescription `P.ε`: the energy-first integral over the photon
momenta. The external data are `(α, β, μ)`: outgoing and incoming spinor index and the index of the
external photon. -/
noncomputable def value (P : Params) (D : Ct) (G : Fin x.c → Momentum → Id → Id → ℂ)
    (p' p : Momentum) (t : Ends) : ℂ :=
  jointEnergyFirstIntegral x.c fun ℓ => x.integrand P D G p' p t.2.2 ℓ t.1 t.2.1

/-- The regulated photon on every line but `k`, which has the function `G`. -/
noncomputable def onPhoton (P : Params) (k : Fin x.c) (G : Momentum → Id → Id → ℂ) :
    Fin x.c → Momentum → Id → Id → ℂ := Function.update (fun _ => light P) k G

/-- The vertices that are counterterms. -/
def ctSites : Finset (Fin (x.m + 1)) := Finset.univ.filter fun i => (x.step i).isCt

/-- The graph with the level of the counterterm at `i` raised by one. -/
def raise (i : Fin (x.m + 1)) : LineGraph := ⟨x.m, x.c, Function.update x.step i (x.step i).raise⟩

/-! ### The graph as a host -/

/-- The electron momentum after the vertex `j` as a linear form in the photon momenta, with `d` more
loop momenta that do not occur. -/
def form (d : ℕ) (j : Fin x.m) : Linear (x.c + d) :=
  basis (.inr (x.passed j none)) + ∑ k, if x.under j k then basis (.inl (Fin.castAdd d k)) else 0

/-- The graph with the piece `A` on the photon `k`: the photon runs from its first end to the piece
and from there to its second end. -/
abbrev host (k : Fin x.c) (A : Piece) : Host where
  m := x.m
  b := x.c * 2
  w := x.c + 1
  r := 1
  s := x.c
  l := x.c + A.d
  A := fun _ => A
  rule := fun i => (x.step i).rule
  probe := x.probe
  start := Fin.snoc (fun j => .inl (Step.slot (j, 0))) (.inr (0, 1))
  stop := Fin.snoc (fun j => if j = k then .inr (0, 0) else .inl (Step.slot (j, 1)))
    (.inl (Step.slot (k, 1)))
  electron := x.form A.d
  light := Fin.snoc (fun j => -basis (.inl (Fin.castAdd A.d j))) (-basis (.inl (Fin.castAdd A.d k)))
  feed := fun _ => basis (.inl (Fin.castAdd A.d k))
  mainLoop := Fin.castAdd _
  localLoop := fun _ => Fin.natAdd x.c

/-- The graph without an insertion. -/
abbrev plain : Host where
  m := x.m
  b := x.c * 2
  w := x.c
  r := 0
  s := x.c
  l := x.c + 0
  A := fun j => j.elim0
  rule := fun i => (x.step i).rule
  probe := x.probe
  start := fun j => .inl (Step.slot (j, 0))
  stop := fun j => .inl (Step.slot (j, 1))
  electron := x.form 0
  light := fun j => -basis (.inl (Fin.castAdd 0 j))
  feed := fun j => j.elim0
  mainLoop := Fin.castAdd _
  localLoop := fun j => j.elim0

end LineGraph

end QED.FourLoop.Rows

end
