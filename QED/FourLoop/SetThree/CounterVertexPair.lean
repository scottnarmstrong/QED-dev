/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexKinds

/-!
# The graphs with two photons and one counterterm: words and the statement of the sums

* `pairWord s`: the 27 graphs with one counterterm on the crossed (`s = 0`) or rainbow (`s = 1`)
  skeleton: at the vertex `v` or on the line `l` of the graph with the external photon on the
  segment `j`.
* `pair_table`: their numbers in the list of graphs.
* `SumsTwo`: the statement that the projected integrands of a family of graphs with two photons add
  up to the traces of the skeleton `s` with given coefficients.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.OrderNine QED.Dirac QED.Algebra.DiracTrace
open QED.ChainPilot
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtNumLink
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

open LineGraph Step

/-- The photon ends and the external photon along the skeleton `(s, j)`. -/
def skelPort (s : Fin 2) (j : Fin 3) : Fin 5 → Option (Fin 2 × Fin 2) :=
  let a : Option (Fin 2 × Fin 2) := some (0, 0)
  let b : Option (Fin 2 × Fin 2) := some (1, 0)
  let c : Option (Fin 2 × Fin 2) := some (![0, 1] s, 1)
  let d : Option (Fin 2 × Fin 2) := some (![1, 0] s, 1)
  ![![a, none, b, c, d], ![a, b, none, c, d], ![a, b, c, none, d]] j

/-- The word of the skeleton `(s, j)` with a counterterm of level `0` at the vertex `v`. -/
def pairG (s : Fin 2) (j : Fin 3) (v : Fin 5) : Fin 5 → Step 2 := fun i =>
  if i = v then .current 0 (skelPort s j i) else .gauge (skelPort s j i)

/-- The word of the skeleton `(s, j)` with a counterterm of level `0` on the line `l`. -/
def pairF (s : Fin 2) (j : Fin 3) (l : Fin 4) : Fin 6 → Step 2 := fun i =>
  if i = l.succ.castSucc then .kinetic 0 else .gauge (skelPort s j (l.succ.predAbove i))

/-- The 27 graphs with two photons and one counterterm on the skeleton `s`. -/
def pairWord (s : Fin 2) : Fin 3 × (Fin 5 ⊕ Fin 4) → Word 2
  | (j, .inl v) => ⟨4, pairG s j v⟩
  | (j, .inr l) => ⟨5, pairF s j l⟩

/-- The position of the skeleton `(s, j)` in the list of the six skeletons. -/
def skelIdx (s : Fin 2) (j : Fin 3) : ℕ := 3 * s.val + (2 - j.val)

/-- The numbers of the graphs of `pairWord`. -/
def pairIdx (x : Fin 2 × Fin 3 × (Fin 5 ⊕ Fin 4)) : Fin 121 :=
  match x with
  | (s, j, .inl v) => Fin.ofNat 121 (74 + 6 * v.val + skelIdx s j)
  | (s, j, .inr l) => Fin.ofNat 121 (50 + 6 * l.val + skelIdx s j)

private theorem graph_eq {m c : ℕ} {s s' : Fin (m + 1) → Step c} (h : ∀ i, s i = s' i) :
    (⟨m, c, s⟩ : LineGraph) = ⟨m, c, s'⟩ := by rw [funext h]

private theorem pair_graph (s : Fin 2) (x : Fin 3 × (Fin 5 ⊕ Fin 4)) :
    graphThree (pairIdx (s, x)) = (pairWord s x).graph := by
  obtain ⟨j, v | l⟩ := x
  · fin_cases s <;> fin_cases j <;> fin_cases v <;>
      exact graph_eq fun i => by fin_cases i <;> rfl
  · fin_cases s <;> fin_cases j <;> fin_cases l <;>
      exact graph_eq fun i => by fin_cases i <;> rfl

theorem pair_table : (∀ x, graphThree (pairIdx x) = (pairWord x.1 x.2).graph) ∧
    Function.Injective pairIdx ∧ Finset.univ.image pairIdx =
      Finset.univ.filter fun i : Fin 121 => 50 ≤ i.val ∧ i.val < 104 := by
  refine ⟨fun x => pair_graph x.1 x.2, ?_, ?_⟩ <;> decide +kernel

theorem fit_pair : ∀ s x, (pairWord s x).graph.Fit := by decide +kernel

/-- The projection of the integrand of a graph with two photons at the photon momenta `m k`. -/
noncomputable def projTwo (P : Params) (E : Ct) (Φ : Fin 2 → ℝ → ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ)
    (x : Word 2) : ℂ :=
  linkProj P.m (x.graph.ker P E (fun c => .scalar (Φ c)) 0 fun c => (P.m : ℂ) • k c)

/-- The product of the scalar factors of the five vertices and four propagators. -/
noncomputable def twoK (P : Params) : ℂ := (I * P.e) ^ 5 * ((1 / I) * (P.m : ℂ)⁻¹) ^ 4

/-- The factor of the graphs with two photons. -/
noncomputable def twoC (P : Params) (Φ : Fin 2 → ℝ → ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ) : ℂ :=
  Mixed.norm 2 * (Φ 0 0 ((P.m : ℂ) ^ 2 * dotV (k 0) (k 0)) *
    Φ 1 0 ((P.m : ℂ) ^ 2 * dotV (k 1) (k 1))) * twoK P *
      (dotV (k 0) (k 0) * dotV (k 1) (k 1))

/-- The projected integrands of the graphs `f` add up to the traces of the skeleton `s` with the
coefficients `a`. -/
def SumsTwo {ι : Type*} [Fintype ι] (X : Params) (E : Ct) (s : Fin 2) (f : ι → Word 2)
    (a : Fin 2 → ℂ) : Prop :=
  ∀ (Φ : Fin 2 → ℝ → ℂ → ℂ) (k : Fin 2 → Fin 4 → ℂ),
    (∀ i, seCtDen2 s (-k 0) (-k 1) i ≠ 0) →
      48 * ∑ r, projTwo X E Φ k (f r) =
        twoC X Φ (-k) * ∑ n, a n * seCtTarget2 s n (-k 0) (-k 1)

end QED.FourLoop.Rows

end
