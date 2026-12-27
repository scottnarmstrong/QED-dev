/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardGraphs
public import QED.FourLoop.SetThree.RotateLowLine

/-!
# The graphs of the tables on the rotated contour

A `LineGraph` whose photons all have the same function without longitudinal part becomes a `Graph`
(`LineGraph.toGraph`). Its integral `Graph.int` is the integral of `LineGraph.ker` at `ε = 0` over
the rotated contour, on which all photons have the same energy offset (`int_toGraph`).

The conditions `Graph.Good` are checked on the shape of the word, by a decidable test (`chk`,
`good_toGraph`).
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward

/-! ### Alternating lists -/

/-- The list `G n, E (n - 1), G (n - 1), …, E 0, G 0`. -/
def alt {α : Type*} : (n : ℕ) → (Fin (n + 1) → α) → (Fin n → α) → List α
  | 0, G, _ => [G 0]
  | n + 1, G, E => alt n (fun i => G i.succ) (fun i => E i.succ) ++ [E 0, G 0]

theorem map_alt {α β : Type*} (f : α → β) : ∀ (n : ℕ) (G : Fin (n + 1) → α) (E : Fin n → α),
    (alt n G E).map f = alt n (f ∘ G) (f ∘ E)
  | 0, _, _ => rfl
  | n + 1, G, E => by simp [alt, map_alt f n, Function.comp_def]

/-- An open line is the product of the alternating list, up to the scalar factors of its
matrices. -/
theorem lineProd_alt : ∀ (n : ℕ) (G : Fin (n + 1) → Mat) (E : Fin n → Mat) (g : Fin (n + 1) → ℂ)
    (z : ℂ), lineProd n (fun i => g i • G i) (fun j => z • E j) =
      (z ^ n * ∏ i, g i) • (alt n G E).prod
  | 0, G, E, g, z => by simp [lineProd, alt]
  | n + 1, G, E, g, z => by
    rw [lineProd, lineProd_alt n (fun i => G i.succ) (fun i => E i.succ) (fun i => g i.succ) z,
      Fin.prod_univ_succ (fun i => g i), alt, List.prod_append]
    simp only [List.prod_cons, List.prod_nil, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc]
    congr 1
    ring

/-! ### The word of a line graph -/

section Slots
variable (x : LineGraph) (P : Params) (D : Ct)

/-- The photons above the line after the vertex `j`. -/
def above (j : Fin x.m) : Finset (Fin x.c) := Finset.univ.filter fun k => x.under j k = true

/-- The side of the external photon and the photons above the line that enters a vertex. -/
def before : Fin (x.m + 1) → Bool × Finset (Fin x.c) :=
  Fin.cons (false, ∅) fun j => (x.passed j none, above x j)

/-- The slot of a vertex. -/
noncomputable def stepSlot {c : ℕ} (l : Option (Fin c × Fin 2) → Id) (s : Bool × Finset (Fin c)) :
    Rows.Step c → Slot c
  | .gauge a => .vertex ((I * P.e) • gamma (l a))
  | .current n a =>
    .vertex ((I * ((P.e ^ (2 * (n + 1)) * D.d₁ electron n * P.e : ℝ) : ℂ)) • gamma (l a))
  | .kinetic n => .step ((P.e ^ (2 * (n + 1)) * D.d₂ electron n : ℝ) : ℂ)
      ((P.e ^ (2 * (n + 1)) * D.dm electron n : ℝ) : ℂ) s.1 s.2

/-- The word of the graph, from the outgoing to the incoming end. -/
noncomputable def slots (l : Option (Fin x.c × Fin 2) → Id) : List (Slot x.c) :=
  alt x.m (fun i => stepSlot P D l (before x i) (x.step i))
    fun j => .line (x.passed j none) (above x j)

/-- The factor of a vertex beside its slot. -/
noncomputable def weightOf {c : ℕ} : Rows.Step c → ℂ
  | .kinetic _ => I
  | _ => 1

/-- The product of the factors `1 / i` of the propagators and `i` of the electron counterterms. -/
noncomputable def scale : ℂ := (1 / I) ^ x.m * ∏ i, weightOf (x.step i)

/-- The two external momenta by the side of the external photon. -/
noncomputable def ext (p' p : Fin 4 → ℝ) (o : Bool) : Fin 4 → ℂ := cv (if o then p' else p)

theorem momentum_eq (p' p : Fin 4 → ℝ) (d : ℝ) (y : Fin x.c → Pt) (j : Fin x.m) :
    x.momentumC p' p (fun k => turn d (y k)) j =
      mom d (ext p' p) y (x.passed j none) (above x j) := by
  rw [LineGraph.momentumC, mom, above, Finset.sum_filter]
  rfl

theorem incoming_eq (p' p : Fin 4 → ℝ) (d : ℝ) (y : Fin x.c → Pt) (i : Fin (x.m + 1)) :
    x.incomingC p' p (fun k => turn d (y k)) i =
      mom d (ext p' p) y (before x i).1 (before x i).2 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [LineGraph.incomingC, before, mom, ext]
  · simp only [LineGraph.incomingC, before, Fin.cons_succ]
    exact momentum_eq x p' p d y j

theorem vertex_slot {c : ℕ} (l : Option (Fin c × Fin 2) → Id) (b : Bool × Finset (Fin c))
    (q : Bool → Fin 4 → ℂ) (d : ℝ) (y : Fin c → Pt) (s : Rows.Step c) :
    LineGraph.vertexC P D l (mom d q y b.1 b.2) s =
      weightOf s • (((stepSlot P D l b s).factor d q y).letter P.m 0).value := by
  cases s with
  | gauge a => exact (one_smul _ _).symm
  | current n a => exact (one_smul _ _).symm
  | kinetic n =>
    simp only [LineGraph.vertexC, weightOf, stepSlot, Slot.factor, Factor.letter, Letter.step,
      stepValue, smul_neg, neg_smul, ofReal_mul]

/-- **The open line is the word of slots.** -/
theorem word_slots (p' p : Fin 4 → ℝ) (d : ℝ) (y : Fin x.c → Pt) (μ : Id) (t : Fin x.c → Duo) :
    x.wordC P D 0 p' p (fun k => turn d (y k)) μ t =
      scale x • val P.m d (ext p' p) (slots x P D (x.index μ t)) y := by
  rw [LineGraph.wordC]
  simp only [momentum_eq, incoming_eq, vertex_slot]
  rw [lineProd_alt, val, slots, map_alt, map_alt]
  rfl

end Slots

/-! ### The graph -/

/-- The graph with the function `Φ` on all photons, times `ρ`. The factor `i ^ c` is that of the
rotation. -/
noncomputable def toGraph (x : LineGraph) (P : Params) (D : Ct) (ρ : ℂ) (μ : Id) : Graph where
  c := x.c
  ι := Fin x.c → Duo
  z t := ρ * (I ^ x.c * Mixed.norm x.c * scale x) *
    ∏ k, (Minkowski.metric (t k).1 (t k).2 : ℂ)
  slots t := slots x P D (x.index μ t)

/-- The integral of a graph with equal photons over the contour with the energy offset `d`. -/
noncomputable def contour (x : LineGraph) (P : Params) (D : Ct) (Φ : ℝ → ℂ → ℂ) (d : ℝ)
    (p' p : Fin 4 → ℝ) (μ : Id) : Mat := Matrix.of fun s t =>
  I ^ x.c * ∫ ℓ : Fin x.c → Pt,
    x.ker P D (fun _ => .scalar Φ) 0 (shiftPt I (fun _ => d) ℓ) p' p μ s t

/-- **The integral of the graph is the integral of the integrand of the table.** -/
theorem int_toGraph (x : LineGraph) (P : Params) (D : Ct) (ρ : ℂ) (μ : Id) (Φ : ℝ → ℂ → ℂ)
    {X : Field} (hm : X.m = P.m)
    (hD : ∀ y, X.D y = Φ 0 (dotC (turn X.d y) (turn X.d y))) (p' p : Fin 4 → ℝ) :
    (toGraph x P D ρ μ).int X (Graph.valF X) (ext p' p) =
      ρ • contour x P D Φ X.d p' p μ := by
  refine Matrix.ext fun s t => ?_
  change ∫ y, _ = ρ * (I ^ x.c * ∫ y, _)
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : (toGraph x P D ρ μ).integrand X (Graph.valF X) (ext p' p) y =
      ρ • I ^ x.c • x.ker P D (fun _ => .scalar Φ) 0 (fun k => turn X.d (y k)) p' p μ := by
    rw [LineGraph.ker]
    simp only [Graph.integrand, Graph.valF, value_slots, hm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h (k : Fin x.c) : (PhotonFun.scalar Φ).tensor 0 (turn X.d (y k)) (r k).1 (r k).2 =
        (Minkowski.metric (r k).1 (r k).2 : ℂ) * X.D (y k) := by
      simp [PhotonFun.tensor, PhotonFun.scalar, hD]
    have h' : x.wordC P D 0 p' p (fun k => turn X.d (y k)) μ r = scale x •
        val P.m X.d (ext p' p) ((toGraph x P D ρ μ).slots r) y := word_slots x P D p' p X.d y μ r
    simp only [h, Finset.prod_mul_distrib, h', smul_smul]
    change ((∏ k : Fin x.c, X.D (y k)) * (ρ * (I ^ x.c * Mixed.norm x.c * scale x) *
      ∏ k, (Minkowski.metric (r k).1 (r k).2 : ℂ))) • _ = _
    congr 1
    ring
  change (toGraph x P D ρ μ).integrand X (Graph.valF X) (ext p' p) y s t = _
  rw [e]
  rfl

/-! ### The conditions on the word -/

/-- A slot without its matrices and coefficients. -/
inductive Shape (c : ℕ)
  | line (o : Bool) (S : Finset (Fin c))
  | vertex
  | step (o : Bool) (S : Finset (Fin c))
  deriving DecidableEq

section Test
variable {c : ℕ}

/-- The shape of a slot. -/
def Slot.shape : Slot c → Shape c
  | line o S => .line o S
  | vertex _ => .vertex
  | step _ _ o S => .step o S

/-- A test for `Fits`. -/
def chk : List (Shape c) → Finset (Fin c) → Bool
  | [], T => decide (T = ∅)
  | .vertex :: L, T => chk L T
  | .step _ S :: L, T => decide (S = ∅) && chk L T
  | .line o S :: .step o' S' :: L, T => decide (o = o' ∧ S = S') && chk L T
  | .line _ S :: L, T => (List.finRange c).any (fun k =>
      decide (k ∈ S ∧ k ∈ T ∧ ∀ j ∈ S, j ≤ k) && chk L (T.erase k)) || chk L T

theorem fits_line {o : Bool} {S : Finset (Fin c)} {L : List (Slot c)} {T : Finset (Fin c)}
    (ih : ∀ T, chk (L.map Slot.shape) T = true → Fits L T)
    (h : ((List.finRange c).any (fun k => decide (k ∈ S ∧ k ∈ T ∧ ∀ j ∈ S, j ≤ k) &&
      chk (L.map Slot.shape) (T.erase k)) || chk (L.map Slot.shape) T) = true) :
    Fits (.line o S :: L) T := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hk
    obtain ⟨a, b, d⟩ := of_decide_eq_true h1
    have := (ih _ h2).pay o S k d a (Finset.notMem_erase k T)
    rwa [Finset.insert_erase b] at this
  · exact (ih _ h).line o S

/-- **The test is sound.** -/
theorem chk_fits : ∀ (L : List (Slot c)) (T : Finset (Fin c)),
    chk (L.map Slot.shape) T = true → Fits L T
  | [], T, h => by
    obtain rfl : T = ∅ := of_decide_eq_true h
    exact .nil
  | .vertex A :: L, T, h => (chk_fits L T h).vertex A
  | .step d₂ dm o S :: L, T, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl : S = ∅ := of_decide_eq_true h1
    exact (chk_fits L T h2).tree d₂ dm o
  | .line o S :: .step d₂ dm o' S' :: L, T, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h1
    exact (chk_fits L T h2).absorb d₂ dm o S
  | [.line o S], T, h => fits_line (fun T h => chk_fits [] T h) h
  | .line o S :: .vertex A :: L, T, h =>
    fits_line (fun T h => chk_fits (.vertex A :: L) T h) h
  | .line o S :: .line o' S' :: L, T, h =>
    fits_line (fun T h => chk_fits (.line o' S' :: L) T h) h

/-- The condition `Slot.Under` for a shape. -/
def Shape.under (N : ℕ) : Shape c → Bool
  | .line _ S => decide (1 ≤ S.card ∧ S.card ≤ N)
  | _ => true

/-- The sign of a shape. -/
def Shape.sign : Shape c → ℤ
  | .line _ _ => -1
  | _ => 1

end Test

/-- The shape of a vertex. -/
def stepShape {c : ℕ} (s : Bool × Finset (Fin c)) : Rows.Step c → Shape c
  | .kinetic _ => .step s.1 s.2
  | _ => .vertex

/-- The shape of the word of a graph. -/
def shapes (x : LineGraph) : List (Shape x.c) :=
  alt x.m (fun i => stepShape (before x i) (x.step i))
    fun j => .line (x.passed j none) (above x j)

theorem shapes_eq (x : LineGraph) (P : Params) (D : Ct) (l : Option (Fin x.c × Fin 2) → Id) :
    (slots x P D l).map Slot.shape = shapes x := by
  rw [slots, map_alt, shapes]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases x.step i <;> rfl

/-- The conditions of `Graph.Good` for a graph of the tables, and the number of its vertices. -/
def Sound (N : ℕ) (x : LineGraph) : Bool :=
  chk (shapes x) Finset.univ && (shapes x).all (Shape.under N) &&
    decide (((shapes x).map Shape.sign).sum = 1)

theorem good_toGraph {N : ℕ} {x : LineGraph} (h : Sound N x = true) (P : Params) (D : Ct) (ρ : ℂ)
    (μ : Id) : (toGraph x P D ρ μ).Good N ∧
      ∀ i, (((toGraph x P D ρ μ).slots i).map Slot.sign).sum = 1 := by
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have e (t) := shapes_eq x P D (x.index μ t)
  refine ⟨⟨fun t => chk_fits _ _ ((congrArg (chk · _) (e t)).trans h1), fun t s hs => ?_⟩,
    fun t => ?_⟩
  · have := List.all_eq_true.mp h2 s.shape ((e t) ▸ List.mem_map_of_mem hs)
    cases s with
    | line o S =>
      change 1 ≤ S.card ∧ S.card ≤ N
      exact of_decide_eq_true this
    | vertex A => trivial
    | step a b o S => trivial
  · rw [← of_decide_eq_true h3, ← e t, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    cases s <;> rfl

/-- All vertex graphs with two photons fulfil the conditions. -/
theorem sound_two : ∀ i, Sound 2 (graphTwo i) = true := by decide +kernel

/-- All self-energy graphs with two photons fulfil the conditions. -/
theorem sound_self : ∀ i, Sound 2 (graphSelf i) = true := by decide +kernel

end QED.FourLoop.SetThree.Ward

end
