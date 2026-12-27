/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterStatement
public import QED.FourLoop.SetThree.CounterJoinInt

/-!
# Rows with a raised counterterm

A graph whose counterterm has its level raised by one is the graph with the counterterms of the next
level, `shiftCt`. So for the graphs with one counterterm the raised rows are plain rows
(`raisedRows_one`). For the graphs with two counterterms the sum over the two raised levels is the
polarization of the value, which is quadratic in the counterterms (`raisedRows_double`). This uses
that the integrals exist, for `ε > 0`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.WickModel QED.OrderNine QED.TwoLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo Ends light)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Rows

namespace QED.FourLoop.Rows

/-- The counterterms of the next level, with the power `e²` that belongs to one level. -/
def shiftCt (e : ℝ) (E : Ct) : Ct :=
  ⟨fun f n => e ^ 2 * E.d₁ f (n + 1), fun f n => e ^ 2 * E.d₂ f (n + 1),
    fun f n => e ^ 2 * E.dm f (n + 1), fun n => e ^ 2 * E.d₃ (n + 1)⟩

/-- The sum of two families of counterterms. -/
def addCt (E F : Ct) : Ct :=
  ⟨fun f n => E.d₁ f n + F.d₁ f n, fun f n => E.d₂ f n + F.d₂ f n,
    fun f n => E.dm f n + F.dm f n, fun n => E.d₃ n + F.d₃ n⟩

namespace LineGraph

variable {c : ℕ} (P : Params) (E F : Ct) (l : Option (Fin c × Fin 2) → Id) (k : Momentum)

theorem vertex_raise {s : Step c} (hs : s.isCt = true) :
    vertex P E l k s.raise = vertex P (shiftCt P.e E) l k s := by
  have e : ∀ (n : ℕ) (x : ℝ), P.e ^ (2 * (n + 1 + 1)) * x =
      P.e ^ (2 * (n + 1)) * (P.e ^ 2 * x) := fun n x => by ring
  rcases s with a | ⟨n, a⟩ | n
  · simp [Step.isCt] at hs
  · simp only [Step.raise, vertex, shiftCt, e]
  · simp only [Step.raise, vertex, shiftCt, e]

theorem vertex_gauge {s : Step c} (hs : s.isCt = false) : vertex P E l k s = vertex P F l k s := by
  rcases s with a | ⟨n, a⟩ | n
  · rfl
  · simp [Step.isCt] at hs
  · simp [Step.isCt] at hs

theorem vertex_addCt {s : Step c} (hs : s.isCt = true) :
    vertex P (addCt E F) l k s = vertex P E l k s + vertex P F l k s := by
  rcases s with a | ⟨n, a⟩ | n
  · simp [Step.isCt] at hs
  · simp only [vertex, addCt]
    push_cast
    module
  · simp only [vertex, addCt, QED.TwoLoop.Insertion.fermionCtMatrix]
    push_cast
    module

variable (x : LineGraph)

theorem raise_port (i j : Fin (x.m + 1)) :
    ((x.raise j).step i).port = (x.step i).port := by
  change ((Function.update x.step j (x.step j).raise) i).port = _
  rcases eq_or_ne i j with rfl | h
  · rw [Function.update_self]
    rcases x.step i with a | ⟨n, a⟩ | n <;> rfl
  · rw [Function.update_of_ne h]

/-- The momenta depend only on the photon ends at the vertices. -/
theorem momentum_congr {m c : ℕ} {st st' : Fin (m + 1) → Step c}
    (h : ∀ i, (st i).port = (st' i).port) :
    (⟨m, c, st⟩ : LineGraph).momentum = (⟨m, c, st'⟩ : LineGraph).momentum := by
  funext p' p ℓ i
  simp only [momentum, under, passed, h]
  rfl

/-- The raised graph has the momenta of the graph, only the vertex at `j` is changed. -/
theorem word_raise (j : Fin (x.m + 1)) (p' p : Momentum) (ℓ : Fin x.c → Momentum) (μ : Id)
    (d : Fin x.c → Duo) : (x.raise j).word P E p' p ℓ μ d =
      lineProd x.m (fun i => vertex P E (x.index μ d) (x.incoming p' p ℓ i)
        (Function.update x.step j (x.step j).raise i))
        fun j => (1 / I) • QED.OneLoop.electronPropagator P.m P.ε (x.momentum p' p ℓ j) := by
  have hp := x.raise_port (j := j)
  obtain ⟨m, c, st⟩ := x
  have hm := momentum_congr hp
  change (⟨m, c, Function.update st j (st j).raise⟩ : LineGraph).word P E p' p ℓ μ d = _
  have hm' : (⟨m, c, Function.update st j (st j).raise⟩ : LineGraph).momentum =
    (⟨m, c, st⟩ : LineGraph).momentum := hm
  have hn : (⟨m, c, Function.update st j (st j).raise⟩ : LineGraph).index μ d =
      (⟨m, c, st⟩ : LineGraph).index μ d := by
    funext a
    rcases a with _ | ⟨k, e⟩ <;> rfl
  simp only [word, incoming, hm', hn]

/-- **One counterterm**: the raised graph is the graph with the counterterms of the next level. -/
theorem word_raise_one {j : Fin (x.m + 1)} (hj : x.ctSites = {j}) (p' p : Momentum)
    (ℓ : Fin x.c → Momentum) (μ : Id) (d : Fin x.c → Duo) :
    (x.raise j).word P E p' p ℓ μ d = x.word P (shiftCt P.e E) p' p ℓ μ d := by
  rw [word_raise]
  unfold word
  congr 1
  funext i
  have hi : (x.step i).isCt = true ↔ i = j := by
    have : i ∈ x.ctSites ↔ i = j := by rw [hj, Finset.mem_singleton]
    simpa [ctSites] using this
  rcases eq_or_ne i j with rfl | h
  · rw [Function.update_self, vertex_raise P E _ _ (hi.2 rfl)]
  · rw [Function.update_of_ne h]
    exact vertex_gauge P _ _ _ _ (by simpa using mt hi.1 h)

/-! ### The ordered product is linear in each vertex -/

theorem lineProd_update_add : ∀ (n : ℕ) (G : Fin (n + 1) → Matrix Id Id ℂ)
    (S : Fin n → Matrix Id Id ℂ) (i : Fin (n + 1)) (A B : Matrix Id Id ℂ),
    lineProd n (Function.update G i (A + B)) S =
      lineProd n (Function.update G i A) S + lineProd n (Function.update G i B) S
  | 0, G, S, i, A, B => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [lineProd]
  | n + 1, G, S, i, A, B => by
    have hz : ∀ C : Matrix Id Id ℂ, (fun j : Fin (n + 1) => Function.update G 0 C j.succ) =
        fun j => G j.succ := fun C => funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
    have hs : ∀ (t : Fin (n + 1)) (C : Matrix Id Id ℂ),
        (fun j : Fin (n + 1) => Function.update G t.succ C j.succ) =
          Function.update (fun j => G j.succ) t C := by
      intro t C
      funext j
      simp only [Function.update_apply, Fin.succ_inj]
    refine Fin.cases ?_ (fun t => ?_) i
    · simp only [lineProd, hz, Function.update_self, mul_add]
    · have h0 : ∀ C : Matrix Id Id ℂ, Function.update G t.succ C 0 = G 0 :=
        fun C => Function.update_of_ne (Fin.succ_ne_zero t).symm _ _
      simp only [lineProd, hs, h0, lineProd_update_add n, add_mul]

/-- The polarization of the ordered product in two vertices. -/
theorem lineProd_polar {n : ℕ} (G G' : Fin (n + 1) → Matrix Id Id ℂ)
    (S : Fin n → Matrix Id Id ℂ) {a b : Fin (n + 1)} (hab : a ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → G' i = G i)
    (H : Fin (n + 1) → Matrix Id Id ℂ) (ha : H a = G a + G' a) (hb : H b = G b + G' b)
    (hH : ∀ i, i ≠ a → i ≠ b → H i = G i) :
    lineProd n (Function.update G a (G' a)) S + lineProd n (Function.update G b (G' b)) S +
        (lineProd n G S + lineProd n G' S) = lineProd n H S := by
  let L := fun A B => lineProd n (Function.update (Function.update G b B) a A) S
  have e1 : lineProd n (Function.update G a (G' a)) S = L (G' a) (G b) := by
    simp only [L, Function.update_eq_self]
  have e2 : lineProd n (Function.update G b (G' b)) S = L (G a) (G' b) := by
    simp only [L]; congr 1; funext i
    rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self, Function.update_of_ne hab]
    · rw [Function.update_of_ne hi]
  have e3 : lineProd n G S = L (G a) (G b) := by
    simp only [L, Function.update_eq_self]
  have e4 : ∀ K : Fin (n + 1) → Matrix Id Id ℂ, (∀ i, i ≠ a → i ≠ b → K i = G i) →
      lineProd n K S = L (K a) (K b) := by
    intro K hK
    simp only [L]; congr 1; funext i
    rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
    · rcases eq_or_ne i b with rfl | hi'
      · rw [Function.update_of_ne hi, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi', hK i hi hi']
  have l1 : ∀ A A' B, L (A + A') B = L A B + L A' B :=
    fun A A' B => lineProd_update_add n _ S a A A'
  have l2 : ∀ A B B', L A (B + B') = L A B + L A B' := by
    intro A B B'
    have u := fun C : Matrix Id Id ℂ => Function.update_comm hab.symm C A G
    simp only [L, u, lineProd_update_add]
  rw [e1, e2, e3, e4 G' h, e4 H hH, ha, hb, l1, l2, l2]
  abel

/-- **Two counterterms**: the two raised graphs and the graph with the two families of counterterms
add up to the graph with the sum of the families. -/
theorem word_raise_two {a b : Fin (x.m + 1)} (hab : a ≠ b) (hs : x.ctSites = {a, b})
    (p' p : Momentum) (ℓ : Fin x.c → Momentum) (μ : Id) (d : Fin x.c → Duo) :
    (x.raise a).word P E p' p ℓ μ d + (x.raise b).word P E p' p ℓ μ d +
        (x.word P E p' p ℓ μ d + x.word P (shiftCt P.e E) p' p ℓ μ d) =
      x.word P (addCt E (shiftCt P.e E)) p' p ℓ μ d := by
  have hi : ∀ i, (x.step i).isCt = true ↔ i = a ∨ i = b := by
    intro i
    have : i ∈ x.ctSites ↔ i = a ∨ i = b := by rw [hs, Finset.mem_insert, Finset.mem_singleton]
    simpa [ctSites] using this
  have hr : ∀ j, (x.step j).isCt = true → ∀ i, vertex P E (x.index μ d) (x.incoming p' p ℓ i)
      (Function.update x.step j (x.step j).raise i) =
        Function.update (fun i => vertex P E (x.index μ d) (x.incoming p' p ℓ i) (x.step i)) j
          (vertex P (shiftCt P.e E) (x.index μ d) (x.incoming p' p ℓ j) (x.step j)) i := by
    intro j hj i
    rcases eq_or_ne i j with rfl | h
    · rw [Function.update_self, Function.update_self, vertex_raise P E _ _ hj]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hg : ∀ i, i ≠ a → i ≠ b → (x.step i).isCt = false := by
    intro i h1 h2
    simpa using mt (hi i).1 (by tauto)
  rw [word_raise, word_raise, funext (hr a ((hi a).2 (.inl rfl))),
    funext (hr b ((hi b).2 (.inr rfl)))]
  exact lineProd_polar _ (fun i => vertex P (shiftCt P.e E) (x.index μ d) (x.incoming p' p ℓ i)
    (x.step i)) _ hab (fun i h1 h2 => vertex_gauge P _ _ _ _ (hg i h1 h2)) _
    (vertex_addCt P _ _ _ _ ((hi a).2 (.inl rfl))) (vertex_addCt P _ _ _ _ ((hi b).2 (.inr rfl)))
    fun i h1 h2 => vertex_gauge P _ _ _ _ (hg i h1 h2)

/-! ### Values -/

theorem integrand_raise (G : Fin x.c → Momentum → Id → Id → ℂ) (p' p : Momentum) (μ : Id)
    (j : Fin (x.m + 1)) (ℓ : Fin x.c → Momentum) : (x.raise j).integrand P E G p' p μ ℓ =
      Mixed.norm x.c • ∑ d : Fin x.c → Duo, (∏ k, G k (ℓ k) (d k).1 (d k).2) •
        ((x.raise j).word P E p' p ℓ μ d : Matrix Id Id ℂ) := rfl

theorem integrand_raise_one (G : Fin x.c → Momentum → Id → Id → ℂ) (p' p : Momentum) (μ : Id)
    {j : Fin (x.m + 1)} (hj : x.ctSites = {j}) (ℓ : Fin x.c → Momentum) :
    (x.raise j).integrand P E G p' p μ ℓ = x.integrand P (shiftCt P.e E) G p' p μ ℓ := by
  rw [integrand_raise, integrand]
  simp only [word_raise_one P E x hj]

theorem value_raise_one (G : Fin x.c → Momentum → Id → Id → ℂ) (p' p : Momentum) (t : Ends)
    (hx : x.ctSites.card = 1) :
    ∑ j ∈ x.ctSites, (x.raise j).value P E G p' p t = x.value P (shiftCt P.e E) G p' p t := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hx
  rw [hj, Finset.sum_singleton]
  change jointEnergyFirstIntegral x.c _ = jointEnergyFirstIntegral x.c _
  congr 1
  funext ℓ
  exact congrFun (congrFun (integrand_raise_one P E x G p' p t.2.2 hj ℓ) t.1) t.2.1

theorem integrand_raise_two (G : Fin x.c → Momentum → Id → Id → ℂ) (p' p : Momentum) (μ : Id)
    {a b : Fin (x.m + 1)} (hab : a ≠ b) (hs : x.ctSites = {a, b}) (ℓ : Fin x.c → Momentum) :
    (x.raise a).integrand P E G p' p μ ℓ + (x.raise b).integrand P E G p' p μ ℓ +
        (x.integrand P E G p' p μ ℓ + x.integrand P (shiftCt P.e E) G p' p μ ℓ) =
      x.integrand P (addCt E (shiftCt P.e E)) G p' p μ ℓ := by
  rw [integrand_raise, integrand_raise]
  unfold integrand
  rw [← smul_add, ← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  simp only [← smul_add, word_raise_two P E x hab hs]

theorem value_raise_two (p' p : Momentum) (t : Ends) (hε : 0 < P.ε) (hx : x.ctSites.card = 2)
    (h1 : x.OnePhoton ∧ (x.step 0).port ≠ none)
    (h2 : ∀ j, (x.raise j).OnePhoton ∧ ((x.raise j).step 0).port ≠ none) :
    ∑ j ∈ x.ctSites, (x.raise j).value P E (fun _ => light P) p' p t =
      x.value P (addCt E (shiftCt P.e E)) (fun _ => light P) p' p t -
        (x.value P E (fun _ => light P) p' p t +
          x.value P (shiftCt P.e E) (fun _ => light P) p' p t) := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hx
  rw [hs, Finset.sum_pair hab, eq_sub_iff_add_eq]
  have i1 := (x.raise a).integrable_onePhoton (h2 a).1 (h2 a).2 P hε E p' p t
  have i2 := (x.raise b).integrable_onePhoton (h2 b).1 (h2 b).2 P hε E p' p t
  have i3 := x.integrable_onePhoton h1.1 h1.2 P hε E p' p t
  have i4 := x.integrable_onePhoton h1.1 h1.2 P hε (shiftCt P.e E) p' p t
  change jointEnergyFirstIntegral x.c _ + jointEnergyFirstIntegral x.c _ +
    (jointEnergyFirstIntegral x.c _ + jointEnergyFirstIntegral x.c _) =
      jointEnergyFirstIntegral x.c _
  refine (congrArg₂ _ (ClassLimit.jointEnergyFirstIntegral_add i1 i2).symm
    (ClassLimit.jointEnergyFirstIntegral_add i3 i4).symm).trans ?_
  refine (ClassLimit.jointEnergyFirstIntegral_add
    (ClassIntegrable.jointEnergyFirstIntegrable_add i1 i2)
    (ClassIntegrable.jointEnergyFirstIntegrable_add i3 i4)).symm.trans ?_
  congr 1
  funext ℓ
  exact congrFun (congrFun (integrand_raise_two P E x (fun _ => light P) p' p t.2.2 hab hs ℓ)
    t.1) t.2.1

end LineGraph

end QED.FourLoop.Rows

namespace QED.FourLoop.SetThree

variable (X : Params) (D E : Ct)

private theorem value_one (x : LineGraph) (ε : ℝ) (p' p : Momentum) (t : Ends)
    (hx : x.ctSites.card = 1) : ∑ j ∈ x.ctSites, (x.raise j).value { X with ε } E
        (fun _ => light { X with ε }) p' p t =
      x.value { X with ε } (shiftCt X.e E) (fun _ => light { X with ε }) p' p t :=
  LineGraph.value_raise_one { X with ε := ε } E x (fun _ => light { X with ε := ε }) p' p t hx

private theorem value_two (x : LineGraph) {ε : ℝ} (hε : 0 < ε) (p' p : Momentum) (t : Ends)
    (hx : x.ctSites.card = 2) (h1 : x.OnePhoton ∧ (x.step 0).port ≠ none)
    (h2 : ∀ j, (x.raise j).OnePhoton ∧ ((x.raise j).step 0).port ≠ none) :
    ∑ j ∈ x.ctSites, (x.raise j).value { X with ε } E (fun _ => light { X with ε }) p' p t =
      x.value { X with ε } (addCt E (shiftCt X.e E)) (fun _ => light { X with ε }) p' p t -
        (x.value { X with ε } E (fun _ => light { X with ε }) p' p t +
          x.value { X with ε } (shiftCt X.e E) (fun _ => light { X with ε }) p' p t) :=
  LineGraph.value_raise_two { X with ε := ε } E x p' p t hε hx h1 h2

/-- **The raised rows of graphs with one counterterm** are plain rows. -/
theorem raisedRows_one {S : Finset (Fin 121)} (hS : ∀ i ∈ S, (graphThree i).ctSites.card = 1) :
    raisedRows S X E = plainRows S X (shiftCt X.e E) := by
  funext ε p' p μ
  ext α β
  simp only [raisedRows, plainRows, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc := hS i hi
  generalize graphThree i = x at hc ⊢
  exact value_one X E x ε p' p (α, β, μ) hc

private theorem mem_double {i : Fin 121} (hi : i ∈ doubleGraphs) : 104 ≤ i.val := by
  have : 109 ≤ i.val := by simpa only [doubleGraphs, Finset.mem_filter, Finset.mem_univ,
    true_and] using hi
  omega

private theorem raisedRows_two (S : Finset (Fin 121))
    (h2 : ∀ i ∈ S, (graphThree i).ctSites.card = 2) (h3 : ∀ i ∈ S, 104 ≤ i.val) {ε : ℝ}
    (hε : 0 < ε) (p' p : Momentum) (μ : Id) :
    raisedRows S X E ε p' p μ = plainRows S X (addCt E (shiftCt X.e E)) ε p' p μ -
      (plainRows S X E ε p' p μ + plainRows S X (shiftCt X.e E) ε p' p μ) := by
  ext α β
  simp only [raisedRows, plainRows, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc := h2 i hi
  obtain ⟨g1, g2⟩ := onePhoton_single i (h3 i hi)
  generalize graphThree i = x at hc g1 g2 ⊢
  exact value_two X E x hε p' p (α, β, μ) hc g1 g2

private theorem card_double {i : Fin 121} (hi : i ∈ doubleGraphs) :
    (graphThree i).ctSites.card = 2 := (counterGraphs_kinds.2.2.2.2.1 i hi).2

/-- **The raised rows of the graphs with two counterterms**, for `ε > 0`. -/
theorem raisedRows_double {ε : ℝ} (hε : 0 < ε) (p' p : Momentum) (μ : Id) :
    raisedRows doubleGraphs X E ε p' p μ =
      plainRows doubleGraphs X (addCt E (shiftCt X.e E)) ε p' p μ -
        (plainRows doubleGraphs X E ε p' p μ +
          plainRows doubleGraphs X (shiftCt X.e E) ε p' p μ) :=
  raisedRows_two X E doubleGraphs (fun _ => card_double) (fun _ => mem_double) hε p' p μ

/-- Marked rows and raised rows are additive in the set of graphs. -/
theorem rows_union {S T : Finset (Fin 121)} (h : Disjoint S T) (ε : ℝ) (p' p : Momentum) (μ : Id) :
    markedRows (S ∪ T) X D E ε p' p μ =
        markedRows S X D E ε p' p μ + markedRows T X D E ε p' p μ ∧
      raisedRows (S ∪ T) X E ε p' p μ =
        raisedRows S X E ε p' p μ + raisedRows T X E ε p' p μ := by
  constructor <;>
  · ext α β
    simp only [markedRows, raisedRows, Matrix.add_apply, Matrix.of_apply,
      Finset.sum_union h, mul_add]

end QED.FourLoop.SetThree

end
