/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingPhoton
public import QED.FourLoop.Statement.OrderNineBlocks

/-!
# The graphs of the groups IV(b), IV(c), IV(d)

`wordHost` is the graph with a given open line and a given closed loop, without inserted pieces. The
momenta of its electron lines are computed from momentum conservation.

* `graphD`: the 18 graphs of IV(d);
* `chordB`, `currentB`, `massB`: the 60 + 24 + 24 graphs of IV(b);
* `chordC`, `currentC`, `massC`: the 48 + 18 + 12 graphs of IV(c);
* `amplitudeIVd`, `amplitudeIVb`, `amplitudeIVc`: the sums of their amplitudes at fixed regulators;
* `raw_wordHost`: the integrand of such a graph in matrix form, a matrix product for the open line
  times the traces of the loop times the photon propagators.

That the group IV(d) is this sum is proved in `GraphGroupD.lean`, `shapeAmplitude_IVd`. For IV(b) and
IV(c) this file has the definitions only.
-/

@[expose] public section

open QED.WickModel
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id light Linear basis realize)
open QED.ChainPilot.Marked (Rule openNode)
open QED.OrderNine QED.TwoLoop
open QED.OneLoop (electronPropagator)
open Complex

namespace QED.FourLoop.Ring

/-! ### Hosts from words -/

/-- The end of the photon `j` at which its momentum leaves a fermion line. -/
abbrev away {w : ℕ} (j : Fin w) : Option (Fin (w + w)) := some (j.castAdd w)

/-- The end of the photon `j` at which its momentum enters a fermion line. -/
abbrev into {w : ℕ} (j : Fin w) : Option (Fin (w + w)) := some (j.natAdd w)

/-- The momentum that a photon end brings to a fermion line. The external photon brings `p' - p`. -/
def inflow {w l : ℕ} (k : Fin w → Linear l) : Option (Fin (w + w)) → Linear l
  | none => basis (.inr true) - basis (.inr false)
  | some a => Fin.addCases (fun j => -k j) k a

/-- The momentum that a site brings to its fermion line. -/
def ruleFlow {w l : ℕ} (k : Fin w → Linear l) : Rule (w + w) → Linear l
  | .gauge a => inflow k a
  | .current a => inflow k a
  | .kinetic => 0

/-- **The graph with a given open line and a given loop.** `line` lists the sites of the open line
from the input to the output, `loop` the sites of the closed loop in cyclic order, `k j` is the
momentum of the photon `j` and `q` the number of the loop momentum of the closed loop. The photon
`j` runs from its end `away j` to its end `into j`. The momenta of the electron lines follow from
momentum conservation:
* the line between the sites `j` and `j + 1` of the open line has `p` plus what the sites `0, …, j`
  bring;
* the line from the site `j + 1` to the site `j` of the loop has the loop momentum `q` plus what the
  sites after `j` bring. -/
abbrev wordHost {m c w l : ℕ} (line : Fin (m + 1) → Rule (w + w))
    (loop : Fin (c + 1) → Rule (w + w))
    (probe : Fin (m + 1) ⊕ Fin (c + 1)) (k : Fin w → Linear l) (q : Fin l) : Host where
  m := m
  c := c
  b := w + w
  w := w
  r := 0
  s := l
  l := l
  A := fun j => j.elim0
  rule := line
  ringRule := loop
  probe := probe
  start := fun j => .inl (j.castAdd w)
  stop := fun j => .inl (j.natAdd w)
  electron := fun j => basis (.inr false) + ∑ s, if s ≤ j.castSucc then ruleFlow k (line s) else 0
  ring := fun j => basis (.inl q) + ∑ s, if j < s then ruleFlow k (loop s) else 0
  light := k
  feed := fun j => j.elim0
  mainLoop := id
  localLoop := fun j => j.elim0

/-! ### IV(d) -/

/-- The four photon momenta of IV(d): `k₀, k₁, k₂` and `-(k₀ + k₁ + k₂)`. -/
def fourMomenta : Fin 4 → Linear 4 :=
  ![basis (.inl 0), basis (.inl 1), basis (.inl 2),
    -(basis (.inl 0) + basis (.inl 1) + basis (.inl 2))]

/-- The open line of IV(d) with the external photon on the internal electron line `a`. -/
def lineD : Fin 3 → Fin 5 → Rule (4 + 4) :=
  ![![.gauge (into 3), .gauge none, .gauge (into 2), .gauge (into 1), .gauge (into 0)],
    ![.gauge (into 3), .gauge (into 2), .gauge none, .gauge (into 1), .gauge (into 0)],
    ![.gauge (into 3), .gauge (into 2), .gauge (into 1), .gauge none, .gauge (into 0)]]

/-- The loop of IV(d) in the order `i`: the photon `0`, then the photons `1, 2, 3` permuted. -/
def loopD (i : Fin 6) : Fin 4 → Rule (4 + 4) :=
  ![.gauge (away 0), .gauge (away (source i 0).succ), .gauge (away (source i 1).succ),
    .gauge (away (source i 2).succ)]

/-- **The 18 graphs of IV(d)**: six orders of the loop, three places of the external photon. -/
abbrev graphD (i : Fin 6) (a : Fin 3) : Host :=
  wordHost (lineD a) (loopD i) (.inl (a.succ.castSucc)) fourMomenta 3

/-! ### IV(b) and IV(c) -/

/-- The three photon momenta between the loop and the open line, `k₀`, `k₁`, `p' - p - k₀ - k₁`. -/
def threeMomenta : Fin 3 → Linear 3 :=
  ![basis (.inl 0), basis (.inl 1),
    basis (.inr true) - basis (.inr false) - basis (.inl 0) - basis (.inl 1)]

/-- The same momenta, and the momentum `3` of one more photon. -/
def threeAndOne : Fin 4 → Linear 4 :=
  ![basis (.inl 0), basis (.inl 1),
    basis (.inr true) - basis (.inr false) - basis (.inl 0) - basis (.inl 1), basis (.inl 3)]

/-- The open line of three vertices. The photon `0` ends at the output. -/
def lineThree {n : ℕ} (e : Fin 3 → Fin n) : Fin 3 → Rule (n + n) :=
  ![.gauge (into (e 2)), .gauge (into (e 1)), .gauge (into (e 0))]

/-- The loop of four vertices in the order `i`, with the external photon at the site `0`. -/
def loopFour {n : ℕ} (e : Fin 3 → Fin n) (i : Fin 6) : Fin 4 → Rule (n + n) :=
  ![.gauge none, .gauge (away (e (source i 0))), .gauge (away (e (source i 1))),
    .gauge (away (e (source i 2)))]

/-- The ends of the internal photon among the sites `0, …, 5` of the loop of IV(b). -/
def endsB : Fin 10 → Fin 6 × Fin 6 :=
  ![(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The ends of the internal photon among the sites `0, …, 4` of the open line of IV(c). -/
def endsC : Fin 8 → Fin 5 × Fin 5 :=
  ![(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]

/-- `rule` with two more sites, `x` at the place `s.1` and `y` at the place `s.2` of the new line,
for `s.1 < s.2`. -/
def withEnds {n b : ℕ} (rule : Fin (n + 1) → Rule b) (s : Fin (n + 3) × Fin (n + 3)) (x y : Rule b)
    (j : Fin (n + 3)) : Rule b :=
  if j = s.1 then x else if j = s.2 then y else
    rule (Fin.ofNat (n + 1) (j.val - (if s.1 < j then 1 else 0) - if s.2 < j then 1 else 0))

/-- `rule` with a level-`0` `gaugeCt` in place of the `gauge` vertex at the site `v`. -/
def withCurrent {n b : ℕ} (rule : Fin n → Rule b) (v j : Fin n) : Rule b :=
  if j = v then (match rule j with | .gauge a => .current a | r => r) else rule j

/-- `rule` with a level-`0` `fermionCt` between the sites `v` and `v + 1`. -/
def withMass {n b : ℕ} (rule : Fin (n + 1) → Rule b) (v : Fin (n + 1)) : Fin (n + 2) → Rule b :=
  Fin.insertNth (α := fun _ => Rule b) v.succ .kinetic rule

/-- **The 60 graphs of IV(b) without counterterm.** -/
abbrev chordB (i : Fin 6) (a : Fin 10) : Host :=
  wordHost (lineThree (Fin.castSucc (n := 3))) (withEnds (loopFour (Fin.castSucc (n := 3)) i)
    (endsB a) (.gauge (away 3)) (.gauge (into 3))) (.inr 0) threeAndOne 2

/-- The 24 graphs of IV(b) with a vertex counterterm on the loop, also at the external photon. -/
abbrev currentB (i : Fin 6) (v : Fin 4) : Host :=
  wordHost (lineThree id) (withCurrent (loopFour id i) v) (.inr 0) threeMomenta 2

/-- The 24 graphs of IV(b) with a self-energy counterterm on one of the four lines of the loop. -/
abbrev massB (i : Fin 6) (v : Fin 4) : Host :=
  wordHost (lineThree id) (withMass (loopFour id i) v) (.inr 0) threeMomenta 2

/-- **The 48 graphs of IV(c) without counterterm.** -/
abbrev chordC (i : Fin 6) (a : Fin 8) : Host :=
  wordHost (withEnds (lineThree (Fin.castSucc (n := 3))) (endsC a) (.gauge (into 3))
    (.gauge (away 3))) (loopFour (Fin.castSucc (n := 3)) i) (.inr 0) threeAndOne 2

/-- The 18 graphs of IV(c) with a vertex counterterm on the open line. -/
abbrev currentC (i : Fin 6) (v : Fin 3) : Host :=
  wordHost (withCurrent (lineThree id) v) (loopFour id i) (.inr 0) threeMomenta 2

/-- The 12 graphs of IV(c) with a self-energy counterterm on one of the two internal lines of the
open line. -/
abbrev massC (i : Fin 6) (v : Fin 2) : Host :=
  wordHost (withMass (lineThree id) v.castSucc) (loopFour id i) (.inr 0) threeMomenta 2

/-! ### The amplitudes at fixed regulators -/

/-- The energy-first integral of the integrand of one graph, with the factor `1 / i`. -/
noncomputable def graphAmplitude (H : Host) : Amplitude := fun P D p' p ε μ => Matrix.of fun α β =>
  (1 / I) * jointEnergyFirstIntegral H.l (raw { P with ε } D H p' p (α, β, μ))

noncomputable def amplitudeIVd : Amplitude := ∑ i : Fin 6, ∑ a : Fin 3, graphAmplitude (graphD i a)

noncomputable def amplitudeIVb : Amplitude := ∑ i : Fin 6,
  (∑ a : Fin 10, graphAmplitude (chordB i a) +
    (∑ v : Fin 4, graphAmplitude (currentB i v) + ∑ v : Fin 4, graphAmplitude (massB i v)))

noncomputable def amplitudeIVc : Amplitude := ∑ i : Fin 6,
  (∑ a : Fin 8, graphAmplitude (chordC i a) +
    (∑ v : Fin 3, graphAmplitude (currentC i v) + ∑ v : Fin 2, graphAmplitude (massC i v)))

/-! ### The integrand in matrix form -/

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- `N n * S (n-1) * N (n-1) * … * S 0 * N 0`. -/
noncomputable def lineProd : (n : ℕ) → (Fin (n + 1) → Mat) → (Fin n → Mat) → Mat
  | 0, N, _ => N 0
  | n + 1, N, S => N (Fin.last _) * S (Fin.last _) *
      lineProd n (fun j => N j.castSucc) fun j => S j.castSucc

/-- `N 0 * S 0 * N 1 * S 1 * … * N n * S n`. -/
noncomputable def ringProd {n : ℕ} (N S : Fin n → Mat) : Mat :=
  (List.ofFn fun j => N j * S j).prod

/-- The vertex factor of a site: `i e γ`, `i e³ d₁ γ` or the self-energy counterterm, with the
level-`0` coefficients of the flavour `f`. `d` gives the Lorentz indices of the photon ends. -/
noncomputable def siteMat (P : Params) (D : Ct) (f : Fields) {b : ℕ} (μ : Id) (d : Fin b → Id)
    (k : Momentum) (r : Rule b) : Mat :=
  Matrix.of fun i j => openNode P D f (fun a => a.elim μ d) k i j r

/-- `(1/i)` times the propagator. -/
noncomputable def propMat (M ε : ℝ) (k : Momentum) : Mat := (1 / I) • electronPropagator M ε k

/-! ### Sums over spinor indices -/

private theorem sum_line {m : ℕ} (N : Fin (m + 1) → Mat) (S : Fin m → Mat) (a b : Id) :
    ∑ y : (Fin m → Id) × (Fin m → Id),
        (∏ j, N j ((Fin.snoc y.1 a : Fin (m + 1) → Id) j) ((Fin.cons b y.2 : Fin (m + 1) → Id) j)) *
          ∏ i, S i (y.2 i) (y.1 i) = lineProd m N S a b := by
  induction m generalizing a with
  | zero =>
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    simp [lineProd, Fin.snoc]
  | succ m ih =>
    have e (F : (Fin (m + 1) → Id) → ℂ) : ∑ x, F x = ∑ c, ∑ u : Fin m → Id, F (Fin.snoc u c) := by
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Id).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [Fintype.sum_prod_type, e]
    refine Eq.trans ?_ (Matrix.mul_apply (M := N (Fin.last _) * S (Fin.last _))).symm
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [e]
    rw [Finset.sum_comm, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ih, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine (congrArg₂ (· * ·) (Fin.prod_univ_castSucc _) (Fin.prod_univ_castSucc _)).trans ?_
    have hc : (Fin.cons b (Fin.snoc v d : Fin (m + 1) → Id) : Fin (m + 2) → Id) =
        Fin.snoc (Fin.cons b v : Fin (m + 1) → Id) d := Fin.cons_snoc_eq_snoc_cons ..
    simp only [hc, Fin.snoc_castSucc, Fin.snoc_last]
    ring

private theorem prod_path {n : ℕ} (A : Fin (n + 1) → Mat) (a b : Id) :
    (List.ofFn A).prod a b = ∑ x : Fin n → Id,
      ∏ j, A j ((Fin.cons a x : Fin (n + 1) → Id) j) ((Fin.snoc x b : Fin (n + 1) → Id) j) := by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_unique]
    simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => Id).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = ∏ j, A j ((Fin.cons a (Fin.cons c x : Fin (n + 1) → Id) : Fin (n + 2) → Id) j)
      ((Fin.snoc (Fin.cons c x : Fin (n + 1) → Id) b : Fin (n + 2) → Id) j)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    exact (Fin.prod_univ_succ fun j => (A j
      ((Fin.cons a (Fin.cons c x : Fin (n + 1) → Id) : Fin (n + 2) → Id) j)
      ((Fin.cons c (Fin.snoc x b : Fin (n + 1) → Id) : Fin (n + 2) → Id) j) : ℂ)).symm

private theorem trace_cycle {n : ℕ} (A : Fin (n + 1) → Mat) :
    ∑ x : Fin (n + 1) → Id, ∏ j, A j (x j) (x (j + 1)) = (List.ofFn A).prod.trace := by
  rw [Matrix.trace, ← (Fin.consEquiv fun _ : Fin (n + 1) => Id).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, prod_path]
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun j _ => ?_
  change A j ((Fin.cons a x : Fin (n + 1) → Id) j) ((Fin.cons a x : Fin (n + 1) → Id) (j + 1)) = _
  congr 1
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Fin.last_add_one, Fin.cons_zero, Fin.snoc_last]
  · rw [Fin.coeSucc_eq_succ, Fin.cons_succ, Fin.snoc_castSucc]

private theorem sum_ring {n : ℕ} (N S : Fin (n + 1) → Mat) :
    ∑ y : (Fin (n + 1) → Id) × (Fin (n + 1) → Id),
        (∏ j, N j (y.1 j) (y.2 j)) * ∏ i, S i (y.2 i) (y.1 (i + 1)) = (ringProd N S).trace := by
  rw [ringProd, ← trace_cycle, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

/-- **The integrand of a graph without inserted pieces in matrix form.** -/
theorem raw_wordHost {m c w l : ℕ} (line : Fin (m + 1) → Rule (w + w))
    (loop : Fin (c + 1) → Rule (w + w)) (probe : Fin (m + 1) ⊕ Fin (c + 1))
    (k : Fin w → Linear l) (q : Fin l)
    (P : Params) (D : Ct) (p' p : Momentum) (α β μ : Id) (ℓ : Fin l → Momentum) :
    let H := wordHost line loop probe k q
    raw P D H p' p (α, β, μ) ℓ =
      Mixed.norm l * ∑ d : Fin (w + w) → Id,
        lineProd m
          (fun j => siteMat P D (.inl 0) μ d (incoming H p' p ℓ j) (line j))
          (fun j => propMat P.m P.ε (realize p' p ℓ (H.electron j))) α β *
        (-∑ f, ((flavors P).coeff f : ℂ) * (ringProd
          (fun j => siteMat P D f μ d (realize p' p ℓ (H.ring j)) (loop j))
          (fun j => propMat ((flavors P).mass f) P.ε (realize p' p ℓ (H.ring j)))).trace) *
        ∏ j, light P (realize p' p ℓ (k j)) (d (j.castAdd w)) (d (j.natAdd w)) := by

  intro H
  have ho (d : Fin (w + w) → Id) :
      openChain P D H p' p ℓ (α, β, μ) (d, fun j => j.elim0) = lineProd m
        (fun j => siteMat P D (.inl 0) μ d (incoming H p' p ℓ j) (line j))
        (fun j => propMat P.m P.ε (realize p' p ℓ (H.electron j))) α β := by
    rw [← sum_line]
    rfl
  have hr (d : Fin (w + w) → Id) (f : Fields) :
      ringTrace P D H p' p ℓ μ (d, fun j => j.elim0) f = (ringProd
        (fun j => siteMat P D f μ d (realize p' p ℓ (H.ring j)) (loop j))
        (fun j => propMat ((flavors P).mass f) P.ε (realize p' p ℓ (H.ring j)))).trace := by
    rw [← sum_ring]
    rfl
  unfold raw
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_eq_single (fun j => j.elim0) (fun x hx => (hx (funext fun j => j.elim0)).elim),
    Fin.prod_univ_zero, mul_one, ho, ringLoop]
  simp only [hr]
  rfl

end QED.FourLoop.Ring

end
