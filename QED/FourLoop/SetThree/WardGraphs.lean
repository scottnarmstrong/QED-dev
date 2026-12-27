/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardSlot
public import QED.FourLoop.SetThree.WardShares

/-!
# Any number of other photons

A `Graph` is a finite family of words with coefficients; it is integrated over the momenta of its
photons on the rotated contour at `ε = 0` (`Graph.int`). `Blocks` contains the irreducible
self-energy and vertex graphs by the number of the other photons. All other photons have the same
function `X.D`.

`Blocks.graphs n` is the sum over the irreducible vertex graphs with one longitudinal photon of the
momentum `k` and `n` other photons: the two ends of the longitudinal photon run over all places in
all chains of words for which the graph is irreducible. The words of a chain are integrated
separately.

* `Blocks.graphs_eq`: the sum is `rows` of `WardOrder`;
* `Blocks.graphs_shell`: between spinors that the irreducible self-energies annihilate, it is the
  irreducible vertex plus the insertions at momentum zero;
* `Blocks.long_vertex`: integrated with a longitudinal photon function `h`, it is `H = ∫ h` times
  the irreducible vertex, for any momentum transfer;
* `Blocks.long_vertex_shares`: with the insertions of the shares `-H (1, 1, 1)`, except the one of a
  single graph `t`, there remains `H` times this graph.
-/

@[expose] public section

open Complex MeasureTheory QED.ChainProof.RepsIntBB

namespace QED.FourLoop.SetThree.Ward

/-- The other photons on the rotated contour, all with the function `D` and the energy offset
`d`. -/
structure Field where
  /-- The mass of the electron. -/
  m : ℝ
  /-- The bound of the energy offsets of the electron lines. -/
  b₀ : ℝ
  /-- The energy offset of the photons. -/
  d : ℝ
  D : Pt → ℂ
  nonneg : 0 ≤ b₀
  lt : b₀ < m
  tame : Tame D

/-- A graph with `c` photons: a sum over `ι` of words with coefficients. -/
structure Graph where
  c : ℕ
  ι : Type
  [fin : Fintype ι]
  z : ι → ℂ
  slots : ι → List (Slot c)

attribute [instance] Graph.fin

/-- Every line is under at least one and at most `N` photons. -/
def Slot.Under {c : ℕ} (N : ℕ) : Slot c → Prop
  | line _ S => 1 ≤ S.card ∧ S.card ≤ N
  | _ => True

/-- The conditions on a graph. -/
structure Graph.Good (N : ℕ) (G : Graph) : Prop where
  fits : ∀ i, Fits (G.slots i) Finset.univ
  under : ∀ i, ∀ s ∈ G.slots i, s.Under N

/-- The conditions on the energy offsets, for the external offsets `b` and the offset `e` of the
longitudinal photon. -/
structure Field.Offsets (X : Field) (N : ℕ) (b : Bool → ℝ) (e : ℝ) : Prop where
  zero : ∀ o, |b o + e| ≤ X.b₀
  value : ∀ o, ∀ j : ℕ, 1 ≤ j → j ≤ N → |b o + j * X.d| ≤ X.b₀
  moved : ∀ o, ∀ j : ℕ, 1 ≤ j → j ≤ N → |b o + e + j * X.d| ≤ X.b₀

/-- The momenta `turn (b o) (x o)` on both sides. -/
noncomputable def pair (b : Bool → ℝ) (x : Bool → Pt) : Bool → Fin 4 → ℂ :=
  fun o => turn (b o) (x o)

theorem pair_add (b : Bool → ℝ) (x : Bool → Pt) (e : ℝ) (z : Pt) :
    (fun o => pair b x o + turn e z) = pair (fun o => b o + e) fun o => x o + z :=
  funext fun _ => turn_add ..

section Words
variable {c : ℕ}

theorem value_slots (m d : ℝ) (k : Fin 4 → ℂ) (q : Bool → Fin 4 → ℂ) (L : List (Slot c))
    (y : Fin c → Pt) : value (word m k (L.map (Slot.factor d q y))) = val m d q L y :=
  value_word ..

theorem moved_slots (m d : ℝ) (k : Fin 4 → ℂ) (q : Bool → Fin 4 → ℂ) (L : List (Slot c))
    (y : Fin c → Pt) : moved (word m k (L.map (Slot.factor d q y))) =
      val m d (fun o => q o + k) L y := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [val_cons, ← ih, List.map_cons, word, List.map_cons, moved_cons, ← word]
    congr 1
    cases s with
    | line o S =>
      change epC m 0 (q o + _ + k) = epC m 0 (q o + k + _)
      rw [add_right_comm]
    | vertex A => rfl
    | step d₂ dm o S =>
      change stepValue m d₂ dm (q o + _ + k) = stepValue m d₂ dm (q o + k + _)
      rw [add_right_comm]

variable {X : Field} {N : ℕ} {b : Bool → ℝ} {e : ℝ}

theorem Field.Offsets.room (h : X.Offsets N b e) {s : Slot c} (hs : s.Under N) :
    s.Room X.b₀ X.d b ∧ s.Room X.b₀ X.d fun o => b o + e := by
  cases s with
  | line o S => exact ⟨h.value o _ hs.1 hs.2, h.moved o _ hs.1 hs.2⟩
  | vertex A => exact ⟨trivial, trivial⟩
  | step d₂ dm o S => exact ⟨trivial, trivial⟩

theorem Field.Offsets.regular (h : X.Offsets N b e) (x : Bool → Pt) (z : Pt) {L : List (Slot c)}
    (hL : ∀ s ∈ L, s.Under N) (y : Fin c → Pt) :
    ∀ f ∈ L.map (Slot.factor X.d (pair b x) y), f.Regular X.m (turn e z) := by
  intro f hf
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  have hr := h.room (hL s hs)
  cases s with
  | line o S =>
    refine ⟨den_ne x X.nonneg X.lt hr.1 y, ?_⟩
    have e1 : mom X.d (pair b x) y o S + turn e z =
        mom X.d (pair (fun o => b o + e) fun o => x o + z) y o S := by
      rw [← pair_add, mom, mom, add_right_comm]
    rw [e1]
    exact den_ne (b := fun o => b o + e) (o := o) (S := S) (fun o => x o + z) X.nonneg X.lt hr.2 y
  | vertex A => trivial
  | step d₂ dm o S => trivial

end Words

/-! ### The integral of a graph -/

namespace Graph
variable (X : Field) (G : Graph)

/-- The integrand of `Graph.int`. -/
noncomputable def integrand (F : List Factor → Mat) (q : Bool → Fin 4 → ℂ) (y : Fin G.c → Pt) :
    Mat := ∑ i, ((∏ s, X.D (y s)) * G.z i) • F ((G.slots i).map (Slot.factor X.d q y))

/-- The integral of a function `F` of the word over the momenta of the photons. -/
noncomputable def int (F : List Factor → Mat) (q : Bool → Fin 4 → ℂ) : Mat :=
  matInt volume (G.integrand X F q)

variable {X G} {N : ℕ} {b : Bool → ℝ} {e : ℝ} {x : Bool → Pt} {z : Pt}

/-- The value of a word. -/
noncomputable def valF (X : Field) (L : List Factor) : Mat := value (word X.m 0 L)

/-- The value of a word at the moved momenta. -/
noncomputable def movF (X : Field) (k : Fin 4 → ℂ) (L : List Factor) : Mat := moved (word X.m k L)

theorem valF_eq (k : Fin 4 → ℂ) (L : List Factor) : value (word X.m k L) = valF X L := by
  rw [valF, value_word, value_word]

theorem integrable_all (hG : G.Good N) (h : X.Offsets N b e) (κ : Fin 4 → ℂ) :
    MatIntegrable volume (G.integrand X (valF X) (pair b x)) ∧
      MatIntegrable volume (G.integrand X (movF X (turn e z)) (pair b x)) ∧
      MatIntegrable volume (G.integrand X (zeroSum X.m κ) (pair b x)) := by
  have hr (i) (s) (hs : s ∈ G.slots i) := h.room (hG.under i s hs)
  refine ⟨MatIntegrable.sum fun i _ => ?_, MatIntegrable.sum fun i _ => ?_,
    MatIntegrable.sum fun i _ => ?_⟩
  · simp only [valF, value_slots]
    exact ((hG.fits i).integrable x X.nonneg X.lt κ (fun s hs => (hr i s hs).1) X.tame _).1
  · simp only [movF, moved_slots, pair_add]
    exact ((hG.fits i).integrable (fun o => x o + z) X.nonneg X.lt κ
      (fun s hs => (hr i s hs).2) X.tame _).1
  · exact ((hG.fits i).integrable x X.nonneg X.lt κ (fun s hs => (hr i s hs).1) X.tame _).2

/-- An expression that is linear in the value, the moved value and the insertions goes through the
integral. -/
theorem int_linear (hG : G.Good N) (h : X.Offsets N b e) (κ : Fin 4 → ℂ) {K : List Factor → Mat}
    {P Q R S T : Mat} (hK : ∀ i y, K ((G.slots i).map (Slot.factor X.d (pair b x) y)) =
      P * movF X (turn e z) ((G.slots i).map (Slot.factor X.d (pair b x) y)) * Q +
        R * valF X ((G.slots i).map (Slot.factor X.d (pair b x) y)) +
        valF X ((G.slots i).map (Slot.factor X.d (pair b x) y)) * S +
        T * zeroSum X.m κ ((G.slots i).map (Slot.factor X.d (pair b x) y))) :
    G.int X K (pair b x) = P * G.int X (movF X (turn e z)) (pair b x) * Q +
      R * G.int X (valF X) (pair b x) + G.int X (valF X) (pair b x) * S +
        T * G.int X (zeroSum X.m κ) (pair b x) := by
  obtain ⟨i1, i2, i3⟩ := integrable_all (x := x) (z := z) hG h κ
  have e : G.integrand X K (pair b x) = fun y =>
      P * G.integrand X (movF X (turn e z)) (pair b x) y * Q +
        R * G.integrand X (valF X) (pair b x) y + G.integrand X (valF X) (pair b x) y * S +
          T * G.integrand X (zeroSum X.m κ) (pair b x) y := by
    funext y
    simp only [integrand, hK, smul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  have a1 := i2.mul P Q
  have a2 := i1.mul_left R
  have a3 := i1.mul_right S
  have a4 := i3.mul_left T
  rw [int, e, matInt_add ((a1.add a2).add a3) a4, matInt_add (a1.add a2) a3, matInt_add a1 a2,
    matInt_mul i2, matInt_mul_left i1, matInt_mul_right i1, matInt_mul_left i3]
  rfl

end Graph

/-! ### Lists of graphs -/

open Graph

/-- The sum over a list of graphs. -/
noncomputable def tot (X : Field) (F : List Factor → Mat) (q : Bool → Fin 4 → ℂ)
    (B : List Graph) : Mat := (B.map fun G => G.int X F q).sum

theorem tot_cons (X : Field) (F : List Factor → Mat) (q : Bool → Fin 4 → ℂ) (G : Graph)
    (B : List Graph) : tot X F q (G :: B) = G.int X F q + tot X F q B := by simp [tot]

variable {X : Field} {N : ℕ} {b : Bool → ℝ} {e : ℝ} {x : Bool → Pt} {z : Pt} {B : List Graph}

theorem tot_linear (hB : ∀ G ∈ B, G.Good N) (h : X.Offsets N b e) (κ : Fin 4 → ℂ)
    {K : List Factor → Mat} {P Q R S T : Mat}
    (hK : ∀ L, (∀ f ∈ L, f.Regular X.m (turn e z)) → K L = P * movF X (turn e z) L * Q +
      R * valF X L + valF X L * S + T * zeroSum X.m κ L) :
    tot X K (pair b x) B = P * tot X (movF X (turn e z)) (pair b x) B * Q +
      R * tot X (valF X) (pair b x) B + tot X (valF X) (pair b x) B * S +
        T * tot X (zeroSum X.m κ) (pair b x) B := by
  induction B with
  | nil => simp [tot]
  | cons G B ih =>
    have hG := hB G (.head _)
    simp only [tot_cons]
    rw [ih fun G' hG' => hB G' (.tail _ hG'), int_linear hG h κ fun i y =>
      hK _ (h.regular x z (hG.under i) y)]
    noncomm_ring

/-! ### The places of the longitudinal photon -/

/-- The amputated external line on the left. -/
noncomputable def outer (X : Field) (k p : Fin 4 → ℂ) : Letter Mat :=
  .left (inv X.m p) (epC X.m 0 (p + k)) (slashC k)

/-- The amputated external line on the right. -/
noncomputable def inner (X : Field) (k p : Fin 4 → ℂ) : Letter Mat :=
  .right (inv X.m p) (epC X.m 0 (p + k)) (slashC k)

/-- Both ends on a word or on the external lines. -/
noncomputable def pairF (X : Field) (k p' p : Fin 4 → ℂ) (L : List Factor) : Mat :=
  pairSum (outer X k p' :: (word X.m k L ++ [inner X k p]))

/-- One end on a word or on the external line on its left. -/
noncomputable def leaveF (X : Field) (k p : Fin 4 → ℂ) (L : List Factor) : Mat :=
  leaveSum (outer X k p :: word X.m k L)

/-- One end on a word or on the external line on its right. -/
noncomputable def enterF (X : Field) (k p : Fin 4 → ℂ) (L : List Factor) : Mat :=
  enterSum (word X.m k L ++ [inner X k p])

/-- The irreducible graphs by the number of the photons. -/
structure Blocks (N : ℕ) where
  self : ℕ → List Graph
  vert : ℕ → List Graph
  self_zero : self 0 = []
  self_good : ∀ n, ∀ G ∈ self n, G.Good N
  vert_good : ∀ n, ∀ G ∈ vert n, G.Good N

namespace Blocks
variable (Y : Blocks N) (X)

/-- The irreducible self-energy with `n` photons at the momentum `p`. -/
noncomputable def selfVal (n : ℕ) (p : Fin 4 → ℂ) : Mat := tot X (valF X) (fun _ => p) (Y.self n)

/-- The irreducible vertex with `n` photons. -/
noncomputable def vertVal (n : ℕ) (q : Bool → Fin 4 → ℂ) : Mat := tot X (valF X) q (Y.vert n)

/-- The insertions at momentum zero into the irreducible vertex. -/
noncomputable def vertZero (κ : Fin 4 → ℂ) (n : ℕ) (q : Bool → Fin 4 → ℂ) : Mat :=
  tot X (zeroSum X.m κ) q (Y.vert n)

/-- One side of the external photon. -/
noncomputable def side (k p : Fin 4 → ℂ) : Orders Mat where
  a := inv X.m p
  s := epC X.m 0 (p + k)
  σ n := Y.selfVal X n p
  σ' n := tot X (movF X k) (fun _ => p) (Y.self n)

/-- **The irreducible vertex graphs with the longitudinal photon `k` and `n` other photons.** The
first sum has both ends on the word with the external photon or on the external lines. In the other
sums the first end is on the first word or on the external line before it, the second end on the
last word or on the external line after it, and the words between them have the moved momenta. The
external photon is on the last word, on the first word, or on a word between them. -/
noncomputable def graphs (n : ℕ) (k : Fin 4 → ℂ) (q : Bool → Fin 4 → ℂ) : Mat :=
  let l := Y.side X k (q true)
  let r := Y.side X k (q false)
  let last := fun i => tot X (leaveF X k (q true)) (fun _ => q true) (Y.self i)
  let first := fun i => tot X (enterF X k (q false)) (fun _ => q false) (Y.self i)
  tot X (pairF X k (q true) (q false)) q (Y.vert n) +
    ∑ p ∈ Finset.antidiagonal n, (∑ t ∈ Finset.antidiagonal p.1,
      tot X (leaveF X k (q true)) q (Y.vert t.1) * chain r.s r.σ' t.2) * first p.2 +
    ∑ p ∈ Finset.antidiagonal n, (∑ t ∈ Finset.antidiagonal p.1,
      last t.1 * chain l.s l.σ' t.2) * tot X (enterF X k (q false)) q (Y.vert p.2) +
    ∑ p ∈ Finset.antidiagonal n, (∑ t ∈ Finset.antidiagonal p.1,
      (∑ v ∈ Finset.antidiagonal t.1, (∑ s ∈ Finset.antidiagonal v.1,
        last s.1 * chain l.s l.σ' s.2) * tot X (movF X k) q (Y.vert v.2)) *
          chain r.s r.σ' t.2) * first p.2

variable {X} {Y}

theorem side_zero (k p : Fin 4 → ℂ) : (Y.side X k p).σ' 0 = 0 := by simp [side, Y.self_zero, tot]

theorem both (h : X.Offsets N b e) (o : Bool) : X.Offsets N (fun _ => b o) e :=
  ⟨fun _ => h.zero o, fun _ => h.value o, fun _ => h.moved o⟩

theorem den (h : X.Offsets N b e) (x : Bool → Pt) (z : Pt) (o : Bool) :
    denC X.m 0 (pair b x o + turn e z) ≠ 0 := by
  rw [pair, turn_add]; exact den_turn_ne X.nonneg X.lt (h.zero o) _

theorem pair_eq (h : X.Offsets N b e) (hB : ∀ G ∈ B, G.Good N) :
    tot X (pairF X (turn e z) (pair b x true) (pair b x false)) (pair b x) B =
      onWord (Y.side X (turn e z) (pair b x true)) (Y.side X (turn e z) (pair b x false))
        (tot X (valF X) (pair b x) B) (tot X (movF X (turn e z)) (pair b x) B)
        (tot X (zeroSum X.m (turn e z)) (pair b x) B) := by
  rw [tot_linear hB h (turn e z)
    (P := inv X.m (pair b x true) * epC X.m 0 (pair b x true + turn e z))
    (Q := epC X.m 0 (pair b x false + turn e z) * inv X.m (pair b x false))
    (R := 1 - inv X.m (pair b x true) * epC X.m 0 (pair b x true + turn e z))
    (S := -(epC X.m 0 (pair b x false + turn e z) * inv X.m (pair b x false))) (T := 1)
    fun L hL => ?_]
  · simp only [onWord, side]
    noncomm_ring
  · rw [pairF, outer, inner, pairs_word hL (den h x z true) (den h x z false), restSum_word hL,
      valF_eq, movF]
    noncomm_ring

theorem leave_eq (h : X.Offsets N b e) (hB : ∀ G ∈ B, G.Good N) (o : Bool) :
    tot X (leaveF X (turn e z) (pair b x o)) (pair b x) B =
      onLast (Y.side X (turn e z) (pair b x o)) (tot X (valF X) (pair b x) B)
        (tot X (movF X (turn e z)) (pair b x) B) := by
  rw [tot_linear hB h 0 (P := -(inv X.m (pair b x o) * epC X.m 0 (pair b x o + turn e z)))
    (Q := 1) (R := 1) (S := 0) (T := 0) fun L hL => ?_]
  · simp only [onLast, side]
    noncomm_ring
  · have hl := Letter.ward_left (a := inv X.m (pair b x o)) (inverse_epC (den h x z o))
      (slashC_eq X.m (pair b x o) (turn e z))
    rw [leaveF, outer, leaveSum_eq (List.forall_mem_cons.mpr ⟨hl, word_hasWard hL⟩), value_cons,
      moved_cons, valF_eq, movF]
    simp only [Letter.left]
    noncomm_ring

theorem enter_eq (h : X.Offsets N b e) (hB : ∀ G ∈ B, G.Good N) (o : Bool) :
    tot X (enterF X (turn e z) (pair b x o)) (pair b x) B =
      onFirst (Y.side X (turn e z) (pair b x o)) (tot X (valF X) (pair b x) B)
        (tot X (movF X (turn e z)) (pair b x) B) := by
  rw [tot_linear hB h 0 (P := -1)
    (Q := epC X.m 0 (pair b x o + turn e z) * inv X.m (pair b x o)) (R := 1) (S := 0) (T := 0)
    fun L hL => ?_]
  · simp only [onFirst, side]
    noncomm_ring
  · have hr := Letter.ward_right (a := inv X.m (pair b x o)) (inverse_epC (den h x z o))
      (slashC_eq X.m (pair b x o) (turn e z))
    have hw : ∀ l ∈ word X.m (turn e z) L ++ [inner X (turn e z) (pair b x o)], l.HasWard := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact word_hasWard hL l hl
      · rw [List.mem_singleton.mp hl]; exact hr
    rw [enterF, enterSum_eq hw, value_append, moved_append, valF_eq, movF]
    simp only [inner, Letter.right, value_cons, moved_cons, value_nil, moved_nil]
    noncomm_ring

/-- **The graphs after the integration over the other photons.** -/
theorem graphs_eq (h : X.Offsets N b e) (n : ℕ) :
    Y.graphs X n (turn e z) (pair b x) =
      rows (Y.side X (turn e z) (pair b x true)) (Y.side X (turn e z) (pair b x false))
        (fun i => Y.vertVal X i (pair b x))
        (fun i => tot X (movF X (turn e z)) (pair b x) (Y.vert i))
        (fun i => Y.vertZero X (turn e z) i (pair b x)) n := by
  have hl (i : ℕ) : tot X (leaveF X (turn e z) (pair b x true)) (fun _ => pair b x true)
      (Y.self i) = onLast (Y.side X (turn e z) (pair b x true))
        ((Y.side X (turn e z) (pair b x true)).σ i) ((Y.side X (turn e z) (pair b x true)).σ' i) :=
    leave_eq (x := fun _ => x true) (both h true) (Y.self_good i) true
  have hr (i : ℕ) : tot X (enterF X (turn e z) (pair b x false)) (fun _ => pair b x false)
      (Y.self i) = onFirst (Y.side X (turn e z) (pair b x false))
        ((Y.side X (turn e z) (pair b x false)).σ i)
          ((Y.side X (turn e z) (pair b x false)).σ' i) :=
    enter_eq (x := fun _ => x false) (both h false) (Y.self_good i) false
  have hv (i : ℕ) := leave_eq (Y := Y) (x := x) (z := z) h (Y.vert_good i) true
  have hv' (i : ℕ) := enter_eq (Y := Y) (x := x) (z := z) h (Y.vert_good i) false
  simp only [graphs, hl, hr, hv, hv', pair_eq (Y := Y) h (Y.vert_good n)]
  rw [rows_expand]
  rfl

/-- **The graphs between spinors on the shell**, for any momentum transfer. The hypotheses are the
mass conditions: the inverse propagator and the irreducible self-energies with at most `n` photons
annihilate the spinors. -/
theorem graphs_shell (h : X.Offsets N b e) (n : ℕ) {w u : Mat}
    (hw : w * inv X.m (pair b x true) = 0)
    (hw' : ∀ i ≤ n, w * Y.selfVal X i (pair b x true) = 0)
    (hu : inv X.m (pair b x false) * u = 0)
    (hu' : ∀ i ≤ n, Y.selfVal X i (pair b x false) * u = 0) :
    w * Y.graphs X n (turn e z) (pair b x) * u = w * Y.vertVal X n (pair b x) * u +
      w * Y.vertZero X (turn e z) n (pair b x) * u := by
  have key := rows_shell (Y.side X (turn e z) (pair b x true))
    (Y.side X (turn e z) (pair b x false)) (fun i => Y.vertVal X i (pair b x))
    (fun i => tot X (movF X (turn e z)) (pair b x) (Y.vert i))
    (fun i => Y.vertZero X (turn e z) i (pair b x)) (side_zero ..) (side_zero ..) (n := n)
    hw hw' hu hu' 0
  rw [← graphs_eq h, add_zero, add_zero, mul_add, add_mul, mul_neg, neg_mul] at key
  rw [← key]
  abel

end Blocks

/-! ### The insertions at momentum zero are linear -/

theorem int_zero_linear {G : Graph} (hG : G.Good N) (h : X.Offsets N b e) (k : Fin 4 → ℂ) :
    G.int X (zeroSum X.m k) (pair b x) =
      ∑ μ, k μ • G.int X (zeroSum X.m (unit μ)) (pair b x) := by
  have hi (μ : Fin 4) := (integrable_all (x := x) (z := 0) hG h (unit μ)).2.2
  have e : G.integrand X (zeroSum X.m k) (pair b x) = fun y =>
      ∑ μ, k μ • G.integrand X (zeroSum X.m (unit μ)) (pair b x) y := by
    funext y
    simp only [integrand, zeroSum_expand X.m k, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => smul_comm ..
  refine Matrix.ext fun i j => ?_
  rw [int, e]
  simp only [int, matInt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun μ _ => (hi μ i j).const_mul (k μ)]
  exact Finset.sum_congr rfl fun μ _ => integral_const_mul ..

theorem tot_zero_linear (hB : ∀ G ∈ B, G.Good N) (h : X.Offsets N b e) (k : Fin 4 → ℂ) :
    tot X (zeroSum X.m k) (pair b x) B =
      ∑ μ, k μ • tot X (zeroSum X.m (unit μ)) (pair b x) B := by
  induction B with
  | nil => simp [tot]
  | cons G B ih =>
    simp only [tot_cons, smul_add, Finset.sum_add_distrib]
    rw [ih fun G' hG' => hB G' (.tail _ hG'), int_zero_linear (hB G (.head _)) h]

/-! ### The shares -/

/-- The insertions of the shares `ζ (1, 1, 1)` into a word. -/
noncomputable def shareF (X : Field) (ζ : ℂ) (L : List Factor) : Mat :=
  placeSum (fun A f B => valF X A * f.share X.m ζ * valF X B) L

/-- The sign of a slot: `-1` for a line, `1` for a vertex or a counterterm. -/
def Slot.sign {c : ℕ} : Slot c → ℤ
  | line _ _ => -1
  | _ => 1

theorem sign_factor {c : ℕ} (d : ℝ) (q : Bool → Fin 4 → ℂ) (y : Fin c → Pt) (L : List (Slot c)) :
    ((L.map (Slot.factor d q y)).map Factor.sign).sum = (L.map Slot.sign).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => by cases s <;> rfl

/-- **The shares add up to `ζ` times the graphs**, if every word has one factor more than lines. -/
theorem tot_shares (hB : ∀ G ∈ B, G.Good N)
    (hs : ∀ G ∈ B, ∀ i, ((G.slots i).map Slot.sign).sum = 1) (h : X.Offsets N b e) (ζ : ℂ) :
    tot X (shareF X ζ) (pair b x) B = ζ • tot X (valF X) (pair b x) B := by
  induction B with
  | nil => simp [tot]
  | cons G B ih =>
    rw [tot_cons, tot_cons, ih (fun G' hG' => hB G' (.tail _ hG'))
      fun G' hG' => hs G' (.tail _ hG'), smul_add]
    congr 1
    have e : G.integrand X (shareF X ζ) (pair b x) = fun y =>
        ζ • G.integrand X (valF X) (pair b x) y := by
      funext y
      simp only [integrand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have key := shares_word ζ (h.regular x 0 ((hB G (.head _)).under i) y)
        ((sign_factor ..).trans (hs G (.head _) i))
      simp only [valF_eq] at key
      rw [shareF, key, smul_comm]
    refine Matrix.ext fun i j => ?_
    rw [int, e]
    exact integral_const_mul ..

/-! ### The integral over the longitudinal photon -/

namespace Blocks
variable {Y : Blocks N} {h : Pt → ℂ}

/-- **The vertex graphs with one longitudinal and `n` other photons**, between spinors on the shell:
`H = ∫ h` times the irreducible vertex with `n` photons, for any momentum transfer. -/
theorem long_vertex (L : Longitudinal h e) (ho : X.Offsets N b e) (n : ℕ) {w u : Mat}
    (hw : w * inv X.m (pair b x true) = 0)
    (hw' : ∀ i ≤ n, w * Y.selfVal X i (pair b x true) = 0)
    (hu : inv X.m (pair b x false) * u = 0)
    (hu' : ∀ i ≤ n, Y.selfVal X i (pair b x false) * u = 0) :
    MatIntegrable volume (fun z => h z • (w * Y.graphs X n (turn e z) (pair b x) * u)) ∧
      matInt volume (fun z => h z • (w * Y.graphs X n (turn e z) (pair b x) * u)) =
        (∫ z, h z) • (w * Y.vertVal X n (pair b x) * u) := by
  have hL := L.linear fun μ => w * Y.vertZero X (unit μ) n (pair b x) * u
  have lin (z : Pt) : ∑ μ, turn e z μ • (w * Y.vertZero X (unit μ) n (pair b x) * u) =
      w * Y.vertZero X (turn e z) n (pair b x) * u := by
    rw [vertZero, tot_zero_linear (Y.vert_good n) ho (turn e z)]
    simp only [vertZero, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp only [lin] at hL
  have i1 := MatIntegrable.smul_const L.integrable (w * Y.vertVal X n (pair b x) * u)
  simp only [graphs_shell ho n hw hw' hu hu', smul_add]
  exact ⟨i1.add hL.1, by rw [matInt_add i1 hL.1, hL.2, matInt_smul_const, add_zero]⟩

/-- **The longitudinal photon with its shares.** If the shares `-H (1, 1, 1)` are inserted into all
irreducible vertex graphs with `n` photons except the graph `t`, then between spinors on the shell
there remains `H` times the graph `t`. -/
theorem long_vertex_shares (L : Longitudinal h e) (ho : X.Offsets N b e) (n : ℕ) {t : Graph}
    (hB : Y.vert n = t :: B) (hs : ∀ G ∈ B, ∀ i, ((G.slots i).map Slot.sign).sum = 1) {w u : Mat}
    (hw : w * inv X.m (pair b x true) = 0)
    (hw' : ∀ i ≤ n, w * Y.selfVal X i (pair b x true) = 0)
    (hu : inv X.m (pair b x false) * u = 0)
    (hu' : ∀ i ≤ n, Y.selfVal X i (pair b x false) * u = 0) :
    matInt volume (fun z => h z • (w * Y.graphs X n (turn e z) (pair b x) * u)) +
        w * tot X (shareF X (-∫ z, h z)) (pair b x) B * u =
      (∫ z, h z) • (w * t.int X (valF X) (pair b x) * u) := by
  have hg := Y.vert_good n
  rw [hB] at hg
  rw [(long_vertex L ho n hw hw' hu hu').2,
    tot_shares (fun G hG => hg G (.tail _ hG)) hs ho, vertVal, hB, tot_cons]
  simp only [mul_add, add_mul, smul_add, neg_smul, mul_neg, neg_mul, mul_smul_comm,
    smul_mul_assoc]
  abel

end Blocks

end QED.FourLoop.SetThree.Ward
end
