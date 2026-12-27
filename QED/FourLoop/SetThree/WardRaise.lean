/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardList

/-!
# The graphs with a raised counterterm

A graph of `graphThree` with one counterterm raised by one level is a graph of `graphTwo` with an
insertion: a vertex becomes a vertex counterterm, a counterterm is raised by two levels, or a
counterterm of level `1` is inserted into an electron line (`raised_perm`, checked by the kernel).

If the inserted counterterms are the shares `ζ (1, 1, 1)` at level `1` and `ζ (d₁, d₂, d_m)` at
level `2` (`Shared`), an insertion at a vertex or a counterterm is `ζ` times the graph, and an
insertion into a line is `-ζ` times the graph, already for the integrands on the contour
(`ker_bump`, `ker_split`). A graph has one vertex more than lines. So the sum is `ζ` times
the sum over `graphTwo` (`raised_sum`).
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

/-! ### The word as a list -/

/-- A factor of the open line: the momentum before it, and the vertex, or nothing for a line. -/
abbrev Code (c : ℕ) := (Bool × Finset (Fin c)) × Option (Rows.Step c)

/-- The factors of the open line, from the outgoing to the incoming end. -/
def codes (x : LineGraph) : List (Code x.c) :=
  alt x.m (fun i => (before x i, some (x.step i))) fun j => (before x j.succ, none)

/-- The matrix of a factor. -/
noncomputable def codeVal {c : ℕ} (P : Params) (D : Ct) (l : Option (Fin c × Fin 2) → Id) (d : ℝ)
    (q : Bool → Fin 4 → ℂ) (y : Fin c → Pt) : Code c → Mat
  | (b, some s) => LineGraph.vertexC P D l (mom d q y b.1 b.2) s
  | (b, none) => (1 / I) • epC P.m 0 (mom d q y b.1 b.2)

theorem lineProd_eq_alt : ∀ (n : ℕ) (G : Fin (n + 1) → Mat) (E : Fin n → Mat),
    lineProd n G E = (alt n G E).prod
  | 0, G, E => by simp [lineProd, alt]
  | n + 1, G, E => by
    rw [lineProd, lineProd_eq_alt n, alt, List.prod_append]
    simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem word_codes (x : LineGraph) (P : Params) (D : Ct) (p' p : Fin 4 → ℝ) (d : ℝ)
    (y : Fin x.c → Pt) (μ : Id) (t : Fin x.c → Duo) :
    x.wordC P D 0 p' p (fun k => turn d (y k)) μ t =
      ((codes x).map (codeVal P D (x.index μ t) d (ext p' p) y)).prod := by
  rw [LineGraph.wordC, lineProd_eq_alt, codes, map_alt]
  simp only [momentum_eq, incoming_eq]
  rfl

/-! ### The insertions -/

/-- A vertex with an insertion. -/
def up {c : ℕ} : Rows.Step c → Rows.Step c
  | .gauge a => .current 1 a
  | .current l a => .current (l + 2) a
  | .kinetic l => .kinetic (l + 2)

/-- The insertion at the vertex `j`. -/
abbrev bump (x : LineGraph) (j : Fin (x.m + 1)) : LineGraph :=
  ⟨x.m, x.c, Function.update x.step j (up (x.step j))⟩

/-- The insertion of a counterterm of level `1` into the line after the vertex `l`. -/
abbrev split (x : LineGraph) (l : Fin x.m) : LineGraph :=
  ⟨x.m + 1, x.c, Fin.insertNth (α := fun _ => Rows.Step x.c) l.succ.castSucc (.kinetic 1) x.step⟩

/-- The graphs with a raised counterterm. -/
def raisedList : List LineGraph := (List.finRange 121).flatMap fun i =>
  (List.finRange ((graphThree i).m + 1)).flatMap fun j =>
    if ((graphThree i).step j).isCt then [(graphThree i).raise j] else []

/-- The insertions into a graph. -/
def insertions (x : LineGraph) : List LineGraph :=
  (List.finRange (x.m + 1)).map (bump x) ++ (List.finRange x.m).map (split x)

/-- A vertex as four numbers. -/
def stepKey {c : ℕ} : Rows.Step c → ℕ × ℕ × ℕ × ℕ
  | .gauge none => (0, 0, 0, 0)
  | .gauge (some (k, e)) => (1, 0, k.val, e.val)
  | .current l none => (2, l, 0, 0)
  | .current l (some (k, e)) => (3, l, k.val, e.val)
  | .kinetic l => (4, l, 0, 0)

theorem stepKey_injective {c : ℕ} : Function.Injective (stepKey (c := c)) := by
  intro s t h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun a => a.2.1) h
  have h2 := congrArg (fun a => a.2.2.1) h
  have h3 := congrArg (fun a => a.2.2.2) h
  clear h
  rcases s with (_ | ⟨k, e⟩) | ⟨l, _ | ⟨k, e⟩⟩ | l <;>
    rcases t with (_ | ⟨k', e'⟩) | ⟨l', _ | ⟨k', e'⟩⟩ | l' <;>
    first
    | exact absurd h0 (by simp only [stepKey]; decide)
    | rfl
    | (obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; rfl)
    | (obtain rfl := Fin.ext h2; obtain rfl := Fin.ext h3; obtain rfl := h1; rfl)
    | (obtain rfl := h1; rfl)

/-- A graph as a list of numbers. -/
def graphKey (x : LineGraph) : ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ) :=
  (x.m, x.c, List.ofFn fun i => stepKey (x.step i))

theorem graphKey_injective : Function.Injective graphKey := by
  rintro ⟨m, c, s⟩ ⟨m', c', s'⟩ h
  simp only [graphKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have h1 := List.ofFn_injective h
  congr 1
  exact funext fun i => stepKey_injective (congrFun h1 i)

/-- **The raised counterterms are all insertions into the graphs of order `e⁵`**, each once. -/
theorem raised_perm : raisedList.Perm ((List.finRange 11).flatMap fun b =>
    insertions (graphTwo b)) :=
  (List.map_perm_map_iff graphKey_injective).mp (List.isPerm_iff.mp (by decide +kernel))

/-- The word of the insertion at a vertex. -/
def BumpOK (x : LineGraph) (j : Fin (x.m + 1)) : Prop :=
  let n := 2 * (x.m - j.val)
  codes x = (codes x).take n ++ (before x j, some (x.step j)) :: (codes x).drop (n + 1) ∧
    (codes (bump x j) : List (Code x.c)) =
      (codes x).take n ++ (before x j, some (up (x.step j))) :: (codes x).drop (n + 1)

instance (x : LineGraph) (j : Fin (x.m + 1)) : Decidable (BumpOK x j) :=
  by unfold BumpOK; infer_instance

/-- The word of the insertion into a line. -/
def SplitOK (x : LineGraph) (l : Fin x.m) : Prop :=
  let n := 2 * (x.m - l.val) - 1
  let b := before x l.succ
  codes x = (codes x).take n ++ (b, none) :: (codes x).drop (n + 1) ∧
    (codes (split x l) : List (Code x.c)) = (codes x).take n ++
      (b, none) :: (b, some (.kinetic 1)) :: (b, none) :: (codes x).drop (n + 1) ∧
    1 ≤ b.2.card ∧ b.2.card ≤ 2

instance (x : LineGraph) (l : Fin x.m) : Decidable (SplitOK x l) :=
  by unfold SplitOK; infer_instance

theorem bump_two : ∀ i j, BumpOK (graphTwo i) j := by decide +kernel

theorem split_two : ∀ i l, SplitOK (graphTwo i) l := by decide +kernel

/-! ### The shares -/

/-- The counterterms `U` are those of `D` at level `0`, `ζ (1, 1, 1)` at level `1` and
`ζ (d₁, d₂, d_m)` at level `2`, with the powers of the charge. -/
structure Shared (P : Params) (D U : Ct) (ζ : ℝ) : Prop where
  zero : U.d₁ electron 0 = D.d₁ electron 0 ∧ U.d₂ electron 0 = D.d₂ electron 0 ∧
    U.dm electron 0 = D.dm electron 0
  one : P.e ^ 4 * U.d₁ electron 1 = ζ ∧ P.e ^ 4 * U.d₂ electron 1 = ζ ∧
    P.e ^ 4 * U.dm electron 1 = ζ
  two : P.e ^ 6 * U.d₁ electron 2 = ζ * (P.e ^ 2 * D.d₁ electron 0) ∧
    P.e ^ 6 * U.d₂ electron 2 = ζ * (P.e ^ 2 * D.d₂ electron 0) ∧
    P.e ^ 6 * U.dm electron 2 = ζ * (P.e ^ 2 * D.dm electron 0)

section Values
variable {c : ℕ} {P : Params} {D U : Ct} {ζ : ℝ} {l : Option (Fin c × Fin 2) → Id}

theorem vertex_low (h : Shared P D U ζ) (κ : Fin 4 → ℂ) {s : Rows.Step c} (hs : s.level = 0) :
    LineGraph.vertexC P U l κ s = LineGraph.vertexC P D l κ s := by
  obtain ⟨h1, h2, h3⟩ := h.zero
  cases s with
  | gauge a => rfl
  | current n a =>
    obtain rfl : n = 0 := hs
    simp only [LineGraph.vertexC, h1]
  | kinetic n =>
    obtain rfl : n = 0 := hs
    simp only [LineGraph.vertexC, h2, h3]

theorem vertex_up (h : Shared P D U ζ) (κ : Fin 4 → ℂ) {s : Rows.Step c} (hs : s.level = 0) :
    LineGraph.vertexC P U l κ (up s) = (ζ : ℂ) • LineGraph.vertexC P D l κ s := by
  obtain ⟨h1, -, -⟩ := h.one
  obtain ⟨k1, k2, k3⟩ := h.two
  cases s with
  | gauge a =>
    simp only [up, LineGraph.vertexC, Nat.reduceAdd, Nat.reduceMul, h1, smul_smul]
    congr 1
    push_cast
    ring
  | current n a =>
    obtain rfl : n = 0 := hs
    simp only [up, LineGraph.vertexC, Nat.reduceAdd, Nat.reduceMul, k1, smul_smul]
    congr 1
    push_cast
    ring
  | kinetic n =>
    obtain rfl : n = 0 := hs
    simp only [up, LineGraph.vertexC, Nat.reduceAdd, Nat.reduceMul, k2, k3]
    push_cast
    module

theorem line_split (h : Shared P D U ζ) {κ : Fin 4 → ℂ} (hκ : denC P.m 0 κ ≠ 0) :
    ((1 / I) • epC P.m 0 κ) * (LineGraph.vertexC P U l κ (.kinetic 1) *
      ((1 / I) • epC P.m 0 κ)) = (-ζ : ℂ) • ((1 / I) • epC P.m 0 κ) := by
  obtain ⟨-, h2, h3⟩ := h.one
  have e1 : LineGraph.vertexC P U l κ (.kinetic 1) = (-I * ζ) • inv P.m κ := by
    simp only [LineGraph.vertexC, Nat.reduceAdd, Nat.reduceMul, h2, h3, inv]
    rw [mul_smul, smul_add (ζ : ℂ), smul_smul]
    push_cast
    rfl
  have e2 : epC P.m 0 κ * (inv P.m κ * epC P.m 0 κ) = epC P.m 0 κ := by
    rw [(inverse_epC hκ).2, mul_one]
  rw [e1]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, e2]
  congr 1
  field_simp

end Values

/-! ### The integrands -/

section Ker
variable {x : LineGraph} {P : Params} {D U : Ct} {ζ : ℝ} {A : PhotonFun} {d : ℝ} {p' p : Fin 4 → ℝ}

/-- Equal factors have equal matrices if all counterterms have level `0`. -/
theorem prod_low (h : Shared P D U ζ) (l : Option (Fin x.c × Fin 2) → Id) (y : Fin x.c → Pt)
    {L : List (Code x.c)} (hL : ∀ a ∈ L, ∀ s, a.2 = some s → s.level = 0) :
    (L.map (codeVal P U l d (ext p' p) y)).prod = (L.map (codeVal P D l d (ext p' p) y)).prod := by
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  obtain ⟨b, s⟩ := a
  cases s with
  | none => rfl
  | some s => exact vertex_low h _ (hL _ ha s rfl)

theorem mem_alt {α : Type*} : ∀ {n : ℕ} {G : Fin (n + 1) → α} {E : Fin n → α} {a : α},
    a ∈ alt n G E → (∃ i, a = G i) ∨ ∃ j, a = E j
  | 0, G, E, a, h => .inl ⟨0, List.mem_singleton.mp h⟩
  | n + 1, G, E, a, h => by
    rcases List.mem_append.mp h with h | h
    · rcases mem_alt h with ⟨i, h⟩ | ⟨j, h⟩
      · exact .inl ⟨i.succ, h⟩
      · exact .inr ⟨j.succ, h⟩
    · rcases List.mem_cons.mp h with h | h
      · exact .inr ⟨0, h⟩
      · exact .inl ⟨0, List.mem_singleton.mp h⟩

theorem codes_low (hx : ∀ j, (x.step j).level = 0) :
    ∀ a ∈ codes x, ∀ s, a.2 = some s → s.level = 0 := by
  intro a ha s hs
  rcases mem_alt ha with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain rfl := Option.some.inj hs
    exact hx i
  · cases hs

/-- **The insertion at a vertex** is `ζ` times the graph. -/
theorem ker_bump (h : Shared P D U ζ) (hx : ∀ j, (x.step j).level = 0) {j : Fin (x.m + 1)}
    (hj : BumpOK x j) (y : Fin x.c → Pt) (μ : Id) :
    (bump x j).ker P U (fun _ => A) 0 (fun k => turn d (y k)) p' p μ =
      (ζ : ℂ) • x.ker P D (fun _ => A) 0 (fun k => turn d (y k)) p' p μ := by
  have key (t : Fin x.c → Duo) : (bump x j).wordC P U 0 p' p (fun k => turn d (y k)) μ t =
      (ζ : ℂ) • x.wordC P D 0 p' p (fun k => turn d (y k)) μ t := by
    have hi : (bump x j).index μ t = x.index μ t := by
      funext a
      rcases a with _ | ⟨k, e⟩ <;> rfl
    refine (word_codes (bump x j) P U p' p d y μ t).trans ?_
    rw [hi]
    rw [word_codes x P D p' p d y μ t]
    have hl := codes_low hx
    obtain ⟨h1, h2⟩ := hj
    refine (congrArg (fun L => (List.map (codeVal P U (x.index μ t) d (ext p' p) y) L).prod)
      h2).trans ?_
    conv_rhs => rw [h1]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [prod_low h _ y fun a ha => hl a (List.mem_of_mem_take ha),
      prod_low h _ y fun a ha => hl a (List.mem_of_mem_drop ha)]
    simp only [codeVal, vertex_up h _ (hx j), smul_mul_assoc, mul_smul_comm]
  rw [LineGraph.ker, LineGraph.ker, smul_comm (ζ : ℂ)]
  refine congrArg (Mixed.norm x.c • ·) (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    Finset.smul_sum.symm)
  rw [smul_comm (ζ : ℂ)]
  exact congrArg _ (key t)

/-- **The insertion into a line** is `-ζ` times the graph. -/
theorem ker_split (h : Shared P D U ζ) (hx : ∀ j, (x.step j).level = 0) {l : Fin x.m}
    (hl : SplitOK x l) (y : Fin x.c → Pt) (μ : Id)
    (hd : ∀ (o : Bool) (S : Finset (Fin x.c)), 1 ≤ S.card → S.card ≤ 2 →
      denC P.m 0 (mom d (ext p' p) y o S) ≠ 0) :
    (split x l).ker P U (fun _ => A) 0 (fun k => turn d (y k)) p' p μ =
      (-ζ : ℂ) • x.ker P D (fun _ => A) 0 (fun k => turn d (y k)) p' p μ := by
  have key (t : Fin x.c → Duo) : (split x l).wordC P U 0 p' p (fun k => turn d (y k)) μ t =
      (-ζ : ℂ) • x.wordC P D 0 p' p (fun k => turn d (y k)) μ t := by
    have hi : (split x l).index μ t = x.index μ t := by
      funext a
      rcases a with _ | ⟨k, e⟩ <;> rfl
    refine (word_codes (split x l) P U p' p d y μ t).trans ?_
    rw [hi]
    rw [word_codes x P D p' p d y μ t]
    have hc := codes_low hx
    obtain ⟨h1, h2, h3, h4⟩ := hl
    refine (congrArg (fun L => (List.map (codeVal P U (x.index μ t) d (ext p' p) y) L).prod)
      h2).trans ?_
    conv_rhs => rw [h1]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [prod_low h _ y fun a ha => hc a (List.mem_of_mem_take ha),
      prod_low h _ y fun a ha => hc a (List.mem_of_mem_drop ha)]
    have e := line_split (l := x.index μ t) h (hd (before x l.succ).1 _ h3 h4)
    simp only [codeVal]
    rw [← mul_assoc _ _ (List.prod _), ← mul_assoc _ _ (List.prod _), e]
    simp only [smul_mul_assoc, mul_smul_comm]
  rw [LineGraph.ker, LineGraph.ker, smul_comm (-ζ : ℂ)]
  refine congrArg (Mixed.norm x.c • ·) (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    Finset.smul_sum.symm)
  rw [smul_comm (-ζ : ℂ)]
  exact congrArg _ (key t)

end Ker

/-! ### The sum -/

theorem sum_isCt (x : LineGraph) (f : LineGraph → Mat) : ∑ j ∈ x.ctSites, f (x.raise j) =
    (((List.finRange (x.m + 1)).flatMap fun j =>
      if (x.step j).isCt then [x.raise j] else []).map f).sum := by
  rw [LineGraph.ctSites, Finset.sum_filter, Fin.sum_univ_def]
  induction List.finRange (x.m + 1) with
  | nil => rfl
  | cons j L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append]
    split <;> simp

theorem sum_flat {α : Type*} (L : List α) (g : α → List LineGraph) (f : LineGraph → Mat) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **The sum over the graphs with a raised counterterm** is `ζ` times the sum over the graphs of
order `e⁵`. The integrals are those over the rotated contour. -/
theorem raised_sum {P : Params} {D U : Ct} {ζ : ℝ} (h : Shared P D U ζ) (Φ : ℝ → ℂ → ℂ) {d : ℝ}
    {p' p : Fin 4 → ℝ} (μ : Id)
    (hd : ∀ (c : ℕ) (y : Fin c → Pt) (o : Bool) (S : Finset (Fin c)), 1 ≤ S.card → S.card ≤ 2 →
      denC P.m 0 (mom d (ext p' p) y o S) ≠ 0) :
    ∑ i, ∑ j ∈ (graphThree i).ctSites, contour ((graphThree i).raise j) P U Φ d p' p μ =
      (ζ : ℂ) • ∑ b, contour (graphTwo b) P D Φ d p' p μ := by
  let f : LineGraph → Mat := fun x => contour x P U Φ d p' p μ
  have hb (b) (j) : f (bump (graphTwo b) j) = (ζ : ℂ) • contour (graphTwo b) P D Φ d p' p μ := by
    refine Matrix.ext fun s t => ?_
    simp only [f, contour, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    refine congrArg (I ^ (graphTwo b).c * ·)
      ((integral_congr_ae (.of_forall fun y => ?_)).trans (integral_const_mul _ _))
    exact congrFun (congrFun (ker_bump h (graph_level.2.1 b) (bump_two b j) y μ) s) t
  have hs (b) (l) : f (split (graphTwo b) l) =
      (-ζ : ℂ) • contour (graphTwo b) P D Φ d p' p μ := by
    refine Matrix.ext fun s t => ?_
    simp only [f, contour, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    refine congrArg (I ^ (graphTwo b).c * ·)
      ((integral_congr_ae (.of_forall fun y => ?_)).trans (integral_const_mul _ _))
    exact congrFun (congrFun (ker_split h (graph_level.2.1 b) (split_two b l) y μ
      fun o S => hd _ y o S) s) t
  calc _ = (raisedList.map f).sum := by
        rw [raisedList, sum_flat, Fin.sum_univ_def]
        exact congrArg List.sum (List.map_congr_left fun i _ => sum_isCt (graphThree i) f)
    _ = _ := by
        rw [(raised_perm.map f).sum_eq, sum_flat, ← Fin.sum_univ_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [insertions, List.map_append, List.sum_append, List.map_map, List.map_map,
          ← Fin.sum_univ_def, ← Fin.sum_univ_def]
        simp only [Function.comp_apply, hb, hs, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        module

end QED.FourLoop.SetThree.Ward

end
