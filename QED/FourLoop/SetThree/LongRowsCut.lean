/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsPlaces

/-!
# A photon of a graph as the longitudinal one

If the photon `k` of a graph has the tensor `k_a k_b`, then the sum over its two Lorentz indices
puts the contracted matrix at its two ends (`cut_word`). So `slashed` is the integrand of the word
`Atom.cut k`, and `sliced` is its integral (`sliced_eq`), up to the constant of one photon.

`cutList_total` is the sum over the graphs of a list and their photons.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.ChainProof.SetECtLine (lineProd)
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

variable {c : ℕ}

/-- The atom is the vertex with the end `(k, i)` of a photon. -/
def Atom.isEnd (k : Fin c) (i : Fin 2) : Atom c → Bool
  | .gauge a => decide (a = some (k, i))
  | .current _ a => decide (a = some (k, i))
  | _ => false

/-- The word has no longitudinal photon, and each end of each photon occurs once. -/
def whole (L : List (Atom c)) : Bool := L.all Atom.plain &&
  decide (∀ k : Fin c, L.countP (Atom.isEnd k 0) = 1 ∧ L.countP (Atom.isEnd k 1) = 1)

/-! ### The names of the other photons -/

theorem rest_self (k : Fin (c + 1)) : rest k k = none := by
  rw [rest, List.find?_eq_none]
  intro i _
  simp [Fin.succAbove_ne]

theorem rest_succAbove (k : Fin (c + 1)) (i : Fin c) : rest k (k.succAbove i) = some i := by
  have h : (rest k (k.succAbove i)).isSome = true := by
    rw [rest, List.find?_isSome]
    exact ⟨i, List.mem_finRange i, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h
  have := List.find?_some hj
  rw [hj, Fin.succAbove_right_injective (of_decide_eq_true this)]

namespace Env
variable {E : Env}

/-! ### The word of a graph -/

theorem lineProd_eq (n : ℕ) (G : Fin (n + 1) → Mat) (A : Fin n → Mat) :
    lineProd n G A = (alt n G A).prod := by
  simpa using lineProd_alt n G A (fun _ => 1) 1

/-- **The open line of the table is the product of the word of the graph.** -/
theorem wordC_eq (x : LineGraph) {p' p : Fin 4 → ℝ} (hq : E.q = Ward.ext p' p)
    (hm : E.X.m = E.P.m) (w : Fin x.c → Fin 4 → ℂ) (t : Fin x.c → Duo) :
    x.wordC E.P E.D 0 p' p w E.μ t = E.prod w t (atoms x) := by
  rw [LineGraph.wordC, lineProd_eq, prod, atoms, map_alt]
  congr 2
  · funext i
    simp only [Function.comp_apply]
    generalize x.step i = s
    cases s with
    | gauge a => simp only [LineGraph.vertexC, stepAtom, mat, port_index]
    | current l a =>
      simp only [LineGraph.vertexC, stepAtom, mat, port_index, ct₁, ofReal_mul]
    | kinetic l =>
      have e : x.incomingC p' p w i = E.mom w
          (Fin.cons (α := fun _ => Bool) false (fun j => x.passed j none) i) false
          (Fin.cons (α := fun _ => Fin x.c → Bool) bare (fun j => x.under j) i) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [LineGraph.incomingC, mom, bare, hq, Ward.ext]
        · simp [LineGraph.incomingC, LineGraph.momentumC, mom, hq, Ward.ext]
      simp only [LineGraph.vertexC, stepAtom, mat, stepValue, e, ct₂, ctm, hm, neg_smul, smul_neg,
        ofReal_mul]
  · funext j
    simp [LineGraph.momentumC, mat, mom, hq, Ward.ext, hm]

/-! ### The sum over the indices of the longitudinal photon -/

/-- A product in which one factor depends on the summation index. -/
theorem sum_one {ι α : Type*} [Fintype ι] (u : ι → ℂ) (g : ι → α → Mat) (g₀ : α → Mat)
    (r : α → Bool) : ∀ L : List α, L.countP r = 1 →
      (∀ a ∈ L, r a = false → ∀ i, g i a = g₀ a) →
      (∀ a ∈ L, r a = true → ∑ i, u i • g i a = g₀ a) →
      ∑ i, u i • (L.map (g i)).prod = (L.map g₀).prod
  | [], h, _, _ => by simp at h
  | a :: L, h, h0, h1 => by
    cases ha : r a with
    | true =>
      have hL : L.countP r = 0 := by
        rw [List.countP_cons, ha] at h
        simpa using h
      have e (i : ι) : (L.map (g i)).prod = (L.map g₀).prod :=
        congrArg _ (List.map_congr_left fun b hb => h0 b (.tail _ hb)
          (by simpa using List.countP_eq_zero.mp hL b hb) i)
      simp only [List.map_cons, List.prod_cons, e, ← smul_mul_assoc]
      rw [← Finset.sum_mul, h1 a (.head _) ha]
    | false =>
      have hL : L.countP r = 1 := by
        rw [List.countP_cons, ha] at h
        simpa using h
      simp only [List.map_cons, List.prod_cons, h0 a (.head _) ha, ← mul_smul_comm]
      rw [← Finset.mul_sum, sum_one u g g₀ r L hL (fun b hb => h0 b (.tail _ hb))
        fun b hb => h1 b (.tail _ hb)]

section Cut
variable (k : Fin (c + 1)) {w : Fin (c + 1) → Fin 4 → ℂ} (t : Fin c → Duo)

/-- The Lorentz indices with the pair `d` at the photon `k`. -/
def put (d : Duo) : Fin (c + 1) → Duo := k.insertNth (α := fun _ => Duo) d t

variable {k t}

theorem mom_cut (hw : w k = E.κ) (o : Bool) (S : Fin (c + 1) → Bool) : E.mom w o false S =
    E.mom (fun i => w (k.succAbove i)) o (S k) fun i => S (k.succAbove i) := by
  simp only [mom, Fin.sum_univ_succAbove _ k, hw, Bool.false_eq_true, ite_false, add_zero,
    add_assoc]

/-- An atom without an end of the photon `k`. -/
theorem mat_cut (hw : w k = E.κ) {a : Atom (c + 1)} (hp : a.plain = true)
    (h0 : a.isEnd k 0 = false) (h1 : a.isEnd k 1 = false) (d : Duo) :
    E.mat w (put k t d) a = E.mat (fun i => w (k.succAbove i)) t (a.cut k) := by
  have key (p : Fin (c + 1) × Fin 2) (h0 : some p ≠ some (k, 0)) (h1 : some p ≠ some (k, 1)) :
      ∃ i, p.1 = k.succAbove i := by
    obtain ⟨j, e⟩ := p
    refine (Fin.exists_succAbove_eq (x := j) (y := k) ?_).imp fun i hi => hi.symm
    rintro rfl
    fin_cases e
    · exact h0 rfl
    · exact h1 rfl
  have hport (i : Fin c) (e : Fin 2) :
      port E.μ (put k t d) (some (k.succAbove i, e)) = port E.μ t (some (i, e)) := by
    simp [port, put]
  cases a with
  | line o v S =>
    cases v with
    | true => cases hp
    | false => simp only [mat, Atom.cut, mom_cut hw]
  | kinetic l o v S =>
    cases v with
    | true => cases hp
    | false => simp only [mat, Atom.cut, mom_cut hw]
  | gauge a =>
    cases a with
    | none => rfl
    | some p =>
      obtain ⟨i, hi⟩ := key p (of_decide_eq_false h0) (of_decide_eq_false h1)
      obtain ⟨j, e⟩ := p
      obtain rfl : j = _ := hi
      simp only [Atom.cut, rest_succAbove, Option.elim_some, mat, hport]
  | current l a =>
    cases a with
    | none => rfl
    | some p =>
      obtain ⟨i, hi⟩ := key p (of_decide_eq_false h0) (of_decide_eq_false h1)
      obtain ⟨j, e⟩ := p
      obtain rfl : j = _ := hi
      simp only [Atom.cut, rest_succAbove, Option.elim_some, mat, hport]
  | slash => cases hp
  | slashCt l => cases hp

theorem sum_gamma (z : ℂ) : ∑ a, Link.lowerC E.κ a • z • gamma a = z • slashC E.κ := by
  rw [slashC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_comm ..

/-- The first end of the photon `k`. -/
theorem mat_first {a : Atom (c + 1)} (h : a.isEnd k 0 = true) (b : Id) :
    ∑ i, Link.lowerC E.κ i • E.mat w (put k t (i, b)) a =
      E.mat (fun i => w (k.succAbove i)) t (a.cut k) := by
  have hport (i : Id) : port E.μ (put k t (i, b)) (some (k, 0)) = i := by simp [port, put]
  cases a with
  | gauge a =>
    obtain rfl := of_decide_eq_true h
    simp only [Atom.cut, rest_self, Option.elim_none, mat, hport]
    exact sum_gamma _
  | current l a =>
    obtain rfl := of_decide_eq_true h
    simp only [Atom.cut, rest_self, Option.elim_none, mat, hport]
    exact sum_gamma _
  | _ => cases h

/-- The second end of the photon `k`. -/
theorem mat_second {a : Atom (c + 1)} (h : a.isEnd k 1 = true) (b : Id) :
    ∑ i, Link.lowerC E.κ i • E.mat w (put k t (b, i)) a =
      E.mat (fun i => w (k.succAbove i)) t (a.cut k) := by
  have hport (i : Id) : port E.μ (put k t (b, i)) (some (k, 1)) = i := by simp [port, put]
  cases a with
  | gauge a =>
    obtain rfl := of_decide_eq_true h
    simp only [Atom.cut, rest_self, Option.elim_none, mat, hport]
    exact sum_gamma _
  | current l a =>
    obtain rfl := of_decide_eq_true h
    simp only [Atom.cut, rest_self, Option.elim_none, mat, hport]
    exact sum_gamma _
  | _ => cases h

/-- An atom without the first end does not depend on the first index. -/
theorem mat_free {a : Atom (c + 1)} (h : a.isEnd k 0 = false) (i j b : Id) :
    E.mat w (put k t (i, b)) a = E.mat w (put k t (j, b)) a := by
  have hport (p : Fin (c + 1) × Fin 2) (hp : some p ≠ some (k, 0)) :
      port E.μ (put k t (i, b)) (some p) = port E.μ (put k t (j, b)) (some p) := by
    obtain ⟨l, e⟩ := p
    rcases eq_or_ne l k with rfl | hl
    · fin_cases e
      · exact absurd rfl hp
      · simp [port, put]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hl
      simp [port, put]
  cases a with
  | gauge a =>
    cases a with
    | none => rfl
    | some p => simp only [mat, hport p (of_decide_eq_false h)]
  | current l a =>
    cases a with
    | none => rfl
    | some p => simp only [mat, hport p (of_decide_eq_false h)]
  | _ => rfl

theorem end_one {a : Atom c} {k : Fin c} (h : a.isEnd k 1 = true) : a.isEnd k 0 = false := by
  cases a with
  | gauge a =>
    obtain rfl := of_decide_eq_true h
    simp [Atom.isEnd]
  | current l a =>
    obtain rfl := of_decide_eq_true h
    simp [Atom.isEnd]
  | _ => rfl

/-- **The sum over the indices of the longitudinal photon** puts the contracted matrix at its two
ends. -/
theorem cut_word (hw : w k = E.κ) {L : List (Atom (c + 1))} (hL : whole L = true) :
    ∑ d : Duo, (Link.lowerC E.κ d.1 * Link.lowerC E.κ d.2) • E.prod w (put k t d) L =
      E.prod (fun i => w (k.succAbove i)) t (L.map (Atom.cut k)) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hL
  have hp := List.all_eq_true.mp h1
  obtain ⟨n0, n1⟩ := of_decide_eq_true h2 k
  let g₀ (a : Atom (c + 1)) : Mat := E.mat (fun i => w (k.succAbove i)) t (a.cut k)
  let mid (b : Id) (a : Atom (c + 1)) : Mat :=
    if a.isEnd k 0 then g₀ a else E.mat w (put k t (0, b)) a
  have s1 (b : Id) : ∑ i, Link.lowerC E.κ i • E.prod w (put k t (i, b)) L =
      (L.map (mid b)).prod := by
    refine sum_one _ (fun i a => E.mat w (put k t (i, b)) a) _ (Atom.isEnd k 0) L n0
      (fun a _ ha i => ?_) fun a _ ha => ?_
    · simp only [mid, ha, Bool.false_eq_true, ite_false]
      exact mat_free ha i 0 b
    · simp only [mid, ha, ite_true]
      exact mat_first ha b
  have s2 : ∑ b, Link.lowerC E.κ b • (L.map (mid b)).prod = (L.map g₀).prod := by
    refine sum_one _ mid _ (Atom.isEnd k 1) L n1 (fun a hm ha b => ?_) fun a _ ha => ?_
    · cases h0 : a.isEnd k 0 with
      | true => simp only [mid, h0, ite_true]
      | false =>
        simp only [mid, h0, Bool.false_eq_true, ite_false]
        exact mat_cut hw (hp a hm) h0 ha _
    · simp only [mid, end_one ha, Bool.false_eq_true, ite_false]
      exact mat_second ha 0
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (s2.trans ?_)
  · rw [← s1 b, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, mul_smul]
  · rw [prod, List.map_map]
    rfl

end Cut

/-! ### The integrand and the integral -/

section Slice
variable {m : ℕ} {s : Fin (m + 1) → Rows.Step (c + 1)} {Φ : ℝ → ℂ → ℂ} {e : ℝ}
  {p' p : Fin 4 → ℝ} {z : Pt}

/-- **The integrand with the longitudinal tensor on the photon `k`.** -/
theorem slashed_eq (hq : E.q = Ward.ext p' p) (hκ : E.κ = turn e z) (hm : E.X.m = E.P.m)
    (hD : ∀ y, E.X.D y = Φ 0 (dotC (turn E.X.d y) (turn E.X.d y)))
    (hL : whole (atoms ⟨m, c + 1, s⟩) = true) (k : Fin (c + 1)) (y : {j // j ≠ k} → Pt) :
    slashed ⟨m, c + 1, s⟩ E.P E.D Φ E.X.d e p' p E.μ k z y = Mixed.norm 1 •
      E.amp ⟨c, (atoms ⟨m, c + 1, s⟩).map (Atom.cut k)⟩ fun i => y (finSuccAboveEquiv k i) := by
  set w : Fin (c + 1) → Fin 4 → ℂ := fun j => turn (if j = k then e else E.X.d) (joinAt k z y j)
  have w1 : w k = E.κ := by simp [w, joinAt, hκ]
  have w2 (i : Fin c) : w (k.succAbove i) = turn E.X.d (y (finSuccAboveEquiv k i)) := by
    simp [w, joinAt, Fin.succAbove_ne, finSuccAboveEquiv_apply]
  have hf (t : Fin c → Duo) (d : Duo) : (∏ j, (Function.update (fun _ : Fin (c + 1) =>
      PhotonFun.scalar Φ) k slashPhoton j).tensor 0 (w j) (put k t d j).1 (put k t d j).2) =
        (Link.lowerC E.κ d.1 * Link.lowerC E.κ d.2) *
          ∏ i, ((Minkowski.metric (t i).1 (t i).2 : ℂ) * E.X.D (y (finSuccAboveEquiv k i))) := by
    rw [Fin.prod_univ_succAbove _ k]
    congr 1
    · simp [put, PhotonFun.tensor, slashPhoton, w1]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Function.update_of_ne (Fin.succAbove_ne k i), w2, hD]
      simp [put, PhotonFun.tensor, PhotonFun.scalar]
  have hw (t : Fin (c + 1) → Duo) := wordC_eq (E := E) ⟨m, c + 1, s⟩ hq hm w t
  change I ^ c • (Mixed.norm (c + 1) • ∑ t : Fin (c + 1) → Duo, (∏ j, (Function.update
    (fun _ : Fin (c + 1) => PhotonFun.scalar Φ) k slashPhoton j).tensor 0 (w j) (t j).1 (t j).2) •
      LineGraph.wordC ⟨m, c + 1, s⟩ E.P E.D 0 p' p w E.μ t) = Mixed.norm 1 • ∑ t : Fin c → Duo, _
  simp only [hw]
  rw [← (Fin.insertNthEquiv (fun _ => Duo) k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : (∑ d : Duo, (∏ j, (Function.update (fun _ : Fin (c + 1) =>
      PhotonFun.scalar Φ) k slashPhoton j).tensor 0 (w j) (put k t d j).1 (put k t d j).2) •
        E.prod w (put k t d) (atoms ⟨m, c + 1, s⟩)) =
      (∏ i, ((Minkowski.metric (t i).1 (t i).2 : ℂ) * E.X.D (y (finSuccAboveEquiv k i)))) •
        E.prod (fun i => turn E.X.d (y (finSuccAboveEquiv k i))) t
          ((atoms ⟨m, c + 1, s⟩).map (Atom.cut k)) := by
    simp only [hf, mul_comm (Link.lowerC E.κ _ * Link.lowerC E.κ _),
      mul_smul _ (Link.lowerC E.κ _ * _)]
    rw [← Finset.smul_sum, cut_word w1 hL]
    simp only [w2]
  refine (congrArg (fun A : Mat => I ^ c • Mixed.norm (c + 1) • A) h1).trans ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [light, norm_pow (c + 1)]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The integral over the other photons** is the integral of the word. -/
theorem sliced_eq (hq : E.q = Ward.ext p' p) (hκ : E.κ = turn e z) (hm : E.X.m = E.P.m)
    (hD : ∀ y, E.X.D y = Φ 0 (dotC (turn E.X.d y) (turn E.X.d y)))
    (hL : whole (atoms ⟨m, c + 1, s⟩) = true) (k : Fin (c + 1))
    (hf : E.Fine ⟨c, (atoms ⟨m, c + 1, s⟩).map (Atom.cut k)⟩) :
    MatIntegrable volume (slashed ⟨m, c + 1, s⟩ E.P E.D Φ E.X.d e p' p E.μ k z) ∧
      sliced ⟨m, c + 1, s⟩ E.P E.D Φ E.X.d e p' p E.μ k z = Mixed.norm 1 •
        E.val ⟨c, (atoms ⟨m, c + 1, s⟩).map (Atom.cut k)⟩ := by
  have h := matInt_equiv (finSuccAboveEquiv k)
    (E.amp ⟨c, (atoms ⟨m, c + 1, s⟩).map (Atom.cut k)⟩)
  have e1 := funext fun y => slashed_eq (E := E) (Φ := Φ) (z := z) hq hκ hm hD hL k y
  constructor
  · refine (congrArg (MatIntegrable volume) e1).mpr fun i j => ?_
    exact (h.1.mpr hf i j).const_mul _
  · refine (congrArg (matInt volume) e1).trans ((matInt_const_smul _ _).trans ?_)
    exact congrArg _ h.2

end Slice

/-- **The sum over the graphs of a list and their photons.** -/
theorem cutList_total {Φ : ℝ → ℂ → ℂ} {e : ℝ} {p' p : Fin 4 → ℝ} {z : Pt}
    (hq : E.q = Ward.ext p' p) (hκ : E.κ = turn e z) (hm : E.X.m = E.P.m)
    (hD : ∀ y, E.X.D y = Φ 0 (dotC (turn E.X.d y) (turn E.X.d y))) :
    ∀ B : List LineGraph, (∀ x ∈ B, whole (atoms x) = true) → (∀ d ∈ cutList B, E.Fine d) →
      (∀ x ∈ B, ∀ k, MatIntegrable volume (slashed x E.P E.D Φ E.X.d e p' p E.μ k z)) ∧
        (B.map fun x => ∑ k, sliced x E.P E.D Φ E.X.d e p' p E.μ k z).sum =
          Mixed.norm 1 • E.total (cutList B)
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, by simp [cutList, total]⟩
  | ⟨m, 0, s⟩ :: B, hw, hf => by
    obtain ⟨h1, h2⟩ := cutList_total hq hκ hm hD B (fun x hx => hw x (.tail _ hx)) hf
    refine ⟨fun x hx k => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact k.elim0
      · exact h1 x hx k
    · rw [List.map_cons, List.sum_cons, h2]
      exact (congrArg (· + _) (Fin.sum_univ_zero _)).trans (zero_add _)
  | ⟨m, c + 1, s⟩ :: B, hw, hf => by
    obtain ⟨h1, h2⟩ := cutList_total hq hκ hm hD B (fun x hx => hw x (.tail _ hx))
      fun d hd => hf d (List.mem_append_right _ hd)
    have key (k : Fin (c + 1)) := sliced_eq (Φ := Φ) (z := z) hq hκ hm hD (hw _ (.head _)) k
      (hf _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange k))))
    refine ⟨fun x hx k => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (key k).1
      · exact h1 x hx k
    · have e2 : (∑ k : Fin (c + 1), sliced ⟨m, c + 1, s⟩ E.P E.D Φ E.X.d e p' p E.μ k z) =
          Mixed.norm 1 • E.total (cuts ⟨c + 1, atoms ⟨m, c + 1, s⟩⟩) := by
        rw [cuts, total, List.map_map, ← Fin.sum_univ_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => (key k).2
      rw [List.map_cons, List.sum_cons, h2]
      refine (congrArg (· + _) e2).trans ?_
      rw [← smul_add, ← total_append]
      rfl

end Env

end QED.FourLoop.SetThree.Ward.Long

end
