/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ShiftLegs
public import QED.FourLoop.SetOneD.ValueEuclid
public import QED.FourLoop.SetOneD.RowsLimit

/-!
# The Euclidean integrand of a graph as the trace of a word

The integrand of a graph with a single closed loop, at Euclidean loop momenta, is a constant times
the regulated photons times the trace of a word (`turn_word`). That the word belongs to the graph
is a decidable condition (`Spells`).
-/

@[expose] public section
open QED.WickModel QED.ChainProof.SetALinkV
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.PowerCounting QED.PowerCounting.Frame QED.PowerCounting.Polarization
open QED.PowerCounting.Plane (point)
open QED.FourLoop.DressedLoop.PolarizationValue QED.FourLoop.Turn
open QED.FourLoop.QuenchedLoop.Rows
open Matrix QED.Dirac QED.GradedProof QED.GradedProof.RPi4

/-! ### Words of a layout -/

variable {n : ℕ} (b : Fin 4)

/-- The letter of a vertex. -/
def spell : Option (Port n) → Letter n
  | some (.inl _) => .leg
  | some (.inr (.inl i)) => .light i
  | some (.inr (.inr i)) => .light i
  | none => .mass

/-- The word `w` of a layout, whose external photon `1` is at the vertex number `p`, is the vertex
of the external photon `0` followed by the letters `l`, with the momenta of `lineAfter`. -/
structure Spells (B : Env n n 0 0) (w : Word n n) (p : ℕ) (l : List (Letter n)) : Prop where
  wire : ∀ j i, B.wire j i = if i = j then 1 else 0
  len : w.length = l.length + 1
  head : ∀ i : Fin w.length, i.val = 0 → (w.get i).port = some (.inl 0)
  port : ∀ (i : Fin w.length) (j : Fin l.length), i.val = j.val + 1 →
    spell (w.get i).port = l.get j
  offset : ∀ (i : Fin w.length) (j : Fin n),
    (w.get i).offset j = if (l.take i.val).count (.light j) = 1 then 1 else 0
  flow : ∀ i : Fin w.length, before p i = if Letter.leg ∈ l.take i.val then 0 else -1

/-! ### Products over the vertices -/

theorem prod_smul (m : ℕ) (a : Fin m → ℂ) (A : Fin m → Mat) :
    (List.ofFn fun j => a j • A j).prod = (∏ j, a j) • (List.ofFn A).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.prod_univ_succ,
      smul_mul_smul_comm]

theorem wordProductAt_eq (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l : List (Letter n)) (done : List (Letter n)) : wordProductAt b M x k q ν done l =
      (List.ofFn fun j : Fin l.length => letterMatrixAt b ν (l.get j) *
        euclidLine M (lineAfter x k q (done ++ l.take (j.val + 1)))).prod := by
  induction l generalizing done with
  | nil => simp [wordProductAt]
  | cons a l ih =>
    rw [wordProductAt, ih, List.ofFn_succ, List.prod_cons]
    simp [List.append_assoc]

/-- The scalar factor of a vertex and the line after it. -/
def charge (P : Params) (M : ℝ) : Letter n → ℂ
  | .leg => P.e
  | .light _ => P.e
  | .mass => (P.e : ℂ) ^ 2 * -(M : ℂ)

theorem charge_word (P : Params) (M : ℝ) {r : ℕ} {l : List (Letter n)} (h : l ∈ loopWords n r) :
    (∏ j : Fin l.length, charge P M (l.get j)) =
      (P.e : ℂ) ^ (2 * n + 1 + 2 * r) * (-(M : ℂ)) ^ r := by
  have hp : l.Perm (letters n r) := by
    simpa [loopWords, List.mem_permutations'] using h
  have h1 : (∏ j : Fin l.length, charge P M (l.get j)) = (l.map (charge P M)).prod := by
    rw [← List.prod_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map l (charge P M))
  have h2 : ∀ L : List (Fin n), ((L.flatMap fun i => [Letter.light i, Letter.light i]).map
      (charge P M)).prod = (P.e : ℂ) ^ (2 * L.length) := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.length_cons]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, charge]
      ring
  rw [h1, (hp.map (charge P M)).prod_eq, letters, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, h2, List.length_finRange, List.map_replicate, List.prod_replicate]
  simp only [charge]
  ring

/-! ### One vertex -/

/-- The polarization indices with equal indices at the two ends of every photon. -/
def fill (o : Fin 2 → Idx) (ν : Fin n → Idx) : Gauge n := Sum.elim o (Sum.elim ν ν)

theorem insertion_spell (P : Params) (f : Fields) (ν : Fin n → Idx) (v : CVec)
    (a : Option (Port n)) :
    insertion P unitMass f (fill ![b,b] ν) v a * prop P 0 f v =
      charge P ((flavors P).mass f) (spell a) •
        (letterMatrixAt b ν (spell a) * epC ((flavors P).mass f) 0 v) := by
  have hI : I * (1 / I) = 1 := by rw [mul_one_div, div_self I_ne_zero]
  have hg (c : Idx) : gaugeV P c * prop P 0 f v =
      (P.e : ℂ) • (gamma c * epC ((flavors P).mass f) 0 v) := by
    rw [gaugeV, prop, smul_mul_smul_comm]
    congr 1
    linear_combination (P.e : ℂ) * hI
  rcases a with _ | (i | i | i)
  · change kinetic P unitMass f v * prop P 0 f v = _
    rw [kinetic_unitMass, prop, smul_mul_smul_comm]
    simp only [spell, charge, letterMatrixAt]
    congr 1
    push_cast
    linear_combination (-(P.e : ℂ) ^ 2 * ((flavors P).mass f : ℂ)) * hI
  · change gaugeV P (![b,b] i) * prop P 0 f v = _
    rw [hg]
    fin_cases i <;> rfl
  · exact hg (ν i)
  · exact hg (ν i)

theorem point_shift {U : ℂ} {q r : Vec} (h : q 0 = 0) :
    point (turnPlane U) q r = point (turnPlane U) 0 (r + q) := by
  rw [turn_point, turn_point]
  congr 1
  · simp [h]
  · funext i
    simp [Fin.tail]

theorem slot_line {B : Env n n 0 0} {w : Word n n} {p : ℕ} {l : List (Letter n)}
    (h : Spells B w p l) {k : Vec} (hk : k 0 = 0) (x : Loops (n+1)) (i : Fin w.length) :
    point (turnPlane I) (slotShift (s := 0) (before p) (.inl i) • k)
        (Polarization.atSpin B w x (.inl i)) =
      point (turnPlane I) 0 (lineAfter (x 0) (-k) (Fin.tail x) (l.take i.val)) := by
  rw [point_shift (by simp [hk])]
  congr 1
  have h1 : Polarization.atSpin B w x (.inl i) = x 0 + atWire x (w.get i).offset := rfl
  have h2 : slotShift (s := 0) (before p) (.inl i) = (before p i : ℤ) := rfl
  have h3 : atWire x (w.get i).offset = ∑ j, (w.get i).offset j • x j.succ := rfl
  rw [h1, h2, h3, h.flow, lineAfter, add_right_comm]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.offset]
    split_ifs <;> simp [Fin.tail]

/-- **The trace of the loop.** -/
theorem loopTrace_word (P : Params) {B : Env n n 0 0} {w : Word n n} {p r : ℕ}
    {l : List (Letter n)} (h : Spells B w p l) (hl : l ∈ loopWords n r) {k : Vec} (hk : k 0 = 0)
    (x : Loops (n+1)) (f : Fields) (ν : Fin n → Idx) :
    loopTrace P unitMass B w (fun i => point (turnPlane I) (slotShift (before p) i • k)
        (Polarization.atSpin B w x i)) f (fill ![b,b] ν) =
      ((P.e : ℂ) ^ (2 * n + 2 + 2 * r) * (-((flavors P).mass f : ℂ)) ^ r) *
        (gamma b * euclidLine ((flavors P).mass f) (lineAfter (x 0) (-k) (Fin.tail x) []) *
          wordProductAt b ((flavors P).mass f) (x 0) (-k) (Fin.tail x) ν [] l).trace := by
  set M := (flavors P).mass f with hM
  have hp : ∀ i : Fin w.length, packetAt P unitMass 0 B w
      (fun i => point (turnPlane I) (slotShift (before p) i • k) (Polarization.atSpin B w x i))
        (fun _ => f) (fill ![b,b] ν) (.inl i) =
      charge P M (spell (w.get i).port) • (letterMatrixAt b ν (spell (w.get i).port) *
        euclidLine M (lineAfter (x 0) (-k) (Fin.tail x) (l.take i.val))) := by
    intro i
    rw [euclidLine, ← slot_line h hk]
    exact insertion_spell b P f ν _ (w.get i).port
  unfold loopTrace
  simp only [hp]
  rw [chain_eq, List.ofFn_congr h.len, List.ofFn_succ, List.prod_cons, wordProductAt_eq]
  have h0 : spell (w.get (Fin.cast h.len.symm 0)).port = Letter.leg := by
    rw [h.head _ (by simp)]; rfl
  have hs : ∀ j : Fin l.length, spell (w.get (Fin.cast h.len.symm j.succ)).port = l.get j :=
    fun j => h.port _ _ (by simp)
  simp only [h0, hs, Fin.val_cast, Fin.val_succ, Fin.val_zero, List.take_zero, List.nil_append]
  rw [prod_smul, charge_word P M hl, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  simp only [charge, letterMatrixAt]
  congr 1
  ring

/-! ### The photons -/

/-- The squared length of a Euclidean momentum. -/
def sq4 (v : Vec) : ℝ := ∑ j, v j ^ 2

theorem denC_euclid (M : ℝ) (v : Vec) :
    denC M 0 (point (turnPlane I) 0 v) = ((sq4 v + M ^ 2 : ℝ) : ℂ) := by
  rw [turn_point, denC_mk, sq4, Fin.sum_univ_succ]
  simp only [sq3, Fin.tail, Pi.zero_apply, add_zero, Pi.add_apply]
  push_cast
  rw [add_zero, mul_pow, I_sq]
  ring

/-- The scalar factor of a regulated photon. -/
def hardPhoton (P : Params) (c : ℝ) : ℝ := (c + P.mγ ^ 2)⁻¹ - (c + P.Λ ^ 2)⁻¹

theorem bridge_euclid (P : Params) (v : Vec) (a b : Idx) :
    bridge P 0 (point (turnPlane I) 0 v) a b =
      (1 / I) * (hardPhoton P (sq4 v) : ℂ) * (Minkowski.metric a b : ℂ) := by
  rw [bridge, phC, denC_euclid, denC_euclid, hardPhoton]
  push_cast
  ring

theorem wire_eq {B : Env n n 0 0} (h : ∀ j i, B.wire j i = if i = j then 1 else 0)
    (x : Loops (n+1)) (j : Fin n) : atWire x (B.wire j) = x j.succ := by
  change ∑ i, B.wire j i • x i.succ = _
  simp [h]

/-- The metric makes the two indices of every photon equal. -/
theorem pinned_sum (o : Fin 2 → Idx) (H : Gauge n → ℂ) :
    (∑ y : PinnedAt n o, (∏ j, (Minkowski.metric (y.1 (send j)) (y.1 (take j)) : ℂ)) * H y.1) =
      ∑ ν : Fin n → Idx, (∏ j, (Minkowski.metric (ν j) (ν j) : ℂ)) * H (fill o ν) := by
  symm
  refine Finset.sum_of_injOn (fun ν => (⟨fill o ν, fun _ => rfl⟩ : PinnedAt n o)) ?_ (by simp) ?_
    (fun _ _ => rfl)
  · intro a _ b _ hab
    funext j
    exact congrArg (fun y : PinnedAt n o => y.1 (send j)) hab
  · intro y _ hy
    have : ∃ j, y.1 (send j) ≠ y.1 (take j) := by
      by_contra hc
      push Not at hc
      refine hy ⟨fun j => y.1 (send j), by simp, Subtype.ext (funext fun a => ?_)⟩
      rcases a with i | j | j
      · exact (y.2 i).symm
      · rfl
      · exact hc j
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Minkowski.metric, hj]), zero_mul]

/-- The sum over the flavours of the traces of a word, in the units of `P`. -/
def flavourTrace (P : Params) (r : ℕ) (k x : Vec) (q : Fin n → Vec) (l : List (Letter n)) : ℂ :=
  ∑ f, ((flavors P).coeff f : ℂ) * (-((flavors P).mass f : ℂ)) ^ r *
    wordTraceAt b ((flavors P).mass f) x k q l

/-- **The Euclidean integrand of a graph as the trace of a word.** -/
theorem turn_word (P : Params) {B : Env n n 0 0} {w : Word n n} {p r : ℕ}
    {l : List (Letter n)} (h : Spells B w p l) (hl : l ∈ loopWords n r) {k : Vec} (hk : k 0 = 0)
    (x : Loops (n+1)) :
    onTurn I P unitMass B w (before p) k ![b,b] x =
      ((P.e : ℂ) ^ (2 * n + 2 + 2 * r) * (1 / I) ^ n) *
        (((∏ j : Fin n, hardPhoton P (sq4 (x j.succ)) : ℝ) : ℂ) *
          flavourTrace b P r (-k) (x 0) (Fin.tail x) l) := by
  have hw : 0 < w.length := by rw [h.len]; omega
  rw [onTurn, integrand_gather _ _ _ _ hw, Rows.gather, flavourTrace, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hq (y : Gauge n) :
      photonLines P unitMass 0 B (fun s => point (turnPlane I) 0 (atWire x s)) y =
        ((1 / I) ^ n * ((∏ j : Fin n, hardPhoton P (sq4 (x j.succ)) : ℝ) : ℂ)) *
          ∏ j, (Minkowski.metric (y (send j)) (y (take j)) : ℂ) := by
    rw [photonLines]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, wire_eq h.wire, bridge_euclid]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ofReal_prod]
  simp only [hq, mul_assoc]
  simp only [← Finset.mul_sum]
  rw [pinned_sum ![b,b] fun y => loopTrace P unitMass B w (fun i => point (turnPlane I)
    (slotShift (before p) i • k) (Polarization.atSpin B w x i)) f y]
  simp only [loopTrace_word b P h hl hk, wordTraceAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

end
end QED.FourLoop.QuenchedLoop.Euclid
end
