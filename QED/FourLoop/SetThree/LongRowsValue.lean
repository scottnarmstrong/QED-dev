/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.LongRowsWord

/-!
# The values of the words

`Env` contains the parameters, the function of the other photons, the momenta and the index of the
external photon. `Env.mat` is the matrix of an atom, with all factors `i`, `1 / i` and `e` of the
rules of the table, and `Env.prod` is the product over a word.

A word without a longitudinal photon is, up to its scalar factors `Env.scale`, a word of factors of
`WardLine`. The lists of the words with one or both ends of the longitudinal photon at all places
have the sums `enterF`, `leaveF` and `pairF` of `WardGraphs`, with one factor `e` for each end
(`enterLeg_sum`, `leaveLeg_sum`, `bothLeg_sum`).
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward.Long

/-- The data of the integrals: `q` contains the external momenta by the side of the external photon,
`κ` is the momentum of the longitudinal photon, and `μ` is the index of the external photon. -/
structure Env where
  P : Params
  D : Ct
  X : Field
  q : Bool → Fin 4 → ℂ
  κ : Fin 4 → ℂ
  μ : Id

variable {c : ℕ}

/-- The Lorentz index of a photon end. -/
def port (μ : Id) (t : Fin c → Duo) : Option (Fin c × Fin 2) → Id
  | none => μ
  | some (k, e) => if e = 0 then (t k).1 else (t k).2

namespace Env
variable (E : Env)

/-- The momentum of a line, for the momenta `w` of the other photons. -/
def mom (w : Fin c → Fin 4 → ℂ) (o v : Bool) (S : Fin c → Bool) : Fin 4 → ℂ :=
  E.q o + (if v then E.κ else 0) + ∑ j, if S j then w j else 0

/-- The coefficient of the counterterm vertex of level `l`. -/
noncomputable def ct₁ (l : ℕ) : ℂ := ((E.P.e ^ (2 * (l + 1)) * E.D.d₁ electron l : ℝ) : ℂ)

/-- The kinetic coefficient of the counterterm of level `l`. -/
noncomputable def ct₂ (l : ℕ) : ℂ := ((E.P.e ^ (2 * (l + 1)) * E.D.d₂ electron l : ℝ) : ℂ)

/-- The mass coefficient of the counterterm of level `l`. -/
noncomputable def ctm (l : ℕ) : ℂ := ((E.P.e ^ (2 * (l + 1)) * E.D.dm electron l : ℝ) : ℂ)

/-- The matrix of an atom, for the momenta `w` and the Lorentz indices `t` of the other photons. -/
noncomputable def mat (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) : Atom c → Mat
  | .line o v S => (1 / I) • epC E.X.m 0 (E.mom w o v S)
  | .gauge a => (I * E.P.e) • gamma (port E.μ t a)
  | .current l a => (I * (E.ct₁ l * E.P.e)) • gamma (port E.μ t a)
  | .kinetic l o v S => I • stepValue E.X.m (E.ct₂ l) (E.ctm l) (E.mom w o v S)
  | .slash => (I * E.P.e) • slashC E.κ
  | .slashCt l => (I * (E.ct₁ l * E.P.e)) • slashC E.κ

/-- The product of the matrices of a word. -/
noncomputable def prod (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) (L : List (Atom c)) : Mat :=
  (L.map (E.mat w t)).prod

/-- The sum of the products over a list of words. -/
noncomputable def sum (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) (Q : List (List (Atom c))) : Mat :=
  (Q.map (E.prod w t)).sum

/-- The factor of the electron line of an atom without the longitudinal photon. -/
noncomputable def factor (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) : Atom c → Factor
  | .line o _ S => .line (E.q o + ∑ j, if S j then w j else 0)
  | .gauge a => .vertex ((I * E.P.e) • gamma (port E.μ t a))
  | .current l a => .vertex ((I * (E.ct₁ l * E.P.e)) • gamma (port E.μ t a))
  | .kinetic l o _ S => .step (E.ct₂ l) (E.ctm l) (E.q o + ∑ j, if S j then w j else 0)
  | _ => .vertex 0

/-- The scalar factor beside `factor`. -/
noncomputable def weight : Atom c → ℂ
  | .line _ _ _ => 1 / I
  | .kinetic _ _ _ _ => I
  | _ => 1

/-- The product of the scalar factors of a word. -/
noncomputable def scale (L : List (Atom c)) : ℂ := (L.map weight).prod

/-- The word of factors. -/
noncomputable def factors (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) (L : List (Atom c)) :
    List Factor := L.map (E.factor w t)

variable {E} {w : Fin c → Fin 4 → ℂ} {t : Fin c → Duo}

theorem prod_nil : E.prod w t [] = 1 := rfl

theorem prod_cons (a : Atom c) (L : List (Atom c)) :
    E.prod w t (a :: L) = E.mat w t a * E.prod w t L := by simp [prod]

theorem prod_append (L M : List (Atom c)) :
    E.prod w t (L ++ M) = E.prod w t L * E.prod w t M := by simp [prod]

theorem sum_nil : E.sum w t [] = 0 := rfl

theorem sum_cons (L : List (Atom c)) (Q : List (List (Atom c))) :
    E.sum w t (L :: Q) = E.prod w t L + E.sum w t Q := by simp [sum]

theorem sum_append (Q R : List (List (Atom c))) :
    E.sum w t (Q ++ R) = E.sum w t Q + E.sum w t R := by simp [sum]

/-- A common word on the right. -/
theorem sum_right (Q : List (List (Atom c))) (M : List (Atom c)) :
    E.sum w t (Q.map (· ++ M)) = E.sum w t Q * E.prod w t M := by
  induction Q with
  | nil => simp [sum]
  | cons L Q ih => rw [List.map_cons, sum_cons, sum_cons, ih, prod_append, add_mul]

/-- A common word on the left. -/
theorem sum_left (L : List (Atom c)) (Q : List (List (Atom c))) :
    E.sum w t (Q.map (L ++ ·)) = E.prod w t L * E.sum w t Q := by
  induction Q with
  | nil => simp [sum]
  | cons M Q ih => rw [List.map_cons, sum_cons, sum_cons, ih, prod_append, mul_add]

theorem sum_first (a : Atom c) (Q : List (List (Atom c))) :
    E.sum w t (Q.map (a :: ·)) = E.mat w t a * E.sum w t Q := by
  have := sum_left (E := E) (w := w) (t := t) [a] Q
  rwa [prod_cons, prod_nil, mul_one] at this

/-- All products of two lists of words. -/
theorem sum_flatMap (Q R : List (List (Atom c))) :
    E.sum w t (Q.flatMap fun s => R.map (s ++ ·)) = E.sum w t Q * E.sum w t R := by
  induction Q with
  | nil => simp [sum]
  | cons L Q ih => rw [List.flatMap_cons, sum_append, ih, sum_left, sum_cons, add_mul]

theorem scale_cons (a : Atom c) (L : List (Atom c)) : scale (a :: L) = weight a * scale L := by
  simp [scale]

/-! ### The atoms -/

/-- The conditions of the Ward identity: the levels of the counterterms, the equality of the vertex
and the kinetic counterterm at these levels, and the denominators of the lines. -/
structure Ready (E : Env) (w : Fin c → Fin 4 → ℂ) (t : Fin c → Duo) (a : Atom c) : Prop where
  plain : a.plain = true
  equal : ∀ l ≤ 1, E.D.d₁ electron l = E.D.d₂ electron l
  regular : (E.factor w t a).Regular E.X.m E.κ

variable {a : Atom c}

theorem mat_value (h : Ready E w t a) :
    E.mat w t a = weight a • ((E.factor w t a).letter E.X.m E.κ).value := by
  have hp := h.plain
  cases a with
  | line o v S =>
    cases v with
    | true => cases hp
    | false => simp [mat, mom, weight, factor, Factor.letter, Letter.line]
  | gauge a => simp [mat, weight, factor, Factor.letter, Letter.vertex]
  | current l a => simp [mat, weight, factor, Factor.letter, Letter.vertex]
  | kinetic l o v S =>
    cases v with
    | true => cases hp
    | false => simp [mat, mom, weight, factor, Factor.letter, Letter.step]
  | slash => cases hp
  | slashCt l => cases hp

theorem mat_moved (h : Ready E w t a) :
    E.mat w t a.move = weight a • ((E.factor w t a).letter E.X.m E.κ).moved := by
  have hp := h.plain
  cases a with
  | line o v S =>
    simp [mat, mom, weight, factor, Factor.letter, Letter.line, Atom.move, add_right_comm]
  | gauge a => simp [mat, weight, factor, Factor.letter, Letter.vertex, Atom.move]
  | current l a => simp [mat, weight, factor, Factor.letter, Letter.vertex, Atom.move]
  | kinetic l o v S =>
    simp [mat, mom, weight, factor, Factor.letter, Letter.step, Atom.move, add_right_comm]
  | slash => cases hp
  | slashCt l => cases hp

theorem ct_eq (h : Ready E w t a) {l : ℕ} (hl : l ≤ 1) : E.ct₁ l = E.ct₂ l := by
  rw [ct₁, ct₂, h.equal l hl]

/-- The scalars of a line with one end of the longitudinal photon. -/
theorem line_scalar (e : ℂ) (A B K : Mat) :
    ((1 / I) • A) * (((I * e) • K) * ((1 / I) • B)) = (1 / I * e) • (A * K * B) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  field_simp

theorem sum_leave (h : Ready E w t a) : E.sum w t a.leave =
    (weight a * E.P.e) • ((E.factor w t a).letter E.X.m E.κ).single := by
  have hp := h.plain
  cases a with
  | line o v S =>
    cases v with
    | true => cases hp
    | false =>
      simp only [Atom.leave, sum_cons, sum_nil, add_zero, prod_cons, prod_nil, mul_one, mat, weight,
        factor, Factor.letter, Letter.line, mom, Bool.false_eq_true, ite_false, ite_true]
      rw [line_scalar, add_right_comm]
  | gauge a => simp [Atom.leave, sum_nil, factor, Factor.letter, Letter.vertex]
  | current l a => simp [Atom.leave, sum_nil, factor, Factor.letter, Letter.vertex]
  | kinetic l o v S =>
    have hl : l ≤ 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
    simp only [Atom.leave, sum_cons, sum_nil, add_zero, prod_cons, prod_nil, mul_one, mat, weight,
      factor, Factor.letter, Letter.step, smul_smul, ct_eq h hl]
    congr 1
    ring
  | slash => cases hp
  | slashCt l => cases hp

theorem sum_enter (h : Ready E w t a) : E.sum w t a.enter =
    (weight a * E.P.e) • ((E.factor w t a).letter E.X.m E.κ).single := by
  have hp := h.plain
  cases a with
  | line o v S =>
    cases v with
    | true => cases hp
    | false =>
      have hr := h.regular
      simp only [Atom.enter, sum_cons, sum_nil, add_zero, prod_cons, prod_nil, mul_one, mat, weight,
        factor, Factor.letter, Letter.line, mom, Bool.false_eq_true, ite_false, ite_true]
      rw [line_scalar, add_right_comm]
      exact congrArg _ (Letter.line_comm (inverse_epC hr.1) (inverse_epC hr.2) (slashC_eq ..))
  | gauge a => simp [Atom.enter, sum_nil, factor, Factor.letter, Letter.vertex]
  | current l a => simp [Atom.enter, sum_nil, factor, Factor.letter, Letter.vertex]
  | kinetic l o v S => exact sum_leave h
  | slash => cases hp
  | slashCt l => cases hp

theorem sum_both (h : Ready E w t a) : E.sum w t a.both =
    (weight a * E.P.e ^ 2) • ((E.factor w t a).letter E.X.m E.κ).double := by
  have hp := h.plain
  cases a with
  | line o v S =>
    cases v with
    | true => cases hp
    | false =>
      simp only [Atom.both, sum_cons, sum_nil, add_zero, prod_cons, prod_nil, mul_one, mat, weight,
        factor, Factor.letter, Letter.line, mom, Bool.false_eq_true, ite_false, ite_true]
      rw [add_right_comm (E.q o)]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      field_simp
  | gauge a => simp [Atom.both, sum_nil, factor, Factor.letter, Letter.vertex]
  | current l a => simp [Atom.both, sum_nil, factor, Factor.letter, Letter.vertex]
  | kinetic l o v S => simp [Atom.both, sum_nil, factor, Factor.letter, Letter.step]
  | slash => cases hp
  | slashCt l => cases hp

/-! ### The words -/

variable {L : List (Atom c)}

theorem word_cons (a : Atom c) (L : List (Atom c)) : word E.X.m E.κ (E.factors w t (a :: L)) =
    (E.factor w t a).letter E.X.m E.κ :: word E.X.m E.κ (E.factors w t L) := rfl

theorem prod_value (h : ∀ a ∈ L, Ready E w t a) :
    E.prod w t L = scale L • value (word E.X.m E.κ (E.factors w t L)) := by
  induction L with
  | nil => simp [prod, scale, factors, word]
  | cons a L ih =>
    rw [prod_cons, mat_value (h a (.head _)), ih fun b hb => h b (.tail _ hb), word_cons,
      value_cons, scale_cons, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem prod_moved (h : ∀ a ∈ L, Ready E w t a) : E.prod w t (L.map Atom.move) =
    scale L • moved (word E.X.m E.κ (E.factors w t L)) := by
  induction L with
  | nil => simp [prod, scale, factors, word]
  | cons a L ih =>
    rw [List.map_cons, prod_cons, mat_moved (h a (.head _)), ih fun b hb => h b (.tail _ hb),
      word_cons, moved_cons, scale_cons, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem enterAll_sum (h : ∀ a ∈ L, Ready E w t a) : E.sum w t (enterAll L) =
    (scale L * E.P.e) • enterSum (word E.X.m E.κ (E.factors w t L)) := by
  induction L with
  | nil => simp [enterAll, sum, factors, word, enterSum]
  | cons a L ih =>
    have ha := h a (.head _)
    have hL : ∀ b ∈ L, Ready E w t b := fun b hb => h b (.tail _ hb)
    rw [enterAll, sum_append, sum_right, sum_first, sum_enter ha, mat_moved ha, ih hL,
      prod_value hL, word_cons, enterSum_cons, scale_cons]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    congr 2 <;> ring

theorem leaveAll_sum (h : ∀ a ∈ L, Ready E w t a) : E.sum w t (leaveAll L) =
    (scale L * E.P.e) • leaveSum (word E.X.m E.κ (E.factors w t L)) := by
  induction L with
  | nil => simp [leaveAll, sum, factors, word, leaveSum]
  | cons a L ih =>
    have ha := h a (.head _)
    have hL : ∀ b ∈ L, Ready E w t b := fun b hb => h b (.tail _ hb)
    rw [leaveAll, sum_append, sum_right, sum_first, sum_leave ha, mat_value ha, ih hL,
      prod_moved hL, word_cons, leaveSum_cons, scale_cons]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    congr 2 <;> ring

theorem bothAll_sum (h : ∀ a ∈ L, Ready E w t a) : E.sum w t (bothAll L) =
    (scale L * E.P.e ^ 2) • pairSum (word E.X.m E.κ (E.factors w t L)) := by
  induction L with
  | nil => simp [bothAll, sum, factors, word, pairSum]
  | cons a L ih =>
    have ha := h a (.head _)
    have hL : ∀ b ∈ L, Ready E w t b := fun b hb => h b (.tail _ hb)
    rw [bothAll, sum_append, sum_append, sum_flatMap, sum_right, sum_first, sum_leave ha,
      sum_both ha, mat_value ha, ih hL, enterAll_sum hL, prod_value hL, word_cons, pairSum_cons,
      scale_cons]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    congr 1
    · congr 1 <;> (congr 1; ring)
    · congr 1; ring

/-! ### The external lines -/

theorem enterSum_last (L : List (Letter Mat)) (r : Letter Mat) :
    enterSum (L ++ [r]) = enterSum L * r.value + moved L * r.single := by
  induction L with
  | nil => simp [enterSum, placeSum_cons]
  | cons l L ih =>
    rw [List.cons_append, enterSum_cons, enterSum_cons, ih, value_append, value_cons, value_nil,
      moved_cons]
    noncomm_ring

theorem pairSum_last (L : List (Letter Mat)) {r : Letter Mat} (hr : r.double = 0) :
    pairSum (L ++ [r]) = pairSum L * r.value + leaveSum L * r.single := by
  induction L with
  | nil => simp [pairSum, leaveSum, enterSum, placeSum_cons, hr]
  | cons l L ih =>
    rw [List.cons_append, pairSum_cons, pairSum_cons, leaveSum_cons, ih, enterSum_last,
      value_append, value_cons, value_nil]
    noncomm_ring

theorem prod_head (o : Bool) : E.prod w t (headEnd o) =
    (E.P.e : ℂ) • (slashC E.κ * epC E.X.m 0 (E.q o + E.κ)) := by
  simp only [headEnd, prod_cons, prod_nil, mul_one, mat, mom, bare, ite_true, Bool.false_eq_true,
    ite_false, Finset.sum_const_zero, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  field_simp

theorem prod_tail (o : Bool) : E.prod w t (tailEnd o) =
    (E.P.e : ℂ) • (epC E.X.m 0 (E.q o + E.κ) * slashC E.κ) := by
  simp only [tailEnd, prod_cons, prod_nil, mul_one, mat, mom, bare, ite_true, Bool.false_eq_true,
    ite_false, Finset.sum_const_zero, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  field_simp

/-- **The outgoing end** on a word or on the external line on its left. -/
theorem leaveLeg_sum (h : ∀ a ∈ L, Ready E w t a) (o : Bool) : E.sum w t (leaveLeg o L) =
    (scale L * E.P.e) • leaveF E.X E.κ (E.q o) (E.factors w t L) := by
  rw [leaveLeg, sum_cons, prod_append, prod_head, prod_moved h, leaveAll_sum h, leaveF, outer,
    leaveSum_cons]
  simp only [Letter.left, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]

/-- **The incoming end** on a word or on the external line on its right. -/
theorem enterLeg_sum (h : ∀ a ∈ L, Ready E w t a) (o : Bool) : E.sum w t (enterLeg o L) =
    (scale L * E.P.e) • enterF E.X E.κ (E.q o) (E.factors w t L) := by
  rw [enterLeg, sum_cons, prod_append, prod_tail, prod_moved h, enterAll_sum h, enterF, inner,
    enterSum_last]
  simp only [Letter.right, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  module

/-- **Both ends** on a word or on the external lines. -/
theorem bothLeg_sum (h : ∀ a ∈ L, Ready E w t a) : E.sum w t (bothLeg L) =
    (scale L * E.P.e ^ 2) • pairF E.X E.κ (E.q true) (E.q false) (E.factors w t L) := by
  rw [bothLeg, sum_append, sum_append, sum_left, sum_right, prod_head, prod_tail,
    enterLeg_sum h, bothAll_sum h, leaveAll_sum h, pairF, outer, inner, pairSum_cons,
    pairSum_last _ rfl, enterF, inner]
  simp only [Letter.right, Letter.left, one_mul, mul_one, zero_mul, add_zero, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_add, add_assoc,
    mul_assoc]
  module

end Env

end QED.FourLoop.SetThree.Ward.Long

end
