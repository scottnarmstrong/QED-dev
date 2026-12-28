/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJointCore
public import QED.FourLoop.Passage.RowLegFar
public import QED.FourLoop.Passage.RowEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joints of two legs at regular points

If the test `jointTest` is true, then the rows of the two legs at the point `X / Y` differ at most
by the stored bounds (`jointTest_sound`). This gives the condition `RowData.JointOk`:

* `jointOk_fin`: a joint of two legs at finite `x`;
* `jointOk_far`: the joint with the last leg.

The error `δ` of the joint has to be at least the sum of the bounds times the bounds of the solution
at the point; `sum_le_jointErr` gives this sum from integers.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-! ### Values at `1` and `-1` from remainders -/

section Values

variable {w v M S low q K : ℕ} {z : ℤ}

theorem abs_eval_dpol_le (hz : |z| = 1) (h : Fits w v M S) :
    |(dpol w M S).eval z| ≤ M * 2 ^ v := by
  rw [dpol, eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ v) fun k _ => ?_).trans
    (by simp))
  rw [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow, hz, one_pow, mul_one, Nat.abs_cast]
  exact_mod_cast (h.lt k).le

/-- The remainder is the value at `z`, plus `K`. -/
theorem mod_eq_eval (hz : |z| = 1) (hq : (q : ℤ) = 2 ^ w - z) (hK : K = M * 2 ^ v)
    (hKq : 2 * K < q) (h : Fits w v M S) :
    (((S + K) % q : ℕ) : ℤ) = K + (dpol w M S).eval z := by
  have h1 : (q : ℤ) ∣ (S + K : ℕ) - (K + (dpol w M S).eval z) := by
    have h2 := sub_dvd_eval_sub ((2 : ℤ) ^ w) z (dpol w M S)
    rw [eval_dpol h, ← hq] at h2
    refine h2.trans (dvd_of_eq ?_)
    push_cast; ring
  have h3 := abs_le.1 (abs_eval_dpol_le hz h)
  have h4 : (K : ℤ) = M * 2 ^ v := by exact_mod_cast hK
  have h5 : (2 * K : ℤ) < q := by exact_mod_cast hKq
  rw [← h4] at h3
  rw [Int.natCast_mod, (Int.modEq_iff_dvd.2 h1).symm.eq]
  exact Int.emod_eq_of_lt (by linarith) (by linarith)

theorem mod_sub_mod (hz : |z| = 1) (hq : (q : ℤ) = 2 ^ w - z) (hK : K = M * 2 ^ v)
    (hKq : 2 * K < q) (hl : Fits w v M low) (h : Fits w v M S) :
    (((S + K) % q : ℕ) : ℤ) - ((low + K) % q : ℕ) = (upol w M low S).eval z := by
  rw [mod_eq_eval hz hq hK hKq h, mod_eq_eval hz hq hK hKq hl, upol, eval_sub]
  ring

end Values

/-! ### Reading -/

theorem withRed_sound {lim K q : ℕ} : ∀ {us : List ℕ} {c : List ℕ → Bool},
    withRed lim K q us c = true → (∀ x ∈ us, Lim lim x) ∧ c (us.map fun u => (u + K) % q) = true
  | [], _, h => ⟨by simp, h⟩
  | u :: us, c, h => by
    replace h : and (Nat.beq (Nat.land u lim) u) (bindN ((u + K) % q) fun x =>
      withRed lim K q us fun l => c (x :: l)) = true := h
    rw [Bool.and_eq_true, bindN_eq] at h
    obtain ⟨h1, h2⟩ := withRed_sound h.2
    exact ⟨List.forall_mem_cons.2 ⟨h.1, h1⟩, h2⟩

theorem withReds_sound {lim K q : ℕ} : ∀ {W : ITree (Fn (List (List ℕ)))}
    {c : ITree (Fn (List ℕ)) → Bool}, withReds lim K q W c = true →
      (∀ i, ∀ x ∈ (W.get i).u.getD 0 [], Lim lim x) ∧
        c (W.map (Fn.map fun u => (u.getD 0 []).map fun x => (x + K) % q)) = true
  | .leaf r, c, h => by
    obtain ⟨h1, h2⟩ := withRed_sound (us := at' [] r.u 0) h
    rw [at'_eq] at h1 h2
    exact ⟨fun _ => h1, h2⟩
  | .node m l r, c, h => by
    replace h : withReds lim K q l (fun a => withReds lim K q r fun b => c (.node m a b)) =
      true := h
    obtain ⟨h1, h2⟩ := withReds_sound h
    obtain ⟨h3, h4⟩ := withReds_sound h2
    refine ⟨fun i => ?_, h4⟩
    have h5 : (ITree.node m l r).get i = Bool.rec (r.get i) (l.get i) (Nat.blt i m) := rfl
    rw [h5]
    cases Nat.blt i m
    exacts [h3 i, h1 i]

/-- The polynomials without logarithms are the first ones. -/
theorem withLogs_getD_zero (ps : List Piece) (o x : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    (withLogs ps o T x id).getD 0 [] = (withPolys ps o x Prod.mk).1 := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have h : withLogs ps o (T + 1) x id = _ :=
    (withPolys_eq ps o x fun u x => withLogs ps o T x fun l => id (u :: l)).trans
      (withLogs_eq _ _ _ _ _)
  rw [h]
  rfl

/-! ### The values of a block -/

theorem Side.abs_z (s : Side) : |s.z| = 1 := by cases s <;> rfl

/-- What the program computes for a block. -/
structure EndVal.Ok (P X Y : ℕ) (e : Side × Block) (g : EndVal) : Prop where
  log : 1 ≤ e.2.L.es.length
  R_pos : 0 < e.2.L.R
  Q_pos : 0 < e.2.L.Q
  P_le : e.2.P ≤ P
  point : e.1.point e.2.L X Y = true
  pos : g.pos = e.1.pos e.2.a
  far : g.far = e.1.isFar
  f : g.f = 2 ^ (P - e.2.P)
  q : ∀ i, (g.V.get i).q = (e.2.L.U.get i).q
  val : ∀ i n, (((g.V.get i).u.getD n g.low : ℕ) : ℤ) - g.low = (e.2.L.u i 0 n).eval e.1.z

theorem withEnd_sound {P X Y : ℕ} {s : Side} {B : Block} {c : EndVal → Bool}
    (h : withEnd P X Y s B c = true) : ∃ g, EndVal.Ok P X Y (s, B) g ∧ c g = true := by
  unfold withEnd at h
  rw [Bool.and_eq_true, withPieces_eq] at h
  simp only [bindN_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, withWide_eq] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := h
  simp only [endCond, Bool.and_eq_true] at h0
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := h0
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  obtain ⟨h4, h5⟩ := withReds_sound h3
  refine ⟨_, ⟨a2, Nat.blt_eq.mp a3, Nat.blt_eq.mp a4, Nat.le_of_ble_eq_true a5, a6, rfl, rfl, rfl,
    fun i => ?_, fun i n => ?_⟩, h5⟩
  · dsimp only
    rw [ITree.get_map, ITree.get_map]; rfl
  · dsimp only
    have hl : Fits B.L.w B.L.v B.L.M B.L.pieces.2 := fits_of_land a1 h1
    have hu : ((B.L.U.map fun r : Fn ℕ => r.map fun x =>
        withLogs B.L.pieces.1 r.o 1 x id).get i).u.getD
        0 [] = (B.L.wide.get i).u.getD 0 [] := by
      rw [wide_get, ITree.get_map]
      exact (withLogs_getD_zero _ _ _ le_rfl).trans (withLogs_getD_zero _ _ _ a2).symm
    have hf : Fits B.L.w B.L.v B.L.M (num B.L.pieces.2 (B.L.wide.get i).u 0 n) := by
      have h6 := h4 i
      change ∀ x ∈ ((B.L.U.map fun r : Fn ℕ => r.map fun x =>
        withLogs B.L.pieces.1 r.o 1 x id).get i).u.getD 0 [], _ at h6
      rw [hu] at h6
      rw [num, List.getD_eq_getElem?_getD]
      rcases h7 : ((B.L.wide.get i).u.getD 0 [])[n]? with _ | x
      · exact hl
      · exact fits_of_land a1 (h6 x (List.mem_of_getElem? h7))
    have hq : ((s.modulus B.L.w : ℕ) : ℤ) = 2 ^ B.L.w - s.z := by
      have : 1 ≤ 2 ^ B.L.w := Nat.one_le_two_pow
      cases s <;> simp only [Side.modulus, Side.z, Nat.pred_eq_sub_one, Nat.pow_eq,
        Nat.succ_eq_add_one] <;> push_cast [this] <;> ring
    refine Eq.trans ?_ (mod_sub_mod (s.abs_z) hq rfl (Nat.blt_eq.mp h2) hl hf)
    congr 2
    rw [ITree.get_map]
    change ((((B.L.U.map fun r : Fn ℕ => r.map fun x =>
      withLogs B.L.pieces.1 r.o 1 x id).get i).u.getD 0 []).map _).getD n _ = _
    rw [hu, num]
    generalize (B.L.wide.get i).u.getD 0 [] = l
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[n]? <;> rfl

theorem withEnds_sound {P X Y : ℕ} : ∀ {es : List (Side × Block)} {c : List EndVal → Bool},
    withEnds P X Y es c = true → ∃ gs, List.Forall₂ (EndVal.Ok P X Y) es gs ∧ c gs = true
  | [], _, h => ⟨[], .nil, h⟩
  | e :: es, c, h => by
    obtain ⟨g, h1, h2⟩ := withEnd_sound (c := fun g => withEnds P X Y es fun l => c (g :: l)) h
    obtain ⟨gs, h3, h4⟩ := withEnds_sound h2
    exact ⟨g :: gs, .cons h1 h3, h4⟩

/-! ### The sums -/

/-- The contribution of a block to the difference of the rows. -/
def EndVal.term (X Y m b : ℕ) (Es : List ℤ) (j : ℕ) (g : EndVal) : ℤ :=
  (if g.pos then 1 else -1) * (g.factor X Y m (g.V.get j).q *
    ∑ c ∈ range Es.length, ((((g.V.get j).u.getD (b + c) g.low : ℕ) : ℤ) - g.low) * Es.getD c 0)

theorem jointSum_sound {X Y m b : ℕ} {Es : List ℤ} {j : ℕ} : ∀ {gs : List EndVal} {p n : ℕ}
    {c : ℕ → ℕ → Bool}, jointSum X Y m b Es j gs p n c = true →
      (∀ g ∈ gs, g.far = true → (g.V.get j).q ≤ m) ∧ ∃ p' n' : ℕ, c p' n' = true ∧
        (p' : ℤ) - n' = p - n + (gs.map (EndVal.term X Y m b Es j)).sum
  | [], p, n, _, h => ⟨by simp, p, n, h, by simp⟩
  | g :: gs, p, n, c, h => by
    replace h : and (Bool.rec true (Nat.ble (g.V.get j).q m) g.far)
      (conv (dropL b (g.V.get j).u) Es 0 0 0 0 fun p' n' s t =>
        bindN (g.factor X Y m (g.V.get j).q) fun f =>
        bindN (f * (p' + g.low * t)) fun x => bindN (f * (n' + g.low * s)) fun y =>
          Bool.rec (bindN (p + y) fun p => bindN (n + x) fun n => jointSum X Y m b Es j gs p n c)
            (bindN (p + x) fun p => bindN (n + y) fun n => jointSum X Y m b Es j gs p n c)
              g.pos) = true := h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨x, y, h2, h3⟩ := conv_sound g.low (g.V.get j).u b Es
    obtain ⟨p₁, n₁, s₁, t₁, h, h4, h5⟩ := h2 _ _ _ _ _ h
    simp only [bindN_eq] at h
    have h6 : g.far = true → (g.V.get j).q ≤ m := fun h6 => by
      rw [h6] at h1
      exact Nat.le_of_ble_eq_true h1
    simp only [Nat.cast_zero, sub_zero, zero_add] at h4 h5
    have h7 : (p₁ + g.low * t₁ : ℤ) - (n₁ + g.low * s₁) = ∑ c ∈ range Es.length,
        ((((g.V.get j).u.getD (b + c) g.low : ℕ) : ℤ) - g.low) * Es.getD c 0 := by
      rw [← h3]; linear_combination h4 - (g.low : ℤ) * h5
    rcases hg : g.pos with _ | _ <;> rw [hg] at h <;> obtain ⟨h8, p₂, n₂, h9, h10⟩ :=
      jointSum_sound h <;> refine ⟨List.forall_mem_cons.2 ⟨h6, h8⟩, p₂, n₂, h9, ?_⟩ <;>
      rw [h10, List.map_cons, List.sum_cons, EndVal.term, ← h7, hg] <;> push_cast
    · ring
    · rw [ite_eq_left rfl]; ring

/-- The leading coefficients of a column. -/
theorem withCol_e (K x : ℕ) : (withCol K x id).e = (withPols K x Prod.mk).1 := by
  have h : withCol K x id = withPols K x fun e x =>
      withEnts K (Nat.mod x 1024) (Nat.shiftRight x 10) fun l => (⟨e, l⟩ : Col) := by
    simp only [withCol, bindN_eq]; rfl
  rw [h, withPols_eq, withEnts_eq]

theorem joints_sound {K X Y m U : ℕ} {Ys : List ℕ} {gs : List EndVal} : ∀ {cs : List ℕ}
    {hs : List (ℕ × ℕ)} {j₀ : ℕ}, joints K X Y m U Ys gs cs hs j₀ = true → ∀ j < cs.length,
      (∀ l ∈ ((cols K cs).getD j default).e, l.length ≤ Ys.length) ∧
      ∀ b ≤ (hs.getD j (0, 0)).1, (∀ g ∈ gs, g.far = true → (g.V.get (j₀ + j)).q ≤ m) ∧
        |(gs.map (EndVal.term X Y m b (((cols K cs).getD j default).e.map fun l => dot l Ys)
          (j₀ + j))).sum| ≤ ((hs.getD j (0, 0)).2 * U : ℕ)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => absurd h Bool.false_ne_true
  | x :: cs, h₁ :: hs, j₀, h, j, hj => by
    replace h : and (withPols K x fun e _ => evsK Ys e fun Es => bindN (h₁.2 * U) fun H =>
        allBelow (fun b => jointSum X Y m b Es j₀ gs 0 0 fun p n =>
          and (Nat.ble p (n + H)) (Nat.ble n (p + H))) (h₁.1 + 1))
        (bindN (j₀ + 1) fun j => joints K X Y m U Ys gs cs hs j) = true := h
    rw [Bool.and_eq_true, bindN_eq] at h
    cases j with
    | zero =>
      have h1 := h.1
      rw [withPols_eq] at h1
      obtain ⟨h2, h3⟩ := evsK_sound h1
      rw [bindN_eq] at h3
      have h4 : ((cols K (x :: cs)).getD 0 default).e = (withPols K x Prod.mk).1 := withCol_e K x
      rw [h4]
      refine ⟨h2, fun b hb => ?_⟩
      obtain ⟨h5, p, n, h6, h7⟩ := jointSum_sound (allBelow_sound h3 b (Nat.lt_succ_of_le hb))
      refine ⟨h5, ?_⟩
      rw [Bool.and_eq_true] at h6
      have h8 := Nat.le_of_ble_eq_true h6.1
      have h9 := Nat.le_of_ble_eq_true h6.2
      simp only [Nat.cast_zero, sub_self, zero_add] at h7
      rw [add_zero, ← h7, abs_le]
      change _ ∧ _ ≤ ((h₁.2 * U : ℕ) : ℤ)
      change -((h₁.2 * U : ℕ) : ℤ) ≤ _ ∧ _
      constructor <;> omega
    | succ j =>
      have h1 := joints_sound h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [show j₀ + (j + 1) = j₀ + 1 + j by omega]
      exact h1

/-! ### The rows at the joint -/

theorem fac_end (s a t : ℕ) {z : ℝ} (hz : |z| = 1) : fac s a t z = if t = 0 then z ^ a else 0 := by
  have h1 : (z ^ a)⁻¹ = z ^ a := by
    rcases (abs_eq zero_le_one).1 hz with rfl | rfl
    · simp
    · rcases Nat.even_or_odd a with h | h <;> simp [h.neg_one_pow]
  rw [fac, hz, Real.log_one, Real.sqrt_one, one_pow, one_mul]
  split_ifs with h
  · rw [h, pow_zero, one_div, h1]
  · rw [zero_pow h, zero_div]

/-- The value of a function of a block at the joint. -/
theorem LegData.val_end (L : LegData) (hT : 1 ≤ L.es.length) (s a i n : ℕ) {z : ℤ}
    (hz : |z| = 1) : L.val s a i n z = (z : ℝ) ^ a * ((L.u i 0 n).eval z : ℤ) := by
  have hz' : |(z : ℝ)| = 1 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hz
  rw [LegData.val, sum_eq_single 0 (fun t _ ht => by
      rw [fac_end _ _ _ hz', ite_eq_right ht, zero_mul])
    (fun h => absurd (mem_range.2 hT) h), fac_end _ _ _ hz', ite_eq_left rfl]
  congr 1
  have h := Polynomial.aeval_algebraMap_apply ℝ z (L.u i 0 n)
  simpa using h

/-- The multipliers of a block at the point `x`. -/
def endMu (e : Side × Block) (x : ℝ) : ℕ → ℕ → ℝ :=
  match e.1 with
  | .left => e.2.mu x
  | .right => e.2.mu x
  | .far => e.2.nu x

/-- The sign in the difference of the rows. -/
def Side.sgn : Side → ℝ
  | .left => 1
  | .right => -1
  | .far => -1

theorem dot_eq (l : List ℤ) {X Y D : ℕ} (hY : 0 < Y) (hl : l.length ≤ D + 1) :
    (dot l ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k)) : ℝ) =
      Y ^ D * evp l (X / Y) := by
  have h1 := sum_zip (fun u : ℕ => (u : ℤ)) 0 rfl
    ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k)) l
  have h2 : dot l ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k)) =
      ∑ k ∈ range l.length, ((X ^ k * Y ^ (D - k) : ℕ) : ℤ) * l.getD k 0 := by
    have h3 : ∀ (l : List ℤ) (Z : List ℕ),
        dot l Z = ((Z.zip l).map fun x => (x.1 : ℤ) * x.2).sum := by
      intro l
      induction l with
      | nil => intro Z; simp [dot]
      | cons a l ih =>
        intro Z
        cases Z with
        | nil => simp [dot]
        | cons y Z =>
          have := ih Z
          simp only [dot, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
          rw [this, mul_comm]
    rw [h3, h1]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < D + 1 := (mem_range.1 hk).trans_le hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hk']
    simp
  have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  rw [h2, evp_eq, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := by have := (mem_range.1 hk).trans_le hl; omega
  rw [div_pow]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

/-- **The contribution of a block** is the value of its row at the joint, times powers of `2`, `X`
and `Y`. -/
theorem EndVal.Ok.term_eq {P X Y m b D j : ℕ} {e : Side × Block} {g : EndVal}
    (h : EndVal.Ok P X Y e g)
    (hX : 0 < X) (hY : 0 < Y) (hq : g.far = true → (g.V.get j).q ≤ m) {S : List Col}
    (hS : ∀ l ∈ (S.getD j default).e, l.length ≤ D + 1) :
    (g.term X Y m b ((S.getD j default).e.map fun l =>
      dot l ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k))) j : ℝ) =
        2 ^ P * (Y ^ D * X ^ m) * (e.1.sgn * rowE S (endMu e (X / Y)) (X / Y) j b) := by
  obtain ⟨s, B⟩ := e
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.R_pos.ne'
  have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.Q_pos.ne'
  have hP : (2 : ℝ) ^ P = 2 ^ (P - B.P) * 2 ^ B.P := by rw [← pow_add, Nat.sub_add_cancel h.P_le]
  have key (n : ℕ) : 2 ^ P * X ^ m * (s.sgn * endMu (s, B) (X / Y) j n) =
      (if g.pos then 1 else -1) * (g.factor X Y m (g.V.get j).q *
        ((B.L.u j 0 n).eval s.z : ℤ)) := by
    have h1 := B.L.val_end h.log B.s B.a j n s.abs_z
    have h0 := h.point
    have hq' := hq
    rw [h.far, h.q] at hq'
    rw [h.pos, EndVal.factor, h.far, h.f, h.q]
    dsimp only at hq' h0 ⊢
    cases s
    · have h2 : (B.L.Q * X : ℝ) = (B.L.C + B.L.R) * Y := by
        exact_mod_cast Nat.eq_of_beq_eq_true h0
      have hz : B.L.z (X / Y) = ((Side.left.z : ℤ) : ℝ) := by
        simp only [Side.z, LegData.z]; push_cast; field_simp; linear_combination h2
      change 2 ^ P * (X : ℝ) ^ m * (1 * B.mu (X / Y) j n) =
        1 * ((2 ^ (P - B.P) * X ^ m : ℕ) * _)
      rw [Block.mu, hz, h1, hP]
      simp only [Side.z]
      push_cast; field_simp; simp
    · have h2 : (B.L.Q * X + B.L.R * Y : ℝ) = B.L.C * Y := by
        exact_mod_cast Nat.eq_of_beq_eq_true h0
      have hz : B.L.z (X / Y) = ((Side.right.z : ℤ) : ℝ) := by
        simp only [Side.z, LegData.z]; push_cast; field_simp; linear_combination h2
      have h3 : ((Side.right.z : ℤ) : ℝ) ^ B.a =
          -(if Side.right.pos B.a = true then 1 else -1) := by
        change ((-1 : ℤ) : ℝ) ^ B.a = -(if (Nat.beq (B.a % 2) 1) = true then 1 else -1)
        push_cast
        rcases Nat.even_or_odd B.a with ha | ha
        · rw [ha.neg_one_pow, Nat.even_iff.1 ha]; norm_num
        · rw [ha.neg_one_pow, Nat.odd_iff.1 ha]; norm_num
      change 2 ^ P * (X : ℝ) ^ m * (-1 * B.mu (X / Y) j n) =
        _ * ((2 ^ (P - B.P) * X ^ m : ℕ) * _)
      rw [Block.mu, hz, h1, hP, h3]
      push_cast; field_simp
    · have h2 : (B.L.R * X : ℝ) = B.L.Q * Y := by
        exact_mod_cast Nat.eq_of_beq_eq_true h0
      have hz : B.L.y (X / Y) = ((Side.far.z : ℤ) : ℝ) := by
        simp only [Side.z, LegData.y]; push_cast; field_simp; linear_combination -h2
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hq' rfl)
      change 2 ^ P * (X : ℝ) ^ m * (-1 * B.nu (X / Y) j n) =
        -1 * ((2 ^ (P - B.P) * (X ^ (m - (B.L.U.get j).q) * Y ^ (B.L.U.get j).q) : ℕ) * _)
      rw [Block.nu, hz, h1, hP]
      simp only [Side.z]
      rw [hr, Nat.add_sub_cancel_left, pow_add, div_pow]
      push_cast; field_simp; simp
  rw [EndVal.term, rowE, List.length_map]
  push_cast
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have h2 := h.val j (b + n)
  have h3 : ((((g.V.get j).u.getD (b + n) g.low : ℕ) : ℝ) - g.low) =
      ((B.L.u j 0 (b + n)).eval s.z : ℤ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) h2
  have h4 : ((((S.getD j default).e.map fun l => dot l ((List.range' 0 (D + 1)).map fun k =>
      X ^ k * Y ^ (D - k))).getD n 0 : ℤ) : ℝ) =
        Y ^ D * evp ((S.getD j default).e.getD n []) (X / Y) := by
    rw [← dot_eq _ hY (hS _ (getD_mem _ _ (mem_range.1 hn)))]
    congr 1
    generalize (S.getD j default).e = l at hn ⊢
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (mem_range.1 hn), Option.map_some, Option.getD_some]
  rw [h3, h4]
  have h5 := key (b + n)
  linear_combination (-(Y : ℝ) ^ D * evp ((S.getD j default).e.getD n []) (X / Y)) * h5

/-- **The soundness of the test**, for the blocks of both legs together. -/
theorem jointTest_sound {K : ℕ} {cs : List ℕ} {D P X Y m : ℕ} {es : List (Side × Block)}
    {hs : List (ℕ × ℕ)} (h : jointTest K cs D P X Y m es hs = true) : 0 < X ∧ 0 < Y ∧
      (∀ e ∈ es, 1 ≤ e.2.L.es.length ∧ 0 < e.2.L.R ∧ 0 < e.2.L.Q ∧ e.1.point e.2.L X Y = true) ∧
      ∀ j < cs.length, ∀ b ≤ (hs.getD j (0, 0)).1,
        |(es.map fun e => e.1.sgn * rowE (cols K cs) (endMu e (X / Y)) (X / Y) j b).sum| ≤
          (hs.getD j (0, 0)).2 / 2 ^ P := by
  unfold jointTest at h
  rw [Bool.and_eq_true, Bool.and_eq_true, bindN_eq, withFun_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  replace h1 := Nat.blt_eq.mp h1
  replace h2 := Nat.blt_eq.mp h2
  obtain ⟨gs, h3, h4⟩ := withEnds_sound h
  refine ⟨h1, h2, fun e he => ?_, fun j hj b hb => ?_⟩
  · clear h h4
    induction h3 with
    | nil => simp at he
    | cons h5 _ ih =>
      rcases List.mem_cons.1 he with rfl | he
      exacts [⟨h5.log, h5.R_pos, h5.Q_pos, h5.point⟩, ih he]
  · obtain ⟨h5, h6⟩ := joints_sound h4 j hj
    obtain ⟨h7, h8⟩ := h6 b hb
    rw [zero_add] at h7 h8
    replace h5 : ∀ l ∈ ((cols K cs).getD j default).e, l.length ≤ D + 1 :=
      fun l hl => (h5 l hl).trans_eq (by simp)
    have h9 : (((gs.map (EndVal.term X Y m b (((cols K cs).getD j default).e.map fun l =>
        dot l ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k))) j)).sum : ℤ) : ℝ) =
          2 ^ P * (Y ^ D * X ^ m) * (es.map fun e =>
            e.1.sgn * rowE (cols K cs) (endMu e (X / Y)) (X / Y) j b).sum := by
      clear h h4 h6 h8
      induction h3 with
      | nil => simp
      | cons h10 _ ih =>
        obtain ⟨h11, h12⟩ := List.forall_mem_cons.1 h7
        simp only [List.map_cons, List.sum_cons]
        rw [Int.cast_add, h10.term_eq h1 h2 h11 h5, ih h12]
        ring
    have hU : (0 : ℝ) < Y ^ D * X ^ m := by
      have : (0 : ℝ) < X := by exact_mod_cast h1
      have : (0 : ℝ) < Y := by exact_mod_cast h2
      positivity
    have h10 : |(((gs.map (EndVal.term X Y m b (((cols K cs).getD j default).e.map fun l =>
        dot l ((List.range' 0 (D + 1)).map fun k => X ^ k * Y ^ (D - k))) j)).sum : ℤ) : ℝ)| ≤
          (hs.getD j (0, 0)).2 * (Y ^ D * X ^ m) := by exact_mod_cast h8
    rw [h9, abs_mul, abs_of_pos (by positivity)] at h10
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hU
    linarith

/-! ### The limits of the rows -/

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col}

theorem continuousAt_rowE {mu : ℝ → ℕ → ℕ → ℝ} {x : ℝ}
    (h : ∀ i n, ContinuousAt (fun x => mu x i n) x) (j b : ℕ) :
    ContinuousAt (fun x => rowE S (mu x) x j b) x :=
  tendsto_finsetSum _ fun n _ => (h j (b + n)).mul (continuous_evp _).continuousAt

theorem Block.continuousAt_farRow {B : Block} (hQ : 0 < B.L.Q) (hR : 0 < B.L.R) {x : ℝ}
    (hx : 0 < x) : ContinuousAt (B.farRow S o) x := by
  have hQ' : (0 : ℝ) < B.L.Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < B.L.R := by exact_mod_cast hR
  have h1 : ContinuousAt B.L.y x :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hR'.ne' hx.ne')
  have h2 : B.L.y x ≠ 0 := by rw [LegData.y]; positivity
  refine continuousAt_pi.2 fun s => continuousAt_rowE (fun i n => ?_) s.1 s.2
  exact continuousAt_const.mul (((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hx.ne')).mul
    (ContinuousAt.comp (g := B.L.val B.s B.a i n)
      (B.L.hasDerivAt_val i n (.inl h2)).continuousAt h1))

theorem continuousAt_farRow {x : ℝ} (hx : 0 < x) : ∀ {Bs : List (Block × ℕ)},
    (∀ B ∈ Bs, 0 < B.1.L.R ∧ 0 < B.1.L.Q) → ContinuousAt (farRow Bs S o) x
  | [], _ => continuousAt_const
  | B :: Bs, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    exact (B.1.continuousAt_farRow h1.2 h1.1 hx).add (continuousAt_farRow hx h2)

theorem sum_list_apply {ι β : Type*} {Bs : List β} (f : β → ι → ℝ) (s : ι) :
    (Bs.map f).sum s = (Bs.map fun B => f B s).sum := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

/-! ### The joint -/

/-- The bound of the function of the component `s`. -/
def jointEta (hs : List (ℕ × ℕ)) (P : ℕ) (s : Ord o) : ℝ := (hs.getD s.1 (0, 0)).2 / 2 ^ P

theorem list_sum_neg {β : Type*} (Bs : List β) (f : β → ℝ) :
    (Bs.map fun B => -1 * f B).sum = -(Bs.map f).sum := by
  rw [List.sum_map_mul_left, neg_one_mul]

/-- The blocks of a joint of two legs at finite `x`. -/
def finEnds (Bs Bs' : List Block) : List (Side × Block) :=
  Bs.map (Prod.mk .left) ++ Bs'.map (Prod.mk .right)

/-- The blocks of the joint with the last leg. -/
def farEnds (Bs : List Block) (Bs' : List (Block × ℕ)) : List (Side × Block) :=
  Bs.map (Prod.mk .left) ++ Bs'.map fun B => (.far, B.1)

section Joint

variable {K : ℕ} {cs : List ℕ} {D' P X Y m : ℕ} {Bs Bs' : List Block} {hs : List (ℕ × ℕ)}

theorem off_left {L : LegData} (hR : 0 < L.R) (hY : 0 < Y)
    (h : Side.left.point L X Y = true) (s a T : ℕ) : Off s a T (L.z (X / Y)) := by
  have h1 : (L.Q * X : ℝ) = (L.C + L.R) * Y := by exact_mod_cast Nat.eq_of_beq_eq_true h
  have hR' : (L.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have h2 : L.z (X / Y) = 1 := by rw [LegData.z]; field_simp; linear_combination h1
  exact .inl (by rw [h2]; exact one_ne_zero)

theorem off_right {L : LegData} (hR : 0 < L.R) (hY : 0 < Y)
    (h : Side.right.point L X Y = true) (s a T : ℕ) : Off s a T (L.z (X / Y)) := by
  have h1 : (L.Q * X + L.R * Y : ℝ) = L.C * Y := by exact_mod_cast Nat.eq_of_beq_eq_true h
  have hR' : (L.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  have h2 : L.z (X / Y) = -1 := by rw [LegData.z]; field_simp; linear_combination h1
  exact .inl (by rw [h2]; exact neg_ne_zero.2 one_ne_zero)

/-- **The rows at a joint of two legs at finite `x`.** -/
theorem jointTest_fin (h : jointTest K cs D' P X Y m (finEnds Bs Bs') hs = true)
    (hN : N ≤ cs.length) (ho : ∀ i : Fin N, (hs.getD i (0, 0)).1 = o i) :
    0 < X ∧ 0 < Y ∧ ContinuousAt (finRow Bs (cols K cs) o) (X / Y) ∧
      ContinuousAt (finRow Bs' (cols K cs) o) (X / Y) ∧ ∀ s, |finRow Bs (cols K cs) o (X / Y) s -
        finRow Bs' (cols K cs) o (X / Y) s| ≤ jointEta hs P s := by
  obtain ⟨h1, h2, h3, h4⟩ := jointTest_sound h
  refine ⟨h1, h2, (hasDerivAt_finRow fun B hB => ?_).continuousAt,
    (hasDerivAt_finRow fun B hB => ?_).continuousAt, fun s => ?_⟩
  · obtain ⟨_, h5, _, h6⟩ := h3 (.left, B)
      (List.mem_append_left _ (List.mem_map_of_mem hB))
    exact off_left h5 h2 h6 _ _ _
  · obtain ⟨_, h5, _, h6⟩ := h3 (.right, B)
      (List.mem_append_right _ (List.mem_map_of_mem hB))
    exact off_right h5 h2 h6 _ _ _
  · have h5 := h4 s.1 (s.1.2.trans_le hN) s.2 (by rw [ho]; exact Nat.lt_succ_iff.1 s.2.2)
    rw [finEnds, List.map_append, List.sum_append, List.map_map, List.map_map] at h5
    refine (congrArg abs ?_).trans_le h5
    rw [finRow, finRow, sum_list_apply, sum_list_apply, sub_eq_add_neg, ← list_sum_neg]
    congr 2
    exact List.map_congr_left fun B _ => (one_mul (B.row (cols K cs) o (X / Y) s)).symm

/-- **The rows at the joint with the last leg.** -/
theorem jointTest_far {Bs' : List (Block × ℕ)}
    (h : jointTest K cs D' P X Y m (farEnds Bs Bs') hs = true)
    (hN : N ≤ cs.length) (ho : ∀ i : Fin N, (hs.getD i (0, 0)).1 = o i) :
    0 < X ∧ 0 < Y ∧ ContinuousAt (finRow Bs (cols K cs) o) (X / Y) ∧
      ContinuousAt (farRow Bs' (cols K cs) o) (X / Y) ∧
        ∀ s, |finRow Bs (cols K cs) o (X / Y) s - farRow Bs' (cols K cs) o (X / Y) s| ≤
          jointEta hs P s := by
  obtain ⟨h1, h2, h3, h4⟩ := jointTest_sound h
  have hx : (0 : ℝ) < X / Y := div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨h1, h2, (hasDerivAt_finRow fun B hB => ?_).continuousAt,
    continuousAt_farRow hx fun B hB => ?_, fun s => ?_⟩
  · obtain ⟨_, h5, _, h6⟩ := h3 (.left, B)
      (List.mem_append_left _ (List.mem_map_of_mem hB))
    exact off_left h5 h2 h6 _ _ _
  · obtain ⟨_, h5, h6, _⟩ := h3 (.far, B.1)
      (List.mem_append_right _ (List.mem_map_of_mem hB))
    exact ⟨h5, h6⟩
  · have h5 := h4 s.1 (s.1.2.trans_le hN) s.2 (by rw [ho]; exact Nat.lt_succ_iff.1 s.2.2)
    rw [farEnds, List.map_append, List.sum_append, List.map_map, List.map_map] at h5
    refine (congrArg abs ?_).trans_le h5
    rw [finRow, farRow, sum_list_apply, sum_list_apply, sub_eq_add_neg, ← list_sum_neg]
    congr 2
    exact List.map_congr_left fun B _ => (one_mul (B.row (cols K cs) o (X / Y) s)).symm

variable {D : RowData (Ord o)} {e : Ord o → ℝ → ℝ} {M : Ord o → Ord o → ℝ → ℝ} {k : ℕ}

theorem jointOk_of {u v : ℝ → Ord o → ℝ} (hk : k < D.K) (hp : D.p (k + 1) = X / Y)
    (hm : k + 1 < D.K → D.p (k + 1) < D.p (k + 2)) (h1 : D.lam k = u) (h2 : D.lam (k + 1) = v)
    (h : 0 < X ∧ 0 < Y ∧ ContinuousAt u (X / Y) ∧ ContinuousAt v (X / Y) ∧
      ∀ s, |u (X / Y) s - v (X / Y) s| ≤ jointEta hs P s)
    (hδ : jointEta hs P ⬝ᵥ D.bound (k + 1) (X / Y) ≤ D.δ (k + 1)) : D.JointOk e M k := by
  obtain ⟨hX, hY, h3, h4, h5⟩ := h
  have hx : (0 : ℝ) < X / Y := div_pos (by exact_mod_cast hX) (by exact_mod_cast hY)
  refine RowData.jointOk (u := u (X / Y)) (v := v (X / Y)) (w := 0) (η := jointEta hs P)
    (hp ▸ hx) hk ?_ ?_ hm (fun _ _ => zero_dotProduct _) (fun s => ?_) (hp ▸ hδ)
  · rw [hp, h1]; exact h3.tendsto.mono_left nhdsWithin_le_nhds
  · rw [hp, h2]; exact h4.tendsto.mono_left nhdsWithin_le_nhds
  · rw [Pi.zero_apply, sub_zero]; exact h5 s

/-- **A joint of two legs at finite `x`.** -/
theorem jointOk_fin (h : jointTest K cs D' P X Y m (finEnds Bs Bs') hs = true)
    (hN : N ≤ cs.length) (ho : ∀ i : Fin N, (hs.getD i (0, 0)).1 = o i) (hk : k < D.K)
    (hp : D.p (k + 1) = X / Y) (hm : k + 1 < D.K → D.p (k + 1) < D.p (k + 2))
    (h1 : D.lam k = finRow Bs (cols K cs) o) (h2 : D.lam (k + 1) = finRow Bs' (cols K cs) o)
    (hδ : jointEta hs P ⬝ᵥ D.bound (k + 1) (X / Y) ≤ D.δ (k + 1)) : D.JointOk e M k :=
  jointOk_of hk hp hm h1 h2 (jointTest_fin h hN ho) hδ

/-- **The joint with the last leg.** -/
theorem jointOk_far {Bs' : List (Block × ℕ)}
    (h : jointTest K cs D' P X Y m (farEnds Bs Bs') hs = true)
    (hN : N ≤ cs.length) (ho : ∀ i : Fin N, (hs.getD i (0, 0)).1 = o i) (hk : k + 1 = D.K)
    (hp : D.p (k + 1) = X / Y) (h1 : D.lam k = finRow Bs (cols K cs) o)
    (h2 : D.lam (k + 1) = farRow Bs' (cols K cs) o)
    (hδ : jointEta hs P ⬝ᵥ D.bound (k + 1) (X / Y) ≤ D.δ (k + 1)) : D.JointOk e M k :=
  jointOk_of (by omega) hp (fun h => absurd h (by omega)) h1 h2 (jointTest_far h hN ho) hδ

/-! ### The error of the joint from integers -/

theorem jointErr_eq : ∀ (hs : List (ℕ × ℕ)) (β : List ℕ), hs.length = β.length → jointErr hs β =
    ∑ j ∈ range β.length, ((hs.getD j (0, 0)).1 + 1) * ((hs.getD j (0, 0)).2 * β.getD j 0)
  | [], [], _ => rfl
  | h :: hs, b :: β, hl => by
    change (h.1 + 1) * (h.2 * b) + jointErr hs β = _
    rw [jointErr_eq hs β (Nat.succ.inj hl), List.length_cons, sum_range_succ', add_comm]
    simp

/-- **The error of a joint**, if the functions are at most `β / 2 ^ Z` there. -/
theorem sum_le_jointErr {β : List ℕ} {Z E : ℕ} {B : Ord o → ℝ}
    (ho : ∀ i : Fin N, (hs.getD i (0, 0)).1 = o i) (hN : N = β.length) (hl : hs.length = β.length)
    (hB : ∀ s : Ord o, B s ≤ β.getD s.1 0 / 2 ^ Z) (hE : Nat.ble (jointErr hs β) E = true) :
    jointEta hs P ⬝ᵥ B ≤ E / 2 ^ (P + Z) := by
  subst hN
  have h1 : (jointErr hs β : ℝ) ≤ E := by exact_mod_cast Nat.le_of_ble_eq_true hE
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
  rw [jointErr_eq hs β hl, dotProduct, Fintype.sum_sigma]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun j => (((hs.getD j (0, 0)).1 : ℝ) + 1) *
    ((hs.getD j (0, 0)).2 * β.getD j 0)), sum_div]
  refine sum_le_sum fun i _ => (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hB ⟨i, n⟩)
    (by rw [jointEta]; positivity)).trans_eq ?_
  have h2 : ∀ n : Fin (o i + 1), jointEta hs P (⟨i, n⟩ : Ord o) * (β.getD i 0 / 2 ^ Z) =
      (hs.getD i (0, 0)).2 / 2 ^ P * (β.getD i 0 / 2 ^ Z) := fun _ => rfl
  refine (sum_congr rfl fun n _ => h2 n).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ho, pow_add]
  push_cast
  field_simp

end Joint

end

end QED.FourLoop.Passage.Leg
