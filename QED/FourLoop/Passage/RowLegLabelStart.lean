/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLabels
public import QED.FourLoop.Passage.RowStored
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The row at infinity, with derivatives of some functions

The row `lam` on the last leg is applied to the functions `G`. For finitely many functions `k` also
the derivatives `h k = ∑ j, M k j / e k * G j` are used, because they decay faster than the bounds
of the single functions show. With stored functions `ω k` the product of the row and the functions
is

`∑ j, (lam j - ∑ k, ω k * M k j) * G j + ∑ k, ω k * e k * h k`.

The list `ls` contains the numbers `k`, each with a pair `(p, q)`: the derivative decays at least
like `x ^ (-p / q)`.

* `Block.labTest`: the test of one block;
* `LabData.om`, `labOm`: the functions `ω k` of a block, and of all blocks;
* `LabStart`: the conditions of the theorems, `Stored.labStart`: they follow from the tests;
* `tendsto_start_far_labels`: **the value of the row on the functions at infinity**;
* `labWeights`, `labWeights_split`, `tendsto_labWeights_start`, `exists_labWeights_le`: the same for
  the row as a list of weights of the functions and of the derivatives.

The file ends with a small example with two functions, for the signs and the exponents.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {N : ℕ} {S : List Col} {B : Block} {F : LabData} {x : ℝ} {dec : ℕ → ℕ → ℕ × ℕ}
  {j₀ m m₁ m₂ : ℕ} {v : ℤ} {ls : List (ℕ × ℕ × ℕ)}

/-! ### The test -/

/-- The number `i` occurs in the list. -/
def memK (i : ℕ) (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec false (fun e _ ih => or (Nat.beq e.1 i) ih) ls

theorem memK_sound {i : ℕ} (h : memK i ls = true) : ∃ e ∈ ls, e.1 = i := by
  induction ls with
  | nil => exact absurd h Bool.false_ne_true
  | cons e ls ih =>
    rcases (Bool.or_eq_true _ _).to_iff.1 h with h | h
    · exact ⟨e, List.mem_cons_self, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨e', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩

/-- All functions `ω k` with a number `k` outside the list are zero. -/
def labSupp (N : ℕ) (ls : List (ℕ × ℕ × ℕ)) (U : ITree LabFn) : Bool :=
  allBelow (fun i => LabFn.rec (fun _ _ _ u =>
    List.rec (motive := fun _ => Bool) true (fun _ _ _ => memK i ls) u) (U.get i)) N

theorem labSupp_sound {U : ITree LabFn} (h : labSupp N ls U = true) :
    ∀ i < N, (U.get i).u = [] ∨ ∃ e ∈ ls, e.1 = i := by
  intro i hi
  have h1 : List.rec (motive := fun _ => Bool) true (fun _ _ _ => memK i ls) (U.get i).u = true :=
    allBelow_sound h i hi
  rcases hu : (U.get i).u with _ | ⟨l, u⟩
  · exact .inl rfl
  · rw [hu] at h1
    exact .inr (memK_sound h1)

/-- The numbers `k` increase and are below `N`, and the denominators of the exponents are
positive. -/
def lsTest (N : ℕ) (ls : List (ℕ × ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih n => and (and (Nat.ble n e.1) (Nat.blt e.1 N))
    (and (Nat.blt 0 e.2.2) (ih (Nat.succ e.1)))) ls

theorem lsTest_sound : ∀ {ls : List (ℕ × ℕ × ℕ)} {n : ℕ}, lsTest N ls n = true →
    (∀ e ∈ ls, n ≤ e.1 ∧ e.1 < N ∧ 0 < e.2.2) ∧ (ls.map Prod.fst).Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | e :: ls, n, h => by
    replace h : and (and (Nat.ble n e.1) (Nat.blt e.1 N))
      (and (Nat.blt 0 e.2.2) (lsTest N ls (Nat.succ e.1))) = true := h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := lsTest_sound h4
    have h1 := Nat.le_of_ble_eq_true h1
    refine ⟨List.forall_mem_cons.2 ⟨⟨h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3⟩, fun e' he' => ?_⟩,
      List.nodup_cons.2 ⟨fun h7 => ?_, h6⟩⟩
    · obtain ⟨h7, h8⟩ := h5 e' he'
      exact ⟨h1.trans ((Nat.le_succ _).trans h7), h8⟩
    · obtain ⟨e', h8, h9⟩ := List.mem_map.1 h7
      have := (h5 e' h8).1
      omega

/-- The first coefficients of the component `j` of a block, times the common denominator. The start
function has the number `j₀`, and its component is `v x ^ m`, up to smaller terms and a common
factor. The component `j` must grow less than `x ^ (p / q)` with `(p, q) = dec j 0`. -/
def Block.labFirsts (B : Block) (F : LabData) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (j t : ℕ) :
    List ℤ :=
  bif and (Nat.beq j j₀) (Nat.beq (F.b.get j) 0) then
    B.firsts dec j₀ m (Int.mul (Int.mul (Int.ofNat F.den)
      (Int.ofNat (Nat.pow B.L.Q (Nat.sub F.D B.L.D)))) v) j t 0
  else bif Nat.beq j j₀ then
    List.replicate (zeros B.s (Nat.add B.a (F.b.get j)) (B.L.U.get j).a m 1) 0
  else List.replicate (zeros B.s (Nat.add B.a (F.b.get j)) (B.L.U.get j).a
    (dec j 0).1 (dec j 0).2) 0

/-- The common factor of the polynomials of a component whose exponent is smaller by `b`. -/
def Block.labFac (B : Block) (F : LabData) (b : ℕ) : ℕ :=
  Nat.mul (Nat.pow B.L.R b) (Nat.pow B.L.Q (Nat.sub (Nat.sub F.D B.L.D) b))

/-- **The test of a block at infinity**, with the derivatives of the functions in the list `ls`. The
numbers `dec`, `j₀`, `m`, `v` are those of `Block.startTest`; the conditions are now those for the
components of the row minus the multiples of the equations. The weight of a derivative must grow
less than its power in the list. -/
def Block.labTest (B : Block) (F : LabData) (N : ℕ) (S : List Col) (m₁ m₂ : ℕ)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (ls : List (ℕ × ℕ × ℕ)) : Bool :=
  and (and (and (Nat.blt 0 F.den) (Nat.ble B.L.D F.D)) (and (labSupp N ls F.U)
    (or (Nat.beq (F.b.get j₀) 0) (not (B.isStart j₀ m)))))
  (bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X => bindN (Nat.mul B.L.R (Nat.pow 2 F.w)) fun X' =>
    mixTest S B.L F m₁ m₂ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
      (Nat.pow (Nat.max B.L.R B.L.Q) F.D) (Nat.pow (Nat.max B.L.R B.L.Q) (Nat.sub F.D B.L.D))
      (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k))
      (fun k => Nat.mul (Nat.pow X' (Nat.sub F.D k)) (Nat.pow B.L.Q k)) (B.labFac F)
      (B.labFirsts F dec j₀ m v) (fun p q a b => zeros B.s (Nat.add B.a b) a p q) ls)

/-- The polynomials of the last leg, with the bound `D` of the degrees. -/
def labGeo (L : LegData) (D : ℕ) : Geo := farGeo { L with D := D }

/-- What the test gives for a block. -/
structure Block.LabOk (B : Block) (F : LabData) (N : ℕ) (S : List Col) (dec : ℕ → ℕ → ℕ × ℕ)
    (j₀ m : ℕ) (v : ℤ) (ls : List (ℕ × ℕ × ℕ)) : Prop where
  far : B.FarOk S fun _ : Fin N => 0
  den : 0 < F.den
  deg : B.L.D ≤ F.D
  supp : ∀ i < N, (F.U.get i).u = [] ∨ ∃ e ∈ ls, e.1 = i
  start : F.b.get j₀ = 0 ∨ B.isStart j₀ m = false
  mix : ∀ j < N, MixOk (farGeo B.L) (labGeo B.L F.D) (B.labFac F) F B.L (S.getD j default) j
    (B.labFirsts F dec j₀ m v j)
  lead : ∀ e ∈ ls, e.1 < N → LeadOk (labGeo B.L F.D) F (S.getD e.1 default) e.1 B.L.es.length
    (zeros B.s (B.a + (F.U.get e.1).b) (F.U.get e.1).a e.2.1 e.2.2)

theorem Block.labTest_sound (h : B.FarOk S fun _ : Fin N => 0) (hS : sumTest S m₁ m₂ = true)
    (ht : B.labTest F N S m₁ m₂ dec j₀ m v ls = true) : B.LabOk F N S dec j₀ m v ls := by
  simp only [Block.labTest, bindN_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ht⟩ := ht
  have hy : MulLe (C (B.L.R : ℤ) * X) B.L.R := by simpa using (MulLe.C (B.L.R : ℤ)).mul MulLe.X
  have hp (D k : ℕ) (hk : k ≤ D) : B.L.R ^ (D - k) * B.L.Q ^ k ≤ max B.L.R B.L.Q ^ D := by
    calc _ ≤ max B.L.R B.L.Q ^ (D - k) * max B.L.R B.L.Q ^ k := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hg (D k : ℕ) (hk : k ≤ D) : MulLe ((C (B.L.R : ℤ) * X) ^ (D - k) * C ((B.L.Q : ℤ) ^ k))
      (max B.L.R B.L.Q ^ D) := by
    refine ((hy.pow (D - k)).mul (MulLe.C ((B.L.Q : ℤ) ^ k))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact hp D k hk
  have key := mixTest_sound (G := farGeo B.L) (G' := labGeo B.L F.D) rfl rfl
    (fun k _ => by simp [farGeo]) (fun k _ => by simp [labGeo, farGeo])
    (fun k hk => hg _ k hk) (fun k hk => hg _ k hk) (fun b hb => by
      have h5 := hp (F.D - B.L.D) (F.D - B.L.D - b) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self (by omega)] at h5) hS ht
  exact ⟨h, Nat.blt_eq.mp h1, Nat.le_of_ble_eq_true h2, labSupp_sound h3,
    h4.imp Nat.eq_of_beq_eq_true id, fun j hj => key.1 j (hj.trans_le h.len),
    fun e he hk => key.2 e he (hk.trans_le h.len)⟩

/-! ### The functions of a block -/

/-- **The function `ω k`** of a block. -/
def LabData.om (F : LabData) (B : Block) (x : ℝ) (k : ℕ) : ℝ :=
  (F.den : ℝ)⁻¹ * ((2 ^ B.P)⁻¹ * ((x ^ (F.U.get k).q)⁻¹ * ∑ t ∈ range B.L.es.length,
    fac B.s B.a t (B.L.y x) * aeval (B.L.y x) (listPol ((F.U.get k).u.getD t []))))

theorem LabData.om_eq_zero {k : ℕ} (h : (F.U.get k).u = []) (B : Block) (x : ℝ) :
    F.om B x k = 0 := by
  simp [LabData.om, h]

/-- The common factor of a block. -/
def LabData.fct (F : LabData) (B : Block) : ℝ :=
  (F.den : ℝ)⁻¹ * ((2 ^ B.P)⁻¹ * (B.L.Q ^ F.D : ℝ)⁻¹)

/-- A polynomial of the system, times a power of `x`. -/
theorem inv_pow_mul_evp {L : LegData} (hQ : 0 < L.Q) (hR : 0 < L.R) (hx : 0 < x) {D q a b : ℕ}
    {l : List ℤ} (h1 : q + b ≤ D + a) (h2 : l.length ≤ D + 1 - (D + a - (q + b))) :
    (x ^ q)⁻¹ * evp l x = (L.Q ^ D : ℝ)⁻¹ * ((x ^ a)⁻¹ * x ^ b *
      aeval (L.y x) (pol (labGeo L D).g (D + a - (q + b)) l)) := by
  have hQ' : (L.Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h3 : x ^ (D + a - (q + b)) / x ^ D = x ^ a * (x ^ (q + b))⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
    congr 1; omega
  have h4 : aeval (L.y x) (pol (labGeo L D).g (D + a - (q + b)) l) =
      L.Q ^ D * (x ^ (D + a - (q + b)) / x ^ D * evp l x) :=
    aeval_farGeo (L := { L with D := D }) h2 hR hx.ne'
  rw [h4, h3, pow_add]
  field_simp

/-- The product of a function `ω k` and a polynomial of the system. -/
theorem LabData.om_mul (hQ : 0 < B.L.Q) (hR : 0 < B.L.R) (hx : 0 < x) {k a b : ℕ} {l : List ℤ}
    (h1 : (F.U.get k).q + b ≤ F.D + a)
    (h2 : l.length ≤ F.D + 1 - (F.D + a - ((F.U.get k).q + b))) :
    F.om B x k * evp l x = F.fct B * ((x ^ a)⁻¹ * x ^ b * ∑ t ∈ range B.L.es.length,
      fac B.s B.a t (B.L.y x) * aeval (B.L.y x) (listPol ((F.U.get k).u.getD t []) *
        pol (labGeo B.L F.D).g (F.D + a - ((F.U.get k).q + b)) l)) := by
  have h3 := inv_pow_mul_evp hQ hR hx h1 h2
  simp only [map_mul, ← mul_assoc]
  rw [← sum_mul, LabData.om, LabData.fct]
  linear_combination (F.den : ℝ)⁻¹ * (2 ^ B.P)⁻¹ * (∑ t ∈ range B.L.es.length,
    fac B.s B.a t (B.L.y x) * aeval (B.L.y x) (listPol ((F.U.get k).u.getD t []))) * h3

/-- **A component of the row of a block**, without the multiples of the equations. -/
theorem Block.LabOk.row_eq (h : B.LabOk F N S dec j₀ m v ls) (hx : 0 < x) (j : Fin N) :
    B.farRow S (fun _ : Fin N => 0) x ⟨j, 0⟩ - ((S.getD j default).ent.map fun p =>
        F.om B x p.1 * evp (p.2.getD 0 []) x).sum =
      F.fct B * ((x ^ (B.L.U.get j).a)⁻¹ * x ^ F.b.get j * ∑ t ∈ range B.L.es.length,
        fac B.s B.a t (B.L.y x) *
          aeval (B.L.y x) (mixPol (farGeo B.L) (labGeo B.L F.D) (B.labFac F) F B.L
            (S.getD j default) j t)) := by
  have hd : (F.den : ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  have h0 := h.mix j j.2
  have h1 : ∀ es : List (ℕ × List (List ℤ)),
      (∀ e ∈ es, EntOk F.U (F.D + 1) (F.D + (B.L.U.get j).a) (F.b.get j) e) →
        (es.map fun p => F.om B x p.1 * evp (p.2.getD 0 []) x).sum =
          F.fct B * ((x ^ (B.L.U.get j).a)⁻¹ * x ^ F.b.get j * ∑ t ∈ range B.L.es.length,
            fac B.s B.a t (B.L.y x) * aeval (B.L.y x)
              (es.map (entPol (labGeo B.L F.D) F.U (B.L.U.get j).a (F.b.get j) t)).sum) := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      intro h2
      obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 h2
      simp only [List.map_cons, List.sum_cons, map_add, mul_add, sum_add_distrib]
      rw [ih h4]
      congr 1
      rcases h3 with h3 | ⟨h3, h5⟩
      · rw [LabData.om_eq_zero h3]; simp [entPol, h3]
      · exact LabData.om_mul h.far.Q_pos h.far.R_pos hx h3 h5
  have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.far.Q_pos.ne'
  have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.far.R_pos.ne'
  -- the power of the variable and the factor of the test
  have h2 : (B.labFac F (F.b.get j) : ℝ) * B.L.y x ^ F.b.get j * x ^ F.b.get j * B.L.Q ^ B.L.D =
      B.L.Q ^ F.D := by
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le h0.deg
    have h3 : B.labFac F (F.b.get j) = B.L.R ^ F.b.get j * B.L.Q ^ d := by
      change B.L.R ^ F.b.get j * B.L.Q ^ (F.D - B.L.D - F.b.get j) = _
      rw [show F.D - B.L.D - F.b.get j = d by omega]
    rw [h3, hd', LegData.y, div_pow, mul_pow, pow_add, pow_add]
    push_cast
    field_simp
  have h3 (t : ℕ) : aeval (B.L.y x) (mixPol (farGeo B.L) (labGeo B.L F.D) (B.labFac F) F B.L
      (S.getD j default) j t) = F.den * (B.labFac F (F.b.get j) * B.L.y x ^ F.b.get j) *
        aeval (B.L.y x) (B.farPol S j t 0) - aeval (B.L.y x) ((S.getD j default).ent.map
          (entPol (labGeo B.L F.D) F.U (B.L.U.get j).a (F.b.get j) t)).sum := by
    rw [mixPol, map_sub, map_mul, map_mul, map_pow, aeval_X, Block.farPol]
    simp only [eq_intCast, map_intCast]
    push_cast
    ring
  rw [h1 _ h0.ent, h.far.farRow_eq hx]
  simp only [h3, mul_sub, sum_sub_distrib]
  congr 1
  rw [LabData.fct, ← h2, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have h4 : (B.labFac F (F.b.get j) : ℝ) * B.L.y x ^ F.b.get j ≠ 0 := fun h5 => by
    rw [h5, zero_mul, zero_mul] at h2
    exact pow_ne_zero _ hQ h2.symm
  change _ * (_ * (_ * aeval (B.L.y x) (B.farPol S j t 0))) = _
  generalize (B.labFac F (F.b.get j) : ℝ) * B.L.y x ^ F.b.get j = W at h4 ⊢
  field_simp

/-! ### Limits -/

/-- **The limit of a component**, divided by a power of `x`, from the limits of its terms. -/
theorem tendsto_shape {L : LegData} (hQ : 0 < L.Q) (hR : 0 < L.R) {s a a' b T : ℕ} {K : ℝ}
    {P : ℕ → ℤ[X]} {f : ℝ → ℝ} (hf : ∀ x, 0 < x → f x = K * ((x ^ a')⁻¹ * x ^ b *
      ∑ t ∈ range T, fac s a t (L.y x) * aeval (L.y x) (P t))) (n : ℝ) {c : ℕ → ℝ}
    (hc : ∀ t < T, Tendsto (fun z => z ^ ((a' : ℝ) - b + n) * (fac s a t z * aeval z (P t)))
      (𝓝[>] 0) (𝓝 (c t))) :
    Tendsto (fun x => f x * x ^ (-n)) atTop
      (𝓝 (K * ((L.R / L.Q : ℝ) ^ ((a' : ℝ) - b + n) * ∑ t ∈ range T, c t))) := by
  have hQ' : (0 : ℝ) < L.Q := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < L.R := by exact_mod_cast hR
  have h1 := ((tendsto_finsetSum (range T) fun t ht =>
    (hc t (mem_range.1 ht)).comp (LegData.tendsto_y hQ hR)).const_mul
      ((L.R / L.Q : ℝ) ^ ((a' : ℝ) - b + n))).const_mul K
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h2 : (L.R / L.Q : ℝ) ^ ((a' : ℝ) - b + n) * L.y x ^ ((a' : ℝ) - b + n) =
      (x ^ a')⁻¹ * x ^ b * x ^ (-n) := by
    rw [← Real.mul_rpow (by positivity) (by rw [LegData.y]; positivity),
      show (L.R / L.Q : ℝ) * L.y x = x⁻¹ by rw [LegData.y]; field_simp,
      Real.inv_rpow hx.le, Real.rpow_add hx, Real.rpow_sub hx, mul_inv, Real.rpow_natCast,
      Real.rpow_natCast, inv_div, Real.rpow_neg hx.le, div_eq_inv_mul]
  rw [hf x hx]
  simp only [Function.comp_apply]
  rw [← mul_sum, ← mul_assoc (_ ^ _), h2]
  ring

/-- The terms of the component of the start function. -/
theorem Block.tendsto_term_start (B : Block) {P : ℤ[X]} {t : ℕ}
    (h4 : ∀ i < (B.firsts dec j₀ m v j₀ t 0).length,
      P.coeff i = (B.firsts dec j₀ m v j₀ t 0).getD i 0) :
    Tendsto (fun z => z ^ (((B.L.U.get j₀).a : ℝ) + m) * (fac B.s B.a t z * aeval z P)) (𝓝[>] 0)
      (𝓝 (if t = 0 then bif B.isStart j₀ m then (v : ℝ) else 0 else 0)) := by
  have h6 : (Nat.beq j₀ j₀ && Nat.beq 0 0) = true := by simp
  unfold Block.firsts at h4
  rw [h6] at h4
  simp only [Bool.cond_true] at h4
  by_cases h5 : t = 0 ∧ B.isStart j₀ m = true
  · obtain ⟨rfl, h5⟩ := h5
    obtain ⟨-, h7, h8⟩ := Block.isStart_iff.1 h5
    have h9 : (Nat.beq 0 0 && B.isStart j₀ m) = true := by simp [h5]
    rw [h9] at h4
    simp only [Bool.cond_true, List.length_append, List.length_replicate,
      List.length_singleton] at h4
    change ∀ i, i < B.a - ((B.L.U.get j₀).a + m) + 1 → _ =
      (List.replicate (B.a - ((B.L.U.get j₀).a + m)) (0 : ℤ) ++ [v]).getD i 0 at h4
    have h10 := tendsto_term_coeff (s := B.s) (a := B.a)
      (κ := B.a - ((B.L.U.get j₀).a + m)) (p := P)
      (e := (B.L.U.get j₀).a + (m : ℝ)) (fun k hk => by
        rw [h4 k (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simpa using hk), ← List.getD_eq_getElem?_getD,
          getD_replicate_zero]) (by rw [h7, Nat.cast_sub h8]; push_cast; ring)
    rw [h4 _ (Nat.lt_succ_self _), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)] at h10
    simpa [h5] using h10
  · have h9 : (Nat.beq t 0 && B.isStart j₀ m) = false := by
      rw [Bool.eq_false_iff]
      intro h'
      rw [Bool.and_eq_true] at h'
      exact h5 ⟨Nat.eq_of_beq_eq_true h'.1, h'.2⟩
    rw [h9] at h4
    simp only [Bool.cond_false, List.length_replicate, getD_replicate_zero] at h4
    have h10 : (if t = 0 then bif B.isStart j₀ m then (v : ℝ) else 0 else 0) = 0 := by
      split_ifs with h11
      · rw [Bool.eq_false_iff.2 fun h' => h5 ⟨h11, h'⟩]; rfl
      · rfl
    rw [h10]
    refine tendsto_term_zero (κ := zeros B.s B.a (B.L.U.get j₀).a m 1) h4 ?_
    have h11 := exponent_pos (s := B.s) (a := B.a) (a' := (B.L.U.get j₀).a) (p := m) one_pos
    push_cast at h11
    linarith

/-! ### One block -/

/-- The component `j` of the row of a block, minus the multiples of the equations. -/
def Block.labRow (B : Block) (F : LabData) (S : List Col) (ls : List (ℕ × ℕ × ℕ)) (x : ℝ)
    (j : Fin N) : ℝ :=
  B.farRow S (fun _ : Fin N => 0) x ⟨j, 0⟩ -
    ∑ e : Fin ls.length, F.om B x ls[e].1 * evp (eqCoef S ls[e].1 j) x

/-- A sum over the entries of a column as a sum over the list `ls`. -/
theorem sum_ent {f : ℕ → ℝ} (hn : (ls.map Prod.fst).Nodup) {n : ℕ} :
    ∀ {l : List (ℕ × List (List ℤ))}, incr l n = true →
      (∀ p ∈ l, f p.1 = 0 ∨ ∃ e ∈ ls, e.1 = p.1) →
      (l.map fun p => f p.1 * evp (p.2.getD 0 []) x).sum =
        ∑ e : Fin ls.length, f ls[e].1 * evp (entL ls[e].1 l) x := by
  intro l hl h
  simp only [← sum_entL _ x hl]
  clear hl
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih h2]
    congr 1
    simp only [mul_ite, mul_zero]
    by_cases h3 : ∃ e ∈ ls, e.1 = p.1
    · obtain ⟨e, he, h4⟩ := h3
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      rw [sum_eq_single (⟨i, hi⟩ : Fin ls.length)]
      · simp [h4]
      · intro b _ hb
        refine ite_eq_right fun h5 => hb (Fin.ext ?_)
        refine (hn.getElem_inj_iff (hi := by simp) (hj := by simpa using hi)).1 ?_
        simpa using h5.symm.trans h4.symm
      · simp
    · rw [h1.resolve_right h3, zero_mul]
      refine (sum_eq_zero fun e _ => ite_eq_right fun h4 => h3 ?_).symm
      exact ⟨ls[e], List.getElem_mem _, h4.symm⟩

variable (hS : incrs S = true) (hn : (ls.map Prod.fst).Nodup)

theorem Block.LabOk.labRow_eq (h : B.LabOk F N S dec j₀ m v ls) (hS : incrs S = true)
    (hn : (ls.map Prod.fst).Nodup) (hx : 0 < x) (j : Fin N) :
    B.labRow F S ls x j = F.fct B * ((x ^ (B.L.U.get j).a)⁻¹ * x ^ F.b.get j *
      ∑ t ∈ range B.L.es.length, fac B.s B.a t (B.L.y x) *
        aeval (B.L.y x) (mixPol (farGeo B.L) (labGeo B.L F.D) (B.labFac F) F B.L
          (S.getD j default) j t)) := by
  rw [← h.row_eq hx, Block.labRow]
  congr 1
  refine (sum_ent (f := F.om B x) hn (n := 0) ?_ fun p hp => ?_).symm
  · exact incrs_sound hS _ (getD_mem _ _ (j.2.trans_le h.far.len))
  · exact (h.supp _ (h.far.ent j p hp)).imp (fun h1 => LabData.om_eq_zero h1 B x) id

include hS hn

/-- The component of the start function. -/
theorem Block.LabOk.tendsto_start (h : B.LabOk F N S dec j₀ m v ls) {j : Fin N}
    (hj : (j : ℕ) = j₀) : Tendsto (fun x => B.labRow F S ls x j * x ^ (-(m : ℝ))) atTop
      (𝓝 (B.startVal j₀ m v : ℝ)) := by
  subst hj
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.far.Q_pos
  have hd : (F.den : ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  have h7 : Nat.beq (j : ℕ) j = true := Nat.beq_eq.mpr rfl
  by_cases hb : F.b.get j = 0
  · have h8 (t : ℕ) : B.labFirsts F dec j m v j t = B.firsts dec j m
        (F.den * (B.L.Q ^ (F.D - B.L.D) : ℕ) * v) j t 0 := by
      rw [Block.labFirsts, h7, hb]; rfl
    have key := tendsto_shape h.far.Q_pos h.far.R_pos (fun x hx => h.labRow_eq hS hn hx j) m
      fun t ht => by
        rw [hb, Nat.cast_zero, sub_zero]
        exact B.tendsto_term_start (h8 t ▸ (h.mix j j.2).coeff t ht)
    refine key.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [sum_ite_eq' _ 0, Block.startVal, LabData.fct]
    cases h5 : B.isStart j m
    · simp
    · rw [ite_eq_left (mem_range.2 (Block.isStart_iff.1 h5).1), hb, Nat.cast_zero, sub_zero]
      simp only [Bool.cond_true]
      obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le h.deg
      rw [← Nat.cast_add, Real.rpow_natCast, hd', Nat.add_sub_cancel_left, pow_add]
      push_cast
      field_simp
  · have h5 : B.isStart j m = false := h.start.resolve_left hb
    have h8 (t : ℕ) : B.labFirsts F dec j m v j t =
        List.replicate (zeros B.s (B.a + F.b.get j) (B.L.U.get j).a m 1) 0 := by
      rw [Block.labFirsts, h7, Bool.eq_false_iff.2 fun h' => hb (Nat.eq_of_beq_eq_true h')]
      rfl
    have key := tendsto_shape h.far.Q_pos h.far.R_pos (fun x hx => h.labRow_eq hS hn hx j) m
      (c := fun _ => 0) fun t ht => ?_
    · refine key.trans (le_of_eq (by simp [Block.startVal, h5]))
    · have h4 := (h.mix j j.2).coeff t ht
      simp only [h8, List.length_replicate, getD_replicate_zero] at h4
      refine tendsto_term_zero h4 ?_
      have h11 := exponent_pos (s := B.s) (a := B.a + F.b.get j) (a' := (B.L.U.get j).a) (p := m)
        one_pos
      push_cast at h11
      linarith

/-- The other components. -/
theorem Block.LabOk.tendsto_zero (h : B.LabOk F N S dec j₀ m v ls) {j : Fin N} (hj : (j : ℕ) ≠ j₀)
    (hq : 0 < (dec j 0).2) :
    Tendsto (fun x => B.labRow F S ls x j * x ^ (-growth (dec j 0))) atTop (𝓝 0) := by
  have key := tendsto_shape h.far.Q_pos h.far.R_pos (fun x hx => h.labRow_eq hS hn hx j)
    (growth (dec j 0)) (c := fun _ => 0) fun t ht => ?_
  · simpa using key
  · have h4 := (h.mix j j.2).coeff t ht
    have h6 : Nat.beq (j : ℕ) j₀ = false :=
      Bool.eq_false_iff.2 fun h' => hj (Nat.eq_of_beq_eq_true h')
    have h8 : B.labFirsts F dec j₀ m v j t = List.replicate
        (zeros B.s (B.a + F.b.get j) (B.L.U.get j).a (dec j 0).1 (dec j 0).2) 0 := by
      rw [Block.labFirsts, h6]; rfl
    simp only [h8, List.length_replicate, getD_replicate_zero] at h4
    refine tendsto_term_zero h4 ?_
    have h11 := exponent_pos (s := B.s) (a := B.a + F.b.get j) (a' := (B.L.U.get j).a)
      (p := (dec j 0).1) hq
    rw [growth]
    push_cast at h11 ⊢
    linarith

omit hS hn in
/-- The weights of the derivatives. -/
theorem Block.LabOk.tendsto_lead (h : B.LabOk F N S dec j₀ m v ls) {e : ℕ × ℕ × ℕ} (he : e ∈ ls)
    (hk : e.1 < N) (hq : 0 < e.2.2) :
    Tendsto (fun x => F.om B x e.1 * evp (eqLead S e.1) x * x ^ (-growth e.2)) atTop (𝓝 0) := by
  have h1 := h.lead e he hk
  have key := tendsto_shape h.far.Q_pos h.far.R_pos
    (fun x hx => LabData.om_mul h.far.Q_pos h.far.R_pos hx h1.q_le h1.len)
    (growth e.2) (c := fun _ => 0) fun t ht => ?_
  · exact key.trans (le_of_eq (by simp))
  · refine tendsto_term_zero (h1.coeff t ht) ?_
    have h11 := exponent_pos (s := B.s) (a := B.a + (F.U.get e.1).b) (a' := (F.U.get e.1).a)
      (p := e.2.1) hq
    rw [growth]
    push_cast at h11 ⊢
    linarith

omit hS hn

/-! ### All blocks -/

/-- **The functions `ω k`**, the sums over all blocks. -/
def labOm (Bs : List (((Block × ℕ) × ℤ) × LabData)) (x : ℝ) (k : ℕ) : ℝ :=
  (Bs.map fun B => B.2.om B.1.1.1 x k).sum

/-- The conditions on the blocks of the last leg, with the data of the functions `ω k`. -/
structure LabStart (Bs : List (((Block × ℕ) × ℤ) × LabData)) (N : ℕ) (S : List Col)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (ls : List (ℕ × ℕ × ℕ)) : Prop where
  ok : ∀ B ∈ Bs, B.1.1.1.LabOk B.2 N S dec j₀ m B.1.2 ls
  incr : incrs S = true
  nodup : (ls.map Prod.fst).Nodup
  lt : ∀ e ∈ ls, e.1 < N
  pos : ∀ e ∈ ls, 0 < e.2.2

variable {Bs : List (((Block × ℕ) × ℤ) × LabData)}

/-- The row of all blocks. -/
theorem sum_labRow (Bs : List (((Block × ℕ) × ℤ) × LabData)) (x : ℝ) (j : Fin N) :
    farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ : Fin N => 0) x ⟨j, 0⟩ -
      ∑ e : Fin ls.length, labOm Bs x ls[e].1 * evp (eqCoef S ls[e].1 j) x =
        (Bs.map fun B => B.1.1.1.labRow B.2 S ls x j).sum := by
  induction Bs with
  | nil => simp [farRow, labOm]
  | cons B Bs ih =>
    have h1 := farRow_cons (S := S) B.1 (Bs.map Prod.fst) x (⟨j, 0⟩ : Ord fun _ : Fin N => 0)
    rw [show ((B :: Bs).map Prod.fst) = B.1 :: Bs.map Prod.fst from rfl, h1,
      show ((B :: Bs).map fun B => B.1.1.1.labRow B.2 S ls x j).sum = B.1.1.1.labRow B.2 S ls x j +
        (Bs.map fun B => B.1.1.1.labRow B.2 S ls x j).sum from rfl, ← ih, Block.labRow]
    simp only [labOm, List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    ring

/-- A finite sum of functions with limits. -/
theorem tendsto_sum_map {α : Type*} {f : α → ℝ → ℝ} {c : α → ℝ} {g : ℝ → ℝ} : ∀ {l : List α},
    (∀ a ∈ l, Tendsto (fun x => f a x * g x) atTop (𝓝 (c a))) →
      Tendsto (fun x => (l.map fun a => f a x).sum * g x) atTop (𝓝 (l.map c).sum)
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact h1.add (tendsto_sum_map h2)

/-- A function which is smaller than a power is bounded by this power. -/
theorem exists_le_of_tendsto {f : ℝ → ℝ} {n : ℝ}
    (h : Tendsto (fun x => f x * x ^ (-n)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ x in atTop, |f x| ≤ C * x ^ n := by
  refine ⟨1, ?_⟩
  filter_upwards [h.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1), eventually_gt_atTop 0]
    with x hx hx0
  have h5 := Real.rpow_pos_of_pos hx0 n
  rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_neg hx0.le,
    ← div_eq_mul_inv, div_le_iff₀ h5] at hx

/-! ### The row as a list of weights -/

section Weights

variable {lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ}

/-- **The weights** of the functions and of the derivatives: the components of the row minus the
multiples of the equations, and `ω k * e k`. -/
def labWeights (Bs : List (((Block × ℕ) × ℤ) × LabData)) (S : List Col) (ls : List (ℕ × ℕ × ℕ))
    (lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ) (x : ℝ) : Fin N ⊕ Fin ls.length → ℝ :=
  Sum.elim (fun i => lam x ⟨i, 0⟩ -
      ∑ e : Fin ls.length, labOm Bs x ls[e].1 * evp (eqCoef S ls[e].1 i) x)
    fun e => labOm Bs x ls[e].1 * evp (eqLead S ls[e].1) x

/-- The coefficients of the derivatives as combinations of the functions. -/
def labRel (S : List Col) (ls : List (ℕ × ℕ × ℕ)) (x : ℝ) (e : Fin ls.length) (i : Fin N) : ℝ :=
  evp (eqCoef S ls[e].1 i) x / evp (eqLead S ls[e].1) x

/-- **The components of the row** from the weights, where the leading coefficients of the equations
in the list are not zero. -/
theorem labWeights_split (Bs : List (((Block × ℕ) × ℤ) × LabData))
    (lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ) {x : ℝ} (hx : ∀ e ∈ ls, evp (eqLead S e.1) x ≠ 0)
    (i : Fin N) : lam x ⟨i, 0⟩ = labWeights Bs S ls lam x (.inl i) +
      ∑ k, labWeights Bs S ls lam x (.inr k) * labRel S ls x k i := by
  simp only [labWeights, Sum.elim_inl, Sum.elim_inr, labRel]
  rw [eq_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have := hx _ (List.getElem_mem e.2)
  rw [Fin.getElem_fin]
  field_simp

variable (h : LabStart Bs N S dec j₀ m ls)
  (hl : ∀ᶠ x in atTop, lam x = farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ => 0) x)

include h hl

/-- **The weight of the start function**, which is `c₀ / x ^ m`. -/
theorem tendsto_labWeights_start {i : Fin N} (hi : (i : ℕ) = j₀) (c₀ : ℝ) :
    Tendsto (fun x => labWeights Bs S ls lam x (.inl i) * (c₀ / x ^ m)) atTop
      (𝓝 (startVal (Bs.map Prod.fst) j₀ m * c₀)) := by
  have h1 := tendsto_sum_map (g := fun x => x ^ (-(m : ℝ)))
    (f := fun B x => B.1.1.1.labRow B.2 S ls x i)
    fun B hB => (h.ok B hB).tendsto_start h.incr h.nodup hi
  have h2 : ((startVal (Bs.map Prod.fst) j₀ m : ℚ) : ℝ) =
      (Bs.map fun B => (B.1.1.1.startVal j₀ m B.1.2 : ℝ)).sum := by
    rw [startVal, List.map_map, Stored.cast_sum_map]; rfl
  rw [h2]
  refine (h1.mul_const c₀).congr' ?_
  filter_upwards [hl, eventually_gt_atTop 0] with x hx hx0
  rw [labWeights, Sum.elim_inl, hx, sum_labRow, Real.rpow_neg hx0.le, Real.rpow_natCast]
  ring

/-- **The growth of the other weights**: it is less than the decay of the functions and of the
derivatives. -/
theorem exists_labWeights_le (hd : ∀ i : Fin N, (i : ℕ) ≠ j₀ → 0 < (dec i 0).2) {i₀ : Fin N}
    (hi : (i₀ : ℕ) = j₀) (t : Fin N ⊕ Fin ls.length) (ht : t ≠ .inl i₀) :
    Sum.elim (fun i : Fin N => growth (dec i 0)) (fun e : Fin ls.length => growth ls[e].2) t <
        Sum.elim (fun i : Fin N => ((dec i 0).1 / (dec i 0).2 : ℝ))
          (fun e : Fin ls.length => (ls[e].2.1 / ls[e].2.2 : ℝ)) t ∧
      ∃ C : ℝ, ∀ᶠ x in atTop, |labWeights Bs S ls lam x t| ≤ C * x ^
        Sum.elim (fun i : Fin N => growth (dec i 0)) (fun e : Fin ls.length => growth ls[e].2)
          t := by
  rcases t with i | e
  · have h1 : (i : ℕ) ≠ j₀ := fun h1 => ht (congrArg Sum.inl (Fin.ext (h1.trans hi.symm)))
    refine ⟨growth_lt (hd i h1), exists_le_of_tendsto ?_⟩
    have h2 := tendsto_sum_map (g := fun x => x ^ (-growth (dec i 0))) (c := fun _ => 0)
      (f := fun B x => B.1.1.1.labRow B.2 S ls x i)
      fun B hB => (h.ok B hB).tendsto_zero h.incr h.nodup h1 (hd i h1)
    rw [List.map_const', List.sum_replicate, smul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hl] with x hx
    rw [labWeights, Sum.elim_inl, hx, sum_labRow]
    rfl
  · have he : ls[e] ∈ ls := List.getElem_mem _
    refine ⟨growth_lt (h.pos _ he), exists_le_of_tendsto ?_⟩
    have h2 := tendsto_sum_map (g := fun x => x ^ (-growth ls[e].2)) (c := fun _ => 0)
      (f := fun B x => B.2.om B.1.1.1 x ls[e].1 * evp (eqLead S ls[e].1) x)
      fun B hB => (h.ok B hB).tendsto_lead he (h.lt _ he) (h.pos _ he)
    rw [List.map_const', List.sum_replicate, smul_zero] at h2
    refine h2.congr fun x => ?_
    rw [List.sum_map_mul_right]
    rfl

end Weights

/-- **The value of the row at infinity.** The start function `s₀` is `c₀ / x ^ m`; each other
function `s` decays at least like `x ^ (-p / q)` with `(p, q) = dec s 0`. The function `H e` is the
derivative of the function with the number `ls[e].1`, given by its equation, and decays at least
like `x ^ (-p / q)` with `(p, q) = ls[e].2`. -/
theorem tendsto_start_far_labels (h : LabStart Bs N S dec j₀ m ls)
    {s₀ : Ord fun _ : Fin N => 0} (h1 : (s₀.1 : ℕ) = j₀)
    {G : ℝ → (Ord fun _ : Fin N => 0) → ℝ} {H : Fin ls.length → ℝ → ℝ} {c₀ : ℝ}
    (h0 : ∀ᶠ x in atTop, G x s₀ = c₀ / x ^ m)
    (hd : ∀ s : Ord fun _ : Fin N => 0, s ≠ s₀ → 0 < (dec s.1 0).2)
    (hG : ∀ s : Ord fun _ : Fin N => 0, s ≠ s₀ →
      ∃ C, ∀ᶠ x in atTop, |G x s| ≤ C * x ^ (-((dec s.1 0).1 / (dec s.1 0).2 : ℝ)))
    (he : ∀ e ∈ ls, ∀ᶠ x in atTop, evp (eqLead S e.1) x ≠ 0)
    (hH : ∀ e, ∀ᶠ x in atTop, H e x = ∑ s : Ord fun _ : Fin N => 0,
      evp (eqCoef S ls[e].1 s.1) x / evp (eqLead S ls[e].1) x * G x s)
    (hB : ∀ e : Fin ls.length,
      ∃ C, ∀ᶠ x in atTop, |H e x| ≤ C * x ^ (-(ls[e].2.1 / ls[e].2.2 : ℝ))) :
    Tendsto (fun x => farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ => 0) x ⬝ᵥ G x) atTop
      (𝓝 (startVal (Bs.map Prod.fst) j₀ m * c₀)) := by
  set lam := farRow ((Bs.map Prod.fst).map Prod.fst) S (fun _ : Fin N => 0) with hlam
  have hs (s : Ord fun _ : Fin N => 0) : s = ⟨s.1, 0⟩ := by
    obtain ⟨i, a, ha⟩ := s
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    rfl
  have hd' (i : Fin N) (hi : (i : ℕ) ≠ j₀) : (⟨i, 0⟩ : Ord fun _ : Fin N => 0) ≠ s₀ :=
    fun h2 => hi (h1 ▸ congrArg (fun s : Ord fun _ : Fin N => 0 => (s.1 : ℕ)) h2)
  have key := tendsto_start_of_growth (s₀ := (.inl s₀.1 : Fin N ⊕ Fin ls.length))
    (c := (startVal (Bs.map Prod.fst) j₀ m * c₀ : ℝ))
    (lam := labWeights Bs S ls lam)
    (G := fun x => Sum.elim (fun i => G x ⟨i, 0⟩) fun e => H e x) (θ := _) ?_ ?_
    (fun t ht => (exists_labWeights_le h (.of_forall fun x => rfl)
      (fun i hi => hd ⟨i, 0⟩ (hd' i hi)) h1 t ht).2)
    fun t ht => (exists_labWeights_le (lam := lam) h (.of_forall fun x => rfl)
      (fun i hi => hd ⟨i, 0⟩ (hd' i hi)) h1 t ht).1
  · refine key.congr' ?_
    have h2 : ∀ᶠ x in atTop, ∀ e : Fin ls.length, evp (eqLead S ls[e].1) x ≠ 0 :=
      eventually_all.2 fun e => he _ (List.getElem_mem _)
    filter_upwards [h2, eventually_all.2 hH] with x h3 h4
    have h5 (f : (Ord fun _ : Fin N => 0) → ℝ) : ∑ s, f s = ∑ i : Fin N, f ⟨i, 0⟩ := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => Fin.sum_univ_one fun a => f ⟨i, a⟩
    rw [dotProduct, dotProduct, Fintype.sum_sum_type, h5]
    simp only [Sum.elim_inl, Sum.elim_inr, h4, h5]
    have h6 (i : Fin N) := labWeights_split (S := S) (ls := ls) Bs lam (x := x) (fun e he' => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he'
      exact h3 ⟨k, hk⟩) i
    simp only [h6, add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by rw [labRel]; ring
  · refine (tendsto_labWeights_start (lam := lam) h (.of_forall fun x => rfl) h1 c₀).congr' ?_
    filter_upwards [h0] with x hx
    rw [Sum.elim_inl, ← hs, hx]
  · rintro (i | e) ht
    · exact hG ⟨i, 0⟩ fun h2 => ht (congrArg Sum.inl (congrArg Sigma.fst h2))
    · exact hB e

/-- **The conditions from the tests** of a stored row. The list `Ts` contains the functions `ω k`
for each block of the last leg. -/
theorem Stored.labStart {D : Stored} (h : FarChecks N D.cs D.far) (hS : incrs D.sys = true)
    (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true) (hls : lsTest N ls 0 = true)
    {l : List (ℕ × ℕ)} (Ts : List LabData) (h2 : ∀ B ∈ D.far.zip Ts, withCols 1 D.cs (fun S =>
      B.1.1.1.labTest B.2 N S m₁ m₂ (decOf l) j₀ m B.1.2 ls) = true) :
    LabStart (D.far.zip Ts) N D.sys (decOf l) j₀ m ls := by
  rw [withCols_eq] at h1
  obtain ⟨h3, h4⟩ := lsTest_sound hls
  refine ⟨fun B hB => ?_, hS, h4, fun e he => (h3 e he).2.1, fun e he => (h3 e he).2.2⟩
  have h5 := h2 B hB
  rw [withCols_eq] at h5
  exact Block.labTest_sound (h.sound B.1 (List.of_mem_zip hB).1).1 h1 h5

/-- The blocks of the last leg are those of the stored row. -/
theorem Stored.map_zip {D : Stored} {Ts : List LabData} (h : D.far.length = Ts.length) :
    (D.far.zip Ts).map Prod.fst = D.far := List.map_fst_zip h.le

/-! ### An example

The equations are `x * F₀' = -F₀` and `x ^ 2 * F₁' = F₀ - 2 * x * F₁`. The row is `x` for `F₀` and
`-2 * x ^ 2` for `F₁`. With `ω 1 = x` the components minus the multiples of the equation are zero,
and the weight of the derivative `F₁'` is `x ^ 3`. -/

namespace LabExample

/-- The equations. -/
def sys : List Col := [⟨[[0, 1]], [(0, [[-1]]), (1, [[1]])]⟩, ⟨[[0, 0, 1]], [(1, [[0, -2]])]⟩]

/-- The row. The multipliers are `1` and `-2`. -/
def blk : Block where
  P := 0
  s := 0
  a := 2
  L := { w := 32, v := 8, M := 1, T := 0, n := 0, D := 2, C := 0, R := 1, Q := 1, h := 1, s := -2,
         s' := 2, σ := [(8, 1, 0)], es := [(0, 0)],
         U := .node 1 (.leaf ⟨1, 2, [0], 1, 130⟩) (.leaf ⟨0, 2, [0], 1, 127⟩) }

/-- The function `ω 1`, times `den`. -/
def fn (den : ℕ) (c : ℤ) : LabData where
  den := den
  V := 8
  w := 32
  D := 2
  b := .leaf 0
  U := .node 1 (.leaf ⟨0, 0, 0, []⟩) (.leaf ⟨0, 1, 1, [[c]]⟩)

/-- The test, if the derivative decays more than like `x ^ (-p)`. No function is a start function,
and all components must tend to zero. -/
def run (F : LabData) (p : ℕ) : Bool :=
  blk.labTest F 2 sys 1 2 (fun _ _ => (0, 1)) 2 0 0 [(1, p, 1)]

example : sumTest sys 1 2 = true := by decide +kernel
example : run (fn 1 1) 4 = true := by decide +kernel
example : run (fn 3 3) 4 = true := by decide +kernel
example : run { fn 1 1 with b := .node 2 (.leaf 1) (.leaf 0), D := 3 } 4 = true := by decide +kernel
example : run (fn 1 1) 3 = false := by decide +kernel
example : run (fn 1 (-1)) 4 = false := by decide +kernel
example : run (fn 3 1) 4 = false := by decide +kernel
example : run { fn 1 2 with b := .node 2 (.leaf 1) (.leaf 0), D := 3 } 4 = false := by
  decide +kernel

end LabExample

end

end QED.FourLoop.Passage.Leg
