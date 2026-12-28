/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLow
public import QED.FourLoop.Passage.RowStart
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The row at infinity

On the last leg the row is a sum of blocks: polynomials in `z = Q / (R x)`, times powers of `√z`, of
`log z` and of `1 / z`. The first coefficients of these polynomials decide how fast a component of
the row grows. The test `startTest` computes for each component how many coefficients have to
vanish, and compares the first coefficients with zero. For one component, the one of the start
function, the coefficient at `x ^ m` is given and need not be zero.

* `Block.FarOk.farRow_eq`: a block of the row in terms of the polynomials `rowPol`;
* `tendsto_farRow_start`: the limit of the component of the start function, divided by `x ^ m`;
* `exists_farRow_le`: the bound for the growth of all other components;
* `tendsto_start_far`: the value of the row on the functions at infinity;
* `tendsto_weights_start`, `exists_weights_le`: the same for the row as a list of weights.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col} {B : Block} {x : ℝ}

/-! ### One term -/

/-- A term of the row, times a power of the variable, if the first coefficients vanish. -/
theorem rpow_mul_fac {s a t κ : ℕ} {p q : ℤ[X]} (hp : p = X ^ κ * q) (e : ℝ) {z : ℝ} (hz : 0 < z) :
    z ^ e * (fac s a t z * aeval z p) =
      z ^ (e + s / 2 - a + κ) * Real.log z ^ t * aeval z q := by
  have h1 : √z ^ s = z ^ ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    congr 1; ring
  rw [hp, fac, abs_of_pos hz, h1, map_mul, map_pow, aeval_X, Real.rpow_add hz, Real.rpow_sub hz,
    Real.rpow_add hz, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- A term tends to zero if its power of the variable is positive. -/
theorem tendsto_term_zero {s a t κ : ℕ} {p : ℤ[X]} (hp : ∀ k < κ, p.coeff k = 0) {e : ℝ}
    (he : 0 < e + s / 2 - a + κ) :
    Tendsto (fun z => z ^ e * (fac s a t z * aeval z p)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.2 hp
  set δ := e + s / 2 - a + κ
  have h1 : Tendsto (fun z : ℝ => aeval z q) (𝓝[>] 0) (𝓝 (aeval 0 q)) :=
    (q.continuous_aeval.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => z ^ δ * Real.log z ^ t) (𝓝[>] 0) (𝓝 0) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h3 := (Real.continuousAt_rpow_const 0 δ (.inr he.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [Real.zero_rpow he.ne'] at h3
      simpa using h3
    · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have h3 := (tendsto_log_mul_rpow_nhdsGT_zero (div_pos he ht')).pow t
      rw [zero_pow ht.ne'] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mul_pow, ← Real.rpow_natCast (z ^ (δ / t)), ← Real.rpow_mul (le_of_lt hz),
        div_mul_cancel₀ _ ht'.ne', mul_comm]
  have h3 := h2.mul h1
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rpow_mul_fac hq e hz).symm

/-- A term without logarithm tends to its first coefficient if its power of the variable is zero. -/
theorem tendsto_term_coeff {s a κ : ℕ} {p : ℤ[X]} (hp : ∀ k < κ, p.coeff k = 0) {e : ℝ}
    (he : e + s / 2 - a + κ = 0) :
    Tendsto (fun z => z ^ e * (fac s a 0 z * aeval z p)) (𝓝[>] 0) (𝓝 (p.coeff κ)) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.2 hp
  have h1 : Tendsto (fun z : ℝ => aeval z q) (𝓝[>] 0) (𝓝 (aeval 0 q)) :=
    (q.continuous_aeval.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : aeval (0 : ℝ) q = p.coeff κ := by
    have h3 : p.coeff κ = q.coeff 0 := by simpa [hq] using coeff_X_pow_mul q κ 0
    rw [h3, ← coeff_zero_eq_aeval_zero' q]
    simp
  rw [← h2]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [rpow_mul_fac hq e hz, he]
  simp

/-! ### One block -/

/-- The polynomials of the row on the last leg. -/
def Block.farPol (B : Block) (S : List Col) (j t b : ℕ) : ℤ[X] :=
  rowPol (farGeo B.L) B.L.wide B.L.u (S.getD j default) j t b

/-- **A block of the row** on the last leg, in terms of its polynomials. -/
theorem Block.FarOk.farRow_eq (h : B.FarOk S o) (hx : 0 < x) (s : Ord o) : B.farRow S o x s =
    (2 ^ B.P)⁻¹ * (B.L.Q ^ B.L.D : ℝ)⁻¹ * ((x ^ (B.L.U.get s.1).a)⁻¹ *
      ∑ t ∈ range B.L.es.length, fac B.s B.a t (B.L.y x) *
        aeval (B.L.y x) (B.farPol S s.1 t s.2)) := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  have hok := farTest_sound h1 h2 s.1 (s.1.2.trans_le h.len)
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hx' := hx.ne'
  have he (l : List ℤ) (hl : l ∈ (S.getD s.1 default).e) : aeval (B.L.y x)
      ((farGeo B.L).e B.L.wide s.1 l) = B.L.Q ^ B.L.D *
        (x ^ (B.L.U.get s.1).a * (x ^ (B.L.U.get s.1).q)⁻¹ * evp l x) := by
    have h3 : x ^ (B.L.D + (B.L.U.get s.1).a - (B.L.U.get s.1).q) / x ^ B.L.D =
        x ^ (B.L.U.get s.1).a * (x ^ (B.L.U.get s.1).q)⁻¹ := by
      have := h.noExp s.1
      rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
      congr 1; omega
    rw [Geo.e, wide_a, wide_q, ← h3]
    exact aeval_farGeo (hok.len_e l hl) h.R_pos hx'
  have h4 (t : ℕ) : aeval (B.L.y x) (B.farPol S s.1 t s.2) =
      ∑ n ∈ range (S.getD s.1 default).e.length, aeval (B.L.y x) (B.L.u s.1 t (s.2 + n)) *
        (B.L.Q ^ B.L.D * (x ^ (B.L.U.get s.1).a * (x ^ (B.L.U.get s.1).q)⁻¹ *
          evp ((S.getD s.1 default).e.getD n []) x)) := by
    rw [Block.farPol, rowPol, map_sum]
    exact sum_congr rfl fun n hn => by rw [map_mul, he _ (getD_mem _ _ (mem_range.1 hn))]
  simp only [h4, mul_sum]
  rw [sum_comm, Block.farRow, rowE]
  refine sum_congr rfl fun n _ => ?_
  rw [Block.nu, LegData.val, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  field_simp

/-- The variable of the last leg tends to zero. -/
theorem LegData.tendsto_y {L : LegData} (hQ : 0 < L.Q) (hR : 0 < L.R) :
    Tendsto L.y atTop (𝓝[>] 0) := by
  have hQ : (0 : ℝ) < L.Q := by exact_mod_cast hQ
  have hR : (0 : ℝ) < L.R := by exact_mod_cast hR
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact Set.mem_Ioi.2 (by rw [LegData.y]; positivity)

/-- **The limit of a block**, divided by a power of `x`, from the limits of its terms. -/
theorem Block.FarOk.tendsto_farRow (h : B.FarOk S o) (s : Ord o) (n : ℝ) {c : ℕ → ℝ}
    (hc : ∀ t < B.L.es.length, Tendsto (fun z => z ^ ((B.L.U.get s.1).a + n) *
      (fac B.s B.a t z * aeval z (B.farPol S s.1 t s.2))) (𝓝[>] 0) (𝓝 (c t))) :
    Tendsto (fun x => B.farRow S o x s * x ^ (-n)) atTop (𝓝 ((2 ^ B.P)⁻¹ * (B.L.Q ^ B.L.D : ℝ)⁻¹ *
      ((B.L.R / B.L.Q : ℝ) ^ ((B.L.U.get s.1).a + n) * ∑ t ∈ range B.L.es.length, c t))) := by
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have h1 := ((tendsto_finsetSum (range B.L.es.length) fun t ht =>
    (hc t (mem_range.1 ht)).comp (LegData.tendsto_y h.Q_pos h.R_pos)).const_mul
      ((B.L.R / B.L.Q : ℝ) ^ ((B.L.U.get s.1).a + n))).const_mul
        ((2 ^ B.P)⁻¹ * (B.L.Q ^ B.L.D : ℝ)⁻¹)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h2 : (B.L.R / B.L.Q : ℝ) ^ ((B.L.U.get s.1).a + n) * B.L.y x ^ ((B.L.U.get s.1).a + n) =
      (x ^ (B.L.U.get s.1).a)⁻¹ * x ^ (-n) := by
    rw [← Real.mul_rpow (by positivity) (by rw [LegData.y]; positivity),
      show (B.L.R / B.L.Q : ℝ) * B.L.y x = x⁻¹ by rw [LegData.y]; field_simp,
      Real.inv_rpow hx.le, Real.rpow_add hx, mul_inv, Real.rpow_natCast, Real.rpow_neg hx.le]
  rw [h.farRow_eq hx]
  simp only [Function.comp_apply]
  rw [← mul_sum, ← mul_assoc (_ ^ _), h2]
  ring

/-! ### The test -/

/-- The number of the first coefficients which have to vanish, so that a term with the powers `s`,
`a` and the exponent `a'` of the function grows less than `x ^ (p / q)`. -/
def zeros (s a a' p q : ℕ) : ℕ :=
  bif Nat.blt (Nat.mul (Nat.mul 2 q) a)
    (Nat.add (Nat.mul 2 p) (Nat.mul q (Nat.add s (Nat.mul 2 a'))))
  then 0
  else Nat.succ (Nat.div (Nat.sub (Nat.mul (Nat.mul 2 q) a)
    (Nat.add (Nat.mul 2 p) (Nat.mul q (Nat.add s (Nat.mul 2 a'))))) (Nat.mul 2 q))

theorem lt_zeros {s a a' p q : ℕ} (hq : 0 < q) :
    2 * q * a < 2 * p + q * (s + 2 * a') + 2 * q * zeros s a a' p q := by
  unfold zeros
  change _ < _ + 2 * q * (bif Nat.blt (2 * q * a) (2 * p + q * (s + 2 * a')) then 0
    else (2 * q * a - (2 * p + q * (s + 2 * a'))) / (2 * q) + 1)
  by_cases h : 2 * q * a < 2 * p + q * (s + 2 * a')
  · rw [Nat.blt_eq.mpr h]; exact h
  · rw [Bool.eq_false_iff.2 fun h' => h (Nat.blt_eq.mp h')]
    have := Nat.lt_mul_div_succ (2 * q * a - (2 * p + q * (s + 2 * a'))) (by omega : 0 < 2 * q)
    simp only [Bool.cond_false]
    omega

/-- In the block the component of the start function has the power `x ^ m`, without a logarithm. -/
def Block.isStart (B : Block) (j m : ℕ) : Bool :=
  and (Nat.blt 0 B.L.es.length) (and (Nat.beq B.s 0) (Nat.ble (Nat.add (B.L.U.get j).a m) B.a))

theorem Block.isStart_iff {B : Block} {j m : ℕ} : B.isStart j m = true ↔
    0 < B.L.es.length ∧ B.s = 0 ∧ (B.L.U.get j).a + m ≤ B.a := by
  rw [Block.isStart, Bool.and_eq_true, Bool.and_eq_true]
  exact and_congr Nat.blt_eq.to_iff (and_congr Nat.beq_eq.to_iff Nat.ble_eq.to_iff)

/-- The first coefficients of the polynomials of a block. The component `s` of the row must grow
less than `x ^ (p / q)` with `(p, q) = dec s`. The start function has the number `j₀`; its component
for the order `0` is `v x ^ m`, up to smaller terms and a common factor. -/
def Block.firsts (B : Block) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) (j t b : ℕ) : List ℤ :=
  bif and (Nat.beq j j₀) (Nat.beq b 0) then
    bif and (Nat.beq t 0) (B.isStart j m) then
      List.replicate (Nat.sub B.a (Nat.add (B.L.U.get j).a m)) 0 ++ [v]
    else List.replicate (zeros B.s B.a (B.L.U.get j).a m 1) 0
  else List.replicate (zeros B.s B.a (B.L.U.get j).a (dec j b).1 (dec j b).2) 0

/-- **The test of a block at infinity.** -/
def Block.startTest (B : Block) (S : List Col) (m₁ : ℕ) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) (v : ℤ) :
    Bool :=
  bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X =>
  lowTest S B.L m₁ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k)) (B.firsts dec j₀ m v)

variable {dec : ℕ → ℕ → ℕ × ℕ} {j₀ m : ℕ} {v : ℤ} {m₁ : ℕ}

theorem Block.FarOk.coeff_farPol {m₂ : ℕ} (h : B.FarOk S o) (hS : sumTest S m₁ m₂ = true)
    (ht : B.startTest S m₁ dec j₀ m v = true) (s : Ord o) {t : ℕ} (h1 : t < B.L.es.length) {i : ℕ}
    (hi : i < (B.firsts dec j₀ m v s.1 t s.2).length) :
    (B.farPol S s.1 t s.2).coeff i = (B.firsts dec j₀ m v s.1 t s.2).getD i 0 := by
  rw [Block.startTest, bindN_eq] at ht
  have hy : MulLe (C (B.L.R : ℤ) * X) B.L.R := by simpa using (MulLe.C (B.L.R : ℤ)).mul MulLe.X
  refine lowTest_sound (G := farGeo B.L) rfl (fun k _ => ?_) (fun k hk => ?_) hS ht s.1
    (s.1.2.trans_le h.len) t h1 s.2 (by rw [h.ord]; exact s.2.2) i hi
  · simp [farGeo]
  · refine ((hy.pow (B.L.D - k)).mul (MulLe.C ((B.L.Q : ℤ) ^ k))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc _ ≤ max B.L.R B.L.Q ^ (B.L.D - k) * max B.L.R B.L.Q ^ k := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max B.L.R B.L.Q ^ B.L.D := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ = _ := rfl

theorem getD_replicate_zero (n i : ℕ) : (List.replicate n (0 : ℤ)).getD i 0 = 0 := by
  by_cases h : i < n
  · rw [getD_of_lt 0 _ (by simpa using h), List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

/-- The exponent of a term is smaller than `p / q - 1 / (4 q)`. -/
theorem exponent_pos {s a a' p q : ℕ} (hq : 0 < q) :
    0 < ((a' : ℝ) + ((p : ℝ) / q - 1 / (4 * q))) + s / 2 - a + zeros s a a' p q := by
  have h1 : 2 * q * a + 1 ≤ 2 * p + q * (s + 2 * a') + 2 * q * zeros s a a' p q := lt_zeros hq
  have h2 : (2 * q * a + 1 : ℝ) ≤ 2 * p + q * (s + 2 * a') + 2 * q * zeros s a a' p q := by
    exact_mod_cast h1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : ((a' : ℝ) + ((p : ℝ) / q - 1 / (4 * q))) + s / 2 - a + zeros s a a' p q =
      (2 * p + q * (s + 2 * a') + 2 * q * zeros s a a' p q - 2 * q * a - 1 / 2) / (2 * q) := by
    field_simp; ring
  rw [h3]
  exact div_pos (by linarith) (by linarith)

/-- The weight of the start function in a block. -/
def Block.startVal (B : Block) (j₀ m : ℕ) (v : ℤ) : ℚ :=
  bif B.isStart j₀ m then
    v * (B.L.R / B.L.Q) ^ ((B.L.U.get j₀).a + m) / (2 ^ B.P * B.L.Q ^ B.L.D) else 0

/-- **The component of the start function** in a block. -/
theorem Block.FarOk.tendsto_start {m₂ : ℕ} (h : B.FarOk S o) (hS : sumTest S m₁ m₂ = true)
    (ht : B.startTest S m₁ dec j₀ m v = true) {s : Ord o} (h1 : (s.1 : ℕ) = j₀)
    (h2 : (s.2 : ℕ) = 0) :
    Tendsto (fun x => B.farRow S o x s * x ^ (-(m : ℝ))) atTop (𝓝 (B.startVal j₀ m v : ℝ)) := by
  subst h1
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have key := h.tendsto_farRow s m
    (c := fun t => if t = 0 then bif B.isStart s.1 m then (v : ℝ) else 0 else 0) fun t h3 => ?_
  · refine key.trans (le_of_eq (congrArg 𝓝 ?_))
    rw [sum_ite_eq' _ 0, Block.startVal]
    cases h5 : B.isStart s.1 m
    · simp
    · rw [ite_eq_left (mem_range.2 (Block.isStart_iff.1 h5).1)]
      simp only [Bool.cond_true]
      rw [← Nat.cast_add, Real.rpow_natCast]
      push_cast
      field_simp
  · have h4 := fun i => h.coeff_farPol hS ht s h3 (i := i)
    have h6 : (Nat.beq (s.1 : ℕ) s.1 && Nat.beq (s.2 : ℕ) 0) = true := by simp [h2]
    unfold Block.firsts at h4
    rw [h6] at h4
    simp only [Bool.cond_true] at h4
    by_cases h5 : t = 0 ∧ B.isStart s.1 m = true
    · obtain ⟨rfl, h5⟩ := h5
      obtain ⟨-, h7, h8⟩ := Block.isStart_iff.1 h5
      have h9 : (Nat.beq 0 0 && B.isStart s.1 m) = true := by simp [h5]
      rw [h9] at h4
      simp only [Bool.cond_true, List.length_append, List.length_replicate,
        List.length_singleton] at h4
      change ∀ i, i < B.a - ((B.L.U.get s.1).a + m) + 1 → _ =
        (List.replicate (B.a - ((B.L.U.get s.1).a + m)) (0 : ℤ) ++ [v]).getD i 0 at h4
      have h10 := tendsto_term_coeff (s := B.s) (a := B.a)
        (κ := B.a - ((B.L.U.get s.1).a + m)) (p := B.farPol S s.1 0 s.2)
        (e := (B.L.U.get s.1).a + (m : ℝ)) (fun k hk => by
          rw [h4 k (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simpa using hk), ← List.getD_eq_getElem?_getD,
            getD_replicate_zero]) (by rw [h7, Nat.cast_sub h8]; push_cast; ring)
      rw [h4 _ (Nat.lt_succ_self _), List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)] at h10
      simpa [h5] using h10
    · have h9 : (Nat.beq t 0 && B.isStart s.1 m) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        rw [Bool.and_eq_true] at h'
        exact h5 ⟨Nat.eq_of_beq_eq_true h'.1, h'.2⟩
      rw [h9] at h4
      simp only [Bool.cond_false, List.length_replicate, getD_replicate_zero] at h4
      have h10 : (if t = 0 then bif B.isStart s.1 m then (v : ℝ) else 0 else 0) = 0 := by
        split_ifs with h11
        · rw [Bool.eq_false_iff.2 fun h' => h5 ⟨h11, h'⟩]; rfl
        · rfl
      rw [h10]
      refine tendsto_term_zero (κ := zeros B.s B.a (B.L.U.get s.1).a m 1) h4 ?_
      have h11 := exponent_pos (s := B.s) (a := B.a) (a' := (B.L.U.get s.1).a) (p := m) one_pos
      push_cast at h11
      linarith

/-- The growth of a component, a little less than `x ^ (p / q)`. -/
def growth (pq : ℕ × ℕ) : ℝ := (pq.1 : ℝ) / pq.2 - 1 / (4 * pq.2)

theorem growth_lt {pq : ℕ × ℕ} (h : 0 < pq.2) : growth pq < (pq.1 : ℝ) / pq.2 := by
  have h : (0 : ℝ) < pq.2 := by exact_mod_cast h
  exact sub_lt_self _ (by positivity)

/-- **The other components** in a block. -/
theorem Block.FarOk.tendsto_zero {m₂ : ℕ} (h : B.FarOk S o) (hS : sumTest S m₁ m₂ = true)
    (ht : B.startTest S m₁ dec j₀ m v = true) {s : Ord o} (h1 : ¬((s.1 : ℕ) = j₀ ∧ (s.2 : ℕ) = 0))
    (h2 : 0 < (dec s.1 s.2).2) :
    Tendsto (fun x => B.farRow S o x s * x ^ (-growth (dec s.1 s.2))) atTop (𝓝 0) := by
  have key := h.tendsto_farRow s (growth (dec s.1 s.2)) (c := fun _ => 0) fun t h3 => ?_
  · simpa using key
  · have h4 := fun i => h.coeff_farPol hS ht s h3 (i := i)
    have h6 : (Nat.beq (s.1 : ℕ) j₀ && Nat.beq (s.2 : ℕ) 0) = false := by
      rw [Bool.eq_false_iff]
      intro h'
      rw [Bool.and_eq_true] at h'
      exact h1 ⟨Nat.eq_of_beq_eq_true h'.1, Nat.eq_of_beq_eq_true h'.2⟩
    unfold Block.firsts at h4
    rw [h6] at h4
    simp only [Bool.cond_false, List.length_replicate, getD_replicate_zero] at h4
    exact tendsto_term_zero h4 (exponent_pos h2)

/-! ### The row -/

/-- The conditions on the blocks of the last leg. Each block comes with the number `A` of
`Block.FarPow` and with the coefficient for the start function. -/
structure StartOk (Bs : List ((Block × ℕ) × ℤ)) (S : List Col) (o : Fin N → ℕ)
    (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ) : Prop where
  ok : ∀ B ∈ Bs, B.1.1.FarOk S o
  test : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ ∀ B ∈ Bs, B.1.1.startTest S m₁ dec j₀ m B.2 = true

/-- The weight of the start function at infinity. -/
def startVal (Bs : List ((Block × ℕ) × ℤ)) (j₀ m : ℕ) : ℚ :=
  (Bs.map fun B => B.1.1.startVal j₀ m B.2).sum

theorem farRow_cons (B : (Block × ℕ) × ℤ) (Bs : List ((Block × ℕ) × ℤ)) (x : ℝ) (s : Ord o) :
    farRow ((B :: Bs).map Prod.fst) S o x s =
      B.1.1.farRow S o x s + farRow (Bs.map Prod.fst) S o x s := by
  simp [farRow]

/-- **The component of the start function**: divided by `x ^ m` it has a limit. -/
theorem tendsto_farRow_start {Bs : List ((Block × ℕ) × ℤ)} (h : StartOk Bs S o dec j₀ m)
    {s : Ord o} (h1 : (s.1 : ℕ) = j₀) (h2 : (s.2 : ℕ) = 0) :
    Tendsto (fun x => farRow (Bs.map Prod.fst) S o x s * x ^ (-(m : ℝ))) atTop
      (𝓝 (startVal Bs j₀ m : ℝ)) := by
  obtain ⟨h3, m₁, m₂, hS, h4⟩ := h
  induction Bs with
  | nil => simp [farRow, startVal]
  | cons B Bs ih =>
    obtain ⟨h5, h6⟩ := List.forall_mem_cons.1 h3
    obtain ⟨h7, h8⟩ := List.forall_mem_cons.1 h4
    have h9 := (h5.tendsto_start hS h7 h1 h2).add (ih h6 h8)
    rw [← Rat.cast_add] at h9
    refine (h9.congr fun x => ?_).trans (le_of_eq (by simp [startVal]))
    rw [farRow_cons, add_mul]

/-- **The growth of the other components.** -/
theorem exists_farRow_le {Bs : List ((Block × ℕ) × ℤ)} (h : StartOk Bs S o dec j₀ m)
    {s : Ord o} (h1 : ¬((s.1 : ℕ) = j₀ ∧ (s.2 : ℕ) = 0)) (h2 : 0 < (dec s.1 s.2).2) :
    ∃ C : ℝ, ∀ᶠ x in atTop,
      |farRow (Bs.map Prod.fst) S o x s| ≤ C * x ^ growth (dec s.1 s.2) := by
  obtain ⟨h3, m₁, m₂, hS, h4⟩ := h
  have key : Tendsto (fun x => farRow (Bs.map Prod.fst) S o x s * x ^ (-growth (dec s.1 s.2)))
      atTop (𝓝 0) := by
    induction Bs with
    | nil => simp [farRow]
    | cons B Bs ih =>
      obtain ⟨h5, h6⟩ := List.forall_mem_cons.1 h3
      obtain ⟨h7, h8⟩ := List.forall_mem_cons.1 h4
      have h9 := (h5.tendsto_zero hS h7 h1 h2).add (ih h6 h8)
      rw [add_zero] at h9
      exact h9.congr fun x => by rw [farRow_cons, add_mul]
  refine ⟨1, ?_⟩
  filter_upwards [key.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1), eventually_gt_atTop 0]
    with x hx hx0
  have h5 := Real.rpow_pos_of_pos hx0 (growth (dec s.1 s.2))
  rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_neg hx0.le,
    ← div_eq_mul_inv, div_le_iff₀ h5] at hx

/-- **The value of the row at infinity.** The start function `s₀` is `c₀ / x ^ m`; each other
function `s` decays at least like `x ^ (-p / q)` with `(p, q) = dec s`. -/
theorem tendsto_start_far {Bs : List ((Block × ℕ) × ℤ)} (h : StartOk Bs S o dec j₀ m)
    {s₀ : Ord o} (h1 : (s₀.1 : ℕ) = j₀) (h2 : (s₀.2 : ℕ) = 0) {G : ℝ → Ord o → ℝ} {c₀ : ℝ}
    (h0 : ∀ᶠ x in atTop, G x s₀ = c₀ / x ^ m) (hd : ∀ s : Ord o, s ≠ s₀ → 0 < (dec s.1 s.2).2)
    (hG : ∀ s : Ord o, s ≠ s₀ →
      ∃ C, ∀ᶠ x in atTop, |G x s| ≤ C * x ^ (-((dec s.1 s.2).1 / (dec s.1 s.2).2 : ℝ))) :
    Tendsto (fun x => farRow (Bs.map Prod.fst) S o x ⬝ᵥ G x) atTop
      (𝓝 (startVal Bs j₀ m * c₀)) := by
  refine tendsto_start_of_growth (s₀ := s₀) (n := fun s => growth (dec s.1 s.2)) ?_ hG
    (fun s hs => exists_farRow_le h (fun h3 => hs ?_) (hd s hs)) fun s hs => growth_lt (hd s hs)
  · refine ((tendsto_farRow_start h h1 h2).mul_const c₀).congr' ?_
    filter_upwards [h0, eventually_gt_atTop 0] with x hx hx0
    rw [hx, Real.rpow_neg hx0.le, Real.rpow_natCast]
    ring
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := s
    obtain ⟨⟨a', ha'⟩, b', hb'⟩ := s₀
    obtain rfl : a = a' := h3.1.trans h1.symm
    obtain rfl : b = b' := h3.2.trans h2.symm
    rfl

/-! ### The row as a list of weights

For the order `0` only, in the form in which the assembly of the number uses the row at infinity: as
weights of the functions and of further labels. The weights of the further labels are zero here. -/

section Weights

variable {E : Type} {Bs : List ((Block × ℕ) × ℤ)} {lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ}

/-- The components of the row, and zero for further labels. -/
def weights (E : Type) (lam : ℝ → Ord (fun _ : Fin N => 0) → ℝ) (x : ℝ) : Fin N ⊕ E → ℝ :=
  Sum.elim (fun i => lam x ⟨i, 0⟩) fun _ => 0

theorem weights_split [Fintype E] (r : E → Fin N → ℝ) (x : ℝ) (i : Fin N) :
    lam x ⟨i, 0⟩ = weights E lam x (.inl i) + ∑ k, weights E lam x (.inr k) * r k i := by
  simp [weights]

/-- **The weight of the start function**, which is `c₀ / x ^ m`. -/
theorem tendsto_weights_start (h : StartOk Bs S (fun _ : Fin N => 0) dec j₀ m)
    (hl : ∀ᶠ x in atTop, lam x = farRow (Bs.map Prod.fst) S (fun _ => 0) x) {i : Fin N}
    (hi : (i : ℕ) = j₀) (c₀ : ℝ) : Tendsto (fun x => weights E lam x (.inl i) * (c₀ / x ^ m)) atTop
      (𝓝 (startVal Bs j₀ m * c₀)) := by
  refine ((tendsto_farRow_start h (s := ⟨i, 0⟩) hi rfl).mul_const c₀).congr' ?_
  filter_upwards [hl, eventually_gt_atTop 0] with x hx hx0
  rw [weights, Sum.elim_inl, hx, Real.rpow_neg hx0.le, Real.rpow_natCast]
  ring

/-- **The growth of the other weights.** -/
theorem exists_weights_le (h : StartOk Bs S (fun _ : Fin N => 0) dec j₀ m)
    (hl : ∀ᶠ x in atTop, lam x = farRow (Bs.map Prod.fst) S (fun _ => 0) x)
    (hd : ∀ i : Fin N, (i : ℕ) ≠ j₀ → 0 < (dec i 0).2) {i₀ : Fin N} (hi : (i₀ : ℕ) = j₀)
    (θ : E → ℝ) (t : Fin N ⊕ E) (ht : t ≠ .inl i₀) :
    Sum.elim (fun i : Fin N => growth (dec i 0)) (fun k => θ k - 1) t <
        Sum.elim (fun i : Fin N => ((dec i 0).1 / (dec i 0).2 : ℝ)) θ t ∧
      ∃ C : ℝ, ∀ᶠ x in atTop, |weights E lam x t| ≤
        C * x ^ Sum.elim (fun i : Fin N => growth (dec i 0)) (fun k => θ k - 1) t := by
  rcases t with i | k
  · have h1 : (i : ℕ) ≠ j₀ := fun h1 => ht (congrArg Sum.inl (Fin.ext (h1.trans hi.symm)))
    refine ⟨growth_lt (hd i h1), ?_⟩
    obtain ⟨C, hC⟩ := exists_farRow_le h (s := ⟨i, 0⟩) (fun h2 => h1 h2.1) (hd i h1)
    refine ⟨C, ?_⟩
    filter_upwards [hC, hl] with x h2 h3
    rw [weights, Sum.elim_inl, h3]
    exact h2
  · exact ⟨sub_one_lt _, 0, .of_forall fun x => by simp [weights]⟩

end Weights

end

end QED.FourLoop.Passage.Leg
