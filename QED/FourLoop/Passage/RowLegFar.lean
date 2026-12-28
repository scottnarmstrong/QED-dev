/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegFin

/-!
# The row on the last leg

On the last leg, `x ≥ Q / R`, the row is given by polynomials in `z = Q / (R x)`, with powers of the
square root and of the logarithm of `z`. The multiplier of the function `i` contains the factor
`x ^ (-q i)`.

* `farRow`, `farRow'`: the row and its derivative, for a list of blocks, each with a number `A`;
* `hasDerivAt_farRow`: the condition `deriv` of `RowData.Passed` on the last leg;
* `abs_farRow_residual_le`: the condition `far` of `RowData.Passed`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.Quadrature.ComplexPanel (bindN_eq)

noncomputable section

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col} {B : Block} {x : ℝ}

/-- The variable of the last leg. -/
def LegData.y (L : LegData) (x : ℝ) : ℝ := L.Q / (L.R * x)

/-- The multipliers of a block on the last leg. -/
def Block.nu (B : Block) (x : ℝ) (i n : ℕ) : ℝ :=
  (2 ^ B.P)⁻¹ * ((x ^ (B.L.U.get i).q)⁻¹ * B.L.val B.s B.a i n (B.L.y x))

/-- The derivatives. -/
def Block.nu' (B : Block) (x : ℝ) (i n : ℕ) : ℝ :=
  (2 ^ B.P)⁻¹ * (-(x ^ (B.L.U.get i).q)⁻¹ / x * ((B.L.U.get i).q * B.L.val B.s B.a i n (B.L.y x) +
    B.L.y x * B.L.val' B.s B.a i n (B.L.y x)))

/-- **The row of a block** on the last leg. -/
def Block.farRow (B : Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) (s : Ord o) : ℝ :=
  rowE S (B.nu x) x s.1 s.2

/-- Its derivative. -/
def Block.farRow' (B : Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) (s : Ord o) : ℝ :=
  rowE S (B.nu' x) x s.1 s.2 + rowE' S (B.nu x) x s.1 s.2

/-- The residual of a block, without the matrix of the system. -/
def Block.farRes (B : Block) (S : List Col) (x : ℝ) (j b : ℕ) : ℝ :=
  rowE S (B.nu' x) x j b + rowE' S (B.nu x) x j b + rowM S (B.nu x) x j b

/-- What the kernel has to check for a block on the last leg. -/
structure Block.FarOk (B : Block) (S : List Col) (o : Fin N → ℕ) : Prop where
  exp : 2 * B.L.s = B.L.h * (B.s - 2 * B.a)
  h_pos : 0 < B.L.h
  R_pos : 0 < B.L.R
  Q_pos : 0 < B.L.Q
  /-- the exponents of the multipliers are not too large -/
  noExp : ∀ i, (B.L.U.get i).q ≤ B.L.D + (B.L.U.get i).a
  ord : ∀ i : Fin N, (B.L.U.get i).o = o i + 1
  len : N ≤ S.length
  ent : ∀ j : Fin N, ∀ p ∈ (S.getD j default).ent, p.1 < N
  test : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ farTest S B.L m₁ m₂ = true

/-- The polynomials of the last leg. -/
def farGeo (L : LegData) : Geo where
  g k := (C (L.R : ℤ) * X) ^ (L.D - k) * C ((L.Q : ℤ) ^ k)
  D := L.D
  A := 1
  h := L.h
  s := L.s
  BT := C (L.h : ℤ)
  BE := C (-(L.h : ℤ))
  der := revL

theorem absSum_revL {D q : ℕ} (hq : q ≤ D + 1) {l : List ℤ} (hl : l.length ≤ D + 1) :
    absSum (revL q l) ≤ (D + 1) * absSum l := by
  rw [absSum_eq, absSum_eq, length_revL, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have := mem_range.1 hk
  rw [getD_revL q l this, Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem farTest_sound {S : List Col} {L : LegData} {m₁ m₂ : ℕ} (h1 : sumTest S m₁ m₂ = true)
    (h2 : farTest S L m₁ m₂ = true) : ∀ j < S.length, LegOk L (farGeo L) (S.getD j default) j := by
  unfold farTest at h2
  simp only [bindN_eq, Bool.and_eq_true] at h2
  have hy : MulLe (C (L.R : ℤ) * X) L.R := by simpa using (MulLe.C (L.R : ℤ)).mul MulLe.X
  have hB : MulLe (C (L.h : ℤ)) L.h := MulLe.C (L.h : ℤ)
  have hB' : MulLe (C (-(L.h : ℤ))) L.h := (MulLe.C (-(L.h : ℤ))).mono (by simp)
  refine legTest_sound (G := farGeo L) (r := L.h) rfl rfl rfl rfl rfl (fun k _ => ?_)
    (fun k hk => ?_) hB hB' ?_ ?_
    (fun q hq l hl => absSum_revL hq hl) h2.1 h1 h2.2
  · simp [farGeo]
  · refine ((hy.pow (L.D - k)).mul (MulLe.C ((L.Q : ℤ) ^ k))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc _ ≤ max L.R L.Q ^ (L.D - k) * max L.R L.Q ^ k := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max L.R L.Q ^ L.D := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ = _ := rfl
  · simp [farGeo]
  · simp [farGeo]

/-- The value of a polynomial of the system on the last leg. -/
theorem aeval_farGeo {L : LegData} {i : ℕ} {l : List ℤ} (hl : l.length ≤ L.D + 1 - i)
    (hR : 0 < L.R) (hx : x ≠ 0) :
    aeval (L.y x) (pol (farGeo L).g i l) = L.Q ^ L.D * (x ^ i / x ^ L.D * evp l x) := by
  have hR' : (L.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [pol, map_sum, evp_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : i + k ≤ L.D := by have := mem_range.1 hk; omega
  rw [farGeo]
  simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
  push_cast
  rw [show (L.R : ℝ) * L.y x = L.Q / x by rw [LegData.y]; field_simp]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk'
  rw [hm, Nat.add_sub_cancel_left, div_pow, pow_add (x : ℝ), pow_add (x : ℝ), pow_add (L.Q : ℝ)]
  field_simp
  ring

theorem evp_revL (g : ℕ) (l : List ℤ) (x : ℝ) :
    evp (revL g l) x = g * evp l x - x * evp (derL l) x := by
  rw [evp_eq, evp_eq, evp_eq, length_revL, length_derL, mul_sum, mul_sum]
  have h1 : ∑ k ∈ range (l.length - 1), x * (((derL l).getD k 0 : ℤ) * x ^ k) =
      ∑ k ∈ range l.length, (k : ℝ) * (l.getD k 0 * x ^ k) := by
    rcases Nat.eq_zero_or_pos l.length with h | h
    · simp [h]
    · obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
      rw [hn, sum_range_succ', Nat.add_sub_cancel]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [getD_derL l (by have := mem_range.1 hk; omega)]
      push_cast; ring
  rw [h1, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [getD_revL g l (mem_range.1 hk)]
  push_cast; ring

theorem Block.nu_eq_zero (B : Block) {i n : ℕ} (h : (B.L.U.get i).o ≤ n) (x : ℝ) :
    B.nu x i n = 0 := by
  simp [Block.nu, LegData.val, B.L.u_eq_zero (.inr h)]

/-- **The residual of a block on the last leg**, times a power of `x`, is given by the polynomials
of the test. -/
theorem Block.FarOk.mul_res (h : B.FarOk S o) (hx : 0 < x) (s : Ord o) :
    B.L.h * B.L.Q ^ B.L.D * (x ^ (B.L.U.get s.1).a * x) * B.farRes S x s.1 s.2 = -((2 ^ B.P)⁻¹ *
      ∑ t ∈ range B.L.es.length, fac B.s B.a t (B.L.y x) * aeval (B.L.y x)
        (resPol (farGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2)) := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  obtain ⟨⟨j, hj⟩, b⟩ := s
  have hok := farTest_sound h1 h2 j (hj.trans_le h.len)
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hx' := hx.ne'
  have hz : Off B.s B.a B.L.es.length (B.L.y x) := .inl (by rw [LegData.y]; positivity)
  rw [sum_resPol hz (by exact_mod_cast h.exp) rfl rfl]
  dsimp only
  simp only [Block.farRes, rowE, rowE', rowM, Block.nu, Block.nu']
  have pw (q a : ℕ) (hq : q ≤ B.L.D + a) :
      x ^ (B.L.D + a - q) / x ^ B.L.D = x ^ a * (x ^ q)⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
    congr 1; omega
  have he (l : List ℤ) (hl : l ∈ (S.getD j default).e) : aeval (B.L.y x)
      ((farGeo B.L).e B.L.wide j l) = B.L.Q ^ B.L.D *
        (x ^ (B.L.U.get j).a * (x ^ (B.L.U.get j).q)⁻¹ * evp l x) := by
    rw [Geo.e, wide_a, wide_q, ← pw _ _ (h.noExp j)]
    exact aeval_farGeo (hok.len_e l hl) h.R_pos hx'
  have he' (l : List ℤ) (hl : l ∈ (S.getD j default).e) : aeval (B.L.y x)
      ((farGeo B.L).e' B.L.wide j l) = B.L.Q ^ B.L.D *
        (x ^ (B.L.U.get j).a * (x ^ (B.L.U.get j).q)⁻¹ *
          (((B.L.U.get j).q - (B.L.U.get j).a) * evp l x - x * evp (derL l) x)) := by
    have h3 := hok.len_e l hl
    have h4 : evp (revL ((B.L.U.get j).q - (B.L.U.get j).a) l) x =
        ((B.L.U.get j).q - (B.L.U.get j).a) * evp l x - x * evp (derL l) x := by
      by_cases h5 : (B.L.U.get j).a ≤ (B.L.U.get j).q
      · rw [evp_revL, Nat.cast_sub h5]
      · have h6 : (farGeo B.L).D = B.L.D := rfl
        obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
        simp [revL, derL]
    rw [Geo.e', Geo.e, wide_a, wide_q, ← pw _ _ (h.noExp j), ← h4]
    exact aeval_farGeo ((length_revL _ l).trans_le h3) h.R_pos hx'
  have hm (p : ℕ × List (List ℤ)) (hp : p ∈ (S.getD j default).ent) (l : List ℤ) (hl : l ∈ p.2) :
      aeval (B.L.y x) ((farGeo B.L).m B.L.wide p.1 j l) = B.L.Q ^ B.L.D *
        (x ^ ((B.L.U.get j).a + 1) * (x ^ (B.L.U.get p.1).q)⁻¹ * evp l x) := by
    obtain ⟨h3, h4⟩ := hok.ent p hp
    rw [Geo.m, wide_a, wide_q, ← pw _ _ h3]
    exact aeval_farGeo (h4 l hl) h.R_pos hx'
  have hB : aeval (B.L.y x) (farGeo B.L).BT = B.L.h := by
    simp only [farGeo, eq_intCast, map_intCast]; push_cast; rfl
  have hB' : aeval (B.L.y x) (farGeo B.L).BE = -B.L.h := by
    simp only [farGeo, eq_intCast, map_intCast]; push_cast; rfl
  generalize B.L.y x = z at he he' hm hB hB' ⊢
  have hent : ∀ l : List (ℕ × List (List ℤ)), (∀ p ∈ l, p ∈ (S.getD j default).ent) →
      (2 ^ B.P)⁻¹ * (l.map fun p => ∑ n ∈ range p.2.length, B.L.val B.s B.a p.1 (b + n) z *
        aeval z ((farGeo B.L).m B.L.wide p.1 j (p.2.getD n []))).sum =
      B.L.Q ^ B.L.D * (x ^ (B.L.U.get j).a * x) * (l.map fun p => ∑ n ∈ range p.2.length,
        (2 ^ B.P)⁻¹ * ((x ^ (B.L.U.get p.1).q)⁻¹ * B.L.val B.s B.a p.1 (b + n) z) *
          evp (p.2.getD n []) x).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hl
      obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 hl
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih h5, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      rw [hm p h4 _ (getD_mem _ _ (mem_range.1 hn)), pow_succ]
      ring
  have h3 := hent _ fun _ h => h
  rw [hB, hB', ← sum_add_distrib, mul_add, mul_add _ _ (_ * List.sum _), neg_add,
    neg_mul (B.L.h : ℝ), mul_neg, neg_neg, mul_left_comm (2 ^ B.P)⁻¹, h3, mul_sum, mul_sum,
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    have hn' := getD_mem [] _ (mem_range.1 hn)
    rw [he _ hn', he' _ hn', show ((farGeo B.L).A : ℝ) = 1 by simp [farGeo]]
    field_simp
    ring
  · ring

/-! ### The bound of the residual -/

theorem Block.hasDerivAt_nu (h : B.FarOk S o) (hx : 0 < x) (i n : ℕ) :
    HasDerivAt (fun x => B.nu x i n) (B.nu' x i n) x := by
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hz : Off B.s B.a B.L.es.length (B.L.y x) := .inl (by rw [LegData.y]; positivity)
  have h1 : HasDerivAt B.L.y (-B.L.y x / x) x := by
    refine ((((hasDerivAt_id x).const_mul (B.L.R : ℝ)).inv
      (by simp only [id]; positivity)).const_mul
      (B.L.Q : ℝ)).congr_deriv ?_
    simp only [LegData.y, id, mul_one]
    field_simp
  have h2 : HasDerivAt (fun x : ℝ => (x ^ (B.L.U.get i).q)⁻¹)
      (-((B.L.U.get i).q * (x ^ (B.L.U.get i).q)⁻¹ / x)) x := by
    refine ((hasDerivAt_pow (B.L.U.get i).q x).inv (by positivity)).congr_deriv ?_
    rcases (B.L.U.get i).q with _ | q
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  refine ((h2.mul ((B.L.hasDerivAt_val i n hz).comp x h1)).const_mul _).congr_deriv ?_
  simp only [Block.nu', Function.comp]
  ring

theorem Block.FarOk.hasDerivAt_row (h : B.FarOk S o) (hx : 0 < x) :
    HasDerivAt (B.farRow S o) (B.farRow' S o x) x :=
  hasDerivAt_pi.2 fun s => hasDerivAt_rowE (fun i n => B.hasDerivAt_nu h hx i n) s.1 s.2

/-- The residual with the matrix of the system. -/
theorem Block.FarOk.residual_eq (h : B.FarOk S o) {X : Matrix (Ord o) (Ord o) ℝ}
    (hX : leadMat S o x * X = coeffMat S o x) (s : Ord o) :
    (B.farRow' S o x + B.farRow S o x ᵥ* X) s = B.farRes S x s.1 s.2 :=
  Leg.residual_eq (fun i n hn => B.nu_eq_zero (by rw [h.ord]; exact hn) x) h.ent hX s

/-- The exponents of a block on the last leg are such that the residual decays: the factor in front
of the polynomials may grow like `z ^ (-A)`, up to logarithms. -/
structure Block.FarPow (B : Block) (A : ℕ) : Prop where
  one_le : ∀ t < B.L.es.length, 1 ≤ B.L.κ t + A
  pole : ∀ t < B.L.es.length, 2 * B.a + 2 ≤ B.s + 2 * (B.L.κ t + A)
  log : ∀ t < B.L.es.length, t = 0 ∨ 2 * B.a + 2 < B.s + 2 * (B.L.κ t + A)

/-- The number of the further coefficients of the residual that vanish, for one component. -/
def Block.k (B : Block) (s : Ord o) : ℕ := (B.L.U.get s.1).k.getD s.2 0

/-- The exponent in the bound of the residual of a component. -/
def Block.expo (B : Block) (A : ℕ) (s : Ord o) : ℤ := (B.L.U.get s.1).a + B.k s - A

/-- **The bound of the residual of a block** on the last leg. -/
def Block.farErr (B : Block) (A : ℕ) (s : Ord o) : ℝ := (2 ^ B.P)⁻¹ * (B.L.n / (B.L.h *
  B.L.Q ^ B.L.D) * ((B.L.Q / B.L.R : ℝ) ^ (1 + B.k s - A : ℤ) * ∑ t ∈ range B.L.es.length,
    logBound (B.s + 2 * (B.L.κ t + A) - (2 * B.a + 2)) t * 2 ^ (B.L.es.getD t (0, 0)).2))

theorem Block.FarOk.abs_res_le (h : B.FarOk S o) {A : ℕ} (hp : B.FarPow A) (hx0 : 0 < x)
    (hx : B.L.Q ≤ B.L.R * x) (s : Ord o) :
    |B.farRes S x s.1 s.2| ≤ B.farErr A s / x ^ B.expo A s / x ^ 2 := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  have hok := farTest_sound h1 h2 s.1 (s.1.2.trans_le h.len)
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hh : (0 : ℝ) < B.L.h := by exact_mod_cast h.h_pos
  have h3 := h.mul_res hx0 s
  have hy : 0 < B.L.y x := by rw [LegData.y]; positivity
  have hy1 : |B.L.y x| ≤ 1 := by
    rw [abs_of_pos hy, LegData.y]; exact (div_le_one (by positivity)).2 hx
  have hyx : B.L.y x = B.L.Q / B.L.R / x := by rw [LegData.y, div_div]
  have h4 := hok.abs_sum_le (s := B.s) (a := B.a) (z := B.L.y x) (b := s.2)
    (by rw [h.ord]; exact s.2.2) hy1
  set z := B.L.y x with hz
  have h5 : ∑ t ∈ range B.L.es.length, |fac B.s B.a t z| * (B.L.n *
      2 ^ (B.L.es.getD t (0, 0)).2 * |z| ^ ((B.L.es.getD t (0, 0)).1 +
        (B.L.U.get s.1).k.getD s.2 0)) ≤ ∑ t ∈ range B.L.es.length,
          B.L.n * z ^ (1 + B.k s - A : ℤ) * (logBound (B.s + 2 * (B.L.κ t + A) -
            (2 * B.a + 2)) t * 2 ^ (B.L.es.getD t (0, 0)).2) := by
    refine sum_le_sum fun t ht => ?_
    replace ht := mem_range.1 ht
    obtain ⟨k, hk⟩ : ∃ k, B.L.κ t + A = k + 1 :=
      ⟨B.L.κ t + A - 1, by have := hp.one_le t ht; omega⟩
    have h6 : 2 * B.a ≤ B.s + 2 * k := by have := hp.pole t ht; omega
    have h7 := abs_log_pow_le (m := B.s + 2 * k - 2 * B.a) (t := t)
      (by have := hp.log t ht; omega) hy.ne' (.inr hy1)
    rw [← abs_fac_mul B.s B.a t k hy.ne' h6, abs_of_pos hy] at h7
    rw [show B.s + 2 * (B.L.κ t + A) - (2 * B.a + 2) = B.s + 2 * k - 2 * B.a by omega,
      abs_of_pos hy, ← zpow_natCast z ((B.L.es.getD t (0, 0)).1 + _),
      show (((B.L.es.getD t (0, 0)).1 + (B.L.U.get s.1).k.getD s.2 0 : ℕ) : ℤ) =
        (1 + B.k s - A : ℤ) + (k : ℕ) by
          have h8 : ((B.L.κ t : ℕ) : ℤ) + A = k + 1 := by exact_mod_cast hk
          rw [LegData.κ] at h8
          rw [Block.k]; push_cast; linarith, zpow_add₀ hy.ne', zpow_natCast]
    calc _ = B.L.n * z ^ (1 + B.k s - A : ℤ) * (|fac B.s B.a t z| * z ^ k *
          2 ^ (B.L.es.getD t (0, 0)).2) := by ring
      _ ≤ _ := by gcongr
  have h6 := h4.trans h5
  rw [← mul_sum] at h6
  have h7 : B.L.h * B.L.Q ^ B.L.D * (x ^ (B.L.U.get s.1).a * x) * |B.farRes S x s.1 s.2| ≤
      B.L.h * B.L.Q ^ B.L.D * (x ^ (B.L.U.get s.1).a * x) *
        (B.farErr A s / x ^ B.expo A s / x ^ 2) := by
    have h8 := congrArg abs h3
    rw [abs_mul, abs_neg, abs_mul (2 ^ B.P)⁻¹, abs_of_pos (by positivity :
      (0 : ℝ) < B.L.h * B.L.Q ^ B.L.D * (x ^ (B.L.U.get s.1).a * x)),
      abs_of_pos (by positivity : (0 : ℝ) < (2 ^ B.P)⁻¹)] at h8
    rw [h8]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    have h9 : z ^ (1 + B.k s - A : ℤ) = (B.L.Q / B.L.R : ℝ) ^ (1 + B.k s - A : ℤ) *
        (x ^ (B.L.U.get s.1).a * x) / x ^ B.expo A s / x ^ 2 := by
      have h10 : x ^ (B.L.U.get s.1).a * x * x ^ (1 + B.k s - A : ℤ) = x ^ B.expo A s * x ^ 2 := by
        rw [← pow_succ, ← zpow_natCast x (_ + 1), ← zpow_natCast x 2, ← zpow_add₀ hx0.ne',
          ← zpow_add₀ hx0.ne', Block.expo]
        congr 1; push_cast; ring
      rw [hyx, div_zpow, div_div, div_eq_div_iff (by positivity) (by positivity), ← h10]
      ring
    rw [Block.farErr, h9]
    field_simp
  exact le_of_mul_le_mul_left h7 (by positivity)

/-! ### All blocks of the last leg -/

/-- **The row on the last leg.** -/
def farRow (Bs : List (Block × ℕ)) (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Ord o → ℝ :=
  (Bs.map fun B => B.1.farRow S o x).sum

/-- Its derivative. -/
def farRow' (Bs : List (Block × ℕ)) (S : List Col) (o : Fin N → ℕ) (x : ℝ) : Ord o → ℝ :=
  (Bs.map fun B => B.1.farRow' S o x).sum

/-- The bound of its residual, for each component. -/
def farErr (Bs : List (Block × ℕ)) (s : Ord o) : ℝ := (Bs.map fun B => B.1.farErr B.2 s).sum

/-- **The derivative of the row on the last leg.** -/
theorem hasDerivAt_farRow {Bs : List (Block × ℕ)} (h : ∀ B ∈ Bs, B.1.FarOk S o) (hx : 0 < x) :
    HasDerivAt (farRow Bs S o) (farRow' Bs S o x) x := by
  induction Bs with
  | nil => exact hasDerivAt_const x _
  | cons B Bs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    have h3 : farRow (B :: Bs) S o = fun x => B.1.farRow S o x + farRow Bs S o x := by
      funext x; simp [farRow]
    have h4 : farRow' (B :: Bs) S o x = B.1.farRow' S o x + farRow' Bs S o x := by simp [farRow']
    rw [h3, h4]
    exact (h1.hasDerivAt_row hx).add (ih h2)

theorem logBound_nonneg (m t : ℕ) : 0 ≤ logBound m t := by unfold logBound; positivity

theorem Block.farErr_nonneg (B : Block) (A : ℕ) (s : Ord o) : 0 ≤ B.farErr A s := by
  have h := fun t => logBound_nonneg (B.s + 2 * (B.L.κ t + A) - (2 * B.a + 2)) t
  unfold Block.farErr
  have h1 := sum_nonneg fun t (_ : t ∈ range B.L.es.length) =>
    mul_nonneg (h t) (by positivity : (0 : ℝ) ≤ 2 ^ (B.L.es.getD t (0, 0)).2)
  positivity

/-- **The residual of the row on the last leg.** `X` is the matrix of the system at the point `x`,
and `a` contains the exponents in the bounds of the functions. -/
theorem abs_farRow_residual_le {Bs : List (Block × ℕ)} {X : Matrix (Ord o) (Ord o) ℝ}
    {a : Ord o → ℤ} (h : ∀ B ∈ Bs, B.1.FarOk S o ∧ B.1.FarPow B.2)
    (ha : ∀ B ∈ Bs, ∀ s : Ord o, a s ≤ B.1.expo B.2 s) (hx1 : 1 ≤ x)
    (hx : ∀ B ∈ Bs, B.1.L.Q ≤ B.1.L.R * x) (hX : leadMat S o x * X = coeffMat S o x) (s : Ord o) :
    |(farRow' Bs S o x + farRow Bs S o x ᵥ* X) s| ≤ farErr Bs s / x ^ a s / x ^ 2 := by
  have hx0 : 0 < x := one_pos.trans_le hx1
  induction Bs with
  | nil => simp [farRow, farRow', farErr]
  | cons B Bs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 hx
    obtain ⟨h5, h6⟩ := List.forall_mem_cons.1 ha
    have h7 : (farRow' (B :: Bs) S o x + farRow (B :: Bs) S o x ᵥ* X) s =
        (B.1.farRow' S o x + B.1.farRow S o x ᵥ* X) s +
          (farRow' Bs S o x + farRow Bs S o x ᵥ* X) s := by
      simp only [farRow, farRow', List.map_cons, List.sum_cons, add_vecMul, Pi.add_apply]
      ring
    rw [h7, h1.1.residual_eq hX]
    refine (abs_add_le _ _).trans ?_
    rw [farErr, List.map_cons, List.sum_cons, add_div, add_div]
    refine add_le_add ((h1.1.abs_res_le h1.2 hx0 h3 s).trans ?_) (ih h2 h6 h4)
    have h8 := B.1.farErr_nonneg B.2 s
    gcongr
    exact h5 s

end

end QED.FourLoop.Passage.Leg
