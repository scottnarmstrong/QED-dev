/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegReal
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The row on a leg

A row is given by functions `mu i n` as `∑ n, mu j (b + n) * e_n j`, where the `e_n` are the
stored leading coefficients (`rowE`). Then the residual of the row contains only the stored
polynomials: no quotient occurs.

* `vecMul_residual`: the residual of a row of this form;
* `FinLeg`: the row on a leg at finite `x`, a sum of blocks with different factors;
  `FinLeg.hasDerivAt`, `FinLeg.residual`: its derivative and the bound of its residual.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix
open QED.Quadrature.ComplexPanel (bindN_eq)

noncomputable section

/-! ### Rows from multipliers -/

/-- The row with the multipliers `mu`: the function `j`, the order `b`. -/
def rowE (S : List Col) (mu : ℕ → ℕ → ℝ) (x : ℝ) (j b : ℕ) : ℝ :=
  ∑ n ∈ range (S.getD j default).e.length, mu j (b + n) * evp ((S.getD j default).e.getD n []) x

/-- The same with the derivatives of the leading coefficients. -/
def rowE' (S : List Col) (mu : ℕ → ℕ → ℝ) (x : ℝ) (j b : ℕ) : ℝ :=
  ∑ n ∈ range (S.getD j default).e.length,
    mu j (b + n) * evp (derL ((S.getD j default).e.getD n [])) x

/-- The product of the multipliers with the entries. -/
def rowM (S : List Col) (mu : ℕ → ℕ → ℝ) (x : ℝ) (j b : ℕ) : ℝ :=
  ((S.getD j default).ent.map fun p => ∑ n ∈ range p.2.length,
    mu p.1 (b + n) * evp (p.2.getD n []) x).sum

theorem evp_eq (l : List ℤ) (x : ℝ) : evp l x = ∑ k ∈ range l.length, (l.getD k 0 : ℝ) * x ^ k := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [evp_cons, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun k _ => by ring

/-- The coefficients of the derivative, starting with the factor `k`. -/
theorem derL_aux (f : ℕ → ℤ → ℤ) : ∀ (l : List ℤ) (k : ℕ), (List.rec (motive := fun _ => ℕ → List ℤ)
    (fun _ => []) (fun c _ ih k => f k c :: ih (Nat.succ k)) l k).length = l.length ∧
      ∀ i, i < l.length → (List.rec (motive := fun _ => ℕ → List ℤ)
        (fun _ => []) (fun c _ ih k => f k c :: ih (Nat.succ k)) l k).getD i 0 =
          f (k + i) (l.getD i 0)
  | [], _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | c :: l, k => by
    obtain ⟨h1, h2⟩ := derL_aux f l (k + 1)
    refine ⟨congrArg (· + 1) h1, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i =>
      refine (h2 i (Nat.lt_of_succ_lt_succ hi)).trans ?_
      rw [show k + 1 + i = k + (i + 1) by omega]
      rfl

theorem length_derL (l : List ℤ) : (derL l).length = l.length - 1 := by
  cases l with
  | nil => rfl
  | cons c l => exact (derL_aux (fun k c => Int.mul (Int.ofNat k) c) l 1).1

theorem getD_derL (l : List ℤ) {k : ℕ} (hk : k + 1 < l.length) :
    (derL l).getD k 0 = (k + 1) * l.getD (k + 1) 0 := by
  cases l with
  | nil => simp at hk
  | cons c l =>
    refine ((derL_aux (fun k c => Int.mul (Int.ofNat k) c) l 1).2 k (by simpa using hk)).trans ?_
    change ((1 + k : ℕ) : ℤ) * _ = _
    rw [List.getD_cons_succ]; push_cast; ring

theorem length_revL (g : ℕ) (l : List ℤ) : (revL g l).length = l.length :=
  (derL_aux (fun k c => Int.mul (Int.subNatNat g k) c) l 0).1

theorem getD_revL (g : ℕ) (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    (revL g l).getD k 0 = (g - k) * l.getD k 0 := by
  refine ((derL_aux (fun k c => Int.mul (Int.subNatNat g k) c) l 0).2 k hk).trans ?_
  change Int.subNatNat g (0 + k) * _ = _
  rw [Int.subNatNat_eq_coe, zero_add]

theorem hasDerivAt_evp (l : List ℤ) (x : ℝ) : HasDerivAt (evp l) (evp (derL l) x) x := by
  have h1 : evp l = fun x => ∑ k ∈ range l.length, (l.getD k 0 : ℝ) * x ^ k := funext (evp_eq l)
  rw [h1, evp_eq, length_derL]
  refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k x).const_mul _).congr_deriv ?_
  rcases Nat.eq_zero_or_pos l.length with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    rw [hn, sum_range_succ', Nat.add_sub_cancel]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [getD_derL l (by have := mem_range.1 hk; omega), Nat.add_sub_cancel]
    push_cast; ring

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col} {x : ℝ}

/-- The multipliers as a vector. -/
def vec (o : Fin N → ℕ) (mu : ℕ → ℕ → ℝ) (s : Ord o) : ℝ := mu s.1 s.2

/-- A sum over the orders. The multipliers vanish beyond the last order. -/
theorem sum_orders {mu : ℕ → ℝ} {f : ℕ → ℝ} {n b l : ℕ} (hmu : ∀ k, n ≤ k → mu k = 0)
    (hf : ∀ k, l ≤ k → f k = 0) :
    ∑ k : Fin n, mu k * (if b ≤ (k : ℕ) then f (k - b) else 0) =
      ∑ k ∈ range l, mu (b + k) * f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => mu k * (if b ≤ k then f (k - b) else 0)) n]
  have h1 : ∑ k ∈ range l, mu (b + k) * f k = ∑ k ∈ range (max l (n - b)), mu (b + k) * f k :=
    sum_subset (range_mono (le_max_left _ _)) fun k _ hk => by
      rw [hf k (by simpa using hk), mul_zero]
  have h2 : ∑ k ∈ range (n - b), mu (b + k) * f k =
      ∑ k ∈ range (max l (n - b)), mu (b + k) * f k :=
    sum_subset (range_mono (le_max_right _ _)) fun k _ hk => by
      rw [hmu _ (by simp only [mem_range, not_lt] at hk; omega), zero_mul]
  rw [h1, ← h2]
  rcases le_total b n with hb | hb
  · rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le b) hb,
      sum_eq_zero fun k hk => by rw [ite_eq_right (by have := mem_Ico.1 hk; omega), mul_zero],
      zero_add, sum_Ico_eq_sum_range, range_eq_Ico]
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le hb, range_zero, sum_empty]
    refine sum_eq_zero fun k hk => ?_
    rw [ite_eq_right (by have := mem_range.1 hk; omega), mul_zero]

theorem vecMul_leadMat {mu : ℕ → ℕ → ℝ} (hmu : ∀ i : Fin N, ∀ n, o i + 1 ≤ n → mu i n = 0) :
    vec o mu ᵥ* leadMat S o x = fun s => rowE S mu x s.1 s.2 := by
  funext ⟨j, b⟩
  simp only [vecMul, dotProduct, vec]
  rw [Fintype.sum_sigma, sum_eq_single j (fun i _ hi => ?_) (by simp)]
  · simp only [leadMat, blockMat, of_apply, diagonal_apply_eq]
    refine sum_orders (f := fun n => lead S n j x) (hmu j) fun k hk => ?_
    rw [lead, List.getD_eq_getElem?_getD (l := Col.e _), List.getElem?_eq_none hk]
    rfl
  · refine sum_eq_zero fun n _ => ?_
    simp [leadMat, blockMat, diagonal_apply_ne _ hi]

theorem vecMul_coeffMat {mu : ℕ → ℕ → ℝ} (hmu : ∀ i : Fin N, ∀ n, o i + 1 ≤ n → mu i n = 0)
    (hS : ∀ j : Fin N, ∀ p ∈ (S.getD j default).ent, p.1 < N) :
    vec o mu ᵥ* coeffMat S o x = fun s => rowM S mu x s.1 s.2 := by
  funext ⟨j, b⟩
  -- a number above all numbers of orders
  obtain ⟨K, hK⟩ : ∃ K, ∀ p ∈ (S.getD j default).ent, p.2.length ≤ K := by
    generalize (S.getD j default).ent = l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons p l ih =>
      obtain ⟨K, hK⟩ := ih
      exact ⟨max p.2.length K, List.forall_mem_cons.2
        ⟨le_max_left _ _, fun q hq => (hK q hq).trans (le_max_right _ _)⟩⟩
  have h0 (l : List (List ℤ)) (k : ℕ) (hk : l.length ≤ k) : evp (l.getD k []) x = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl
  simp only [vecMul, dotProduct, vec, coeffMat, blockMat, of_apply]
  rw [Fintype.sum_sigma]
  have h1 (i : Fin N) := sum_orders (mu := mu i) (f := fun n => coeff S n i j x) (l := K) (b := b)
    (hmu i) fun k hk => by
      rw [coeff]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      split_ifs
      · exact h0 _ _ ((hK p hp).trans hk)
      · rfl
  refine (sum_congr rfl fun i _ => h1 i).trans ?_
  rw [sum_comm]
  refine (sum_congr rfl fun k _ => sum_coeff S k j x (fun i => mu i (b + k)) (hS j)).trans ?_
  rw [rowM]
  revert hK
  generalize (S.getD j default).ent = l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hK
    obtain ⟨h2, h3⟩ := List.forall_mem_cons.1 hK
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih h3]
    congr 1
    exact (sum_subset (range_mono h2) fun k _ hk => by
      rw [h0 _ _ (by simpa using hk), mul_zero]).symm

/-- **The residual of a row with multipliers.** `X` is the matrix of the system. -/
theorem residual_eq {mu mu' : ℕ → ℕ → ℝ} {X : Matrix (Ord o) (Ord o) ℝ}
    (hmu : ∀ i : Fin N, ∀ n, o i + 1 ≤ n → mu i n = 0)
    (hS : ∀ j : Fin N, ∀ p ∈ (S.getD j default).ent, p.1 < N)
    (hX : leadMat S o x * X = coeffMat S o x) (s : Ord o) :
    ((fun s : Ord o => rowE S mu' x s.1 s.2 + rowE' S mu x s.1 s.2) +
      (fun s : Ord o => rowE S mu x s.1 s.2) ᵥ* X) s =
        rowE S mu' x s.1 s.2 + rowE' S mu x s.1 s.2 + rowM S mu x s.1 s.2 := by
  rw [← vecMul_leadMat hmu, vecMul_vecMul, hX, vecMul_coeffMat hmu hS]
  rfl

theorem hasDerivAt_rowE {mu : ℝ → ℕ → ℕ → ℝ} {mu' : ℕ → ℕ → ℝ}
    (h : ∀ i n, HasDerivAt (fun x => mu x i n) (mu' i n) x) (j b : ℕ) :
    HasDerivAt (fun x => rowE S (mu x) x j b) (rowE S mu' x j b + rowE' S (mu x) x j b) x := by
  simp only [rowE, rowE', ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun n _ => (h j (b + n)).mul (hasDerivAt_evp _ x)

/-! ### A block -/

/-- A block: the numbers of a leg, and the factor `2 ^ (-P) * √|z| ^ s * log |z| ^ t / z ^ a` in
front of the polynomials. -/
structure Block where
  /-- the numbers -/
  L : LegData
  /-- the scale -/
  P : ℕ
  /-- the power of the square root -/
  s : ℕ
  /-- the order of the pole -/
  a : ℕ

/-- The variable of a leg at finite `x`. -/
def LegData.z (L : LegData) (x : ℝ) : ℝ := (L.Q * x - L.C) / L.R

/-- The multipliers of a block at finite `x`. -/
def Block.mu (B : Block) (x : ℝ) (i n : ℕ) : ℝ := (2 ^ B.P)⁻¹ * B.L.val B.s B.a i n (B.L.z x)

/-- The derivatives. -/
def Block.mu' (B : Block) (x : ℝ) (i n : ℕ) : ℝ :=
  (2 ^ B.P)⁻¹ * (B.L.val' B.s B.a i n (B.L.z x) * (B.L.Q / B.L.R))

/-- **The row of a block** at finite `x`. -/
def Block.row (B : Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) (s : Ord o) : ℝ :=
  rowE S (B.mu x) x s.1 s.2

/-- Its derivative. -/
def Block.row' (B : Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) (s : Ord o) : ℝ :=
  rowE S (B.mu' x) x s.1 s.2 + rowE' S (B.mu x) x s.1 s.2

/-- The residual of a block, without the matrix of the system. -/
def Block.res (B : Block) (S : List Col) (x : ℝ) (j b : ℕ) : ℝ :=
  rowE S (B.mu' x) x j b + rowE' S (B.mu x) x j b + rowM S (B.mu x) x j b

/-- What the kernel has to check for a block at finite `x`. -/
structure Block.FinOk (B : Block) (S : List Col) (o : Fin N → ℕ) : Prop where
  exp : 2 * B.L.s = B.L.h * (B.s - 2 * B.a)
  h_pos : 0 < B.L.h
  R_pos : 0 < B.L.R
  Q_pos : 0 < B.L.Q
  /-- on such a leg the functions have no exponents -/
  noExp : ∀ i, (B.L.U.get i).a = 0 ∧ (B.L.U.get i).q = B.L.D + 1
  ord : ∀ i : Fin N, (B.L.U.get i).o = o i + 1
  len : N ≤ S.length
  ent : ∀ j : Fin N, ∀ p ∈ (S.getD j default).ent, p.1 < N
  test : ∃ m₁ m₂, sumTest S m₁ m₂ = true ∧ finTest S B.L m₁ m₂ = true

/-- The polynomials of a leg at finite `x`. -/
def finGeo (L : LegData) : Geo where
  g k := (C (L.C : ℤ) + C (L.R : ℤ) * X) ^ k * C ((L.Q : ℤ) ^ (L.D - k))
  D := L.D
  A := L.Q
  h := L.h
  s := L.s
  BT := C ((L.h * L.R : ℕ) : ℤ) * X
  BE := C ((L.h * L.R : ℕ) : ℤ) * X
  der _ := derL

theorem absSum_derL {D : ℕ} {l : List ℤ} (hl : l.length ≤ D + 1) :
    absSum (derL l) ≤ (D + 1) * absSum l := by
  rw [absSum_eq, absSum_eq, length_derL]
  rcases Nat.eq_zero_or_pos l.length with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, sum_range_succ', mul_add, mul_sum]
    refine le_add_right (sum_le_sum fun k hk => ?_)
    have := mem_range.1 hk
    rw [getD_derL l (by omega), Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem finTest_sound {S : List Col} {L : LegData} {m₁ m₂ : ℕ} (h1 : sumTest S m₁ m₂ = true)
    (h2 : finTest S L m₁ m₂ = true) : ∀ j < S.length, LegOk L (finGeo L) (S.getD j default) j := by
  unfold finTest at h2
  simp only [bindN_eq, Bool.and_eq_true] at h2
  have hy : MulLe (C (L.C : ℤ) + C (L.R : ℤ) * X) (L.C + L.R) := by
    simpa using (MulLe.C (L.C : ℤ)).add ((MulLe.C (L.R : ℤ)).mul MulLe.X)
  have hB : MulLe (C ((L.h * L.R : ℕ) : ℤ) * X) (L.h * L.R) := by
    simpa only [Int.natAbs_natCast, mul_one] using (MulLe.C ((L.h * L.R : ℕ) : ℤ)).mul MulLe.X
  refine legTest_sound (G := finGeo L) rfl rfl rfl rfl rfl (fun k _ => ?_) (fun k hk => ?_) hB hB ?_
    ?_ (fun _ _ l hl => absSum_derL hl) h2.1 h1 h2.2
  · simp [finGeo]
  · refine ((hy.pow k).mul (MulLe.C ((L.Q : ℤ) ^ (L.D - k)))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc _ ≤ max (L.C + L.R) L.Q ^ k * max (L.C + L.R) L.Q ^ (L.D - k) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max (L.C + L.R) L.Q ^ L.D := by rw [← pow_add, Nat.add_sub_cancel' hk]
      _ = _ := rfl
  · simp [finGeo]
  · simp [finGeo]

/-- The value of a polynomial of the system at finite `x`. -/
theorem aeval_finGeo {L : LegData} {l : List ℤ} (hl : l.length ≤ L.D + 1) {x z : ℝ}
    (hz : L.C + L.R * z = L.Q * x) : aeval z (pol (finGeo L).g 0 l) = L.Q ^ L.D * evp l x := by
  rw [pol, map_sum, evp_eq, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ L.D := by have := mem_range.1 hk; omega
  rw [zero_add, finGeo]
  simp only [map_mul, map_pow, map_add, aeval_X, eq_intCast, map_intCast]
  push_cast
  rw [hz, mul_pow, ← Nat.add_sub_cancel' hk', pow_add, Nat.add_sub_cancel_left]
  ring

theorem Block.mu_eq_zero (B : Block) {i n : ℕ} (h : (B.L.U.get i).o ≤ n) (x : ℝ) :
    B.mu x i n = 0 := by
  simp [Block.mu, LegData.val, B.L.u_eq_zero (.inr h)]

variable {B : Block}

/-- **The residual of a block**, times a power of the denominator, is given by the polynomials of
the test. -/
theorem Block.FinOk.mul_res (h : B.FinOk S o) (x : ℝ) (s : Ord o)
    (hz : Off B.s B.a B.L.es.length (B.L.z x)) :
    B.L.h * B.L.Q ^ B.L.D * B.L.R * B.L.z x * B.res S x s.1 s.2 = (2 ^ B.P)⁻¹ *
      ∑ t ∈ range B.L.es.length, fac B.s B.a t (B.L.z x) * aeval (B.L.z x)
        (resPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2) := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  obtain ⟨⟨j, hj⟩, b⟩ := s
  have hok := finTest_sound h1 h2 j (hj.trans_le h.len)
  have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.Q_pos.ne'
  have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.R_pos.ne'
  rw [sum_resPol hz (by exact_mod_cast h.exp) rfl rfl]
  dsimp only
  have hz : (B.L.C : ℝ) + B.L.R * B.L.z x = B.L.Q * x := by rw [LegData.z]; field_simp; ring
  simp only [Block.res, rowE, rowE', rowM, Block.mu, Block.mu']
  generalize B.L.z x = z at hz ⊢
  have hle : ∀ l ∈ (S.getD j default).e, l.length ≤ B.L.D + 1 := by
    have := hok.len_e
    rw [(h.noExp j).1, (h.noExp j).2] at this
    exact fun l hl => (this l hl).trans (Nat.sub_le _ _)
  have he (l : List ℤ) (hl : l ∈ (S.getD j default).e) :
      aeval z ((finGeo B.L).e B.L.wide j l) = B.L.Q ^ B.L.D * evp l x := by
    rw [Geo.e, wide_a, wide_q, (h.noExp j).1, (h.noExp j).2,
      show (finGeo B.L).D + 0 - (B.L.D + 1) = 0 by simp [finGeo]]
    exact aeval_finGeo (hle l hl) hz
  have he' (l : List ℤ) (hl : l ∈ (S.getD j default).e) :
      aeval z ((finGeo B.L).e' B.L.wide j l) = B.L.Q ^ B.L.D * evp (derL l) x := by
    rw [Geo.e', Geo.e, wide_a, wide_q, (h.noExp j).1, (h.noExp j).2,
      show (finGeo B.L).D + 0 - (B.L.D + 1) = 0 by simp [finGeo]]
    exact aeval_finGeo ((length_derL l).trans_le ((Nat.sub_le _ _).trans (hle l hl))) hz
  have hm (p : ℕ × List (List ℤ)) (hp : p ∈ (S.getD j default).ent) (l : List ℤ) (hl : l ∈ p.2) :
      aeval z ((finGeo B.L).m B.L.wide p.1 j l) = B.L.Q ^ B.L.D * evp l x := by
    have h3 := (hok.ent p hp).2 l hl
    rw [(h.noExp _).1, (h.noExp _).2] at h3
    rw [Geo.m, wide_a, wide_q, (h.noExp _).1, (h.noExp _).2,
      show (finGeo B.L).D + 0 + 1 - (B.L.D + 1) = 0 by simp [finGeo]]
    exact aeval_finGeo (h3.trans (Nat.sub_le _ _)) hz
  have hB : aeval z (finGeo B.L).BT = B.L.h * B.L.R * z := by
    simp only [finGeo, map_mul, aeval_X, eq_intCast, map_intCast]
    push_cast; rfl
  have hent : ∀ l : List (ℕ × List (List ℤ)), (∀ p ∈ l, p ∈ (S.getD j default).ent) →
      (l.map fun p => ∑ n ∈ range p.2.length, B.L.val B.s B.a p.1 (b + n) z *
        aeval z ((finGeo B.L).m B.L.wide p.1 j (p.2.getD n []))).sum * (2 ^ B.P)⁻¹ =
      B.L.Q ^ B.L.D * (l.map fun p => ∑ n ∈ range p.2.length,
        (2 ^ B.P)⁻¹ * B.L.val B.s B.a p.1 (b + n) z * evp (p.2.getD n []) x).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hl
      obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 hl
      simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
      rw [ih h5, sum_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      rw [hm p h4 _ (getD_mem _ _ (mem_range.1 hn))]
      ring
  have h3 := hent _ fun _ h => h
  rw [show (finGeo B.L).BE = (finGeo B.L).BT from rfl, hB, ← sum_add_distrib, mul_add, mul_add _ _
    (_ * List.sum _), mul_left_comm (2 ^ B.P)⁻¹, mul_comm (2 ^ B.P)⁻¹ (List.sum _), h3, mul_sum,
    mul_sum]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    have hn' := getD_mem [] _ (mem_range.1 hn)
    rw [he _ hn', he' _ hn', (h.noExp j).1,
      show (finGeo B.L).A = B.L.Q from rfl]
    push_cast; field_simp; ring
  · ring

/-! ### The bound of the residual -/

/-- The number of the first coefficients of the residual that vanish. -/
def LegData.κ (L : LegData) (t : ℕ) : ℕ := (L.es.getD t (0, 0)).1

/-- The bound of `√|z| ^ m * log |z| ^ t` for `|z| ≤ 1`. -/
def logBound (m t : ℕ) : ℝ := (2 * t / m) ^ t

theorem abs_log_pow_le {m t : ℕ} (hm : t = 0 ∨ 0 < m) {z : ℝ} (hy : z ≠ 0)
    (hy1 : m = 0 ∨ |z| ≤ 1) : √|z| ^ m * |Real.log (|z|)| ^ t ≤ logBound m t := by
  have hr : 0 < √|z| := Real.sqrt_pos.2 (abs_pos.2 hy)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [logBound, pow_zero, pow_zero, mul_one]
    rcases hy1 with rfl | hy1
    · simp
    · exact pow_le_one₀ hr.le (Real.sqrt_le_one.2 hy1)
  · have hm' : 0 < m := hm.resolve_left ht.ne'
    have hy1 := hy1.resolve_left hm'.ne'
    have h1 : Real.log |z| = 2 * Real.log √|z| := by
      rw [Real.log_sqrt (abs_nonneg _)]; ring
    have h2 := Real.abs_log_mul_self_rpow_lt √|z| ((m : ℝ) / t) hr (Real.sqrt_le_one.2 hy1)
      (by positivity)
    have h3 : √|z| ^ m = (√|z| ^ ((m : ℝ) / t)) ^ t := by
      rw [← Real.rpow_mul_natCast hr.le, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
    rw [h1, h3, ← mul_pow, logBound]
    refine pow_le_pow_left₀ (by positivity) ?_ t
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), one_div_div] at h2
    calc _ = 2 * (|Real.log (√|z|)| * √|z| ^ ((m : ℝ) / t)) := by ring
      _ ≤ 2 * (t / m) := by linarith
      _ = _ := by ring

/-- The factor in front of a polynomial, times powers of `z`. -/
theorem abs_fac_mul (s a t k : ℕ) {z : ℝ} (hy : z ≠ 0) (h : 2 * a ≤ s + 2 * k) :
    |fac s a t z| * |z| ^ k = √|z| ^ (s + 2 * k - 2 * a) * |Real.log (|z|)| ^ t := by
  have hr : 0 < √|z| := Real.sqrt_pos.2 (abs_pos.2 hy)
  have h1 : |z| = √|z| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
  have h2 (k : ℕ) : |z| ^ k = √|z| ^ (2 * k) := by rw [pow_mul, ← h1]
  rw [fac, abs_div, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos hr, h2 a, h2 k,
    div_mul_eq_mul_div, div_eq_iff (by positivity)]
  calc _ = √|z| ^ (s + 2 * k) * |Real.log (|z|)| ^ t := by rw [pow_add]; ring
    _ = √|z| ^ (s + 2 * k - 2 * a + 2 * a) * |Real.log (|z|)| ^ t := by rw [Nat.sub_add_cancel h]
    _ = _ := by rw [pow_add]; ring

/-- The exponents of a block at finite `x` are such that the residual is bounded: `κ` coefficients
vanish, one power of `z` is lost by the division, and with a logarithm a power of the square root
has to be left. -/
structure Block.FinPow (B : Block) : Prop where
  one_le : ∀ t < B.L.es.length, 1 ≤ B.L.κ t
  pole : ∀ t < B.L.es.length, 2 * B.a + 2 ≤ B.s + 2 * B.L.κ t
  log : ∀ t < B.L.es.length, t = 0 ∨ 2 * B.a + 2 < B.s + 2 * B.L.κ t

/-- **The bound of the residual of a block** at finite `x`. -/
def Block.err (B : Block) : ℝ := (2 ^ B.P)⁻¹ * (B.L.n / (B.L.h * B.L.Q ^ B.L.D * B.L.R) *
  ∑ t ∈ range B.L.es.length,
    logBound (B.s + 2 * B.L.κ t - (2 * B.a + 2)) t * 2 ^ (B.L.es.getD t (0, 0)).2)

theorem Block.FinOk.abs_res_le (h : B.FinOk S o) (hp : B.FinPow) {x : ℝ} (hx : |B.L.z x| ≤ 1)
    (hz : B.L.z x ≠ 0) (s : Ord o) : |B.res S x s.1 s.2| ≤ B.err := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  have hok := finTest_sound h1 h2 s.1 (s.1.2.trans_le h.len)
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hh : (0 : ℝ) < B.L.h := by exact_mod_cast h.h_pos
  have h3 := h.mul_res x s (.inl hz)
  generalize B.L.z x = z at h3 hx hz
  have hz0 : 0 < |z| := abs_pos.2 hz
  have h4 := hok.abs_sum_le (s := B.s) (a := B.a) (z := z) (b := s.2)
    (by rw [h.ord]; exact s.2.2) hx
  have h5 : ∑ t ∈ range B.L.es.length, |fac B.s B.a t z| * (B.L.n *
      2 ^ (B.L.es.getD t (0, 0)).2 * |z| ^ ((B.L.es.getD t (0, 0)).1 +
        (B.L.U.get s.1).k.getD s.2 0)) ≤ ∑ t ∈ range B.L.es.length, |z| * B.L.n *
          (logBound (B.s + 2 * B.L.κ t - (2 * B.a + 2)) t * 2 ^ (B.L.es.getD t (0, 0)).2) := by
    refine sum_le_sum fun t ht => ?_
    replace ht := mem_range.1 ht
    obtain ⟨k, hk⟩ : ∃ k, B.L.κ t = k + 1 := ⟨B.L.κ t - 1, by have := hp.one_le t ht; omega⟩
    have h6 : 2 * B.a ≤ B.s + 2 * k := by have := hp.pole t ht; omega
    have h7 := abs_log_pow_le (m := B.s + 2 * k - 2 * B.a) (t := t)
      (by have := hp.log t ht; omega) hz (.inr hx)
    rw [← abs_fac_mul B.s B.a t k hz h6] at h7
    rw [show B.s + 2 * B.L.κ t - (2 * B.a + 2) = B.s + 2 * k - 2 * B.a by omega]
    calc _ ≤ |fac B.s B.a t z| * (B.L.n * 2 ^ (B.L.es.getD t (0, 0)).2 * |z| ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (abs_nonneg _)
          exact pow_le_pow_of_le_one (abs_nonneg _) hx (hk.symm.trans_le (Nat.le_add_right _ _))
      _ = |z| * B.L.n * (|fac B.s B.a t z| * |z| ^ k * 2 ^ (B.L.es.getD t (0, 0)).2) := by ring
      _ ≤ _ := by gcongr
  have h6 := h4.trans h5
  rw [← mul_sum] at h6
  have h7 : B.L.h * B.L.Q ^ B.L.D * B.L.R * |z| * |B.res S x s.1 s.2| ≤
      B.L.h * B.L.Q ^ B.L.D * B.L.R * |z| * B.err := by
    have h8 := congrArg abs h3
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (pow_pos hQ _),
      abs_of_pos hR, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ B.P)⁻¹)] at h8
    rw [h8]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    rw [Block.err]
    field_simp
  exact le_of_mul_le_mul_left h7 (by positivity)

end

end QED.FourLoop.Passage.Leg
