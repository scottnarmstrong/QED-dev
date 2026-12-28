/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLow
public import QED.FourLoop.Passage.RowTestCode
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp

/-!
# A leg at a singular point

At the centre `C / Q` of a leg the row is a sum of singular terms `Term.val`, with the rows of a
table `T` of integers, and of a rest that tends to zero.

* `heads Bs`: the singular functions of the blocks, in the order in which the rows are stored;
* `headTest`, `headCode`: the test that the first coefficients of the row of a block are those of
  the table;
* `tendsto_rest`: the rest tends to zero. This gives the hypotheses about the rows in
  `Packed.endOk_of_test` and `Packed.jointOk_of_test`, with `u = 0`;
* `jointOk_of_legs`, `endOk_of_legs`: a joint of two legs at a singular point, and the first point.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage.Packed (Head Data terms rowQ SingTest)
open QED.FourLoop.Passage.Packed (withMap withOrds rows withRows_eq)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-- The singular functions of a block. -/
def Block.heads (B : Block) : List Head :=
  (List.range B.L.es.length).map fun t => ⟨B.s, t, B.a⟩

/-- The singular functions of all blocks. -/
def heads (Bs : List Block) : List Head := Bs.flatMap Block.heads

/-! ### The test -/

/-- The table of the rows, by functions, orders and rows. -/
abbrev Tab := List (List (List (List ℤ)))

/-- The row `r` of the table, for the function `j` and the order `b`. -/
def Tab.at (T : Tab) (r j b : ℕ) : List ℤ := at' [] (at' [] (at' [] T j) b) r

/-- The first coefficients of the row of a block, from the row `r` of the table, which has the
denominator `n`. The factors are `f = 2 ^ P * Q ^ (D + a)` and `g = n * R ^ a`. -/
def headL (R a f g : ℕ) (l : List ℤ) : List ℤ := (List.range (Nat.succ a)).map fun i =>
  Int.ediv (Int.mul (at' 0 l i) (Int.ofNat (Nat.mul (Nat.pow R i) f))) (Int.ofNat g)

/-- The test that the division in `headL` is exact, and that there are no further coefficients. -/
def headE (R a f g : ℕ) (l : List ℤ) : Bool :=
  and (Nat.ble l.length (Nat.succ a)) (allBelow (fun i =>
    decide (Int.emod (Int.mul (at' 0 l i) (Int.ofNat (Nat.mul (Nat.pow R i) f))) (Int.ofNat g) = 0))
      (Nat.succ a))

/-- **The test of the first coefficients of a block** against the rows of the table, from the row
`r` on. -/
def Block.headTest (B : Block) (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n r : ℕ) : Bool :=
  bindN (Nat.mul (Nat.pow 2 B.P) (Nat.pow B.L.Q (Nat.add B.L.D B.a))) fun f =>
  bindN (Nat.mul n (Nat.pow B.L.R B.a)) fun g =>
  bindN (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) fun X =>
  and (allBelow (fun j => allBelow (fun t => allBelow (fun b =>
      headE B.L.R B.a f g (T.at (Nat.add r t) j b)) (B.L.U.get j).o) B.L.es.length) N)
    (lowTest S B.L m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
      (fun k => Nat.mul (Nat.pow X k) (Nat.pow B.L.Q (Nat.sub B.L.D k)))
      fun j t b => headL B.L.R B.a f g (T.at (Nat.add r t) j b))

/-- The tests of all blocks. The rows of the table follow each other in the order of `heads`. -/
def headTests (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n : ℕ) (Bs : List Block) : ℕ → Bool :=
  List.rec (fun _ => true) (fun B _ ih r =>
    and (B.headTest N S m₁ T n r) (ih (Nat.add r B.L.es.length))) Bs

/-- **The test of the first coefficients** for a stored system with `O` orders, and for a stored
table with coefficients of `v` bits and `k` rows. -/
def headCode (O : ℕ) (X : List ℕ) (v k : ℕ) (Y : List (ℕ × ℕ)) (N m₁ n : ℕ) (Bs : List Block)
    (r : ℕ) : Bool :=
  withCols O X fun S => bindN (Nat.pow 2 v) fun A => bindN (Nat.pow 2 (Nat.pred v)) fun H =>
    withMap (fun y => withOrds v A H k y.1 y.2) Y fun T => headTests N S m₁ T n Bs r

theorem headCode_eq (O : ℕ) (X : List ℕ) (v k : ℕ) (Y : List (ℕ × ℕ)) (N m₁ n : ℕ)
    (Bs : List Block) (r : ℕ) :
    headCode O X v k Y N m₁ n Bs r = headTests N (cols O X) m₁ (rows v k Y) n Bs r := by
  rw [headCode, withCols_eq, bindN_eq, bindN_eq]
  exact withRows_eq v k Y _

/-! ### Polynomials -/

/-- A polynomial is the sum of its first coefficients and of a multiple of a power. -/
theorem exists_split : ∀ (κ : ℕ) (p : ℤ[X]),
    ∃ q : ℤ[X], p = ∑ i ∈ range κ, C (p.coeff i) * X ^ i + X ^ κ * q
  | 0, p => ⟨p, by simp⟩
  | κ + 1, p => by
    obtain ⟨q, hq⟩ := exists_split κ p.divX
    refine ⟨q, ?_⟩
    conv_lhs => rw [← divX_mul_X_add p, hq]
    rw [sum_range_succ', add_mul, sum_mul]
    simp only [coeff_divX, pow_zero, mul_one]
    rw [show X ^ κ * q * X = X ^ (κ + 1) * q by ring, add_right_comm]
    congr 2
    exact sum_congr rfl fun i _ => by ring

variable {N : ℕ} {o : Fin N → ℕ} {S : List Col} {B : Block} {T : Tab} {m₁ m₂ n r : ℕ}

theorem Block.FinOk.lowTest_sound (h : B.FinOk S o) (h1 : sumTest S m₁ m₂ = true)
    {tgt : ℕ → ℕ → ℕ → List ℤ}
    (h2 : lowTest S B.L m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
      (fun k => Nat.mul (Nat.pow (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) k)
        (Nat.pow B.L.Q (Nat.sub B.L.D k))) tgt = true) (s : Ord o) {t : ℕ}
    (ht : t < B.L.es.length) {i : ℕ} (hi : i < (tgt s.1 t s.2).length) :
    (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2).coeff i =
      (tgt s.1 t s.2).getD i 0 := by
  refine Leg.lowTest_sound (G := finGeo B.L) rfl (fun k _ => ?_) (fun k hk => ?_) h1 h2 s.1
    (s.1.2.trans_le h.len) t ht s.2 (by rw [h.ord]; exact s.2.2) i hi
  · simp [finGeo]
  · have hy : MulLe (C (B.L.C : ℤ) + C (B.L.R : ℤ) * X) (B.L.C + B.L.R) := by
      simpa using (MulLe.C (B.L.C : ℤ)).add ((MulLe.C (B.L.R : ℤ)).mul MulLe.X)
    refine ((hy.pow k).mul (MulLe.C ((B.L.Q : ℤ) ^ (B.L.D - k)))).mono ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc _ ≤ max (B.L.C + B.L.R) B.L.Q ^ k * max (B.L.C + B.L.R) B.L.Q ^ (B.L.D - k) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max (B.L.C + B.L.R) B.L.Q ^ B.L.D := by rw [← pow_add, Nat.add_sub_cancel' hk]
      _ = _ := rfl

/-- **The row of a block** in terms of the integer polynomials. -/
theorem Block.FinOk.row_eq (h : B.FinOk S o) (x : ℝ) (s : Ord o) :
    B.row S o x s = (2 ^ B.P * B.L.Q ^ B.L.D : ℝ)⁻¹ * ∑ t ∈ range B.L.es.length,
      fac B.s B.a t (B.L.z x) * aeval (B.L.z x)
        (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2) := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h.test
  have hok := finTest_sound h1 h2 s.1 (s.1.2.trans_le h.len)
  have hQ : (B.L.Q : ℝ) ≠ 0 := by exact_mod_cast h.Q_pos.ne'
  have hR : (B.L.R : ℝ) ≠ 0 := by exact_mod_cast h.R_pos.ne'
  have hz : B.L.C + B.L.R * B.L.z x = B.L.Q * x := by rw [LegData.z]; field_simp; ring
  have he (n : ℕ) (hn : n < (S.getD s.1 default).e.length) :
      aeval (B.L.z x) ((finGeo B.L).e B.L.wide s.1 ((S.getD s.1 default).e.getD n [])) =
        B.L.Q ^ B.L.D * evp ((S.getD s.1 default).e.getD n []) x := by
    have h3 := hok.len_e _ (getD_mem [] _ hn)
    have h4 : (finGeo B.L).D + (B.L.wide.get s.1).a - (B.L.wide.get s.1).q = 0 := by
      rw [wide_a, wide_q, (h.noExp _).1, (h.noExp _).2]; simp [finGeo]
    rw [wide_a, wide_q] at h4
    rw [Geo.e, wide_a, wide_q, h4]
    refine aeval_finGeo (h3.trans ?_) hz
    simp [finGeo]
  rw [Block.row, rowE]
  simp only [rowPol, Block.mu, LegData.val, map_sum, map_mul]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun n hn => ?_
  rw [he n (mem_range.1 hn)]
  field_simp

/-! ### The rest -/

/-- The value of a singular term with the row `r` of the table. -/
def headVal (T : Tab) (n : ℕ) (C Q R : ℕ) (H : Head) (r : ℕ) (x : ℝ) (s : Ord o) : ℝ :=
  weight (R / Q) (C / Q) H.s H.t x * (rowQ T r ((Q : ℝ) * x - (C : ℤ)) s / n / (x - C / Q) ^ H.k)

/-- **The rest of a block.** -/
theorem Block.FinOk.tendsto_rest (h : B.FinOk S o) (h1 : sumTest S m₁ m₂ = true) (hn : 0 < n)
    (h2 : B.headTest N S m₁ T n r = true) (s : Ord o) :
    Tendsto (fun x => B.row S o x s - ∑ t ∈ range B.L.es.length,
      headVal T n B.L.C B.L.Q B.L.R ⟨B.s, t, B.a⟩ (r + t) x s) (𝓝[≠] (B.L.C / B.L.Q : ℝ))
        (𝓝 0) := by
  unfold Block.headTest at h2
  simp only [bindN_eq, Bool.and_eq_true] at h2
  obtain ⟨h2, h3⟩ := h2
  have hQ : (0 : ℝ) < B.L.Q := by exact_mod_cast h.Q_pos
  have hR : (0 : ℝ) < B.L.R := by exact_mod_cast h.R_pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hρ : (0 : ℝ) < B.L.R / B.L.Q := by positivity
  set p : ℝ := B.L.C / B.L.Q with hp
  -- the split of the polynomials
  choose q hq using fun t => exists_split (B.a + 1)
    (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2)
  have key (t : ℕ) (ht : t ∈ range B.L.es.length) (x : ℝ) (hx : x ≠ p) :
      (2 ^ B.P * B.L.Q ^ B.L.D : ℝ)⁻¹ * (fac B.s B.a t (B.L.z x) * aeval (B.L.z x)
        (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2)) -
          headVal T n B.L.C B.L.Q B.L.R ⟨B.s, t, B.a⟩ (r + t) x s =
        (2 ^ B.P * B.L.Q ^ B.L.D : ℝ)⁻¹ * (B.L.Q / B.L.R) *
          (weight (B.L.R / B.L.Q) p B.s t x * (x - p)) * aeval (B.L.z x) (q t) := by
    have hz : B.L.z x = (x - p) / (B.L.R / B.L.Q) := by rw [LegData.z, hp]; field_simp
    have hz0 : B.L.z x ≠ 0 := by rw [hz]; exact div_ne_zero (sub_ne_zero.2 hx) hρ.ne'
    have h4 := allBelow_sound (allBelow_sound (allBelow_sound h2 s.1 s.1.2) t (mem_range.1 ht)) s.2
      (by rw [h.ord]; exact s.2.2)
    simp only [headE, Bool.and_eq_true] at h4
    obtain ⟨h4, h5⟩ := h4
    replace h4 := Nat.le_of_ble_eq_true h4
    have h6 (i : ℕ) (hi : i < B.a + 1) : (B.L.R : ℝ) ^ B.a * n *
        (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2).coeff i =
          (T.at (r + t) s.1 s.2).getD i 0 * B.L.R ^ i * (2 ^ B.P * B.L.Q ^ (B.L.D + B.a)) := by
      rw [h.lowTest_sound h1 h3 s (mem_range.1 ht) (by simpa [headL] using hi)]
      have h7 := of_decide_eq_true (allBelow_sound h5 i hi)
      have h8 : Int.ofNat (n * B.L.R ^ B.a) * (headL B.L.R B.a (2 ^ B.P * B.L.Q ^ (B.L.D + B.a))
          (n * B.L.R ^ B.a) (T.at (r + t) s.1 s.2)).getD i 0 =
            at' 0 (T.at (r + t) s.1 s.2) i * Int.ofNat (B.L.R ^ i *
              (2 ^ B.P * B.L.Q ^ (B.L.D + B.a))) := by
        rw [headL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
        exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h7)
      rw [at'_eq] at h8
      have h9 := congrArg (fun z : ℤ => (z : ℝ)) h8
      simp only [Int.ofNat_eq_natCast] at h9
      push_cast at h9
      refine Eq.trans ?_ (h9.trans (by ring))
      rw [mul_comm ((B.L.R : ℝ) ^ B.a)]
      rfl
    -- the two values
    have h7 : (B.L.Q : ℝ) * x - (B.L.C : ℤ) = B.L.R * B.L.z x := by
      rw [LegData.z]; push_cast; field_simp
    have h8 : x - p = B.L.R / B.L.Q * B.L.z x := by rw [hz]; field_simp
    have h9 : fac B.s B.a t (B.L.z x) = weight (B.L.R / B.L.Q) p B.s t x / B.L.z x ^ B.a := by
      rw [fac, weight_eq hρ, sub_zero, hz]
    have h10 : rowQ T (r + t) (B.L.R * B.L.z x) s = ∑ i ∈ range (B.a + 1),
        ((T.at (r + t) s.1 s.2).getD i 0 : ℝ) * (B.L.R * B.L.z x) ^ i := by
      have h11 : rowQ T (r + t) (B.L.R * B.L.z x) s =
          evp (T.at (r + t) s.1 s.2) (B.L.R * B.L.z x) := by
        rw [rowQ, Tab.at, at'_eq, at'_eq, at'_eq]
      rw [h11, evp_eq]
      refine sum_subset (range_mono h4) fun i _ hi => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
      simp
    have h11 : aeval (B.L.z x) (rowPol (finGeo B.L) B.L.wide B.L.u (S.getD s.1 default) s.1 t s.2) =
        (∑ i ∈ range (B.a + 1), ((T.at (r + t) s.1 s.2).getD i 0 * B.L.R ^ i *
          (2 ^ B.P * B.L.Q ^ (B.L.D + B.a)) / (B.L.R ^ B.a * n) : ℝ) * B.L.z x ^ i) +
            B.L.z x ^ (B.a + 1) * aeval (B.L.z x) (q t) := by
      conv_lhs => rw [hq t]
      simp only [map_add, map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [← h6 i (mem_range.1 hi)]
      field_simp
    rw [headVal, h7, h10, ← hp, h8, h9, h11]
    generalize B.L.z x = z at hz0 ⊢
    generalize weight (B.L.R / B.L.Q) p B.s t x = W
    generalize aeval z (q t) = Y
    have h12 : ∑ i ∈ range (B.a + 1), ((T.at (r + t) s.1 s.2).getD i 0 * B.L.R ^ i *
        (2 ^ B.P * B.L.Q ^ (B.L.D + B.a)) / (B.L.R ^ B.a * n) : ℝ) * z ^ i =
          (2 ^ B.P * B.L.Q ^ (B.L.D + B.a)) / (B.L.R ^ B.a * n) * ∑ i ∈ range (B.a + 1),
            ((T.at (r + t) s.1 s.2).getD i 0 : ℝ) * (B.L.R * z) ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    rw [h12, mul_pow, div_pow, pow_add, pow_succ z]
    field_simp
    ring
  -- the limit
  have h4 : Tendsto (fun x => ∑ t ∈ range B.L.es.length, (2 ^ B.P * B.L.Q ^ B.L.D : ℝ)⁻¹ *
      (B.L.Q / B.L.R) * (weight (B.L.R / B.L.Q) p B.s t x * (x - p)) * aeval (B.L.z x) (q t))
        (𝓝[≠] p) (𝓝 0) := by
    refine (tendsto_finsetSum (a := fun _ => (0 : ℝ)) _ fun t _ => ?_).trans_eq
      (congrArg _ sum_const_zero)
    have h5 : Continuous fun x => aeval (B.L.z x) (q t) := by
      refine (Polynomial.continuous_aeval (q t)).comp ?_
      unfold LegData.z
      fun_prop
    have h6 := ((tendsto_weight_mul_sub (p := p) hρ B.s t).const_mul
      ((2 ^ B.P * B.L.Q ^ B.L.D : ℝ)⁻¹ * (B.L.Q / B.L.R))).mul
        ((h5.tendsto p).mono_left nhdsWithin_le_nhds)
    simpa only [mul_zero, zero_mul] using h6
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [h.row_eq, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun t ht => (key t ht x hx).symm

/-! ### All blocks -/

theorem sum_terms (T : Tab) (n C Q R r : ℕ) (P : List Head) (x : ℝ) (s : Ord o) :
    (∑ t, (terms T C Q n r P t).val (R / Q) (C / Q) x) s =
      ∑ t ∈ range P.length, headVal T n C Q R (P.getD t ⟨0, 0, 0⟩) (r + t) x s := by
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range
    (fun t => headVal T n C Q R (P.getD t ⟨0, 0, 0⟩) (r + t) x s)]
  refine sum_congr rfl fun t _ => ?_
  rw [getD_of_lt _ _ t.2]
  rfl

theorem length_heads (B : Block) : B.heads.length = B.L.es.length := by simp [Block.heads]

/-- **The row at the centre of a leg.** The difference of the row and of the singular terms, with
the rows of the table `T`, tends to zero. All blocks have the same centre and radius. -/
theorem tendsto_rest {C Q R : ℕ} {Bs : List Block} (h1 : sumTest S m₁ m₂ = true) (hn : 0 < n)
    (h : ∀ B ∈ Bs, B.FinOk S o ∧ B.L.C = C ∧ B.L.Q = Q ∧ B.L.R = R)
    (h2 : headTests N S m₁ T n Bs r = true) :
    Tendsto (fun x => finRow Bs S o x -
      ∑ t, (terms T C Q n r (heads Bs) t).val (R / Q) (C / Q) x) (𝓝[≠] (C / Q : ℝ)) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun s => ?_
  simp only [Pi.sub_apply, sum_terms, Pi.zero_apply]
  induction Bs generalizing r with
  | nil => simp [finRow, heads]
  | cons B Bs ih =>
    obtain ⟨⟨h3, h4, h5, h6⟩, h7⟩ := List.forall_mem_cons.1 h
    obtain ⟨h8, h9⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
    have h10 := h3.tendsto_rest h1 hn h8 s
    rw [h4, h5, h6] at h10
    have h11 := h10.add (ih h7 h9)
    rw [add_zero] at h11
    refine h11.congr fun x => ?_
    have h12 : heads (B :: Bs) = B.heads ++ heads Bs := rfl
    rw [h12, List.length_append, sum_range_add, length_heads]
    have h13 : ∑ t ∈ range B.L.es.length, headVal T n C Q R
        ((B.heads ++ heads Bs).getD t ⟨0, 0, 0⟩) (r + t) x s = ∑ t ∈ range B.L.es.length,
          headVal T n C Q R ⟨B.s, t, B.a⟩ (r + t) x s := by
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      rw [List.getD_append _ _ _ _ (by rwa [length_heads]), getD_of_lt _ _ (by rwa [length_heads])]
      simp [Block.heads]
    have h14 : ∑ t ∈ range (heads Bs).length, headVal T n C Q R
        ((B.heads ++ heads Bs).getD (B.L.es.length + t) ⟨0, 0, 0⟩) (r + (B.L.es.length + t)) x s =
          ∑ t ∈ range (heads Bs).length, headVal T n C Q R ((heads Bs).getD t ⟨0, 0, 0⟩)
            (Nat.add r B.L.es.length + t) x s := by
      refine sum_congr rfl fun t _ => ?_
      rw [List.getD_append_right _ _ _ _ (by rw [length_heads]; omega), length_heads,
        Nat.add_sub_cancel_left, ← Nat.add_assoc]
      rfl
    have h15 : finRow (B :: Bs) S o x s = B.row S o x s + finRow Bs S o x s := by
      rw [finRow, List.map_cons, List.sum_cons, Pi.add_apply, finRow]
    rw [h13, h14, h15]
    ring

/-- The constant terms of the first row of the table, with the denominator `n`, are at most
`E / F` in absolute value. -/
def finSmall (T : Tab) (N : ℕ) (os : List ℕ) (n E F : ℕ) : Bool := and (Nat.blt 0 F) (allBelow
  (fun j => allBelow (fun b =>
    Nat.ble (Nat.mul (Int.natAbs (at' 0 (T.at 0 j b) 0)) F) (Nat.mul E n))
      (Nat.succ (at' 0 os j))) N)

theorem abs_fin_le {d : Data} {E F : ℕ} (h : finSmall T N d.os d.n E F = true) (hn : 0 < d.n)
    (ho : ∀ i : Fin N, d.os.getD i 0 = o i) (i : Ord o) : |d.fin T i| ≤ E / F := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.blt_eq.mp h1
  have hn' : (0 : ℝ) < d.n := by exact_mod_cast hn
  have h3 := allBelow_sound h2 i.1 i.1.2
  rw [at'_eq 0 d.os, ho] at h3
  have h4 := Nat.le_of_ble_eq_true (allBelow_sound h3 i.2 i.2.2)
  have h5 : d.fin T i = (at' 0 (T.at 0 i.1 i.2) 0 : ℤ) / d.n := by
    rw [Data.fin, Packed.vec, rowQ, at'_eq, Tab.at, at'_eq, at'_eq, at'_eq]
    congr 1
    cases ((T.getD i.1 []).getD i.2 []).getD 0 [] with
    | nil => simp
    | cons c l => rw [evp_cons, zero_mul, add_zero]; rfl
  rw [h5, abs_div, abs_of_pos hn', div_le_div_iff₀ hn' hF, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h4

/-! ### Joints -/

/-- The row minus its singular terms. -/
def rest (T : Tab) (n C Q R r : ℕ) (Bs : List Block) (S : List Col) (o : Fin N → ℕ) (x : ℝ) :
    Ord o → ℝ :=
  finRow Bs S o x - ∑ t, (terms T C Q n r (heads Bs) t).val (R / Q) (C / Q) x

theorem row_eq_rest {P : List Head} {a : ℤ} {b C Q R : ℕ} {Bs : List Block} (hP : P = heads Bs)
    (ha : a = C) (hb : b = Q) (x : ℝ) : finRow Bs S o x =
      rest T n C Q R r Bs S o x + ∑ t, (terms T a b n r P t).val (R / Q) (C / Q) x := by
  subst hP ha hb
  exact (sub_add_cancel _ _).symm

variable {W : RowData (Ord o)} {e : Ord o → ℝ → ℝ} {m : Ord o → Ord o → ℝ → ℝ} {bad : Finset ℝ}
  {d : Data} {η t₀ : Ord o → ℝ} {C Q R R' : ℕ} {Bs Bs' : List Block}

/-- **A joint of two legs at a singular point** `C / Q`. The common table of the two rows is `T`.
The error is the difference of the finite parts, which is the first row of the table. -/
theorem jointOk_of_legs {k : ℕ} (h : SingTest d N S T) (ho : ∀ i : Fin N, d.os.getD i 0 = o i)
    (hc : Coeffs e m bad)
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x)
    (h1 : sumTest S m₁ m₂ = true) (hxs : d.xs = []) (hC : 0 < C) (hR : 0 < R) (hR' : 0 < R')
    (ha : d.a = C) (hb : d.b = Q) (hp : W.p (k + 1) = C / Q) (hk : k + 1 ≤ W.K)
    (hm : k + 1 < W.K → W.p (k + 1) < W.p (k + 2))
    (hB : ∀ B ∈ Bs, B.FinOk S o ∧ B.L.C = C ∧ B.L.Q = Q ∧ B.L.R = R)
    (hB' : ∀ B ∈ Bs', B.FinOk S o ∧ B.L.C = C ∧ B.L.Q = Q ∧ B.L.R = R')
    (hP : d.P = heads Bs) (hP' : d.P' = heads Bs')
    (ht : headTests N S m₁ T d.n Bs 1 = true)
    (ht' : headTests N S m₁ T d.n Bs' (1 + d.P.length) = true)
    (hl : ∀ x, W.lam k x = finRow Bs S o x) (hl' : ∀ x, W.lam (k + 1) x = finRow Bs' S o x)
    (hη : ∀ i, |d.fin T i| ≤ η i) (hδ : η ⬝ᵥ W.bound (k + 1) (W.p (k + 1)) ≤ W.δ (k + 1)) :
    W.JointOk e m k := by
  have hd := h.1
  simp only [Packed.dataOk, Bool.and_eq_true] at hd
  have hQ : 0 < Q := hb ▸ Nat.blt_eq.mp hd.1.1.1
  have hn : 0 < d.n := Nat.blt_eq.mp hd.1.1.2
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR1 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR2 : (0 : ℝ) < R' := by exact_mod_cast hR'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  refine Packed.jointOk_of_test (rho := rest T d.n C Q R 1 Bs S o)
    (rho' := rest T d.n C Q R' (1 + d.P.length) Bs' S o) (u := 0) (u' := 0) (v := -d.fin T)
    (ρ := R / Q) (ρ' := R' / Q) h ho hc hS hxs (by positivity) (by positivity)
    (by rw [hp]; positivity) (by rw [hp, ha, hb]; push_cast; field_simp) hk hm
    (.of_forall fun x => ?_) ?_ (.of_forall fun x => ?_) ?_ (fun i => by simp)
    (fun i => by simpa using hη i) hδ
  · rw [hl, hp]
    exact row_eq_rest hP ha hb x
  · rw [hp]
    exact (tendsto_rest h1 hn hB ht).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  · rw [hl', hp]
    exact row_eq_rest hP' ha hb x
  · rw [hp]
    exact (tendsto_rest h1 hn hB' ht').mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)

/-- **The first point**, if it is singular. The error is the difference of the target and of the
finite part of the row, which is the first row of the table. -/
theorem endOk_of_legs {Φ : (Ord o → ℝ) → Prop} (h : SingTest d N S T)
    (ho : ∀ i : Fin N, d.os.getD i 0 = o i) (hc : Coeffs e m bad)
    (hS : ∀ x, 0 < x → x ∉ bad → leadMat S o x * mat e m x = coeffMat S o x)
    (h1 : sumTest S m₁ m₂ = true) (hC : 0 < C) (hR : 0 < R) (ha : d.a = C) (hb : d.b = Q)
    (hp : W.p 0 = C / Q) (hm : 0 < W.K → W.p 0 < W.p 1)
    (hB : ∀ B ∈ Bs, B.FinOk S o ∧ B.L.C = C ∧ B.L.Q = Q ∧ B.L.R = R)
    (hP : d.P = []) (hP' : d.P' = heads Bs) (ht : headTests N S m₁ T d.n Bs 1 = true)
    (hl : ∀ x, W.lam 0 x = finRow Bs S o x)
    (hΦ : ∀ y, Φ y → ∀ r < d.xs.length, d.extra T r ⬝ᵥ y = 0)
    (hη : ∀ i, |t₀ i - d.fin T i| ≤ η i) (hδ : η ⬝ᵥ W.bound 0 (W.p 0) ≤ W.δ 0) :
    W.EndOk e m t₀ Φ := by
  have hd := h.1
  simp only [Packed.dataOk, Bool.and_eq_true] at hd
  have hQ : 0 < Q := hb ▸ Nat.blt_eq.mp hd.1.1.1
  have hn : 0 < d.n := Nat.blt_eq.mp hd.1.1.2
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR1 : (0 : ℝ) < R := by exact_mod_cast hR
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have h2 : 1 + d.P.length = 1 := by rw [hP]; rfl
  refine Packed.endOk_of_test (rho := rest T d.n C Q R 1 Bs S o) (u := 0) (v := t₀ - d.fin T)
    (ρ := R / Q) h ho hc hS hP (by positivity) (by rw [hp]; positivity)
    (by rw [hp, ha, hb]; push_cast; field_simp) hm hΦ (.of_forall fun x => ?_) ?_
    (fun i => by simp) hη hδ
  · rw [hl, hp]
    simp only [Data.right, h2]
    exact row_eq_rest hP' ha hb x
  · rw [hp]
    exact (tendsto_rest h1 hn hB ht).mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)

end

end QED.FourLoop.Passage.Leg
