/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRowsJoint
public import QED.FourLoop.Passage.PathRowTests

/-!
# The second row with any real numbers at infinity

`RowToInfinity` requires that the limit of the second row at infinity is a known rational number.
Here the limit is any real number (`RowToRealLimit.limit`): the functions of the path may tend to
numbers that are known only up to an error, such as values of the zeta function.

The row limit is a finite sum of the constants from the bounds at infinity, with rational weights
(`RowToRealLimitTests.limit_row`). Individual functions need only obey their stated size estimates.
The weights can be rounded. The estimate `abs_sum_mul_sub_le` needs a centre and an error for
each constant unless both the stored weight and its error are zero.

`abs_total_sub_le_of_rows` puts both rows together. A row with a known rational number at infinity
is the case with the error zero.
-/

open Finset Polynomial Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

open QED.FourLoop.Ends (theta)

/-! ### Values that are known up to an error -/

/-- **A sum of real numbers that are known up to errors.** The numbers `v i` have the centres `q i`
and errors `ρ i`. The weights `W i` are stored as `w i` with errors `η i`. We need an enclosure
of `v i` whenever `w i ≠ 0` or `η i ≠ 0`. Under the stated error budget the weighted sum is
within `κ` of `u`. -/
theorem abs_sum_mul_sub_le {ι : Type*} {s : Finset ι} {W w η q ρ : ι → ℚ} {v : ι → ℝ}
    (hW : ∀ i ∈ s, |W i - w i| ≤ η i)
    (hv : ∀ i ∈ s, w i ≠ 0 ∨ η i ≠ 0 → |v i - q i| ≤ ρ i) {u κ : ℚ}
    (hκ : ∑ i ∈ s, (|w i| * ρ i + η i * (|q i| + ρ i)) + |∑ i ∈ s, w i * q i - u| ≤ κ) :
    |∑ i ∈ s, (W i : ℝ) * v i - u| ≤ κ := by
  have h1 : |∑ i ∈ s, (W i : ℝ) * v i - ((∑ i ∈ s, w i * q i : ℚ) : ℝ)| ≤
      ((∑ i ∈ s, (|w i| * ρ i + η i * (|q i| + ρ i)) : ℚ) : ℝ) := by
    push_cast
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have h2 : |(W i : ℝ) - w i| ≤ η i := by exact_mod_cast hW i hi
    by_cases h : w i ≠ 0 ∨ η i ≠ 0
    · have h3 := hv i hi h
      have h4 : |v i| ≤ |(q i : ℝ)| + ρ i := by
        have := abs_add_le (q i : ℝ) (v i - q i)
        rw [add_sub_cancel] at this
        linarith
      rw [show (W i : ℝ) * v i - w i * q i = w i * (v i - q i) + (W i - w i) * v i by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul h2 h4 (abs_nonneg _) ((abs_nonneg _).trans h2)
    · obtain ⟨h5, h6⟩ := not_or.1 h
      rw [not_not] at h5 h6
      rw [h5, h6, Rat.cast_zero, sub_zero] at h2
      rw [h5, h6, abs_nonpos_iff.1 h2]
      simp
  have h2 : ((∑ i ∈ s, (|w i| * ρ i + η i * (|q i| + ρ i)) : ℚ) : ℝ) +
      |((∑ i ∈ s, w i * q i : ℚ) : ℝ) - u| ≤ κ := by exact_mod_cast hκ
  exact (abs_sub_le _ _ _).trans ((add_le_add_left h1 _).trans h2)

/-! ### The second row -/

variable {n : ℕ}

/-- **The second row, from `t = 1` to infinity, with any limit there.** The fields are those of
`RowToInfinity`, without the known number at infinity. -/
structure RowToRealLimit (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
    (G : ℝ → Fin n → ℝ) (r : RowFunctions (n := n)) where
  ε : ℚ
  change : r.IsChange e m bad
  legs : CheckedOffFinite (r.D.row r.N) (eqE r.D.sys) (eqM r.D.sys)
  err : decide (r.D.totalQ r.N ≤ ε) = true
  first : (r.D.row r.N).p 0 = 1
  bound : (r.D.row r.N).Bounded (r.ordValueAt G)
  -- infinity
  Es : List EndData
  R : ℕ
  Q : ℕ
  M : ℕ
  d : ℕ
  Xs : List Further
  σ : ℕ → Size
  τ : ℕ → Size
  con : ℕ → Bool
  X : ℝ → Fin Xs.length → ℝ
  /-- the constants of the functions of the row at infinity -/
  c : Fin r.N → ℝ
  len : r.D.far.length = Es.length
  hR : 0 < R
  hQ : 0 < Q
  fin : FarCon ((r.D.far.map Prod.fst).zip Es) r.D.sys r.N R Q M d Xs σ τ con
  hX : ∀ᶠ x in atTop, ∀ a, evp Xs[a].1 x * X x a =
    ∑ j : Fin r.N, evp (Xs[a].get j) x * r.valueAt G x j
  size : ∀ j : Fin r.N, (σ j).Holds
    (fun z => r.valueAt G (Q / (R * z)) j - if con j then c j else 0) 0
  sizeX : ∀ a : Fin Xs.length, (τ a).Holds (fun z => X (Q / (R * z)) a) 0

variable {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ} {bad : Finset ℝ} {G : ℝ → Fin n → ℝ}
  {r : RowFunctions (n := n)}

/-- The limit of the second row at infinity: the constants with their weights. -/
noncomputable def RowToRealLimit.limit (b : RowToRealLimit e m bad G r) : ℝ :=
  ∑ j : Fin r.N, (farCon ((r.D.far.map Prod.fst).zip b.Es) b.R b.Q b.M b.d b.Xs b.σ b.con j : ℝ) *
    (if b.con j then b.c j else 0)

/-- The second row has a limit at `t = 1`. It is close to the limit at infinity. -/
theorem RowToRealLimit.ends (b : RowToRealLimit e m bad G r) (hG : Solution e m G)
    (hc : Coeffs e m bad) : ∃ L,
    Tendsto (fun x => (r.D.row r.N).lam 0 x ⬝ᵥ r.ordValueAt G x) (𝓝[>] 1) (𝓝 L) ∧
      |L - b.limit| ≤ b.ε := by
  obtain ⟨L, L', h1, h2, h0⟩ := b.legs.ends (b.change.solution hG hc) b.bound
  refine ⟨L, b.first ▸ h1, ?_⟩
  have h3 := Stored.limit_last (D := r.D) (G := r.valueAt G) b.len b.hR b.hQ b.fin b.hX b.size
    b.sizeX (L := L') h2
  rw [RowToRealLimit.limit, ← h3]
  exact h0.trans (Stored.totalLegs_le b.err)

/-! ### Both rows -/

/-- **A sum of values at `t = 0` from two rows.** The sum has the coefficients `C k` at the places
`loc k`. The weights of the first row are these coefficients up to `η`, and `β` are bounds of the
values at `t = 0`. The limit of the second row at infinity is within `κ` of `u`. Then the sum is
within `ε` of `v`. -/
theorem abs_total_sub_le_of_rows (hG : Solution e m G) (hc : Coeffs e m bad)
    {r r' : RowFunctions (n := n)} (a : RowFromZero e m bad G r) (b : RowToRealLimit e m bad G r')
    {δ : ℚ} (hJ : JointAtOne r r' a.l G δ) {I : Finset ℕ} {C : ℕ → ℚ} {loc : ℕ → Fin n}
    {η β : Fin n → ℚ} (hw : ∀ i, |a.weight i - ∑ k ∈ I with loc k = i, C k| ≤ η i)
    (hβ : ∀ i, η i ≠ 0 → |G 0 i| ≤ β i) {u κ : ℚ} (hu : |b.limit - u| ≤ κ) {v ε : ℚ}
    (hε : ∑ i, η i * β i + a.ε + δ + b.ε + κ + |u - v| ≤ ε) :
    |∑ k ∈ I, (C k : ℝ) * G 0 (loc k) - v| ≤ ε := by
  obtain ⟨L, h1, h2⟩ := a.ends hG hc
  obtain ⟨L', h3, h4⟩ := b.ends hG hc
  have h5 := hJ L L' h1 h3
  have h6 : ∑ k ∈ I, (C k : ℝ) * G 0 (loc k) =
      ∑ i, ((∑ k ∈ I with loc k = i, C k : ℚ) : ℝ) * G 0 i := by
    rw [← sum_fiberwise I loc]
    refine sum_congr rfl fun i _ => ?_
    rw [Rat.cast_sum, Finset.sum_mul]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  have h7 : |∑ i, (a.weight i : ℝ) * G 0 i - ∑ k ∈ I, (C k : ℝ) * G 0 (loc k)| ≤
      ((∑ i, η i * β i : ℚ) : ℝ) := by
    rw [h6, ← sum_sub_distrib, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h8 : |(a.weight i : ℝ) - ((∑ k ∈ I with loc k = i, C k : ℚ) : ℝ)| ≤ η i := by
      exact_mod_cast hw i
    rw [← sub_mul, abs_mul, Rat.cast_mul]
    by_cases h9 : η i = 0
    · rw [h9, Rat.cast_zero] at h8 ⊢
      rw [le_antisymm h8 (abs_nonneg _), zero_mul, zero_mul]
    · exact mul_le_mul h8 (hβ i h9) (abs_nonneg _) ((abs_nonneg _).trans h8)
  have h8 : ((∑ i, η i * β i : ℚ) : ℝ) + a.ε + δ + b.ε + κ + |(u : ℝ) - v| ≤ ε := by
    exact_mod_cast hε
  rw [abs_sub_comm] at h7
  have e1 := abs_sub_le (∑ k ∈ I, (C k : ℝ) * G 0 (loc k)) (∑ i, (a.weight i : ℝ) * G 0 i) L
  have e2 := abs_sub_le (∑ k ∈ I, (C k : ℝ) * G 0 (loc k)) L L'
  have e3 := abs_sub_le (∑ k ∈ I, (C k : ℝ) * G 0 (loc k)) L' b.limit
  have e4 := abs_sub_le (∑ k ∈ I, (C k : ℝ) * G 0 (loc k)) b.limit u
  have e5 := abs_sub_le (∑ k ∈ I, (C k : ℝ) * G 0 (loc k)) u v
  linarith

/-! ### The second row from finite tests -/

variable (r G) in
/-- **The data and tests of the second row, with any limit at infinity.** The fields are those of
`RowToInfinityTests`, without the condition that a value with a weight different from zero is known.
A function of the row that has no constant (`con j = false`) still needs values known to be zero. -/
structure RowToRealLimitTests (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
    (Z : SizesAtInfinity G) (β : ℕ → Fin n → ℚ) (g : Fin n → ℕ) (β' : Fin n → ℚ) where
  ε : ℚ
  change : r.IsChange e m bad
  legs : CheckedOffFinite (r.D.row r.N) (eqE r.D.sys) (eqM r.D.sys)
  err : decide (r.D.totalQ r.N ≤ ε) = true
  first : (r.D.row r.N).p 0 = 1
  hB : ∀ k < r.D.K, ∀ j : Fin r.N, ∑ i, taylorBound (r.S j i) (r.D.x k) (r.D.x (k + 1)) * β k i ≤
      r.D.b k j
  /-- the entries of `S` are numbers -/
  c : Fin r.N → Fin n → ℚ
  one : 1 ≤ r.D.x r.D.K
  hS : ∀ j i, r.S j i = C (c j i)
  hA : ∀ j i, c j i ≠ 0 → (g i : ℤ) ≤ r.D.as.getD j 0
  hB' : ∀ j : Fin r.N, ∑ i, |c j i| * β' i ≤ r.D.b r.D.K j
  -- infinity
  Es : List EndData
  R : ℕ
  Q : ℕ
  M : ℕ
  d : ℕ
  P : ℕ → ℤ
  con : ℕ → Bool
  hP : ∀ (j : Fin r.N) i, c j i ≠ 0 → P j ≤ Z.q i
  hcon : ∀ j : Fin r.N, con j = false → ∀ i, c j i ≠ 0 → Z.known i = some 0
  Xs : List Further
  ix : Fin Xs.length → Fin n × ℕ
  order : ∀ a, (ix a).2 ≤ 4
  cert : ∀ a, ThetaCertificate r (ix a).1 (ix a).2 Xs[a]
  T : ℕ → ℤ
  hT : ∀ a : Fin Xs.length, T a ≤ Z.pow (ix a).1 (ix a).2
  len : r.D.far.length = Es.length
  hR : 0 < R
  hQ : 0 < Q
  fin : FarCon ((r.D.far.map Prod.fst).zip Es) r.D.sys r.N R Q M d Xs (fun j => .bd (P j) 16)
    (fun a => .bd (T a) 16) con

namespace RowToRealLimitTests

variable {Z : SizesAtInfinity G} {β : ℕ → Fin n → ℚ} {g : Fin n → ℕ} {β' : Fin n → ℚ}

/-- The weight of the value of the function `i` of the path at infinity. -/
noncomputable def weight (a : RowToRealLimitTests G r e m bad Z β g β') (i : Fin n) : ℚ :=
  ∑ j : Fin r.N, if a.con j then farCon ((r.D.far.map Prod.fst).zip a.Es) a.R a.Q a.M a.d a.Xs
    (fun j => .bd (a.P j) 16) a.con j * a.c j i else 0

/-- **The second row from its tests** and the facts about the functions of the path. -/
noncomputable def row (a : RowToRealLimitTests G r e m bad Z β g β') (hG : Solution e m G)
    (hc : Coeffs e m bad)
    (near : ∀ k < r.D.K, BoundedOnLeg G (fun _ => 0) (β k) (r.D.x k) (r.D.x (k + 1)))
    (far : BoundedFrom G g β' (r.D.x r.D.K)) : RowToRealLimit e m bad G r where
  ε := a.ε
  change := a.change
  legs := a.legs
  err := a.err
  first := a.first
  bound := bounded_of_legBounds (fun k hk =>
      ⟨fun _ => 0, β k, r.S, fun j i => by simp, near k hk, a.hB k hk⟩)
    ⟨g, β', a.c, a.one, a.hS, far, a.hA, a.hB'⟩
  Es := a.Es
  R := a.R
  Q := a.Q
  M := a.M
  d := a.d
  Xs := a.Xs
  σ j := .bd (a.P j) 16
  τ b := .bd (a.T b) 16
  con := a.con
  X x b := theta^[(a.ix b).2] (fun t => G t (a.ix b).1) x
  c j := ∑ i, (a.c j i : ℝ) * Z.v i
  len := a.len
  hR := a.hR
  hQ := a.hQ
  fin := a.fin
  hX := eventually_all.2 fun b => (a.cert b).isCombination isGoodEnd_atTop a.change hG hc
  size j := RowFunctions.size_atInfinity r Z.val a.hR a.hQ (a.hS j) (a.hP j) fun h i hi => by
    rw [Z.eq i 0 (a.hcon j h i hi), Rat.cast_zero]
  sizeX b := by
    refine Size.holds_far (g := theta^[(a.ix b).2] fun t => G t (a.ix b).1)
        (by norm_num) a.hR a.hQ ?_ 0
    obtain ⟨K, hK⟩ := Z.size (a.ix b).1 (a.order b)
    refine ⟨|K|, ?_⟩
    have h1 : ((a.T b : ℤ) : ℝ) / 16 ≤ (Z.pow (a.ix b).1 (a.ix b).2 : ℝ) / 16 := by
      have : ((a.T b : ℤ) : ℝ) ≤ Z.pow (a.ix b).1 (a.ix b).2 := by exact_mod_cast a.hT b
      linarith
    filter_upwards [hK, eventually_ge_atTop 1] with t h2 h3
    have h4 : 0 < t := by linarith
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (neg_le_neg h1))
          (abs_nonneg K)))

/-- **The limit of the second row** is the weighted sum of the constants `Z.v i` from the size
estimates at infinity. -/
theorem limit_row (a : RowToRealLimitTests G r e m bad Z β g β') (hG : Solution e m G)
    (hc : Coeffs e m bad)
    (near : ∀ k < r.D.K, BoundedOnLeg G (fun _ => 0) (β k) (r.D.x k) (r.D.x (k + 1)))
    (far : BoundedFrom G g β' (r.D.x r.D.K)) :
    (a.row hG hc near far).limit = ∑ i, (a.weight i : ℝ) * Z.v i := by
  simp only [weight, Rat.cast_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change (farCon ((r.D.far.map Prod.fst).zip a.Es) a.R a.Q a.M a.d a.Xs (fun j => .bd (a.P j) 16)
    a.con j : ℝ) * (if a.con j then ∑ i, (a.c j i : ℝ) * Z.v i else 0) = _
  by_cases hj : a.con j
  · simp only [hj, ite_true, mul_sum]
    exact sum_congr rfl fun i _ => by push_cast; ring
  · simp [hj]

/-- **The limit of the second row up to an error.** Enclose `Z.v i` by a rational centre `q i`
and an error `ρ i` whenever the stored weight `w i` or its error `η i` is nonzero. -/
theorem abs_limit_sub_le (a : RowToRealLimitTests G r e m bad Z β g β') (hG : Solution e m G)
    (hc : Coeffs e m bad)
    (near : ∀ k < r.D.K, BoundedOnLeg G (fun _ => 0) (β k) (r.D.x k) (r.D.x (k + 1)))
    (far : BoundedFrom G g β' (r.D.x r.D.K)) {w η q ρ : Fin n → ℚ}
    (hw : ∀ i, |a.weight i - w i| ≤ η i) (hv : ∀ i, w i ≠ 0 ∨ η i ≠ 0 → |Z.v i - q i| ≤ ρ i)
    {u κ : ℚ} (hκ : ∑ i, (|w i| * ρ i + η i * (|q i| + ρ i)) + |∑ i, w i * q i - u| ≤ κ) :
    |(a.row hG hc near far).limit - u| ≤ κ := by
  rw [a.limit_row hG hc near far]
  exact abs_sum_mul_sub_le (fun i _ => hw i) (fun i _ => hv i) hκ

end RowToRealLimitTests

end QED.FourLoop.Passage
