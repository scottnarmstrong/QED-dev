/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRowBounds
public import QED.FourLoop.Ends.Laplace

/-!
# The two rows from finite tests

The facts about the functions of the path are `SizesAtZero`, `SizesAtInfinity`, `BoundedOnLeg` and
`BoundedFrom`. All else in `RowFromZeroTests` and `RowToInfinityTests` is data of a row with finite
tests. The further rows are derivatives `theta^k G_i` with `theta = t d/dt`; `ThetaCertificate`
shows that such a derivative is a combination of the functions of the row.
-/

open Finset Polynomial Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

open QED.FourLoop.Ends (theta)

/-- The derivative `theta` of an analytic function is analytic for positive arguments. -/
theorem analyticOn_theta {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f (Set.Ioi 0)) :
    AnalyticOnNhd ℝ (theta f) (Set.Ioi 0) := fun t ht => analyticAt_id.mul (h.deriv t ht)

/-- All iterates of `theta` keep a function analytic for positive arguments. -/
theorem analyticOn_theta_iterate {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f (Set.Ioi 0)) (k : ℕ) :
    AnalyticOnNhd ℝ (theta^[k] f) (Set.Ioi 0) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact analyticOn_theta ih

variable {n : ℕ} (G : ℝ → Fin n → ℝ)

/-! ### What is needed of the functions of the path -/

/-- **The functions of the path at `t = 0`** (`k ≤ 5`). `c i`: the function has a value there. -/
structure SizesAtZero where
  c : Fin n → Bool
  p : Fin n → ℤ
  pos : ∀ i, c i = true → 0 ≤ p i
  val : ∀ i, ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |G t i - if c i then G 0 i else 0| ≤ K * t ^ ((p i : ℝ) / 16)
  p' : Fin n → ℤ
  der : ∀ i, ∀ k, 1 ≤ k → k ≤ 5 → ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |theta^[k] (fun t => G t i) t| ≤ K * t ^ ((p' i : ℝ) / 16)

/-- **The functions of the path at infinity** (`k ≤ 4`). `v i` is the limit; `known i` is its
value, if it is known. -/
structure SizesAtInfinity where
  v : Fin n → ℝ
  known : Fin n → Option ℚ
  eq : ∀ i a, known i = some a → v i = a
  q : Fin n → ℤ
  pos : ∀ i, known i ≠ some 0 → 0 ≤ q i
  val : ∀ i, ∃ K, ∀ᶠ t in atTop, |G t i - v i| ≤ K * t ^ (-((q i : ℝ) / 16))
  q' : Fin n → ℤ
  der : ∀ i, ∀ k, 1 ≤ k → k ≤ 4 → ∃ K, ∀ᶠ t in atTop,
    |theta^[k] (fun t => G t i) t| ≤ K * t ^ (-((q' i : ℝ) / 16))

variable {G} in
/-- The power of `t`, times `16`, of `theta^k G_i` at `t = 0`. A function with a value is only
bounded. -/
def SizesAtZero.pow (Z : SizesAtZero G) (i : Fin n) (k : ℕ) : ℤ :=
  if k = 0 then if Z.c i then 0 else Z.p i else Z.p' i

variable {G} in
/-- The size of `theta^k G_i` at `t = 0`, for `k ≤ 5`. -/
theorem SizesAtZero.size (Z : SizesAtZero G) (i : Fin n) {k : ℕ} (hk : k ≤ 5) :
    ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ), |theta^[k] (fun t => G t i) t| ≤ K * t ^ ((Z.pow i k : ℝ) / 16) := by
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨K, hK⟩ := Z.val i
    cases hc : Z.c i with
    | false =>
      refine ⟨K, ?_⟩
      filter_upwards [hK] with t h1
      simpa [SizesAtZero.pow, hc] using h1
    | true =>
      refine ⟨|K| + |G 0 i|, ?_⟩
      filter_upwards [hK, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t h1 h2
      have h3 : t ^ ((Z.p i : ℝ) / 16) ≤ 1 := Real.rpow_le_one h2.1.le h2.2.le
        (div_nonneg (by exact_mod_cast Z.pos i hc) (by norm_num))
      have h4 : |G t i - G 0 i| ≤ |K| := by
        rw [hc, ite_eq_left rfl] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
            (Real.rpow_nonneg h2.1.le _)).trans
          (mul_le_of_le_one_right (abs_nonneg K) h3))
      have h5 := abs_add_le (G t i - G 0 i) (G 0 i)
      rw [sub_add_cancel] at h5
      simp only [SizesAtZero.pow, hc, ite_true, Int.cast_zero, zero_div, Real.rpow_zero, mul_one,
        Function.iterate_zero, id]
      linarith
  · obtain ⟨K, hK⟩ := Z.der i k (Nat.one_le_iff_ne_zero.2 h0) hk
    exact ⟨K, by simpa only [SizesAtZero.pow, ite_eq_right h0] using hK⟩

variable {G} in
/-- The power of `1 / t`, times `16`, of `theta^k G_i` at infinity. A function whose limit is not
known to be `0` is only bounded. -/
def SizesAtInfinity.pow (Z : SizesAtInfinity G) (i : Fin n) (k : ℕ) : ℤ :=
  if k = 0 then if Z.known i = some 0 then Z.q i else 0 else Z.q' i

variable {G} in
/-- The size of `theta^k G_i` at infinity, for `k ≤ 4`. -/
theorem SizesAtInfinity.size (Z : SizesAtInfinity G) (i : Fin n) {k : ℕ} (hk : k ≤ 4) :
    ∃ K, ∀ᶠ t in atTop, |theta^[k] (fun t => G t i) t| ≤ K * t ^ (-((Z.pow i k : ℝ) / 16)) := by
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨K, hK⟩ := Z.val i
    by_cases hc : Z.known i = some 0
    · have h1 : Z.v i = 0 := by rw [Z.eq i 0 hc, Rat.cast_zero]
      refine ⟨K, ?_⟩
      filter_upwards [hK] with t h2
      simpa [SizesAtInfinity.pow, hc, h1] using h2
    · refine ⟨|K| + |Z.v i|, ?_⟩
      filter_upwards [hK, eventually_ge_atTop 1] with t h1 h2
      have h0t : 0 ≤ t := by linarith
      have h3 : t ^ (-((Z.q i : ℝ) / 16)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2
        (neg_nonpos.2 (div_nonneg (by exact_mod_cast Z.pos i hc) (by norm_num)))
      have h4 : |G t i - Z.v i| ≤ |K| :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg h0t _)).trans
          (mul_le_of_le_one_right (abs_nonneg K) h3))
      have h5 := abs_add_le (G t i - Z.v i) (Z.v i)
      rw [sub_add_cancel] at h5
      simp only [SizesAtInfinity.pow, hc, ite_true, ite_false, Int.cast_zero, zero_div, neg_zero,
          Real.rpow_zero, mul_one,
        Function.iterate_zero, id]
      linarith
  · obtain ⟨K, hK⟩ := Z.der i k (Nat.one_le_iff_ne_zero.2 h0) hk
    exact ⟨K, by simpa only [SizesAtInfinity.pow, ite_eq_right h0] using hK⟩

/-- **Bounds on one leg**: `t ^ g i |G_i| ≤ β i` between `a` and `b`. -/
def BoundedOnLeg (g : Fin n → ℕ) (β : Fin n → ℚ) (a b : ℚ) : Prop :=
  ∀ t : ℝ, a < t → t < b → ∀ i, t ^ g i * |G t i| ≤ β i

/-- **Bounds from `a` to infinity**: `|G_i| ≤ β i t ^ g i`. -/
def BoundedFrom (g : Fin n → ℕ) (β : Fin n → ℚ) (a : ℚ) : Prop :=
  ∀ t : ℝ, a < t → ∀ i, |G t i| ≤ β i * t ^ g i

/-! ### The derivatives as combinations of the functions of the row -/

variable {G}

/-- `lead * f = ∑ g_j H_j` near the points `x` that are eventually reached. -/
def IsCombination {N : ℕ} (F : Filter ℝ) (H : ℝ → Fin N → ℝ) (f : ℝ → ℝ) (X : Further) : Prop :=
  ∀ᶠ x in F, evp X.1 x * f x = ∑ j : Fin N, evp (X.get j) x * H x j

/-- **One step of the certificate**: from the row `X` of `f` to the row `Y` of `theta f`, with the
factor `U` of the new leading polynomial, a common factor `g` that is taken out of the new row, and
the polynomials `cof`. `e`, `m` is the system of the row. -/
structure ThetaStep {N : ℕ} (e : Fin N → List ℤ) (m : Fin N → Fin N → List ℤ) (X Y : Further) where
  U : List ℤ
  g : List ℤ
  cof : Fin N → List ℤ
  ne : ∃ c ∈ X.1, c ≠ 0
  neg : ∃ c ∈ g, c ≠ 0
  lead : ∀ x : ℝ, evp g x * evp Y.1 x = evp X.1 x * evp U x
  hcof : ∀ j, ∀ x : ℝ, evp (cof j) x * evp (e j) x = x * evp U x * evp (X.get j) x
  row : ∀ k : Fin N, ∀ x : ℝ, evp X.1 x * (evp g x * evp (Y.get k) x) = x * evp U x *
    (evp X.1 x * evp (derL (X.get k)) x - evp (derL X.1) x * evp (X.get k) x) +
      evp X.1 x * ∑ j, evp (cof j) x * evp (m j k) x

/-- A list with an entry that is not zero gives a polynomial that is not zero. -/
theorem polL_ne_zero_of_mem {l : List ℤ} (h : ∃ c ∈ l, c ≠ 0) : polL l ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    intro h1
    rw [polL_cons] at h1
    have h2 : c = 0 := by simpa using congrArg (·.coeff 0) h1
    rw [h2, map_zero, zero_add] at h1
    refine ih ?_ ((mul_eq_zero.1 h1).resolve_left X_ne_zero)
    obtain ⟨a, ha, h3⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [absurd h2 h3, ⟨a, ha, h3⟩]

/-- A filter whose sets contain with a point also a neighbourhood: `t → 0`, `t > 0` and `t → ∞`. -/
structure IsGoodEnd (F : Filter ℝ) : Prop where
  nhds : ∀ {P : ℝ → Prop}, (∀ᶠ x in F, P x) → ∀ᶠ x in F, ∀ᶠ y in 𝓝 x, P y
  pos : ∀ᶠ x in F, 0 < x
  ne : ∀ {l : List ℤ}, (∃ c ∈ l, c ≠ 0) → ∀ᶠ x in F, evp l x ≠ 0

/-- A polynomial that is not zero has finitely many real zeros. -/
theorem finite_zeros_evp {l : List ℤ} (h : ∃ c ∈ l, c ≠ 0) : {x : ℝ | evp l x = 0}.Finite := by
  have h1 : (polL l).map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (polL_ne_zero_of_mem h)
  refine (rootSet_finite ((polL l).map (Int.castRingHom ℝ)) ℝ).subset fun x hx => ?_
  rw [mem_rootSet]
  refine ⟨h1, ?_⟩
  rw [← hx, ← aeval_polL, aeval_def, aeval_def, eval₂_map]
  rfl

/-- The filter at zero from the right is such a filter. -/
theorem isGoodEnd_zero : IsGoodEnd (𝓝[>] (0 : ℝ)) where
  nhds h := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with x h1 h2
    rwa [IsOpen.nhdsWithin_eq isOpen_Ioi h2] at h1
  pos := self_mem_nhdsWithin
  ne h := by
    have h1 : ({x : ℝ | evp _ x = 0} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      ((finite_zeros_evp h).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x h2 h3 h4
    exact h2 ⟨h4, (Set.mem_Ioi.1 h3).ne'⟩

/-- The filter at infinity is such a filter. -/
theorem isGoodEnd_atTop : IsGoodEnd (atTop : Filter ℝ) where
  nhds h := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    filter_upwards [eventually_gt_atTop a] with x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ha y (le_of_lt hy)
  pos := eventually_gt_atTop 0
  ne h := by
    obtain ⟨b, hb⟩ := (finite_zeros_evp h).bddAbove
    filter_upwards [eventually_gt_atTop b] with x hx h4
    exact absurd (hb h4) (not_le.2 hx)

/-- One step of the certificate leads from `f` to `theta f`. -/
theorem IsCombination.step {N : ℕ} {F : Filter ℝ} (hF : IsGoodEnd F) {e : Fin N → List ℤ}
    {m : Fin N → Fin N → List ℤ} {H : ℝ → Fin N → ℝ} {f : ℝ → ℝ} {X Y : Further}
    (hH : ∀ x, 0 < x → ∀ j, DifferentiableAt ℝ (fun t => H t j) x)
    (hsys : ∀ x, 0 < x → ∀ j, evp (e j) x * deriv (fun t => H t j) x = ∑ k : Fin N,
        evp (m j k) x * H x k)
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x) (h : IsCombination F H f X) (s : ThetaStep e m X Y) :
    IsCombination F H (theta f) Y := by
  filter_upwards [hF.nhds h, hF.pos, hF.ne s.ne, hF.ne s.neg] with x h1 h2 h3 h3g
  have h4 : HasDerivAt (fun x => evp X.1 x * f x)
      (evp (derL X.1) x * f x + evp X.1 x * deriv f x) x :=
    (hasDerivAt_evp X.1 x).mul (hf x h2).hasDerivAt
  have h5 : HasDerivAt (fun x => ∑ j : Fin N, evp (X.get j) x * H x j)
      (∑ j : Fin N, (evp (derL (X.get j)) x * H x j +
          evp (X.get j) x * deriv (fun t => H t j) x)) x :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_evp _ x).mul (hH x h2 j).hasDerivAt
  have h6 := h4.unique (h5.congr_of_eventuallyEq h1)
  have h7 := h1.self_of_nhds
  refine mul_left_cancel₀ h3g (mul_left_cancel₀ h3 ?_)
  have h8 : ∑ j : Fin N, evp (X.get j) x * deriv (fun t => H t j) x * (x * evp s.U x) =
      ∑ k : Fin N, (∑ j, evp (s.cof j) x * evp (m j k) x) * H x k := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc _ = evp (s.cof j) x * (evp (e j) x * deriv (fun t => H t j) x) := by
          linear_combination -(deriv (fun t => H t j) x) * s.hcof j x
      _ = _ := by rw [hsys x h2 j, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have h9 : evp X.1 x * (evp s.g x * ∑ k : Fin N, evp (Y.get k) x * H x k) = x * evp s.U x *
      (evp X.1 x * ∑ k : Fin N, evp (derL (X.get k)) x * H x k -
        evp (derL X.1) x * ∑ k : Fin N, evp (X.get k) x * H x k) +
        evp X.1 x * ∑ k : Fin N, (∑ j, evp (s.cof j) x * evp (m j k) x) * H x k := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := s.row k x
    linear_combination H x k * this
  rw [h9, ← h7, ← h8, theta]
  rw [sum_add_distrib] at h6
  rw [← sum_mul]
  linear_combination x * evp s.U x * evp X.1 x * h6 + evp X.1 x * x * deriv f x * s.lead x

/-! ### The further rows -/

variable (r : RowFunctions (n := n)) (G)

/-- The equations of the row, one for each function. -/
theorem rowFunctions_equation {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ} {bad : Finset ℝ}
    (h : r.IsChange e m bad) (hG : Solution e m G) (hc : Coeffs e m bad) (x : ℝ) (hx : 0 < x) :
    (∀ j, DifferentiableAt ℝ (fun t => r.valueAt G t j) x) ∧
      ∀ j : Fin r.N, evp (eqLead r.D.sys j) x * deriv (fun t => r.valueAt G t j) x =
        ∑ k : Fin r.N, evp (eqCoef r.D.sys j k) x * r.valueAt G x k := by
  have h1 := h.solution hG hc
  have h2 (s) : DifferentiableAt ℝ (fun t => r.ordValueAt G t s) x :=
    ((analyticAt_pi_iff.1 (h1.smooth x hx)) s).differentiableAt
  refine ⟨fun j => h2 ⟨j, 0⟩, fun j => ?_⟩
  have h3 := h1.eqn x hx ⟨j, 0⟩
  rw [deriv_pi h2] at h3
  refine h3.trans ?_
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun k _ => by rw [Fin.sum_univ_one]; rfl

/-- **The certificate for `theta^k G_i`**: the row `X` says `lead * theta^k G_i = ∑ g_j H_j`. It
starts with an identity between `S` and the row, then `k` steps with the system of the row. -/
inductive ThetaCertificate (i : Fin n) : ℕ → Further → Type
  | base {X : Further} (h : ∀ x : ℝ, ∀ l, ∑ j : Fin r.N, evp (X.get j) x * aeval x (r.S j l) =
      if l = i then evp X.1 x else 0) : ThetaCertificate i 0 X
  | step {k : ℕ} {X Y : Further} (h : ThetaCertificate i k X)
      (s : ThetaStep (fun j : Fin r.N => eqLead r.D.sys j) (fun j k => eqCoef r.D.sys j k) X Y) :
      ThetaCertificate i (k + 1) Y

variable {r G}

/-- The derivative `theta^k G_i` is the combination that the certificate gives. -/
theorem ThetaCertificate.isCombination {i : Fin n} {F : Filter ℝ} (hF : IsGoodEnd F)
    {e : Fin n → ℝ → ℝ}
    {m : Fin n → Fin n → ℝ → ℝ} {bad : Finset ℝ} (h : r.IsChange e m bad) (hG : Solution e m G)
    (hc : Coeffs e m bad) {k : ℕ} {X : Further} (a : ThetaCertificate r i k X) :
    IsCombination F (r.valueAt G) (theta^[k] fun t => G t i) X := by
  induction a with
  | @base X h0 =>
    refine .of_forall fun x => ?_
    have h1 (j : Fin r.N) : r.valueAt G x j = ∑ l, aeval x (r.S j l) * G x l := rfl
    simp only [h1, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, h0, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rfl
  | @step k X Y a s ih =>
    rw [Function.iterate_succ_apply']
    have h1 : AnalyticOnNhd ℝ (fun t => G t i) (Set.Ioi 0) := fun t ht =>
      analyticAt_pi_iff.1 (hG.smooth t ht) i
    exact ih.step hF (fun x hx => (rowFunctions_equation G r h hG hc x hx).1)
        (fun x hx => (rowFunctions_equation G r h hG hc x hx).2)
      (fun x hx => (analyticOn_theta_iterate h1 k x hx).differentiableAt) s

/-! ### The two rows -/

variable (r G) in
/-- **The data and tests of the first row** (`0 < t < 1`). `β k` are the bounds on the leg `k`. -/
structure RowFromZeroTests (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
    (Z : SizesAtZero G) (g : Fin n → ℕ) (β : ℕ → Fin n → ℚ) where
  l : ℕ
  ε : ℚ
  change : r.IsChange e m bad
  legs : CheckedUpTo (r.D.row r.N) (eqE r.D.sys) (eqM r.D.sys) l
  err : errorUpTo (r.D.row r.N) l ≤ ε
  last : (r.D.row r.N).p (l + 1) = 1
  -- bounds_of_abs_sub_le: the entries of `S` with the factor `t ^ g i`
  S' : Fin r.N → Fin n → ℚ[X]
  hS : ∀ j i, r.S j i = X ^ g i * S' j i
  hB : ∀ k ≤ l, ∀ j : Fin r.N, ∑ i, taylorBound (S' j i) (r.D.x k) (r.D.x (k + 1)) * β k i ≤
      r.D.b k j
  -- the first point
  Es : List EndData
  R : ℕ
  Q : ℕ
  M : ℕ
  d : ℕ
  /-- the size of the function `j` of the row is `t ^ (P j / 16)`, after its value if `con j` -/
  P : ℕ → ℤ
  con : ℕ → Bool
  hP : ∀ (j : Fin r.N) i, r.S j i ≠ 0 → P j ≤ Z.p i + 16 * g i
  hP' : ∀ j : Fin r.N, P j ≤ 16
  hcon : ∀ (j : Fin r.N) i, (r.S j i).coeff 0 ≠ 0 → Z.c i = con j
  /-- the further rows: `theta ^ (ix a).2` of the function `(ix a).1` -/
  Xs : List Further
  ix : Fin Xs.length → Fin n × ℕ
  order : ∀ a, (ix a).2 ≤ 5
  cert : ∀ a, ThetaCertificate r (ix a).1 (ix a).2 Xs[a]
  T : ℕ → ℤ
  hT : ∀ a : Fin Xs.length, T a ≤ Z.pow (ix a).1 (ix a).2
  len : (r.D.leg 0).length = Es.length
  pt : r.D.pt 0 = (0, Q)
  hR : 0 < R
  hQ : 0 < Q
  fin : FinCon ((r.D.leg 0).zip Es) r.D.sys r.N 0 R Q M d Xs (fun j => .bd (P j) 16)
    (fun a => .bd (T a) 16) con

/-- **The first row from its tests** and the facts about the functions of the path. -/
noncomputable def RowFromZeroTests.row {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ}
    {bad : Finset ℝ}
    {Z : SizesAtZero G} {g : Fin n → ℕ} {β : ℕ → Fin n → ℚ} (a : RowFromZeroTests G r e m bad Z g β)
    (hG : Solution e m G) (hc : Coeffs e m bad)
    (near : ∀ k ≤ a.l, BoundedOnLeg G g (β k) (r.D.x k) (r.D.x (k + 1))) :
        RowFromZero e m bad G r where
  l := a.l
  ε := a.ε
  change := a.change
  legs := a.legs
  err := a.err
  last := a.last
  bound k hk := (LegBound.mk g (β k) a.S' a.hS (near k hk) (a.hB k hk)).bound
    (hk.trans_lt a.legs.le)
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
  len := a.len
  pt := a.pt
  hR := a.hR
  hQ := a.hQ
  fin := a.fin
  hX := by
    rw [Nat.cast_zero, zero_div]
    exact eventually_all.2 fun b => (a.cert b).isCombination isGoodEnd_zero a.change hG hc
  size j := RowFunctions.size_atZero r Z.val a.hR a.hQ (a.hS j) (a.hP j) (a.hP' j) (a.hcon j)
  sizeX b := by
    refine Size.holds_fin (C := 0) (g := theta^[(a.ix b).2] fun t => G t (a.ix b).1)
      (by norm_num) a.hR a.hQ ?_ 0
    obtain ⟨K, hK⟩ := Z.size (a.ix b).1 (a.order b)
    refine ⟨|K|, ?_⟩
    have h1 : ((a.T b : ℤ) : ℝ) / 16 ≤ (Z.pow (a.ix b).1 (a.ix b).2 : ℝ) / 16 := by
      have : ((a.T b : ℤ) : ℝ) ≤ Z.pow (a.ix b).1 (a.ix b).2 := by exact_mod_cast a.hT b
      linarith
    simp only [Nat.cast_zero, zero_div, sub_zero]
    filter_upwards [hK, eventually_rpow_le_rpow h1, self_mem_nhdsWithin] with t h2 h3 h4
    have h4 : 0 < t := h4
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg K)))

variable (r G) in
/-- **The data and tests of the second row** (`t > 1`). -/
structure RowToInfinityTests (e : Fin n → ℝ → ℝ) (m : Fin n → Fin n → ℝ → ℝ) (bad : Finset ℝ)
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
  /-- the weights of the limits of the functions of the path -/
  w : Fin n → ℚ
  hw : ∀ i, ∑ j : Fin r.N, (if con j then
    farCon ((r.D.far.map Prod.fst).zip Es) R Q M d Xs (fun j =>
        .bd (P j) 16) con j * c j i else 0) = w i
  hw0 : ∀ i, Z.known i = none → w i = 0

/-- **The second row from its tests** and the facts about the functions of the path. -/
noncomputable def RowToInfinityTests.row {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ}
    {bad : Finset ℝ}
    {Z : SizesAtInfinity G} {β : ℕ → Fin n → ℚ} {g : Fin n → ℕ} {β' : Fin n → ℚ}
    (a : RowToInfinityTests G r e m bad Z β g β') (hG : Solution e m G) (hc : Coeffs e m bad)
    (near : ∀ k < r.D.K, BoundedOnLeg G (fun _ => 0) (β k) (r.D.x k) (r.D.x (k + 1)))
    (far : BoundedFrom G g β' (r.D.x r.D.K)) : RowToInfinity e m bad G r where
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
  u := ∑ i, a.w i * (Z.known i).getD 0
  value := by
    have h1 (i : Fin n) : (a.w i : ℝ) * Z.v i = ((a.w i * (Z.known i).getD 0 : ℚ) : ℝ) := by
      cases h : Z.known i with
      | none => rw [a.hw0 i h]; simp
      | some x => rw [Z.eq i x h]; push_cast; rfl
    rw [Rat.cast_sum, ← sum_congr rfl fun i _ => h1 i]
    simp only [← a.hw, Rat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : a.con j
    · simp only [hj, ite_true, mul_sum]
      exact sum_congr rfl fun i _ => by push_cast; ring
    · simp [hj]

end QED.FourLoop.Passage
