/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Change

/-!
# The seam between the tables along the path and the system of equations

`PathTables` is everything that the tables of the path have to give; `PathTables.solution` is what
FINAL.lean uses. Compared with `solution_of_change`:

* there are `N` rows (functions) and `N` columns, but only the first `n` functions need a
derivative and
  an equation (set 3: `N = 438`, `n = 358`; the rows 358 to 433 are the other functions, the last
four are
  the relations among the columns: such a row is the function `[]`, whose value is `0`);
* the change of columns gives a diagonal matrix, for example `1`;
* the equations are asked directly in `t = 1 - z`, with the stored `e`, `m`; no `E`, `M`, `c`, `L`.
-/

open Filter Topology Polynomial QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.RowCert (Side Poly)

@[expose] public section

namespace QED.FourLoop.GroupV.Path

/-- The functions `F` (first `n` with an equation, denominators `den`), the stored system `e`, `m`.
-/
structure PathTables (l : Filter ℝ) {n N : ℕ} (hn : n ≤ N) (F : Fin N → Side) (den : Fin n → ℕ)
    (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X]) where
  /-- the columns: any functions of `d` and `z` -/
  u : Fin N → ℝ → ℝ → ℂ
  /-- the rows of the functions -/
  T : Fin N → Fin N → ℝ → ℝ → ℂ
  /-- the rows of `2 z d/dz` of the first `n` functions -/
  D : Fin n → Fin N → ℝ → ℝ → ℂ
  /-- the change of columns: column `j`, new column `k` -/
  V : Fin N → Fin N → ℝ → ℝ → ℂ
  /-- the diagonal of the limit of `T V` -/
  p : Fin N → ℤ[X]
  rows : ∀ i, Gen l fun d z => sideVal (F i) d z = ∑ j, T i j d z * u j d z
  slopes : ∀ i, Gen l fun d z => sideVal (slope (F (Fin.castLE hn i))) d z = ∑ j,
      D i j d z * u j d z
  p_ne : ∀ k, p k ≠ 0
  prod : ∀ i k, GenZ fun z => Tendsto (fun d => ∑ j, T i j d z * V j k d z) l
    (𝓝 (if i = k then (p i).aeval (z : ℂ) else 0))
  /-- the product with a column of the system -/
  prodD : ∀ i k : Fin n, GenZ fun z => Tendsto (fun d =>
      (den k * (e i).aeval (1 - z : ℂ)) * ∑ j, D i j d z * V j (Fin.castLE hn k) d z) l
    (𝓝 (-2 * z * den i * (m i k).aeval (1 - z : ℂ) * (p (Fin.castLE hn k)).aeval (z : ℂ)))
  /-- the product with another column: `0`, or anything for a relation -/
  prodD' : ∀ i, ∀ k : Fin N, n ≤ k → GenZ fun z => ∃ L : ℂ, (F k = [] ∨ L = 0) ∧
    Tendsto (fun d => ∑ j, D i j d z * V j k d z) l (𝓝 L)

/-- A polynomial in one variable as a list of terms. -/
noncomputable def ofPol (p : ℤ[X]) : Poly :=
  (List.range (p.natDegree + 1)).map fun k => (k, 0, p.coeff k)

/-- The value of `ofPol p` is the value of `p` at the first variable. -/
theorem eval_ofPol {K : Type*} [CommRing K] (x y : K) (p : ℤ[X]) :
    Poly.eval x y (ofPol p) = p.aeval x := by
  have h (f : ℕ → K) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  rw [Poly.eval, ofPol, List.map_map, aeval_eq_sum_range, h]
  exact Finset.sum_congr rfl fun k _ => by simp

/-- The polynomial `p (1 - X)` is not zero if `p` is not zero. -/
theorem comp_flip_ne {p : ℤ[X]} (h : p ≠ 0) : p.comp (1 - X) ≠ 0 := by
  intro h1
  refine h ?_
  have h2 := congrArg (·.comp (1 - X)) h1
  simpa [comp_assoc] using h2

/-- The value of `p (1 - X)` at `x` is the value of `p` at `1 - x`. -/
theorem aeval_flip {K : Type*} [CommRing K] (p : ℤ[X]) (x : K) :
    (p.comp (1 - X)).aeval x = p.aeval (1 - x) := by
  rw [aeval_comp]; simp

/-- A sum whose terms vanish from `n` on is the sum over the first `n` indices. -/
theorem sum_castLE {n N : ℕ} (hn : n ≤ N) (f : Fin N → ℂ) (h : ∀ j : Fin N, n ≤ j → f j = 0) :
    ∑ j, f j = ∑ j : Fin n, f (Fin.castLE hn j) :=
  (Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _
    (fun j hj => h j (not_lt.1 fun h => hj ⟨⟨j, h⟩, rfl⟩)) fun _ => rfl).symm

/-- **The system of equations from the tables of the path.** -/
theorem PathTables.solution {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side} {den : Fin n → ℕ} {e : Fin n → ℤ[X]}
    {m : Fin n → Fin n → ℤ[X]} (A : PathTables l hn F den e m) (hden : ∀ i, 0 < den i)
    (hS : ∀ i, ∀ u ∈ F (Fin.castLE hn i), ∃ k : Fin 17, prob.Seed 14 k u.1)
    (hext : ∀ i, ∀ z₀ < 1, Ext l z₀ 0 fun x => sideVal (F i) x.1 x.2) (he0 : ∀ i, e i ≠ 0) :
    ∃ G : ℝ → Fin n → ℝ,
      Passage.Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G ∧
      ∀ t, 0 < t → ∀ i, Tendsto (fun x : ℝ × ℝ =>
          (sideVal (F (Fin.castLE hn i)) x.1 (1 - x.2)).re / den i)
        (l ×ˢ 𝓝 t) (𝓝 (G t i)) := by
  classical
  set cf : Fin n → ℕ := fun k => ∏ j ∈ Finset.univ.erase k, den j with hcf
  set Δ : ℕ := ∏ j, den j with hΔ
  have hcfΔ (k) : den k * cf k = Δ := Finset.mul_prod_erase _ _ (Finset.mem_univ k)
  have hΔ0 : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hden i).ne'
  refine exists_solution_of_tendsto hl hi (fun i => F (Fin.castLE hn i)) den hden hS
    (fun i => hext _) (fun i => ofPol ((Δ : ℤ[X]) * (e i).comp (1 - X)))
    (fun i j => ofPol (-2 * (den i : ℤ[X]) * (cf j : ℤ[X]) * X * (m i j).comp (1 - X))) ?_ e m
    (fun i => -2 * (den i : ℤ[X]) * (Δ : ℤ[X]) * (1 - X)) (fun i => ?_)
        (fun i t => ?_) fun i j t => ?_
  · have hlim (i) (z : ℝ) (hz : z < 1) : ∃ g, Tendsto (fun d => sideVal (F i) d z) l (𝓝 g) := by
      obtain ⟨g, -, h⟩ := limit_of_ext hl (hext i)
      have h1 := (h (1 - z) (by linarith)).1.comp (Passage.tendsto_single (y := 1 - z))
      exact ⟨g (1 - z), by simpa [Function.comp_def] using h1⟩
    have key := (((genZ_all A.rows).and (genZ_all A.slopes)).and
      ((genZ_all fun i => genZ_all (A.prod i)).and (genZ_all fun i => genZ_all (A.prodD i)))).and
      ((genZ_all fun i => genZ_all fun k : {k : Fin N // n ≤ k} => A.prodD' i k k.2).and
        ((genZ_all fun k => genZ_ne (A.p_ne k)).and (genZ_all fun i =>
            genZ_ne (comp_flip_ne (he0 i)))))
    obtain ⟨bad, key⟩ := key
    refine fun i => ⟨bad, fun z h0 h1 h2 => ?_⟩
    obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5, k6, k7⟩ := key z h0 h1 h2
    simp only [aeval_flip] at k7
    choose g hg using fun i => hlim i z h1
    choose L hL0 hL using k5
    have hd (k : Fin n) : (den k : ℂ) ≠ 0 := by exact_mod_cast (hden k).ne'
    have h3 := Algebra.RatCert.tendsto_of_change (l := l) (ρ := Fin N) (J := Fin N) (ι := Fin n) rfl
      (T := fun d => Matrix.of fun i j => A.T i j d z)
          (V := fun d => Matrix.of fun j k => A.V j k d z)
      (D := fun d => Matrix.of fun i j => A.D i j d z)
      (P₀ := Matrix.diagonal fun k => (A.p k).aeval (z : ℂ))
      (Q₀ := Matrix.of fun i k => if h : (k : ℕ) < n then
        ((den ⟨k, h⟩ : ℂ) * (e i).aeval (1 - z : ℂ))⁻¹ *
          (-2 * z * den i * (m i ⟨k, h⟩).aeval (1 - z : ℂ) * (A.p k).aeval (z : ℂ)) else L i ⟨k,
              not_lt.1 h⟩)
      (fun i k => by
        rw [Matrix.diagonal_apply]
        exact k3 i k)
      (fun i k => by
        by_cases h : (k : ℕ) < n
        · have h4 := (k4 i ⟨k, h⟩).const_mul ((den ⟨k, h⟩ : ℂ) * (e i).aeval (1 - z : ℂ))⁻¹
          simp only [Matrix.of_apply, dite_eq_left h]
          refine h4.congr fun d => ?_
          rw [inv_mul_cancel_left₀ (mul_ne_zero (hd _) (k7 i))]
          rfl
        · simp only [Matrix.of_apply, dite_eq_right h]
          exact hL i ⟨k, not_lt.1 h⟩)
      (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun k _ => k6 k)
      (C := fun i => (Δ : ℂ) * (e i).aeval (1 - z : ℂ))
      (A := Matrix.of fun i j => if h : (j : ℕ) < n then
        -2 * (den i : ℂ) * cf ⟨j, h⟩ * z * (m i ⟨j, h⟩).aeval (1 - z : ℂ)
        else Δ * (e i).aeval (1 - z : ℂ) * L i ⟨j, not_lt.1 h⟩ / (A.p j).aeval (z : ℂ))
      (fun i k => by
        rw [Matrix.mul_diagonal]
        simp only [Matrix.of_apply]
        by_cases h : (k : ℕ) < n
        · rw [dite_eq_left h, dite_eq_left h, ← hcfΔ ⟨k, h⟩]
          have h5 := hd ⟨k, h⟩
          have h6 := k7 i
          push_cast
          field_simp
        · rw [dite_eq_right h, dite_eq_right h, div_mul_cancel₀ _ (k6 k)])
      (I := fun d j => A.u j d z) (g := g) (fun i => (hg i).congr' (k1 i)) i
    refine h3.congr' ?_
    filter_upwards [eventually_all.2 k1, k2 i] with d h4 h5
    have h6 := sum_castLE hn (fun j => (if h : (j : ℕ) < n then
        -2 * (den i : ℂ) * cf ⟨j, h⟩ * z * (m i ⟨j, h⟩).aeval (1 - z : ℂ)
        else Δ * (e i).aeval (1 - z : ℂ) * L i ⟨j, not_lt.1 h⟩ / (A.p j).aeval (z : ℂ)) *
          sideVal (F j) d z) fun j hj => by
      rw [dite_eq_right (not_lt.2 hj)]
      rcases hL0 i ⟨j, hj⟩ with h | h
      · simp only at h
        rw [h]; simp [sideVal]
      · rw [h]; simp
    simp only [eval_ofPol, map_mul, map_neg, map_natCast, map_ofNat, aeval_X, aeval_flip, h5]
    have h7 : ∑ j : Fin n, -2 * (den i : ℂ) * cf j * z * (m i j).aeval (1 - z : ℂ) *
        sideVal (F (Fin.castLE hn j)) d z = _ := (Finset.sum_congr rfl fun j _ => by
          rw [dite_eq_left (show ((Fin.castLE hn j : Fin N) : ℕ) < n from j.2)]
          rfl).trans h6.symm
    rw [h7]
    simp only [h4]
    rfl
  · have h1 : (1 - X : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (·.coeff 0) h
      simp at this
    have h2 : (den i : ℤ[X]) ≠ 0 := by exact_mod_cast (hden i).ne'
    have h3 : (Δ : ℤ[X]) ≠ 0 := by exact_mod_cast hΔ0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) h3) h1
  · simp only [eval_ofPol, map_mul, map_neg, map_natCast, map_ofNat, aeval_flip, map_sub, map_one,
      aeval_X,
      sub_sub_cancel]
    ring
  · simp only [eval_ofPol, map_mul, map_neg, map_natCast, map_ofNat, aeval_flip, map_sub, map_one,
      aeval_X,
      sub_sub_cancel]
    rw [← hcfΔ j]
    push_cast
    ring

/-! ### A small example of the form of the data

Two functions, one relation, three columns; the second function has no equation. The first function
has a pole in the coefficient of the first column, and the relation is `u₂ = u₀`, multiplied by a
power of `d - 4`. The only facts about integrals are `h0`, `h1`, `h2`, `h0'`; all other fields are
computations. The equation is `2 z dF₀/dz = 2 z F₀`; in `t = 1 - z` it is `F₀' = - F₀`, so `e = 1`,
`m = -1`. -/

example (F₀ F₁ : Side) (u : Fin 3 → ℝ → ℝ → ℂ)
    (h0 : Gen (𝓝[≠] 4) fun d z => sideVal F₀ d z = ((d : ℂ) - 4)⁻¹ * u 0 d z + u 1 d z)
    (h1 : Gen (𝓝[≠] 4) fun d z => sideVal F₁ d z = z * u 1 d z)
    (h2 : Gen (𝓝[≠] 4) fun d z => u 2 d z - u 0 d z = 0)
    (h0' : Gen (𝓝[≠] 4) fun d z => sideVal (slope F₀) d z =
      2 * z * u 1 d z + 2 * z * ((d : ℂ) - 4)⁻¹ * u 2 d z) :
    Nonempty (PathTables (𝓝[≠] 4) (n := 1) (N := 3) (by norm_num) ![F₀, F₁, []] (fun _ => 1)
      (fun _ => 1) fun _ _ => -1) := by
  have h4 : ∀ᶠ d : ℝ in 𝓝[≠] 4, (d : ℂ) - 4 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with d hd h
    exact hd (by exact_mod_cast sub_eq_zero.1 h)
  refine ⟨{
    u := u
    T := fun i j d z =>
      !![((d : ℂ) - 4)⁻¹, 1, 0; 0, (z : ℂ), 0; -((d : ℂ) - 4)⁻¹, 0, ((d : ℂ) - 4)⁻¹] i j
    D := fun _ j d z => ![0, 2 * (z : ℂ), 2 * z * ((d : ℂ) - 4)⁻¹] j
    V := fun j k d z =>
      !![(d : ℂ) - 4, -((d : ℂ) - 4), 0; 0, 1, 0; (d : ℂ) - 4, -((d : ℂ) - 4), (d : ℂ) - 4] j k
    p := ![1, X, 1]
    rows := fun i => ?_
    slopes := fun i => ?_
    p_ne := fun k => ?_
    prod := fun i k => ⟨∅, fun z h h' _ => ?_⟩
    prodD := fun i k => ⟨∅, fun z h h' _ => ?_⟩
    prodD' := fun i k hk => ⟨∅, fun z h h' _ => ⟨![0, 0, 2 * z] k, ?_, ?_⟩⟩ }⟩
  · fin_cases i
    · exact h0.mono fun d z h => by simpa [Fin.sum_univ_three] using h
    · exact h1.mono fun d z h => by simpa [Fin.sum_univ_three] using h
    · refine h2.mono fun d z h => ?_
      have : ((d : ℂ) - 4)⁻¹ * (u 2 d z - u 0 d z) = 0 := by rw [h, mul_zero]
      simp [Fin.sum_univ_three, sideVal]
      linear_combination -this
  · fin_cases i
    exact h0'.mono fun d z h => by simpa [Fin.sum_univ_three] using h
  · fin_cases k <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4] with d hd
    have h1 := inv_mul_cancel₀ hd
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three, hd]
    linear_combination h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4] with d hd
    fin_cases i; fin_cases k
    simp [Fin.sum_univ_three, hd]
  · fin_cases k <;> simp at hk ⊢
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4] with d hd
    have h1 := inv_mul_cancel₀ hd
    fin_cases k <;> simp at hk ⊢ <;> simp [Fin.sum_univ_three, hd]
    linear_combination 2 * (z : ℂ) * h1

end QED.FourLoop.GroupV.Path
