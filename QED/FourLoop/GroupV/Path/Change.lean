/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Base
public import QED.Algebra.RatCert.Limit

/-!
# The differential equations of the limits, from a change of columns

The functions, their derivatives and some relations are combinations of the same integrals `u`,
which may diverge for `d → 4`. A change of columns `V` with regular products gives the equations of
the limits. Only the functions have to converge.
-/

@[expose] public section

open Filter Topology Set Polynomial QED.DimReg
open QED.Algebra.RowCert (Side Poly)
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV.Path

/-- `p z` holds for all `z` in `(0, 1)` outside a finite set. -/
def GenZ (p : ℝ → Prop) : Prop := ∃ bad : Finset ℝ, ∀ z, 0 < z → z < 1 → z ∉ bad → p z

/-- A weaker statement holds outside a finite set as well. -/
theorem GenZ.mono {p q : ℝ → Prop} (h : GenZ p) (hpq : ∀ z, 0 < z → z < 1 → p z → q z) : GenZ q :=
    by
  obtain ⟨b, h⟩ := h
  exact ⟨b, fun z h0 h1 h2 => hpq z h0 h1 (h z h0 h1 h2)⟩

/-- Two statements that hold outside finite sets hold together outside a finite set. -/
theorem GenZ.and {p q : ℝ → Prop} (h : GenZ p) (h' : GenZ q) : GenZ fun z => p z ∧ q z := by
  classical
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  refine ⟨b ∪ b', fun z h0 h1 h2 => ?_⟩
  rw [Finset.mem_union, not_or] at h2
  exact ⟨h z h0 h1 h2.1, h' z h0 h1 h2.2⟩

/-- Finitely many statements that hold outside finite sets hold together outside a finite set. -/
theorem genZ_all {ι : Type*} [Finite ι] {p : ι → ℝ → Prop} (h : ∀ i, GenZ (p i)) :
    GenZ fun z => ∀ i, p i z := by
  classical
  cases nonempty_fintype ι
  choose b h using h
  refine ⟨Finset.univ.biUnion b, fun z h0 h1 h2 i => h i z h0 h1 fun h3 => h2 ?_⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h3⟩

/-- A statement for `d` near `4`, as a statement about `z`. -/
theorem Gen.genZ {l : Filter ℝ} {p : ℝ → ℝ → Prop} (h : Gen l p) :
    GenZ fun z => ∀ᶠ d in l, p d z := h

/-- A polynomial in `z` that is not zero has no zeros outside a finite set. -/
theorem genZ_ne {p : ℤ[X]} (hp : p ≠ 0) : GenZ fun z => p.aeval (z : ℂ) ≠ 0 := by
  classical
  have hq : p.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hp
  refine ⟨(p.map (Int.castRingHom ℝ)).roots.toFinset, fun z _ _ hz h => hz ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hq, IsRoot.def, eval_map]
  have h1 : ((p.eval₂ (Int.castRingHom ℝ) z : ℝ) : ℂ) = p.eval₂ (Int.castRingHom ℂ) (z : ℂ) := by
    refine (Polynomial.hom_eval₂ p (Int.castRingHom ℝ) Complex.ofRealHom z).trans ?_
    congr 1
  exact_mod_cast h1.trans h

/-- **The system from a change of columns.** `R`, `D`, `H` are the coefficients of the functions, of
their derivatives and of relations; `P`, `Q` are the limits of the products with `V`. -/
theorem solution_of_change {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    -- the functions
    {n : ℕ} (fn : Fin n → Side) (den : Fin n → ℕ) (hden : ∀ i, 0 < den i)
    (hS : ∀ i, ∀ u ∈ fn i, ∃ k : Fin 17, prob.Seed 14 k u.1)
    (hext : ∀ i, ∀ z₀ < 1, Ext l z₀ 0 fun x => sideVal (fn i) x.1 x.2)
    -- the coefficients
    {J σ : Type*} [Fintype J] [DecidableEq J] [Fintype σ] [DecidableEq σ]
    (hcard : n + Fintype.card σ = Fintype.card J) (u : J → ℝ → ℝ → ℂ)
    (R D : Fin n → J → ℝ → ℝ → ℂ) (H : σ → J → ℝ → ℝ → ℂ)
    (hR : ∀ i, Gen l fun d z => sideVal (fn i) d z = ∑ j, R i j d z * u j d z)
    (hD : ∀ i, Gen l fun d z => sideVal (slope (fn i)) d z = ∑ j, D i j d z * u j d z)
    (hH : ∀ s, Gen l fun d z => ∑ j, H s j d z * u j d z = 0)
    -- the change of columns
    (V : J → Fin n ⊕ σ → ℝ → ℝ → ℂ) (P : Fin n ⊕ σ → Fin n ⊕ σ → ℝ → ℂ)
    (Q : Fin n → Fin n ⊕ σ → ℝ → ℂ)
    (hP : ∀ i k, GenZ fun z =>
      Tendsto (fun d => ∑ j, R i j d z * V j k d z) l (𝓝 (P (.inl i) k z)))
    (hP' : ∀ s k, GenZ fun z =>
      Tendsto (fun d => ∑ j, H s j d z * V j k d z) l (𝓝 (P (.inr s) k z)))
    (hQ : ∀ i k, GenZ fun z => Tendsto (fun d => ∑ j, D i j d z * V j k d z) l (𝓝 (Q i k z)))
    (hdet : GenZ fun z => (Matrix.of fun i k => P i k z).det ≠ 0)
    -- the matrix
    (E : Fin n → Poly) (M : Fin n → Fin n → Poly) (L : Fin n → σ → ℝ → ℂ)
    (hA : ∀ i k, GenZ fun z => Poly.eval (z : ℂ) 0 (E i) * Q i k z =
      ∑ j, Poly.eval (z : ℂ) 0 (M i j) * P (.inl j) k z + ∑ s, L i s z * P (.inr s) k z)
    (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X]) (c : Fin n → ℤ[X]) (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, ∀ t : ℝ, -(2 * (1 - t) * den i * Poly.eval (1 - t) 0 (E i)) =
      (c i).aeval t * (e i).aeval t)
    (hm : ∀ i j, ∀ t : ℝ, den j * Poly.eval (1 - t) 0 (M i j) =
      (c i).aeval t * (m i j).aeval t) :
    ∃ G : ℝ → Fin n → ℝ,
      Passage.Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G ∧
      ∀ t, 0 < t → ∀ i, Tendsto (fun x : ℝ × ℝ => (sideVal (fn i) x.1 (1 - x.2)).re / den i)
        (l ×ˢ 𝓝 t) (𝓝 (G t i)) := by
  refine exists_solution_of_tendsto hl hi fn den hden hS hext E M ?_ e m c hc he hm
  have hlim (i) (z : ℝ) (hz : z < 1) : ∃ g, Tendsto (fun d => sideVal (fn i) d z) l (𝓝 g) := by
    obtain ⟨g, -, h⟩ := limit_of_ext hl (hext i)
    have h1 := (h (1 - z) (by linarith)).1.comp (Passage.tendsto_single (y := 1 - z))
    exact ⟨g (1 - z), by simpa [Function.comp_def] using h1⟩
  have key := (((genZ_all hR).and (genZ_all hD)).and (genZ_all hH)).and
    ((((genZ_all fun i => genZ_all (hP i)).and (genZ_all fun i => genZ_all (hP' i))).and
      (genZ_all fun i => genZ_all (hQ i))).and (hdet.and (genZ_all fun i => genZ_all (hA i))))
  obtain ⟨bad, key⟩ := key
  refine fun i => ⟨bad, fun z h0 h1 h2 => ?_⟩
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, ⟨⟨k4, k5⟩, k6⟩, k7, k8⟩ := key z h0 h1 h2
  choose g hg using fun i => hlim i z h1
  have h3 := Algebra.RatCert.tendsto_of_change_relations (l := l)
    (R := fun d => Matrix.of fun i j => R i j d z) (H := fun d => Matrix.of fun s j => H s j d z)
    (V := fun d => Matrix.of fun j k => V j k d z) (D := fun d => Matrix.of fun i j => D i j d z)
    (P₀ := Matrix.of fun i k => P i k z) (Q₀ := Matrix.of fun i k => Q i k z)
    (by rw [Fintype.card_fin, hcard]) (fun i k => k4 i k) (fun s k => k5 s k) (fun i k => k6 i k) k7
    (C := fun i => Poly.eval (z : ℂ) 0 (E i)) (A := Matrix.of fun i j => Poly.eval (z : ℂ) 0
        (M i j))
    (L := Matrix.of fun i s => L i s z) (fun i k => k8 i k) (I := fun d j => u j d z) (g := g)
    (fun i => (hg i).congr' (k1 i)) (eventually_all.2 k3) i
  refine h3.congr' ?_
  filter_upwards [eventually_all.2 k1, k2 i] with d h4 h5
  simp only [h4, h5]
  rfl

/-! ### The limits of the products from finitely many coefficients -/

/-- The value of a polynomial is continuous in the second variable. -/
theorem evh_continuous (x : ℂ) (p : ℤ[X][X]) : Continuous fun y : ℂ => evh x y p := by
  simp only [evh, coe_eval₂RingHom, eval₂_eq_eval_map]
  exact Polynomial.continuous _

/-- The value at `e = 0` is the value of the constant coefficient in `e`. -/
theorem evh_zero (x : ℂ) (p : ℤ[X][X]) : evh x 0 p = (p.coeff 0).aeval x := by
  rw [evh, coe_eval₂RingHom, eval₂_at_zero, coe_eval₂RingHom, aeval_def]
  rfl

/-- **A quotient of polynomials in `d - 4` and `z`**: if the orders below `k` vanish above and
below, and the order `k` of the denominator is not zero, then the limit is the quotient of the
coefficients of the order `k`. Nothing is needed of the higher orders. -/
theorem tendsto_quot {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {N q : ℤ[X][X]} {k : ℕ}
    (hN : ∀ i < k, N.coeff i = 0) (hq : ∀ i < k, q.coeff i = 0) (h0 : q.coeff k ≠ 0) :
    GenZ fun z => Tendsto (fun d : ℝ => evh (z : ℂ) ((d : ℂ) - 4) N / evh (z : ℂ) ((d : ℂ) - 4) q) l
      (𝓝 ((N.coeff k).aeval (z : ℂ) / (q.coeff k).aeval (z : ℂ))) := by
  obtain ⟨N', rfl⟩ := X_pow_dvd_iff.2 hN
  obtain ⟨q', rfl⟩ := X_pow_dvd_iff.2 hq
  have hc (p : ℤ[X][X]) : (X ^ k * p).coeff k = p.coeff 0 := by
    simpa using coeff_X_pow_mul p k 0
  rw [hc] at h0
  refine (genZ_ne h0).mono fun z _ _ hz => ?_
  rw [hc, hc, ← evh_zero, ← evh_zero]
  rw [← evh_zero] at hz
  have h1 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto _ (𝓝 (4 : ℝ)) _).mono_left hl
  refine ((((evh_continuous _ N').tendsto 0).comp h1).div
    (((evh_continuous _ q').tendsto 0).comp h1) hz).congr' ?_
  filter_upwards [h4] with d hd
  have h2 : ((d : ℂ) - 4) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (by exact_mod_cast hd))
  have h3 : evh (z : ℂ) ((d : ℂ) - 4) (X ^ k) = ((d : ℂ) - 4) ^ k := by simp [evh]
  simp only [map_mul, h3]
  rw [mul_div_mul_left _ _ h2]
  rfl

/-- Coefficients of a product up to the order `k` need the factors only up to the orders that can
meet: if `f` starts at `a` and `g` at `b`, then changes of `f` above `k - b` and of `g` above
`k - a` have no effect. -/
theorem coeff_mul_window {A : Type*} [CommRing A] {f f' g g' : A[X]} {a b k : ℕ}
    (hf : ∀ i < a, f.coeff i = 0) (hg' : ∀ i < b, g'.coeff i = 0) (hg : ∀ i < b, g.coeff i = 0)
    (h1 : ∀ i, i + b ≤ k → f.coeff i = f'.coeff i) (h2 : ∀ i, i + a ≤ k → g.coeff i = g'.coeff i)
    {i : ℕ} (hi : i ≤ k) : (f * g).coeff i = (f' * g').coeff i := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx := Finset.mem_antidiagonal.1 hx
  by_cases hb : x.2 < b
  · rw [hg _ hb, hg' _ hb, mul_zero, mul_zero]
  · rw [← h1 x.1 (by omega)]
    by_cases ha : x.1 < a
    · rw [hf _ ha, zero_mul, zero_mul]
    · rw [h2 x.2 (by omega)]

end QED.FourLoop.GroupV.Path

end
