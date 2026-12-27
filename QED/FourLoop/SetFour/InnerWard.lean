/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerTriangle
public import QED.FourLoop.SetFour.InnerAnalytic
import Mathlib.Tactic.FinCases

/-!
# Group IV(d): transversality of the light-by-light tensor

* `box_integral`: at real momenta the difference of the tensor at two loop masses is the loop
  momentum integral of the six orders;
* `box_transverse_real`, `box_soft_real`: at real momenta the tensor is transverse in every photon,
  and it vanishes with every single photon momentum;
* `Wide.box_transverse`, `Wide.box_soft`: the same for complex energies, by analytic continuation;
  `box_transverse` and `box_soft` are the case of tame momenta.

The slash of a photon momentum turns the six orders into differences of triangles with shifted
momenta. The integral of the difference of two masses does not change under a shift, so the
contraction of `box (k / M)` with `k` does not depend on `M`; for `M → ∞` it tends to zero. If the
momentum `k j` is a multiple of an axis, then transversality says that the component of the tensor
along this axis vanishes, and this remains true in the limit `k j → 0`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### The six orders at two masses -/

/-- The six orders of the loop with the vertices `V`, the mass `M` and the momenta `κ`. -/
noncomputable def ordersR (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (M : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ringProp (fun j => V (order σ j)) M
    (ringMom (order σ) fun i => castE (κ i)) q

theorem real_wide {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) : Wide fun i => castE (κ i) := by
  refine ⟨?_, fun j l => by simp [castE], fun j => ?_, fun i j _ => ?_⟩
  · funext μ
    have := congrFun h μ
    simp only [Finset.sum_apply, Pi.zero_apply] at this ⊢
    simp only [castE]
    exact_mod_cast this
  · simp [castE]
    norm_num
  · simp [castE]
    norm_num

theorem Wide.good {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) : Good k := fun σ _ hx => h.ringDen_pos σ hx

theorem smul_castE (a : ℝ) (κ : Fin 4 → Fin 4 → ℝ) :
    ((a : ℂ) • fun i => castE (κ i)) = fun i => castE ((a • κ) i) := by
  funext i μ
  simp [castE]

theorem real_good {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (a : ℝ) :
    Good ((a : ℂ) • fun i => castE (κ i)) := by
  rw [smul_castE]
  refine (real_wide ?_).good
  simp only [Pi.smul_apply, ← Finset.smul_sum, h, smul_zero]

/-- **The loop momentum integral at real momenta**: the difference of two loop masses. -/
theorem box_integral {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4) {M M' : ℝ}
    (hM : 0 < M) (hM' : 0 < M') :
    Integrable (fun q => ordersR (fun j => gammaE (ν j)) κ M q -
        ordersR (fun j => gammaE (ν j)) κ M' q) ∧
      ∫ q, (ordersR (fun j => gammaE (ν j)) κ M q - ordersR (fun j => gammaE (ν j)) κ M' q) =
        (Real.pi : ℂ) ^ 2 * (box (((M⁻¹ : ℝ) : ℂ) • fun i => castE (κ i)) ν -
          box (((M'⁻¹ : ℝ) : ℂ) • fun i => castE (κ i)) ν) := by
  have hr (σ : Equiv.Perm (Fin 3)) := ring_real (fun j => gammaE (ν (order σ j)))
    (momR (order σ) κ) hM hM'
  simp only [castE_momR] at hr
  have e : (fun q => ordersR (fun j => gammaE (ν j)) κ M q -
      ordersR (fun j => gammaE (ν j)) κ M' q) = fun q => ∑ σ : Equiv.Perm (Fin 3),
        (ringProp (fun j => gammaE (ν (order σ j))) M
            (ringMom (order σ) fun i => castE (κ i)) q -
          ringProp (fun j => gammaE (ν (order σ j))) M'
            (ringMom (order σ) fun i => castE (κ i)) q) := by
    funext q
    simp only [ordersR, Finset.sum_sub_distrib]
  rw [e, integral_finsetSum _ fun σ _ => (hr σ).1]
  refine ⟨integrable_finsetSum _ fun σ _ => (hr σ).1, ?_⟩
  simp only [fun σ => (hr σ).2.2]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun σ _ => (hr σ).2.1, box_eq, box_eq,
    ← integral_sub ((real_good h _).integrableOn ν) ((real_good h _).integrableOn ν)]
  congr 1
  refine setIntegral_congr_fun measurableSet_simplex fun x hx => ?_
  have hz := sum_ringWord₄ ν
  simp only [valueR_eq (order _) κ ν hM hx, valueR_eq (order _) κ ν hM' hx, boxTerm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
  ring

/-! ### The Ward identity -/

/-- The difference of two masses has the integral zero. -/
def Silent (f : ℝ → (Fin 4 → ℝ) → ℂ) : Prop :=
  ∀ M M' : ℝ, 0 < M → 0 < M' → Integrable (fun q => f M q - f M' q) ∧ ∫ q, (f M q - f M' q) = 0

theorem Silent.add {f g : ℝ → (Fin 4 → ℝ) → ℂ} (hf : Silent f) (hg : Silent g) :
    Silent fun M q => f M q + g M q := by
  intro M M' hM hM'
  obtain ⟨i1, v1⟩ := hf M M' hM hM'
  obtain ⟨i2, v2⟩ := hg M M' hM hM'
  have e : (fun q => f M q + g M q - (f M' q + g M' q)) =
      fun q => (f M q - f M' q) + (g M q - g M' q) := by
    funext q
    ring
  rw [e, integral_add i1 i2, v1, v2, add_zero]
  exact ⟨i1.add i2, rfl⟩

/-- A difference of two shifted triangles. -/
theorem silent_shift {H : Fin 3 → Spin} (hH : ∀ j, turnSign (H j) = -H j)
    {u u' : Fin 3 → Fin 4 → ℝ} (v : Fin 4 → ℝ) (h : ∀ j, u' j = u j + v) :
    Silent fun M q => tri H M u' q - tri H M u q := by
  intro M M' hM hM'
  obtain ⟨i, e⟩ := tri_shift hH hM hM' u v
  have h' : u' = fun j => u j + v := funext h
  subst h'
  have e1 : (fun q => tri H M (fun j => u j + v) q - tri H M u q -
      (tri H M' (fun j => u j + v) q - tri H M' u q)) = fun q =>
        (tri H M (fun j => u j + v) q - tri H M' (fun j => u j + v) q) -
          (tri H M u q - tri H M' u q) := by
    funext q
    ring
  rw [e1]
  exact ⟨i, e⟩

/-- The slash in one of the three places between fixed photons. -/
private theorem ward_three {M : ℝ} (hM : 0 < M) (q : Fin 4 → ℝ) (A B C : Spin)
    (j l m : Fin 4 → ℝ) :
    trace (A * lineR M q (-(j + l + m)) * slashE (castE j) * lineR M q (-(l + m)) * B *
        lineR M q (-m) * C * lineR M q 0) +
      trace (A * lineR M q (-(l + j + m)) * B * lineR M q (-(j + m)) * slashE (castE j) *
        lineR M q (-m) * C * lineR M q 0) +
      trace (A * lineR M q (-(l + m + j)) * B * lineR M q (-(m + j)) * C *
        lineR M q (-j) * slashE (castE j) * lineR M q 0) =
      -(tri ![A, B, C] M ![-(l + m), -m, 0] q -
        tri ![A, B, C] M ![-(l + m + j), -(m + j), -j] q) := by
  have e1 : lineR M q (-(j + l + m)) * slashE (castE j) * lineR M q (-(l + m)) =
      lineR M q (-(l + m + j)) - lineR M q (-(l + m)) := by
    rw [line_ward hM q _ _ j (by abel), show j + l + m = l + m + j by abel]
  have e2 : lineR M q (-(j + m)) * slashE (castE j) * lineR M q (-m) =
      lineR M q (-(m + j)) - lineR M q (-m) := by
    rw [line_ward hM q _ _ j (by abel), add_comm j m]
  have e3 : lineR M q (-j) * slashE (castE j) * lineR M q 0 = lineR M q (-j) - lineR M q 0 :=
    line_ward hM q _ _ j (by abel)
  have h1 (X : Spin) : A * lineR M q (-(j + l + m)) * slashE (castE j) * lineR M q (-(l + m)) =
      A * (lineR M q (-(l + m + j)) - lineR M q (-(l + m))) := by
    rw [← e1]
    simp only [mul_assoc]
  have h2 (X : Spin) : X * lineR M q (-(j + m)) * slashE (castE j) * lineR M q (-m) =
      X * (lineR M q (-(m + j)) - lineR M q (-m)) := by
    rw [← e2]
    simp only [mul_assoc]
  have h3 (X : Spin) : X * lineR M q (-j) * slashE (castE j) * lineR M q 0 =
      X * (lineR M q (-j) - lineR M q 0) := by
    rw [← e3]
    simp only [mul_assoc]
  rw [h1 1, h2, h3, show l + j + m = l + m + j by abel]
  simp only [tri, Matrix.cons_val, mul_sub, sub_mul, trace_sub]
  ring

/-- The slash at the first vertex, for the three rotations of the other photons. -/
private theorem ward_zero {M : ℝ} (hM : 0 < M) (q : Fin 4 → ℝ) (A B C : Spin)
    (a b c d : Fin 4 → ℝ) (h : d + a + b + c = 0) :
    trace (slashE (castE d) * lineR M q (-(a + b + c)) * A * lineR M q (-(b + c)) * B *
        lineR M q (-c) * C * lineR M q 0) +
      trace (slashE (castE d) * lineR M q (-(b + c + a)) * B * lineR M q (-(c + a)) * C *
        lineR M q (-a) * A * lineR M q 0) +
      trace (slashE (castE d) * lineR M q (-(c + a + b)) * C * lineR M q (-(a + b)) * A *
        lineR M q (-b) * B * lineR M q 0) =
      -((tri ![A, B, C] M ![d, -(c + a), -a] q - tri ![A, B, C] M ![-(b + c), -c, 0] q) +
        (tri ![A, B, C] M ![-b, d, -(a + b)] q - tri ![A, B, C] M ![0, -(c + a), -a] q) +
        (tri ![A, B, C] M ![-(b + c), -c, d] q - tri ![A, B, C] M ![-b, 0, -(a + b)] q)) := by
  have hd : -(a + b + c) = d := by rw [neg_eq_iff_add_eq_zero, ← h]; abel
  have hd2 : -(b + c + a) = d := by rw [← hd]; abel
  have hd3 : -(c + a + b) = d := by rw [← hd]; abel
  have e : lineR M q 0 * slashE (castE d) * lineR M q d = lineR M q 0 - lineR M q d :=
    line_ward hM q _ _ d (by abel)
  have cyc (X : Spin) : trace (slashE (castE d) * lineR M q d * X * lineR M q 0) =
      trace ((lineR M q 0 - lineR M q d) * X) := by
    rw [trace_mul_comm, ← e]
    simp only [mul_assoc]
  have w1 := cyc (A * lineR M q (-(b + c)) * B * lineR M q (-c) * C)
  have w2 := cyc (B * lineR M q (-(c + a)) * C * lineR M q (-a) * A)
  have w3 := cyc (C * lineR M q (-(a + b)) * A * lineR M q (-b) * B)
  simp only [← mul_assoc] at w1 w2 w3
  rw [hd, hd2, hd3, w1, w2, w3]
  simp only [tri, Matrix.cons_val, sub_mul, trace_sub]
  have t1 (X Y Z : Spin) : trace (X * A * Y * B * Z * C) = trace (A * Y * B * Z * C * X) := by
    simp only [mul_assoc]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  have t2 (X Y Z : Spin) : trace (X * B * Y * C * Z * A) = trace (A * X * B * Y * C * Z) := by
    rw [trace_mul_comm]
    simp only [mul_assoc]
  have t3 (X Y Z : Spin) : trace (X * C * Y * A * Z * B) = trace (A * Z * B * X * C * Y) := by
    rw [mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  simp only [t1, t2, t3]
  ring

theorem Silent.neg {f : ℝ → (Fin 4 → ℝ) → ℂ} (hf : Silent f) : Silent fun M q => -f M q := by
  intro M M' hM hM'
  obtain ⟨i1, v1⟩ := hf M M' hM hM'
  have e : (fun q => -f M q - -f M' q) = fun q => -(f M q - f M' q) := by
    funext q
    ring
  rw [e, integral_neg, v1, neg_zero]
  exact ⟨i1.neg, rfl⟩

theorem Silent.congr {f g : ℝ → (Fin 4 → ℝ) → ℂ} (hf : Silent f)
    (h : ∀ M, 0 < M → ∀ q, g M q = f M q) : Silent g := by
  intro M M' hM hM'
  simpa only [h M hM, h M' hM'] using hf M M' hM hM'

/-- One order: the photon `0` first, then `a`, `b`, `c`. -/
private noncomputable def one (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (M : ℝ) (q : Fin 4 → ℝ)
    (a b c : Fin 4) : ℂ :=
  trace (V 0 * lineR M q (-(κ a + κ b + κ c)) * V a * lineR M q (-(κ b + κ c)) * V b *
    lineR M q (-κ c) * V c * lineR M q 0)

private theorem ordersR_eq (V : Fin 4 → Spin) (κ : Fin 4 → Fin 4 → ℝ) (M : ℝ) (q : Fin 4 → ℝ) :
    ordersR V κ M q = one V κ M q 1 2 3 + one V κ M q 1 3 2 + one V κ M q 2 1 3 +
      one V κ M q 2 3 1 + one V κ M q 3 1 2 + one V κ M q 3 2 1 := by
  have h (a b c : Fin 4) : ringProp (fun j => V (![0, a, b, c] j)) M
      (ringMom ![0, a, b, c] fun i => castE (κ i)) q = one V κ M q a b c := by
    have g0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
    have g1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
    have g2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
    have g3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
    have e : (ringMom ![0, a, b, c] fun i => castE (κ i)) =
        fun j => castE (momR ![0, a, b, c] κ j) := by
      funext j
      rw [castE_momR]
    rw [e, ringProp_real]
    simp only [ringWord, momR, one, g0, g1, g2, g3]
    simp [Finset.sum_insert, add_assoc]
  unfold ordersR
  rw [sum_orders fun o => ringProp (fun j => V (o j)) M (ringMom o fun i => castE (κ i)) q]
  simp only [h]

private theorem silent_three {A B C : Spin} (hA : turnSign A = -A) (hB : turnSign B = -B)
    (hC : turnSign C = -C) (j l m : Fin 4 → ℝ) :
    Silent fun M q => -(tri ![A, B, C] M ![-(l + m), -m, 0] q -
        tri ![A, B, C] M ![-(l + m + j), -(m + j), -j] q) := by
  refine (silent_shift (fun i => ?_) j fun i => ?_).neg
  · fin_cases i <;> assumption
  · fin_cases i <;> simp

private theorem silent_zero {A B C : Spin} (hA : turnSign A = -A) (hB : turnSign B = -B)
    (hC : turnSign C = -C) (a b c d : Fin 4 → ℝ) (h : d + a + b + c = 0) :
    Silent fun M q =>
      -((tri ![A, B, C] M ![d, -(c + a), -a] q - tri ![A, B, C] M ![-(b + c), -c, 0] q) +
        (tri ![A, B, C] M ![-b, d, -(a + b)] q - tri ![A, B, C] M ![0, -(c + a), -a] q) +
        (tri ![A, B, C] M ![-(b + c), -c, d] q - tri ![A, B, C] M ![-b, 0, -(a + b)] q)) := by
  have hH : ∀ i, turnSign (![A, B, C] i) = -(![A, B, C] i) := fun i => by
    fin_cases i <;> assumption
  have hd : d = -(a + b + c) := by rw [eq_neg_iff_add_eq_zero, ← h]; abel
  subst hd
  refine (((silent_shift hH (-a) fun i => ?_).add (silent_shift hH (-b) fun i => ?_)).add
    (silent_shift hH (-c) fun i => ?_)).neg
  all_goals fin_cases i <;> simp <;> abel

/-- **The Ward identity of the six orders.** With the slash of `κ j` at the vertex of the photon
`j`, the difference of two masses has the integral zero. -/
theorem silent_orders {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4)
    (j : Fin 4) : Silent fun M q =>
      ordersR (Function.update (fun i => gammaE (ν i)) j (slashE (castE (κ j)))) κ M q := by
  have hs : κ 0 + κ 1 + κ 2 + κ 3 = 0 := by simpa [Fin.sum_univ_four] using h
  have g (i : Fin 4) := turnSign_gammaE (ν i)
  by_cases hj : j = 0
  · subst hj
    refine ((silent_zero (g 1) (g 2) (g 3) (κ 1) (κ 2) (κ 3) (κ 0) hs).add
      (silent_zero (g 1) (g 3) (g 2) (κ 1) (κ 3) (κ 2) (κ 0) (by rw [← hs]; abel))).congr
        fun M hM q => ?_
    rw [← ward_zero hM q _ _ _ _ _ _ _ hs,
      ← ward_zero hM q _ _ _ _ _ _ _ (by rw [← hs]; abel), ordersR_eq]
    simp only [one, Function.update_self, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by
      decide), Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    ring
  · obtain ⟨l, m, hl, hm, hsum⟩ : ∃ l m : Fin 4, l ≠ j ∧ m ≠ j ∧ ∀ (V : Fin 4 → Spin) M q,
        ordersR V κ M q = (one V κ M q j l m + one V κ M q l j m + one V κ M q l m j) +
          (one V κ M q j m l + one V κ M q m j l + one V κ M q m l j) := by
      fin_cases j
      · exact absurd rfl hj
      · refine ⟨2, 3, by decide, by decide, fun V M q => ?_⟩
        rw [ordersR_eq]
        change _ = (one V κ M q 1 2 3 + one V κ M q 2 1 3 + one V κ M q 2 3 1) +
          (one V κ M q 1 3 2 + one V κ M q 3 1 2 + one V κ M q 3 2 1)
        ring
      · refine ⟨1, 3, by decide, by decide, fun V M q => ?_⟩
        rw [ordersR_eq]
        change _ = (one V κ M q 2 1 3 + one V κ M q 1 2 3 + one V κ M q 1 3 2) +
          (one V κ M q 2 3 1 + one V κ M q 3 2 1 + one V κ M q 3 1 2)
        ring
      · refine ⟨1, 2, by decide, by decide, fun V M q => ?_⟩
        rw [ordersR_eq]
        change _ = (one V κ M q 3 1 2 + one V κ M q 1 3 2 + one V κ M q 1 2 3) +
          (one V κ M q 3 2 1 + one V κ M q 2 3 1 + one V κ M q 2 1 3)
        ring
    refine ((silent_three (g 0) (g l) (g m) (κ j) (κ l) (κ m)).add
      (silent_three (g 0) (g m) (g l) (κ j) (κ m) (κ l))).congr fun M hM q => ?_
    rw [← ward_three hM, ← ward_three hM, hsum]
    simp only [one, Function.update_self, Function.update_of_ne hl, Function.update_of_ne hm,
      Function.update_of_ne (Ne.symm hj)]

/-! ### Transversality at real momenta -/

private theorem ordersR_sum (κ : Fin 4 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) (j : Fin 4) (M : ℝ)
    (q : Fin 4 → ℝ) (v : Fin 4 → ℂ) :
    ∑ μ, v μ * ordersR (fun i => gammaE (Function.update ν j μ i)) κ M q =
      ordersR (Function.update (fun i => gammaE (ν i)) j (slashE v)) κ M q := by
  have hu (μ : Fin 4) : (fun i => gammaE (Function.update ν j μ i)) =
      Function.update (fun i => gammaE (ν i)) j (gammaE μ) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hl (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) : ∑ μ, v μ * one (Function.update (fun i => gammaE (ν i)) j (gammaE μ))
        κ M q a b c = one (Function.update (fun i => gammaE (ν i)) j (slashE v)) κ M q a b c := by
    have hcases : j = 0 ∨ j = a ∨ j = b ∨ j = c := by
      clear hu
      revert j a b c
      decide
    rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [one, Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc, Function.update_of_ne ha.symm, Function.update_of_ne hb.symm,
      Function.update_of_ne hc.symm, Function.update_of_ne hab, Function.update_of_ne hac,
      Function.update_of_ne hbc, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
      Function.update_of_ne hbc.symm, slashE, Finset.mul_sum, Finset.sum_mul, trace_sum,
      mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  simp only [hu, ordersR_eq, mul_add, Finset.sum_add_distrib]
  rw [hl 1 2 3, hl 1 3 2, hl 2 1 3, hl 2 3 1, hl 3 1 2, hl 3 2 1] <;> decide

theorem box_zero (ν : Fin 4 → Fin 4) : box 0 ν = 0 := by
  simp [box_eq, boxTerm]

/-- **The tensor is transverse at real momenta.** -/
theorem box_transverse_real {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4)
    (j : Fin 4) :
    ∑ μ, (κ j μ : ℂ) * box (fun i => castE (κ i)) (Function.update ν j μ) = 0 := by
  set F : ℝ → ℂ := fun t => ∑ μ, (κ j μ : ℂ) *
    box ((t : ℂ) • fun i => castE (κ i)) (Function.update ν j μ) with hF
  have hc : Continuous F := by
    refine continuous_finsetSum _ fun μ _ => continuous_const.mul ?_
    exact box_continuous (κ := fun t : ℝ => (t : ℂ) • fun i => castE (κ i)) (by fun_prop)
      (fun t => real_good h t) _
  have h0 : F 0 = 0 := by simp [hF, box_zero]
  have h1 {t : ℝ} (ht : 0 < t) : F t = F 1 := by
    obtain ⟨-, e⟩ := silent_orders h ν j t⁻¹ 1 (inv_pos.mpr ht) one_pos
    have hi (μ : Fin 4) := box_integral h (Function.update ν j μ) (inv_pos.mpr ht) one_pos
    simp only [← ordersR_sum, ← Finset.sum_sub_distrib, ← mul_sub] at e
    rw [integral_finsetSum _ fun μ _ => (hi μ).1.const_mul _] at e
    simp only [integral_const_mul, (hi _).2, inv_inv, inv_one] at e
    have hp : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have e2 : (Real.pi : ℂ) ^ 2 * (F t - F 1) = 0 := by
      rw [← e, hF, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [castE]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hp)
  have h2 : F 0 = F 1 := by
    have l1 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto F (𝓝[>] 0) (𝓝 (F 1)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht => (h1 ht).symm)
    exact tendsto_nhds_unique l1 l2
  rw [h0] at h2
  simpa [hF] using h2.symm

/-- **The tensor vanishes with every single photon momentum**, at real momenta. -/
theorem box_soft_real {κ : Fin 4 → Fin 4 → ℝ} (h : ∑ j, κ j = 0) (ν : Fin 4 → Fin 4)
    {j : Fin 4} (hj : κ j = 0) : box (fun i => castE (κ i)) ν = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, l ≠ j := exists_ne j
  set e : Fin 4 → ℝ := Pi.single (ν j) 1 with he
  set κt : ℝ → Fin 4 → Fin 4 → ℝ := fun t =>
    κ + t • (Pi.single j e - Pi.single l e) with hκt
  have hsum (t : ℝ) : ∑ i, κt t i = 0 := by
    simp only [hκt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib, h,
      ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true, sub_self, smul_zero, add_zero]
  have hval (t : ℝ) : κt t j = t • e := by
    simp [hκt, hj, Pi.single_eq_of_ne hl.symm]
  have hc : Continuous fun t => box (fun i => castE (κt t i)) ν := by
    refine box_continuous ?_ (fun t => (real_wide (hsum t)).good) ν
    refine continuous_pi fun i => continuous_pi fun μ => continuous_ofReal.comp ?_
    simp only [hκt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h1 {t : ℝ} (ht : t ≠ 0) : box (fun i => castE (κt t i)) ν = 0 := by
    have hT := box_transverse_real (hsum t) ν j
    rw [hval, Finset.sum_eq_single (ν j) (fun μ _ hμ => by simp [he, hμ]) (by simp)] at hT
    rw [Function.update_eq_self] at hT
    exact (mul_eq_zero.mp hT).resolve_left (by simp [he, ht])
  have h2 : box (fun i => castE (κt 0 i)) ν = 0 := by
    have l1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact tendsto_nhds_unique l1 (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun t ht => (h1 ht).symm))
  simpa [hκt] using h2

/-! ### Continuation to complex energies -/

/-- The imaginary parts of the momenta. -/
def imagPart (k : Fin 4 → Fin 4 → ℂ) (i : Fin 4) (μ : Fin 4) : ℝ := (k i μ).im

/-- The real parts of the momenta. -/
def rePart (k : Fin 4 → Fin 4 → ℂ) (i : Fin 4) (μ : Fin 4) : ℝ := (k i μ).re

/-- The momenta with the imaginary parts multiplied by the variable `z`. -/
noncomputable def ray (k : Fin 4 → Fin 4 → ℂ) (z : ℂ) : Fin 4 → Fin 4 → ℂ :=
  (fun i => castE (rePart k i)) + z • fun i => castE (imagPart k i)

theorem ray_I (k : Fin 4 → Fin 4 → ℂ) : ray k I = k := by
  funext i μ
  simp only [ray, Pi.add_apply, Pi.smul_apply, castE, rePart, imagPart, smul_eq_mul]
  rw [mul_comm I, re_add_im]

theorem ray_eq (k : Fin 4 → Fin 4 → ℂ) (z : ℂ) : ray k z =
    (fun i => castE ((rePart k + z.re • imagPart k) i)) +
      ((z.im : ℂ) * I) • fun i => castE (imagPart k i) := by
  funext i μ
  simp only [ray, Pi.add_apply, Pi.smul_apply, castE, smul_eq_mul, ofReal_add, ofReal_mul]
  nth_rewrite 1 [← re_add_im z]
  ring

theorem ray_real (k : Fin 4 → Fin 4 → ℂ) (t : ℝ) :
    ray k t = fun i => castE ((rePart k + t • imagPart k) i) := by
  rw [ray_eq]
  simp

theorem rePart_sum {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0) : ∑ j, rePart k j = 0 := by
  funext μ
  simpa [rePart] using congrArg (fun v : Fin 4 → ℂ => (v μ).re) h

theorem imagPart_sum {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0) : ∑ j, imagPart k j = 0 := by
  funext μ
  simpa [imagPart] using congrArg (fun v : Fin 4 → ℂ => (v μ).im) h

theorem ray_sum {k : Fin 4 → Fin 4 → ℂ} (h : ∑ j, k j = 0) (t : ℝ) :
    ∑ j, (rePart k + t • imagPart k) j = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    rePart_sum h, imagPart_sum h, smul_zero, add_zero]

/-- The real part of the denominator at the momenta `X + i v Y`. -/
theorem ringDen_split (o : Fin 4 → Fin 4) (X Y : Fin 4 → Fin 4 → ℝ) (v : ℝ) (x : Fin 3 → ℝ) :
    (ringDen o ((fun i => castE (X i)) + ((v : ℂ) * I) • fun i => castE (Y i)) (weights x)).re =
      1 + gapR (momR o X) x - v ^ 2 * gapR (momR o Y) x := by
  have hm (j μ : Fin 4) : ringMom o ((fun i => castE (X i)) + ((v : ℂ) * I) •
      fun i => castE (Y i)) j μ = (momR o X j μ : ℂ) + v * I * momR o Y j μ := by
    simp only [ringMom, momR, castE, Pi.neg_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ofReal_neg, ofReal_sum]
    ring
  have hM (μ : Fin 4) : ringMean o ((fun i => castE (X i)) + ((v : ℂ) * I) •
      fun i => castE (Y i)) (weights x) μ =
        (meanR (momR o X) x μ : ℂ) + v * I * meanR (momR o Y) x μ := by
    simp only [ringMean, meanR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, ofReal_sum,
      ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs (a b : ℝ) : (((a : ℂ) + v * I * b) ^ 2).re = a ^ 2 - v ^ 2 * b ^ 2 := by
    simp [sq]
    ring
  simp only [ringDen, sqC, hm, hM, sub_re, add_re, one_re, re_sum, re_ofReal_mul, hs, gapR, sqE,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  have e : ∑ j, weights x j * (v ^ 2 * ∑ μ, momR o Y j μ ^ 2) =
      v ^ 2 * ∑ j, weights x j * ∑ μ, momR o Y j μ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  ring

/-- **The strip of continuation.** The denominators stay positive a little beyond `k`. -/
theorem Wide.ray_good {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) {z : ℂ} (hz : |z.im| < 17 / 16) :
    Good (ray k z) := by
  intro σ x hx
  rw [ray_eq, ringDen_split]
  have h1 := gapR_nonneg (momR (order σ) (rePart k + z.re • imagPart k)) hx
  have h2 := gapR_nonneg (momR (order σ) (imagPart k)) hx
  have hw : Wide ((fun i => castE ((0 : Fin 4 → Fin 4 → ℝ) i)) +
      (((1 : ℝ) : ℂ) * I) • fun i => castE (imagPart k i)) := by
    refine ⟨?_, fun j l => ?_, fun j => ?_, fun i j hij => ?_⟩
    · have := (real_wide (imagPart_sum h.1)).1
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, this]
      funext μ
      simp [castE]
    · simpa [castE, imagPart] using h.2.1 j l
    · simpa [castE, imagPart] using h.2.2.1 j
    · simpa [castE, imagPart] using h.2.2.2 i j hij
  have h3 := hw.ringDen_re σ hx
  rw [ringDen_split] at h3
  have h4 : 0 ≤ 1 / 2 * ∑ i, ∑ j, weights x i * weights x j *
      ∑ μ, (ringMom (order σ) ((fun i => castE ((0 : Fin 4 → Fin 4 → ℝ) i)) +
        (((1 : ℝ) : ℂ) * I) • fun i => castE (imagPart k i)) i μ -
          ringMom (order σ) ((fun i => castE ((0 : Fin 4 → Fin 4 → ℝ) i)) +
            (((1 : ℝ) : ℂ) * I) • fun i => castE (imagPart k i)) j μ).re ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (mul_nonneg (weights_nonneg hx i) (weights_nonneg hx j))
      (Finset.sum_nonneg fun μ _ => sq_nonneg _)
  have h5 : gapR (momR (order σ) (0 : Fin 4 → Fin 4 → ℝ)) x = 0 := by
    simp [gapR, meanR, momR, sqE]
  have h6 : z.im ^ 2 ≤ (17 / 16) ^ 2 :=
    sq_le_sq' (by linarith [(abs_lt.mp hz).1]) (abs_lt.mp hz).2.le
  nlinarith

theorem isOpen_strip (r : ℝ) : IsOpen {z : ℂ | |z.im| < r} :=
  isOpen_lt (by fun_prop) continuous_const

theorem Wide.ray_analytic {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4) :
    AnalyticOnNhd ℂ (fun z => box (ray k z) ν) {z | |z.im| < 17 / 16} :=
  box_analytic _ _ ν (isOpen_strip _) fun _ hz => h.ray_good hz

/-- **The tensor is transverse in every photon.** -/
theorem Wide.box_transverse {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4)
    (j : Fin 4) : ∑ μ, k j μ * box k (Function.update ν j μ) = 0 := by
  have ha : AnalyticOnNhd ℂ (fun z => ∑ μ, ray k z j μ * box (ray k z) (Function.update ν j μ))
      {z | |z.im| < 17 / 16} := by
    refine Finset.analyticOnNhd_fun_sum _ fun μ _ => AnalyticOnNhd.mul ?_ (h.ray_analytic _)
    simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)
  have := eq_zero_of_real (by norm_num) ha fun t => by
    simp only [ray_real]
    exact box_transverse_real (ray_sum h.1 t) ν j
  simpa only [ray_I] using this

/-- **The tensor vanishes with every single photon momentum.** -/
theorem Wide.box_soft {k : Fin 4 → Fin 4 → ℂ} (h : Wide k) (ν : Fin 4 → Fin 4) {j : Fin 4}
    (hj : k j = 0) : box k ν = 0 := by
  have := eq_zero_of_real (by norm_num) (h.ray_analytic ν) fun t => by
    rw [ray_real]
    refine box_soft_real (ray_sum h.1 t) ν (j := j) ?_
    funext μ
    simp [rePart, imagPart, hj]
  simpa only [ray_I] using this

theorem box_transverse {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (ν : Fin 4 → Fin 4) (j : Fin 4) :
    ∑ μ, k j μ * box k (Function.update ν j μ) = 0 := h.wide.box_transverse ν j

theorem box_soft {k : Fin 4 → Fin 4 → ℂ} (h : Tame k) (ν : Fin 4 → Fin 4) (j : Fin 4)
    (hj : k j = 0) : box k ν = 0 := h.wide.box_soft ν hj

end QED.FourLoop.InnerLight

end
