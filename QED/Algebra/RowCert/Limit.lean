/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Main
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The limit of a reduction

A certificate by rows proves `q w - S = y^E ρ`, where `ρ` is a combination of values with
polynomial coefficients. If the values have at `y = 0` poles of order at most `p`, if `q` has there
a zero of order exactly `r`, and if `r + p < E`, then `w - S / q` tends to zero.
-/

@[expose] public section

open Filter Topology Asymptotics Polynomial

namespace QED.Algebra.RowCert

variable {α : Type*} {L : Filter α} {x y : α → ℂ} {x₀ : ℂ}

theorem continuous_ev (q : Pol2) : Continuous fun u : ℂ × ℂ => ev u.1 u.2 q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial j c =>
    simp only [ev_monomial, eval₂_eq_eval_map]
    exact ((Polynomial.continuous _).comp continuous_fst).mul (continuous_snd.pow j)

/-- The value of a polynomial tends to its value at the limit point. -/
theorem tendsto_ev (q : Pol2) (hx : Tendsto x L (𝓝 x₀)) (hy : Tendsto y L (𝓝 0)) :
    Tendsto (fun a => ev (x a) (y a) q) L (𝓝 (ev x₀ 0 q)) :=
  ((continuous_ev q).tendsto (x₀, 0)).comp (hx.prodMk_nhds hy)

/-- If the coefficients of `y^j` for `j < r` are zero, and the coefficient of `y^r` does not vanish
at `x₀`, then `y^r = O(q)`. -/
theorem pow_isBigO_ev {q : Pol2} {r : ℕ} (hq : ∀ j < r, q.coeff j = 0)
    (h0 : (q.coeff r).eval₂ (Int.castRingHom ℂ) x₀ ≠ 0) (hx : Tendsto x L (𝓝 x₀))
    (hy : Tendsto y L (𝓝 0)) : (fun a => y a ^ r) =O[L] fun a => ev (x a) (y a) q := by
  obtain ⟨g, rfl⟩ := X_pow_dvd_iff.2 hq
  have h1 : ev x₀ 0 g ≠ 0 := by
    have e : ev x₀ 0 g = (g.coeff 0).eval₂ (Int.castRingHom ℂ) x₀ := by
      simp [ev, eval₂_at_zero]
    rw [e]
    simpa [coeff_X_pow_mul'] using h0
  have h2 : (fun _ : α => (1 : ℂ)) =O[L] fun a => ev (x a) (y a) g :=
    (isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨‖ev x₀ 0 g‖ / 2, by positivity, by
      filter_upwards [(tendsto_ev g hx hy).norm.eventually_const_lt
        (half_lt_self (norm_pos_iff.2 h1))] with a ha using ha.le⟩
  have h3 := (isBigO_refl (fun a => y a ^ r) L).mul h2
  refine (h3.congr (fun a => mul_one _) fun a => ?_)
  rw [map_mul, map_pow, show ev (x a) (y a) X = y a from ev_py _ _]

/-- **The remainder after the division by `q`.** -/
theorem tendsto_sub_div {I : α → ℕ → ℂ} {f : ℕ →₀ Pol2} {q : Pol2} {w S : α → ℂ} {p r E : ℕ}
    (hq : ∀ j < r, q.coeff j = 0) (h0 : (q.coeff r).eval₂ (Int.castRingHom ℂ) x₀ ≠ 0)
    (hE : r + p < E) (hx : Tendsto x L (𝓝 x₀)) (hy : Tendsto y L (𝓝 0))
    (hy0 : ∀ᶠ a in L, y a ≠ 0)
    (hI : ∀ M ∈ f.support, (fun a => I a M) =O[L] fun a => (y a)⁻¹ ^ p)
    (h : ∀ᶠ a in L, ev (x a) (y a) q * w a - S a =
      y a ^ E * f.sum fun M g => ev (x a) (y a) g * I a M) :
    Tendsto (fun a => w a - S a / ev (x a) (y a) q) L (𝓝 0) := by
  have h1 := pow_isBigO_ev hq h0 hx hy
  have h2 : ∀ᶠ a in L, ev (x a) (y a) q ≠ 0 := by
    filter_upwards [h1.eq_zero_imp, hy0] with a h5 h6 h7
    exact pow_ne_zero r h6 (h5 h7)
  have h3 : (fun a => f.sum fun M g => ev (x a) (y a) g * I a M) =O[L] fun a => (y a)⁻¹ ^ p := by
    refine IsBigO.fun_sum fun M hM => ?_
    simpa using ((tendsto_ev (f M) hx hy).isBigO_one ℂ).mul (hI M hM)
  have h4 : (fun a => (ev (x a) (y a) q)⁻¹) =O[L] fun a => (y a ^ r)⁻¹ :=
    h1.inv_rev (hy0.mono fun a h6 h7 => absurd h7 (pow_ne_zero r h6))
  have h5 := h4.mul ((isBigO_refl (fun a => y a ^ E) L).mul h3)
  have h6 : (fun a => (y a ^ r)⁻¹ * (y a ^ E * (y a)⁻¹ ^ p)) =ᶠ[L]
      fun a => y a ^ (E - r - p - 1) * y a := by
    filter_upwards [hy0] with a h8
    have e : E = E - r - p - 1 + 1 + r + p := by omega
    conv_lhs => rw [e]
    rw [pow_add, pow_add, inv_pow]
    field_simp
    ring
  have h7 : (fun a => y a ^ (E - r - p - 1) * y a) =O[L] y := by
    simpa using ((hy.isBigO_one ℂ).pow (E - r - p - 1)).mul (isBigO_refl y L)
  refine IsBigO.trans_tendsto (((h5.trans h6.isBigO).trans h7).congr' ?_ .rfl) hy
  filter_upwards [h, h2] with a h9 h10
  rw [← h9]
  field_simp

/-! ### The common denominator -/

/-- The number `g` stands for a polynomial without the powers `y^j` for `j < r`. -/
def Box.low (P : Box) (r g : ℕ) : Bool :=
  (List.range r).all fun j => (List.range P.D).all fun i => decide (P.digit g i j = 0)

theorem Box.low_sound {P : Box} {r g : ℕ} (h : P.low r g = true) :
    ∀ j < r, (P.pol g).coeff j = 0 :=
  fun j hj => Polynomial.ext fun i => by
    have h1 := P.co_pol g i j
    rw [co] at h1
    rw [h1, coeff_zero]
    simp only [Box.low, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    split_ifs with h2
    · exact h j hj i h2.1
    · rfl

/-- The coefficient of `y^r` at a point `x`. -/
theorem Box.eval_coeff {P : Box} {r : ℕ} (hr : r < P.E) (g : ℕ) (x : ℂ) :
    ((P.pol g).coeff r).eval₂ (Int.castRingHom ℂ) x =
      ∑ i ∈ Finset.range P.D, (P.digit g i r : ℂ) * x ^ i := by
  have e : (P.pol g).coeff r = ∑ i ∈ Finset.range P.D, monomial i (P.digit g i r) := by
    refine Polynomial.ext fun i => ?_
    have h1 := P.co_pol g i r
    rw [co] at h1
    rw [h1, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range P.D) i]
    simp [hr]
  rw [e, eval₂_finsetSum]
  simp [eval₂_monomial]

/-! ### Target and master integrals -/

/-- The blocks of a piece: the part `u` of the target with the common denominator `g`, and pairs of
a number and the label of a master integral, with the polynomial `-1`. -/
def blocks (g : ℕ) (u : Side) (ms : List (ℕ × ℕ)) : List (ℕ × Side) :=
  (g, u) :: ms.map fun b => (b.1, [(b.2, [(0, 0, -1)])])

/-- The value of a part of the target. -/
noncomputable def sideVal (I : ℕ → ℂ) (x y : ℂ) (u : Side) : ℂ :=
  (u.map fun v => Poly.eval x y v.2 * I v.1).sum

/-- The value of the combination of master integrals. -/
noncomputable def mastersVal (P : Box) (I : ℕ → ℂ) (x y : ℂ) (ms : List (ℕ × ℕ)) : ℂ :=
  (ms.map fun b => ev x y (P.pol b.1) * I b.2).sum

theorem sidesVal_blocks (P : Box) (I : ℕ → ℂ) (x y : ℂ) (g : ℕ) (u : Side) (ms : List (ℕ × ℕ)) :
    sidesVal P I x y (blocks g u ms) =
      ev x y (P.pol g) * sideVal I x y u - mastersVal P I x y ms := by
  have h : sidesVal P I x y (ms.map fun b => (b.1, [(b.2, [(0, 0, -1)])])) =
      -mastersVal P I x y ms := by
    induction ms with
    | nil => simp [sidesVal, mastersVal]
    | cons b ms ih =>
      simp only [sidesVal, mastersVal, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [Poly.eval]
      ring
  rw [sub_eq_add_neg, ← h]
  simp [blocks, sidesVal, sideVal]

end QED.Algebra.RowCert
