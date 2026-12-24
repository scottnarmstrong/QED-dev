/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRRed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One term in the coordinates of a cone

`Data.rtm` is the term with the parameters `α i ^ nu i`, written in the coordinates `z` of a cone,
without the factor `∏ z j ^ (-κ j (d - 4) / 2)`. It is bounded, decays on the flat faces faster than
every power, and is differentiable in every variable that is not flat.
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

variable {ι : Type*} [Fintype ι]

/-- The reduced form of the polynomial `k`. -/
@[expose] noncomputable def Data.rP (S : Data) (R : ι → Ray) (k : ℕ) (z : ι → ℂ) : ℂ :=
  red (fun j => (R j).v) (fun j => (R j).oP.getD k 0) (S.p k) z

/-- The reduced form of the numerator of the atom `a`. -/
@[expose] noncomputable def Data.rN (S : Data) (R : ι → Ray) (a : ℕ) (z : ι → ℂ) : ℂ :=
  red (fun j => (R j).v) (fun j => (R j).oN.getD a 0) (S.at a).1 z

/-- A monomial of the numerator, with all powers of the coordinates, raised by `σ`. -/
@[expose] noncomputable def Data.rmon (S : Data) (R : ι → Ray) (σ : ι → ℕ) (X : Term)
    (m : List (ℕ × ℕ)) (z : ι → ℂ) : ℂ :=
  (∏ j, z j ^ (S.oM (R j) X m + σ j)) *
    (m.map fun p => (S.rN R p.1 z / S.rP R (S.at p.1).2 z) ^ p.2).prod

/-- A piece of the exponent. -/
@[expose] noncomputable def Data.rex (S : Data) (R : ι → Ray) (e : ℕ × ℕ) (z : ι → ℂ) : ℂ :=
  (∏ j, z j ^ (R j).pc e) * (S.rP R e.1 z / S.rP R e.2 z)

/-- The term in the coordinates of the cone, times `∏ z j ^ σ j`. -/
@[expose] noncomputable def Data.rtm (S : Data) (R : ι → Ray) (σ : ι → ℕ) (X : Term) (d : ℂ)
    (z : ι → ℂ) : ℂ :=
  (X.num.map fun m => evC m.1 d * S.rmon R σ X m.2 z).sum * S.rP R X.u z ^ (-d / 2) *
    Complex.exp (-(X.ex.map fun e => S.rex R e z).sum)

/-- Property (F) for the rays `R`, with a radius `ρ` for the discs. -/
structure Geo (S : Data) (R : ι → Ray) (ρ : ℝ) : Prop where
  h0 : 0 < ρ
  h1 : ρ ≤ 1
  hρ : ∀ k, ρ * cs (S.p k) ≤ 1 / 4
  lo : ∀ k, ∀ m ∈ S.p k, ∀ j, (R j).oP.getD k 0 ≤ idot m.1 (R j).v
  pos : ∀ k, ∀ m ∈ S.p k, 0 < m.2
  mn : ∀ k < S.P.length, ∃ m ∈ S.p k, ∀ j, idot m.1 (R j).v = (R j).oP.getD k 0
  loN : ∀ a, ∀ m ∈ (S.at a).1, ∀ j, (R j).oN.getD a 0 ≤ idot m.1 (R j).v

/-- All polynomials used by the term exist. -/
@[expose] def Data.Wf (S : Data) (X : Term) : Prop :=
  X.u < S.P.length ∧ (∀ e ∈ X.ex, e.1 < S.P.length ∧ e.2 < S.P.length) ∧
    ∀ m ∈ X.num, ∀ p ∈ m.2, (S.at p.1).2 < S.P.length

/-- The term has orders at least `-σ` where it is not flat, and pieces with one sign. -/
structure Good (S : Data) (R : ι → Ray) (σ : ι → ℕ) (X : Term) : Prop where
  wf : S.Wf X
  sgn : ∀ e ∈ X.ex, (∀ j, 0 ≤ (R j).pc e) ∨ ∀ j, (R j).pc e ≤ 0
  ord : ∀ j, (R j).flat X = false → ∀ m ∈ X.num, 0 ≤ S.oM (R j) X m.2 + σ j

/-- The points for one term or a group of terms with flat faces `J`. -/
@[expose] def Reg (J : ι → Bool) (ρ : ℝ) (h : ρ ≤ 1) (z : ι → ℂ) : Prop :=
  (∀ j, z j ∈ near ρ h) ∧ ∀ j, J j = true → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z j = t

theorem pc_nonneg {r : Ray} {X : Term} (h : r.flat X = false) {e : ℕ × ℕ} (he : e ∈ X.ex) :
    0 ≤ r.pc e := by
  simp only [Ray.flat, List.any_eq_false, decide_eq_true_eq, not_lt] at h
  exact h e he

variable {S : Data} {R : ι → Ray} {σ : ι → ℕ} {ρ : ℝ} {X : Term} {z : ι → ℂ}

theorem Geo.unit (g : Geo S R ρ) {k : ℕ} (hk : k < S.P.length) (hz : ∀ j, z j ∈ near ρ g.h1) :
    3 / 4 ≤ (S.rP R k z).re ∧ |(S.rP R k z).im| ≤ 1 / 4 :=
  red_unit g.h0.le hz (g.lo k) (g.pos k) (g.mn k hk) (g.hρ k)

theorem Geo.norm_ge (g : Geo S R ρ) {k : ℕ} (hk : k < S.P.length)
    (hz : ∀ j, z j ∈ near ρ g.h1) : 3 / 4 ≤ ‖S.rP R k z‖ :=
  (g.unit hk hz).1.trans (Complex.re_le_norm _)

theorem Geo.ne (g : Geo S R ρ) {k : ℕ} (hk : k < S.P.length) (hz : ∀ j, z j ∈ near ρ g.h1) :
    S.rP R k z ≠ 0 := norm_pos_iff.1 (by linarith [g.norm_ge hk hz])

theorem Geo.norm_le (g : Geo S R ρ) (k : ℕ) (hz : ∀ j, z j ∈ near ρ g.h1) :
    ‖S.rP R k z‖ ≤ cs (S.p k) := norm_red_le hz (g.lo k)

/-! ### The exponent -/

theorem re_div {a b : ℂ} {B : ℝ} (hB : ‖b‖ ≤ B) (ha : 3 / 4 ≤ a.re ∧ |a.im| ≤ 1 / 4)
    (hb : 3 / 4 ≤ b.re ∧ |b.im| ≤ 1 / 4) : 1 / (2 * B ^ 2) ≤ (a / b).re := by
  have h1 := abs_le.1 ha.2
  have h2 := abs_le.1 hb.2
  have h3 : 3 / 4 ≤ ‖b‖ := hb.1.trans (Complex.re_le_norm _)
  have h4 : Complex.normSq b = ‖b‖ ^ 2 := Complex.normSq_eq_norm_sq b
  rw [Complex.div_re, ← add_div, h4, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have h5 : 1 / 2 ≤ a.re * b.re + a.im * b.im := by nlinarith
  have h6 : ‖b‖ ^ 2 ≤ B ^ 2 := by gcongr
  nlinarith [sq_nonneg B]

theorem Geo.quot (g : Geo S R ρ) {k l : ℕ} (hk : k < S.P.length) (hl : l < S.P.length)
    (hz : ∀ j, z j ∈ near ρ g.h1) :
    ‖S.rP R k z / S.rP R l z‖ ≤ 2 * cs (S.p k) ∧
      1 / (2 * cs (S.p l) ^ 2) ≤ (S.rP R k z / S.rP R l z).re := by
  refine ⟨?_, re_div (g.norm_le l hz) (g.unit hk hz) (g.unit hl hz)⟩
  have h1 := g.norm_ge hl hz
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [g.norm_le k hz, cs_nonneg (S.p k)]

/-- A flat piece: the power in front is real, and large on each of its flat faces. -/
theorem flat_pow {J : ι → Bool} {h : ρ ≤ 1} (hz : Reg J ρ h z) {e : ι → ℤ} (he : ∀ j, e j ≤ 0)
    (hJ : ∀ j, J j = false → e j = 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∏ j, z j ^ e j = T ∧ ∀ j, e j < 0 → ‖z j‖⁻¹ ≤ T := by
  have key : ∀ j, ∃ T : ℝ, 1 ≤ T ∧ z j ^ e j = T ∧ (e j < 0 → ‖z j‖⁻¹ ≤ T) := by
    intro j
    cases hj : J j with
    | false => exact ⟨1, le_rfl, by simp [hJ j hj], fun h => absurd (hJ j hj) h.ne⟩
    | true =>
      obtain ⟨t, h0, h1, e1⟩ := hz.2 j hj
      refine ⟨t ^ e j, one_le_zpow_of_nonpos₀ h0 h1 (he j), by rw [e1]; push_cast; rfl, ?_⟩
      intro h2
      rw [e1, Complex.norm_real, Real.norm_of_nonneg h0.le, ← zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ h0 h1 (by lia)
  choose T h1 h2 h3 using key
  refine ⟨∏ j, T j, one_le_prod₀ fun j _ => h1 j, ?_, fun j hj => (h3 j hj).trans ?_⟩
  · push_cast; exact prod_congr rfl fun j _ => h2 j
  · classical
    rw [← mul_prod_erase univ _ (mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (h1 j)) (one_le_prod₀ fun i _ => h1 i)

theorem Good.rex_re (h : Good S R σ X) (g : Geo S R ρ) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ z, Reg (fun j => (R j).flat X) ρ g.h1 z → ∀ e ∈ X.ex,
      -B ≤ (S.rex R e z).re ∧ ∀ j, (R j).pc e < 0 → c * ‖z j‖⁻¹ ≤ (S.rex R e z).re := by
  set A : ℝ := 1 + ∑ k ∈ range S.P.length, cs (S.p k)
  have hA : ∀ k < S.P.length, cs (S.p k) ≤ A := fun k hk => by
    have := single_le_sum (f := fun k => cs (S.p k)) (fun k _ => cs_nonneg _) (mem_range.2 hk)
    simp only [A]; linarith
  have hA1 : 1 ≤ A := by
    simp only [A]; linarith [sum_nonneg fun k (_ : k ∈ range S.P.length) => cs_nonneg (S.p k)]
  refine ⟨2 * A, 1 / (2 * A ^ 2), by linarith, by positivity, fun z hz e he => ?_⟩
  obtain ⟨h1, h2⟩ := h.wf.2.1 e he
  obtain ⟨q1, q2⟩ := g.quot h1 h2 hz.1
  have hcs : 0 < cs (S.p e.2) := by linarith [g.norm_ge h2 hz.1, g.norm_le e.2 hz.1]
  have q3 : 1 / (2 * A ^ 2) ≤ (S.rP R e.1 z / S.rP R e.2 z).re := by
    refine le_trans ?_ q2
    have := hA _ h2
    gcongr
  have q0 : 0 < 1 / (2 * A ^ 2) := by positivity
  rcases h.sgn e he with s | s
  · have n1 := norm_le_of_near (mon_near hz.1 s)
    have n2 : ‖S.rex R e z‖ ≤ 2 * A := by
      rw [Data.rex, norm_mul]
      nlinarith [hA _ h1, norm_nonneg (S.rP R e.1 z / S.rP R e.2 z)]
    exact ⟨by linarith [(abs_le.1 (Complex.abs_re_le_norm (S.rex R e z))).1],
      fun j hj => absurd (s j) hj.not_ge⟩
  · obtain ⟨T, T1, e1, T2⟩ := flat_pow hz s fun j hj => le_antisymm (s j) (pc_nonneg hj he)
    have e2 : (S.rex R e z).re = T * (S.rP R e.1 z / S.rP R e.2 z).re := by
      rw [Data.rex, e1, Complex.re_ofReal_mul]
    rw [e2]
    refine ⟨by nlinarith, fun j hj => ?_⟩
    rw [mul_comm]
    exact mul_le_mul (T2 j hj) q3 q0.le (by linarith)

/-- **Decay on the flat faces.** -/
theorem Good.exp_le (h : Good S R σ X) (g : Geo S R ρ) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ z, Reg (fun j => (R j).flat X) ρ g.h1 z →
      ‖Complex.exp (-(X.ex.map fun e => S.rex R e z).sum)‖ ≤
        B * ∏ j with (R j).flat X = true, Real.exp (-(c * ‖z j‖⁻¹)) := by
  obtain ⟨B, c, hB, hc, H⟩ := h.rex_re g
  set m : ℝ := Fintype.card ι + 1
  have hm : 0 < m := by positivity
  refine ⟨Real.exp (X.ex.length * B), c / m, by positivity, by positivity, fun z hz => ?_⟩
  have H := H z hz
  set F := (X.ex.map fun e => S.rex R e z).sum
  have e1 : F.re + X.ex.length * B = (X.ex.map fun e => (S.rex R e z).re + B).sum := by
    simp only [F, List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul]
    congr 1
    exact (map_list_sum Complex.reAddGroupHom _).trans (by rw [List.map_map]; rfl)
  have nn : ∀ x ∈ X.ex.map fun e => (S.rex R e z).re + B, 0 ≤ x := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; linarith [(H e he).1]
  have h0 : 0 ≤ F.re + X.ex.length * B := e1 ▸ List.sum_nonneg nn
  have h1 : ∀ j, (R j).flat X = true → c * ‖z j‖⁻¹ ≤ F.re + X.ex.length * B := by
    intro j hj
    obtain ⟨e, he, h2⟩ := List.any_eq_true.1 hj
    have h3 := List.single_le_sum nn _ (List.mem_map_of_mem he)
    rw [e1]; linarith [(H e he).2 j (by simpa using h2)]
  have h2 : ∑ j with (R j).flat X = true, c * ‖z j‖⁻¹ ≤ m * (F.re + X.ex.length * B) := by
    refine (sum_le_card_nsmul _ _ _ fun j hj => h1 j (mem_filter.1 hj).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have : (#{j | (R j).flat X = true} : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
    linarith
  rw [Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Complex.neg_re,
    sum_neg_distrib]
  have h3 : ∑ j with (R j).flat X = true, c / m * ‖z j‖⁻¹ ≤ F.re + X.ex.length * B := by
    rw [← div_le_iff₀' hm, sum_div] at h2
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h2
    ring
  linarith

theorem pow_exp_le {c : ℝ} (hc : 0 < c) (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → (t ^ K)⁻¹ * Real.exp (-(c * t⁻¹)) ≤ C * t ^ N := by
  refine ⟨(K + N).factorial / c ^ (K + N), by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * t⁻¹) (by positivity) (K + N)
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  have e : (c * t⁻¹) ^ (K + N) = c ^ (K + N) / (t ^ K * t ^ N) := by
    rw [mul_pow, inv_pow, pow_add t]; rfl
  rw [e, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### The bound of a term -/

theorem norm_evC_le (c : List ℤ) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ‖evC c d‖ ≤ C := by
  induction c with
  | nil => exact ⟨0, le_rfl, by simp [evC]⟩
  | cons a c ih =>
    obtain ⟨C, h0, h⟩ := ih
    refine ⟨|(a : ℝ)| + |A| * C, by positivity, fun d hd => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_intCast]) ?_)
    rw [norm_mul]
    exact mul_le_mul (hd.trans (le_abs_self A)) (h d hd) (norm_nonneg _) (abs_nonneg _)

/-- The product of the atoms in a monomial is bounded. -/
theorem Geo.atoms_le (g : Geo S R ρ) (m : List (ℕ × ℕ))
    (hm : ∀ p ∈ m, (S.at p.1).2 < S.P.length) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, (∀ j, z j ∈ near ρ g.h1) →
      ‖(m.map fun p => (S.rN R p.1 z / S.rP R (S.at p.1).2 z) ^ p.2).prod‖ ≤ C := by
  induction m with
  | nil => exact ⟨1, zero_le_one, by simp⟩
  | cons p m ih =>
    obtain ⟨C, h0, h⟩ := ih fun q hq => hm q (by simp [hq])
    refine ⟨(2 * cs (S.at p.1).1) ^ p.2 * C, by have := cs_nonneg (S.at p.1).1; positivity,
      fun z hz => ?_⟩
    rw [List.map_cons, List.prod_cons, norm_mul, norm_pow, norm_div]
    have h1 := g.norm_ge (hm p (by simp)) hz
    have h2 : ‖S.rN R p.1 z‖ ≤ cs (S.at p.1).1 := norm_red_le hz (g.loN p.1)
    have h3 : ‖S.rN R p.1 z‖ / ‖S.rP R (S.at p.1).2 z‖ ≤ 2 * cs (S.at p.1).1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [cs_nonneg (S.at p.1).1]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h3 _) (h z hz) (norm_nonneg _)
      (by have := cs_nonneg (S.at p.1).1; positivity)

/-- Powers of the coordinates, with possibly negative exponents on the flat faces. -/
theorem mon_le {J : ι → Bool} {h : ρ ≤ 1} {e : ι → ℤ} {K : ℕ}
    (h1 : ∀ j, J j = false → 0 ≤ e j) (h2 : ∀ j, -(K : ℤ) ≤ e j) (hz : Reg J ρ h z) :
    ‖∏ j, z j ^ e j‖ ≤ ∏ j with J j = true, (‖z j‖ ^ K)⁻¹ := by
  rw [norm_prod, prod_filter]
  refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  cases hj : J j with
  | false => simpa using norm_le_of_near (near_zpow (hz.1 j) (h1 j hj))
  | true =>
    obtain ⟨t, h3, h4, h5⟩ := hz.2 j hj
    simp only [ite_true]
    rw [norm_zpow, h5, Complex.norm_real, Real.norm_of_nonneg h3.le, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right_of_le_one₀ h3 h4 (h2 j)

theorem Good.num_le (h : Good S R σ X) (g : Geo S R ρ) (A : ℝ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ∀ z, Reg (fun j => (R j).flat X) ρ g.h1 z →
      ‖(X.num.map fun m => evC m.1 d * S.rmon R σ X m.2 z).sum‖ ≤
        C * ∏ j with (R j).flat X = true, (‖z j‖ ^ K)⁻¹ := by
  have ho := h.ord
  have hw := h.wf.2.2
  generalize X.num = l at ho hw
  induction l with
  | nil => exact ⟨0, 0, le_rfl, by simp⟩
  | cons m l ih =>
    obtain ⟨C, K, h0, H⟩ := ih (fun j hj q hq => ho j hj q (by simp [hq]))
      fun q hq => hw q (by simp [hq])
    obtain ⟨D, hD, HD⟩ := norm_evC_le m.1 A
    obtain ⟨E, hE, HE⟩ := g.atoms_le m.2 (hw m (by simp))
    set L : ℕ := K + ∑ j, (S.oM (R j) X m.2 + σ j).natAbs
    refine ⟨D * E + C, L, by positivity, fun d hd z hz => ?_⟩
    have hL : ∀ j, -(L : ℤ) ≤ S.oM (R j) X m.2 + σ j := fun j => by
      have := single_le_sum (f := fun j => (S.oM (R j) X m.2 + σ j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      simp only [L] at this ⊢; lia
    have hP : ∏ j with (R j).flat X = true, (‖z j‖ ^ K)⁻¹ ≤
        ∏ j with (R j).flat X = true, (‖z j‖ ^ L)⁻¹ := by
      refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
      obtain ⟨t, h3, h4, h5⟩ := hz.2 j (mem_filter.1 hj).2
      rw [h5, Complex.norm_real, Real.norm_of_nonneg h3.le]
      exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one h3.le h4 (Nat.le_add_right _ _))
    have hQ : 0 ≤ ∏ j with (R j).flat X = true, (‖z j‖ ^ L)⁻¹ :=
      prod_nonneg fun j _ => by positivity
    rw [List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((H d hd z hz).trans (by gcongr)))
    rw [norm_mul, mul_assoc, Data.rmon, norm_mul, mul_comm E]
    exact mul_le_mul (HD d hd) (mul_le_mul (mon_le (fun j hj => ho j hj m (by simp)) hL hz)
      (HE z hz.1) (norm_nonneg _) hQ) (by positivity) hD

theorem Geo.cpow_le (g : Geo S R ρ) {k : ℕ} (hk : k < S.P.length) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ∀ z, (∀ j, z j ∈ near ρ g.h1) →
      ‖S.rP R k z ^ (-d / 2)‖ ≤ C := by
  set B : ℝ := 2 + cs (S.p k)
  have hB : 1 ≤ B := by have := cs_nonneg (S.p k); simp only [B]; linarith
  refine ⟨B ^ A * Real.exp (Real.pi * A), by positivity, fun d hd z hz => ?_⟩
  have h1 := g.norm_ge hk hz
  have h2 := g.norm_le k hz
  have hA : 0 ≤ A := (norm_nonneg d).trans hd
  have e1 : (-d / 2).re = -d.re / 2 := by simp
  have e2 : (-d / 2).im = -d.im / 2 := by simp
  have r1 := abs_le.1 ((Complex.abs_re_le_norm d).trans hd)
  have r2 := (Complex.abs_im_le_norm d).trans hd
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, e1, e2]
  have h3 : ‖S.rP R k z‖ ^ (-d.re / 2) ≤ B ^ A := by
    rcases le_total 1 ‖S.rP R k z‖ with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : -d.re / 2 ≤ A)).trans
        (Real.rpow_le_rpow (by linarith) (by simp only [B]; linarith) hA)
    · refine (Real.rpow_le_rpow_of_exponent_ge (by linarith) h
        (by linarith : -A ≤ -d.re / 2)).trans ?_
      rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
      refine Real.rpow_le_rpow (by positivity) ?_ hA
      rw [inv_le_comm₀ (by linarith) (by linarith)]
      refine le_trans ?_ h1
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      have := cs_nonneg (S.p k); simp only [B]; norm_num; linarith
  have h4 : -(Complex.arg (S.rP R k z) * (-d.im / 2)) ≤ Real.pi * A := by
    refine (le_abs_self _).trans ?_
    rw [abs_neg, abs_mul, abs_div, abs_neg, abs_two]
    exact mul_le_mul (Complex.abs_arg_le_pi _) (by linarith [abs_nonneg d.im]) (by positivity)
      Real.pi_pos.le
  gcongr

/-- **Bound of one term**, with any power on the flat faces. -/
theorem Good.bound (h : Good S R σ X) (g : Geo S R ρ) (A : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ∀ z, Reg (fun j => (R j).flat X) ρ g.h1 z →
      ‖S.rtm R σ X d z‖ ≤ C * ∏ j with (R j).flat X = true, ‖z j‖ ^ N := by
  obtain ⟨C, K, hC, H1⟩ := h.num_le g A
  obtain ⟨D, hD, H2⟩ := g.cpow_le h.wf.1 A
  obtain ⟨B, c, hB, hc, H3⟩ := h.exp_le g
  obtain ⟨E, hE, H4⟩ := pow_exp_le hc K N
  refine ⟨C * D * B * E ^ #{j | (R j).flat X = true}, by positivity, fun d hd z hz => ?_⟩
  set s : Finset ι := {j | (R j).flat X = true}
  have hP : 0 ≤ ∏ j ∈ s, (‖z j‖ ^ K)⁻¹ := prod_nonneg fun j _ => by positivity
  have key : (∏ j ∈ s, (‖z j‖ ^ K)⁻¹) * ∏ j ∈ s, Real.exp (-(c * ‖z j‖⁻¹)) ≤
      E ^ #s * ∏ j ∈ s, ‖z j‖ ^ N := by
    rw [← prod_mul_distrib, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => H4 _ ?_
    obtain ⟨t, h3, -, h5⟩ := hz.2 j (mem_filter.1 hj).2
    rw [h5, Complex.norm_real, Real.norm_of_nonneg h3.le]; exact h3
  rw [Data.rtm, norm_mul, norm_mul]
  calc _ ≤ (C * ∏ j ∈ s, (‖z j‖ ^ K)⁻¹) * D * (B * ∏ j ∈ s, Real.exp (-(c * ‖z j‖⁻¹))) := by
        have := H1 d hd z hz
        have := H2 d hd z hz.1
        have := H3 z hz
        gcongr
    _ = C * D * B * ((∏ j ∈ s, (‖z j‖ ^ K)⁻¹) * ∏ j ∈ s, Real.exp (-(c * ‖z j‖⁻¹))) := by ring
    _ ≤ C * D * B * (E ^ #s * ∏ j ∈ s, ‖z j‖ ^ N) := by gcongr
    _ = _ := by ring

/-! ### Differentiability -/

variable [DecidableEq ι]

omit [Fintype ι] in
theorem near_update {h : ρ ≤ 1} (hz : ∀ j, z j ∈ near ρ h) {i : ι} {w : ℂ} (hw : ‖w‖ < ρ) (j : ι) :
    Function.update z i w j ∈ near ρ h := by
  rcases eq_or_ne j i with rfl | e
  · simpa using near_small hw.le
  · simpa [Function.update_of_ne e] using hz j

theorem Good.diff (h : Good S R σ X) (g : Geo S R ρ) (hz : ∀ j, z j ∈ near ρ g.h1) {i : ι}
    (hi : (R i).flat X = false) (d : ℂ) :
    DifferentiableOn ℂ (fun w => S.rtm R σ X d (Function.update z i w)) (Metric.ball 0 ρ) := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hw := near_update hz (i := i) (mem_ball_zero_iff.1 hw)
  have dP : ∀ k, DifferentiableAt ℂ (fun w => S.rP R k (Function.update z i w)) w := fun k =>
    diff_red (v := fun j => (R j).v) (fun m hm => g.lo k m hm i) w
  have dQ : ∀ {k l}, l < S.P.length → DifferentiableAt ℂ (fun w =>
      S.rP R k (Function.update z i w) / S.rP R l (Function.update z i w)) w := fun hl =>
    (dP _).div (dP _) (g.ne hl hw)
  have dsum : ∀ {β : Type} (l : List β) (f : β → ℂ → ℂ), (∀ b ∈ l, DifferentiableAt ℂ (f b) w) →
      DifferentiableAt ℂ (fun w => (l.map fun b => f b w).sum) w := by
    intro β l f hf
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf b (by simp)).add (ih fun c hc => hf c (by simp [hc]))
  refine ((dsum _ _ fun m hm => ?_).mul ?_).mul (dsum _ _ fun e he => ?_).neg.cexp
  · refine DifferentiableAt.const_mul ((diff_mon (e := fun j => S.oM (R j) X m.2 + σ j)
      (h.ord i hi m hm) w).mul ?_) _
    have hq := h.wf.2.2 m hm
    generalize m.2 = l at hq
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (((diff_red (v := fun j => (R j).v) (fun m hm => g.loN p.1 m hm i) w).div (dP _)
        (g.ne (hq p (by simp)) hw)).pow _).mul (ih fun q hq' => hq q (by simp [hq']))
  · refine (dP _).cpow_const (Or.inl ?_)
    linarith [(g.unit h.wf.1 hw).1]
  · exact (diff_mon (e := fun j => (R j).pc e) (pc_nonneg hi he) w).mul (dQ (h.wf.2.1 e he).2)

end QED.ThreeLoopE.ThmR
