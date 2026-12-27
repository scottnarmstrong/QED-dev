/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.TableLimit
public import QED.FourLoop.SetOneD.ElectronCheckSets
import QED.ThreeLoopE.SetEThmRSound
import QED.FourLoop.SetOneD.ElectronFanBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One term of a table below four dimensions

The terms of a table cancel each other on some rays, so that one term alone need not be integrable
at `d = 4`. For `d < 4` no cancellation is needed: on a ray where a monomial of the numerator has
order `0`, the polynomial `U` has positive order, and the power `U ^ (-d / 2)` gives the missing
part of the exponent.

`Alone S R`: this condition on the rays. `alone_bound`: with the conditions `Fan.SetsOK` it bounds
the density of every term, at fixed `d` between `4 - 1 / 6` and `4`, by a multiple of the integrable
function `pMaj δ`, where the factor and `δ > 0` depend on `d`. `alone_integrable`: so the piece of
the term is integrable.
-/

@[expose] public section

open Finset QED.ThreeLoopE QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

variable {ι : Type*} [Fintype ι] {S : Data} {R : ι → Ray} {ρ : ℝ} {X : Term}

/-! ### One term on a cone -/

/-- The exponent on the face `j`: any large power on a flat face, `ω j` on the others. -/
def facePow (R : ι → Ray) (X : Term) (ω : ι → ℕ) (N : ℕ) (j : ι) : ℕ :=
  if (R j).flat X = true then N else ω j

/-- The numerator of the term, at real coordinates. -/
theorem num_le_order (h : Good S R 0 X) (g : Geo S R ρ) {ω : ι → ℕ}
    (hω : ∀ j, (R j).flat X = false → ∀ m ∈ X.num, (ω j : ℤ) ≤ S.oM (R j) X m.2) (d : ℂ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖(X.num.map fun m => evC m.1 d * S.rmon R 0 X m.2 fun j => t j).sum‖ ≤
        C * ∏ j, if (R j).flat X = true then (t j ^ K)⁻¹ else t j ^ ω j := by
  have hw := h.wf.2.2
  generalize X.num = l at hω hw
  induction l with
  | nil =>
    refine ⟨0, 0, le_rfl, by simp⟩
  | cons m l ih =>
    obtain ⟨C, K, h0, H⟩ := ih (fun j hj q hq => hω j hj q (by simp [hq]))
      fun q hq => hw q (by simp [hq])
    obtain ⟨E, hE, HE⟩ := g.atoms_le m.2 (hw m (by simp))
    set L : ℕ := K + ∑ j, (S.oM (R j) X m.2).natAbs
    refine ⟨‖evC m.1 d‖ * E + C, L, by positivity, fun t ht => ?_⟩
    have hL : ∀ j, -(L : ℤ) ≤ S.oM (R j) X m.2 := fun j => by
      have := single_le_sum (f := fun j => (S.oM (R j) X m.2).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      simp only [L] at this ⊢; lia
    have hz : ∀ j, (t j : ℂ) ∈ near ρ g.h1 := fun j => near_ofReal (ht j).1.le (ht j).2
    set Q : ℕ → ℝ := fun K => ∏ j, if (R j).flat X = true then (t j ^ K)⁻¹ else t j ^ ω j
    have hQ : ∀ K, 0 ≤ Q K := fun K => prod_nonneg fun j _ => by
      have := (ht j).1; split_ifs <;> positivity
    have hP : Q K ≤ Q L := by
      refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
      · have := (ht j).1; split_ifs <;> positivity
      · have := (ht j).1
        split_ifs
        · exact inv_anti₀ (by positivity)
            (pow_le_pow_of_le_one this.le (ht j).2 (Nat.le_add_right _ _))
        · exact le_rfl
    have hM : ‖∏ j, (t j : ℂ) ^ (S.oM (R j) X m.2 + ((0 : ι → ℕ) j : ℕ))‖ ≤ Q L := by
      rw [norm_prod]
      refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
      have h1 := (ht j).1
      rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg h1.le, Pi.zero_apply, Nat.cast_zero,
        add_zero]
      cases hj : (R j).flat X with
      | true =>
        rw [ite_eq_left rfl, ← zpow_natCast, ← zpow_neg]
        exact zpow_le_zpow_right_of_le_one₀ h1 (ht j).2 (hL j)
      | false =>
        rw [ite_eq_right (by simp), ← zpow_natCast]
        exact zpow_le_zpow_right_of_le_one₀ h1 (ht j).2 (hω j hj m (by simp))
    rw [List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((H t ht).trans
      (mul_le_mul_of_nonneg_left hP h0)))
    rw [norm_mul, mul_assoc, Data.rmon, norm_mul, mul_comm E]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hM (HE _ hz) (norm_nonneg _) (hQ L))
      (norm_nonneg _)

/-- **The term on a cone at real coordinates**: it has the orders `ω j` on the faces that are not
flat, and is smaller than any power on the flat faces. -/
theorem rtm_le_order (h : Good S R 0 X) (g : Geo S R ρ) {ω : ι → ℕ}
    (hω : ∀ j, (R j).flat X = false → ∀ m ∈ X.num, (ω j : ℤ) ≤ S.oM (R j) X m.2) (d : ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖S.rtm R 0 X d fun j => t j‖ ≤ C * ∏ j, t j ^ facePow R X ω N j := by
  obtain ⟨C, K, hC, H1⟩ := num_le_order h g hω d
  obtain ⟨D, hD, H2⟩ := g.cpow_le h.wf.1 ‖d‖
  obtain ⟨B, c, hB, hc, H3⟩ := h.exp_le g
  obtain ⟨E, hE, H4⟩ := pow_exp_le hc K N
  refine ⟨C * D * B * ∏ j, (if (R j).flat X = true then E else 1), ?_, fun t ht => ?_⟩
  · have : 0 ≤ ∏ j, (if (R j).flat X = true then E else 1) :=
      prod_nonneg fun j _ => by split_ifs <;> positivity
    positivity
  have hz : Reg (fun j => (R j).flat X) ρ g.h1 fun j => (t j : ℂ) :=
    ⟨fun j => near_ofReal (ht j).1.le (ht j).2, fun j _ => ⟨t j, (ht j).1, (ht j).2, rfl⟩⟩
  have hP : 0 ≤ ∏ j, (if (R j).flat X = true then (t j ^ K)⁻¹ else t j ^ ω j) :=
    prod_nonneg fun j _ => by have := (ht j).1; split_ifs <;> positivity
  have h3 := H3 _ hz
  rw [prod_filter] at h3
  have hF : 0 ≤ ∏ j, (if (R j).flat X = true then Real.exp (-(c * ‖(t j : ℂ)‖⁻¹)) else 1) :=
    prod_nonneg fun j _ => by split_ifs <;> positivity
  have key : (∏ j, if (R j).flat X = true then (t j ^ K)⁻¹ else t j ^ ω j) *
      (∏ j, if (R j).flat X = true then Real.exp (-(c * ‖(t j : ℂ)‖⁻¹)) else 1) ≤
      (∏ j, if (R j).flat X = true then E else 1) * ∏ j, t j ^ facePow R X ω N j := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · have := (ht j).1; split_ifs <;> positivity
    · have h1 := (ht j).1
      rw [facePow, Complex.norm_real, Real.norm_of_nonneg h1.le]
      split_ifs
      · exact H4 _ h1
      · simp
  rw [Data.rtm, norm_mul, norm_mul]
  calc _ ≤ _ * D * _ := by
        refine mul_le_mul (mul_le_mul (H1 t ht) (H2 d le_rfl _ hz.1) (norm_nonneg _)
          (by positivity)) h3 (norm_nonneg _) (by positivity)
    _ = C * D * B * ((∏ j, if (R j).flat X = true then (t j ^ K)⁻¹ else t j ^ ω j) *
      (∏ j, if (R j).flat X = true then Real.exp (-(c * ‖(t j : ℂ)‖⁻¹)) else 1)) := by ring
    _ ≤ C * D * B * _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **One term on a cone, at fixed `d ≤ 4`.** `V j` bounds the length of the ray `j`. The exponent
that remains on a face that is not flat is `ω j + κ j (4 - d) / 2`, with the order `κ j` of `U`. -/
theorem term_cone {n : ℕ} (h : Good S R 0 X) (g : Geo S R ρ) {ω : ι → ℕ} {V : ι → ℝ} {δ d : ℝ}
    (hω : ∀ j, (R j).flat X = false → ∀ m ∈ X.num, (ω j : ℤ) ≤ S.oM (R j) X m.2)
    (hδ : 0 ≤ δ) (hn : S.nu.length = n) (hnu : ∀ a ∈ S.nu, 1 ≤ a) (hl : ∀ j, (R j).v.length ≤ n)
    (hV : ∀ j, ∑ i : Fin n, |((R j).v.getD i 0 : ℝ)| ≤ V j)
    (hm : ∀ j, (R j).flat X = false →
      δ * V j ≤ ω j + ((R j).oP.getD X.u 0 : ℝ) * ((4 - d) / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : Fin n → ℝ, (∀ i, 0 < α i) → ∀ s : ι → ℝ, (∀ j, 0 ≤ s j) →
      (∀ i : Fin n, -Real.log (α i) = ∑ j, s j * (R j).v.getD i 0) →
      ‖(∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * S.tval X d (ThmR.ext α)‖ ≤
        C * SetEPC.pMaj δ α := by
  obtain ⟨N, hN⟩ := exists_nat_ge
    (∑ j, |δ * V j - ((R j).oP.getD X.u 0 : ℝ) * ((4 - d) / 2)|)
  obtain ⟨C, hC, H⟩ := rtm_le_order h g hω d N
  have all : ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖evM S.nu (pt (fun j => (R j).v) fun j => t j) *
        S.tval X d (pt (fun j => (R j).v) fun j => t j)‖ ≤ C * ∏ j, t j ^ (δ * V j) := by
    intro t ht
    have e := term_chart (σ := 0) (fun j => (ht j).1) g h.wf (fun j => (ht j).2) d
    simp only [Pi.zero_apply, pow_zero, prod_const_one, one_mul] at e
    have hT : 0 < ∏ j, t j ^ (R j).oP.getD X.u 0 := prod_pos fun j _ => zpow_pos (ht j).1 _
    have er : (-((d : ℂ) - 4) / 2).re = (4 - d) / 2 := by simp
    rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hT, er, ← Real.finsetProd_rpow _ _
      fun j _ => (zpow_pos (ht j).1 _).le]
    refine (mul_le_mul_of_nonneg_left (H t ht) (prod_nonneg fun j _ =>
      Real.rpow_nonneg (zpow_pos (ht j).1 _).le _)).trans ?_
    rw [mul_left_comm, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_) hC
    · have := (ht j).1; positivity
    · have h0 := (ht j).1
      rw [← Real.rpow_intCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast, ← Real.rpow_add h0]
      refine Real.rpow_le_rpow_of_exponent_ge h0 (ht j).2 ?_
      rw [facePow]
      cases hj : (R j).flat X with
      | true =>
        have := single_le_sum
          (f := fun j => |δ * V j - ((R j).oP.getD X.u 0 : ℝ) * ((4 - d) / 2)|)
          (fun _ _ => abs_nonneg _) (mem_univ j)
        rw [ite_eq_left rfl]
        linarith [le_abs_self (δ * V j - ((R j).oP.getD X.u 0 : ℝ) * ((4 - d) / 2))]
      | false =>
        rw [ite_eq_right (by simp)]
        linarith [hm j hj]
  refine ⟨C, hC, fun α hα s hs h => ?_⟩
  have key := all (fun j => Real.exp (-s j)) fun j =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (hs j))⟩
  have ex : pt (fun j => (R j).v) (fun j => (Real.exp (-s j) : ℂ)) = ThmR.ext α := by
    funext i
    rw [pt, ThmR.ext]
    split_ifs with hi
    · have : α ⟨i, hi⟩ = ∏ j, Real.exp (-s j) ^ (R j).v.getD i 0 := by
        rw [← Real.exp_log (hα ⟨i, hi⟩), ← neg_neg (Real.log _), h ⟨i, hi⟩, ← sum_neg_distrib,
          Real.exp_sum]
        exact prod_congr rfl fun j _ => by
          rw [← Real.rpow_intCast, ← Real.exp_mul]; congr 1; ring
      rw [this]; push_cast; rfl
    · exact prod_eq_one fun j _ => by
        simp [List.getD, List.getElem?_eq_none ((hl j).trans (not_lt.1 hi))]
  have enu : evM S.nu (ThmR.ext α) =
      (∏ i, (α i : ℂ)) * ∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1) := by
    have h1 : ∀ (m : List ℕ) (x : ℕ → ℂ), evM m x = ∏ i ∈ range m.length, x i ^ m.getD i 0 := by
      intro m
      induction m with
      | nil => simp [evM]
      | cons a m ih => intro x; rw [evM, ih, List.length_cons, prod_range_succ']; simp [mul_comm]
    rw [h1, hn, ← Fin.prod_univ_eq_prod_range (fun i => ThmR.ext α i ^ S.nu.getD i 0),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h2 : 1 ≤ S.nu.getD i 0 := by
      rw [List.getD, List.getElem?_eq_getElem (hn ▸ i.2)]; exact hnu _ (List.getElem_mem _)
    rw [ThmR.ext, dite_eq_left i.2, ← pow_succ']; congr 1; lia
  rw [ex, enu, mul_assoc] at key
  have hP : 0 < ∏ i, α i := prod_pos fun i _ => hα i
  rw [norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg hP.le] at key
  refine le_of_mul_le_mul_left (key.trans ?_) hP
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pMaj_ge hδ hV hα hs h) hC

/-! ### One term on all cones -/

open QED.FourLoop.QuenchedLoop.Electron

/-- **The condition on the rays for one term alone**: where the term is not flat, the polynomial
`U` has positive order, or all monomials of the numerator have positive order. -/
def Alone (N : ℕ) (S : Data) (R : ℕ → Ray) : Prop :=
  ∀ b, 0 < b → b + 1 < 2 ^ (N + 2) → ∀ X ∈ S.terms, (R b).flat X = true ∨
    0 < (R b).oP.getD X.u 0 ∨ ∀ m ∈ X.num, 0 < S.oM (R b) X m.2

theorem alone_chain {N : ℕ} {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK N 1 6 1 34 S R)
    (hA : Alone N S R) {X : Term} (hX : X ∈ S.terms) {d : ℝ} (h1 : 4 - 1 / 6 < d) (h2 : d < 4)
    (σ : Equiv.Perm (Fin (N + 2))) : ∃ K : ℝ, 0 ≤ K ∧ ∀ α : Fin (N + 1) → ℝ, (∀ i, 0 < α i) →
      ∀ s : Fin (N + 1) → ℝ, (∀ j, 0 ≤ s j) →
      (∀ i : Fin (N + 1), -Real.log (α i) =
        ∑ j, s j * (((Fan.bv N (Fan.chainSet σ j)).getD i 0 : ℤ) : ℝ)) →
        ‖(∏ i : Fin (N + 1), (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * S.tval X d (ThmR.ext α)‖ ≤
          K * SetEPC.pMaj ((4 - d) / 68) α := by
  have hc (j : Fin (N + 1)) := Fan.chain σ j j
  have hray (j : Fin (N + 1)) := h.ray _ (hc j).1 (hc j).2.1
  obtain ⟨ρ, r0, r1, hρ⟩ := exists_rad S
  have g := geo_of_check h.wf (List.all_eq_true.2 fun r hr => by
      obtain ⟨j, rfl⟩ := Fan.mem_chainRays hr
      exact (hray j).2.1) (Fan.coneOK_chain h σ) r0 r1 hρ
    (sx := fun j : Fin (N + 1) => (j : ℕ)) fun j => List.mem_range.2 j.isLt
  have eR : (fun j : Fin (N + 1) => (Fan.chainRays R σ).getD (j : ℕ) ray0) =
    fun j => R (Fan.chainSet σ j) := funext fun j => Fan.getD_chainRays R σ j
  rw [eR] at g
  obtain ⟨w1, w2, -, -, w5⟩ := wf_spec h.wf
  have good : Good S (fun j => R (Fan.chainSet σ j)) 0 X := by
    refine ⟨(w5 X hX).1, fun e he => ?_, fun j hj m hm => ?_⟩
    · by_cases h0 : ∀ j : Fin (N + 1), 0 ≤ (R (Fan.chainSet σ j)).pc e
      · exact .inl h0
      · push Not at h0
        obtain ⟨j, hneg⟩ := h0
        refine .inr fun k => ?_
        have := h.sign _ _ (hc j).1 (hc j).2.1 (hc k).1 (hc k).2.1 (Fan.chain σ j k).2.2 X hX e he
        exact nonpos_of_mul_nonneg_right this hneg
    · have hv := (hray j).2.2.1
      simp only [Data.rayV, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.or_eq_true] at hv
      simpa using (hv.1.1.1 X hX).resolve_left (Bool.ne_true_of_eq_false hj) m hm
  set ω : Fin (N + 1) → ℕ := fun j => if 0 < (R (Fan.chainSet σ j)).oP.getD X.u 0 then 0 else 1
  set W : Fin (N + 1) → ℝ := fun j =>
    (((R (Fan.chainSet σ j)).v.foldr (fun x s => |x| + s) 0 : ℤ) : ℝ)
  have hω : ∀ j, (R (Fan.chainSet σ j)).flat X = false → ∀ m ∈ X.num,
      (ω j : ℤ) ≤ S.oM (R (Fan.chainSet σ j)) X m.2 := by
    intro j hj m hm
    simp only [ω]
    split_ifs with hp
    · simpa using good.ord j hj m hm
    · have := (((hA _ (hc j).1 (hc j).2.1 X hX).resolve_left
        (Bool.ne_true_of_eq_false hj)).resolve_left hp) m hm
      push_cast; lia
  have hW : ∀ j, (R (Fan.chainSet σ j)).flat X = false → (4 - d) / 68 * W j ≤
      ω j + ((R (Fan.chainSet σ j)).oP.getD X.u 0 : ℝ) * ((4 - d) / 2) := by
    intro j hj
    simp only [ω, W]
    have h3 := List.all_eq_true.1 (hray j).2.2.2.1 X hX
    simp only [hj, Bool.false_or, decide_eq_true_eq] at h3
    set κ : ℤ := (R (Fan.chainSet σ j)).oP.getD X.u 0
    set V : ℤ := (R (Fan.chainSet σ j)).v.foldr (fun x s => |x| + s) 0
    have h4 : 12 * (V : ℝ) + 34 * |(κ : ℝ)| ≤ 408 := by
      have : 12 * V + 34 * |κ| ≤ 408 := by push_cast at h3; linarith
      exact_mod_cast this
    split_ifs with hp
    · have h5 : (1 : ℝ) ≤ κ := by exact_mod_cast hp
      rw [abs_of_pos (by linarith)] at h4
      push_cast
      nlinarith
    · have h5 : (κ : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hp
      rw [abs_of_nonpos h5] at h4
      have h6 : (0 : ℝ) ≤ V := by simpa using l1_le 0 (R (Fan.chainSet σ j)).v
      have h7 := mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h4)
      have h8 := mul_nonneg (neg_nonneg.2 h5) (sub_nonneg.2 h1.le)
      push_cast
      linarith
  obtain ⟨C, h0, H⟩ := term_cone good g hω (by linarith : (0 : ℝ) ≤ (4 - d) / 68) w1 w2
    (fun j => by rw [(hray j).1, Fan.length_bv])
    (fun j => by rw [← sum_range fun i => |((R (Fan.chainSet σ j)).v.getD i 0 : ℝ)|]
                 exact l1_le _ _) hW
  refine ⟨C, h0, fun α hα s hs e => H α hα s hs fun i => ?_⟩
  rw [e i]
  exact sum_congr rfl fun j _ => by rw [(hray j).1]

/-- **The density of one term below four dimensions**, bounded by an integrable function. -/
theorem alone_bound {N : ℕ} {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK N 1 6 1 34 S R)
    (hA : Alone N S R) (k : ℕ) {d : ℝ} (h1 : 4 - 1 / 6 < d) (h2 : d < 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : Fin (N + 1) → ℝ, (∀ i, 0 < α i) →
      ‖(only S k).dens d α‖ ≤ K * SetEPC.pMaj ((4 - d) / 68) α := by
  have e (α : Fin (N + 1) → ℝ) : (only S k).dens d α =
      (∏ i : Fin (N + 1), (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * S.tval (S.tm k) d (ThmR.ext α) := by
    simp only [Data.dens, only, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  by_cases hk : k < S.terms.length
  · have hX : S.tm k ∈ S.terms := by
      rw [Data.tm, List.getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
    choose K h0 H using alone_chain h hA hX h1 h2
    refine ⟨∑ σ, K σ, sum_nonneg fun σ _ => h0 σ, fun α hα => ?_⟩
    obtain ⟨σ, s, hs, e'⟩ := Fan.cover α
    rw [e]
    exact (H σ α hα s hs e').trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun σ _ => h0 σ) (mem_univ σ)) (SetEPC.pMaj_nonneg hα))
  · refine ⟨0, le_rfl, fun α _ => ?_⟩
    rw [e, Data.tm, List.getD, List.getElem?_eq_none (not_lt.1 hk)]
    simp [Data.tval]

open MeasureTheory Set in
/-- **The piece of one term is integrable below four dimensions.** -/
theorem alone_integrable {N : ℕ} {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK N 1 6 1 34 S R)
    (hA : Alone N S R) (k : ℕ) {d : ℝ} (h1 : 4 - 1 / 6 < d) (h2 : d < 4) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (pieceAt (only S k) d s) (ChainProof.SetEThree.posT N) := by
  obtain ⟨K, hK, H⟩ := alone_bound h hA k h1 h2
  have hδ : 0 < (4 - d) / 68 := by linarith
  have h3 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h4 : Integrable (fun q : (Fin N → ℝ) × ℝ =>
      K * (Fan.major ((4 - d) / 68) q.1 * q.2 ^ (-(1 / 2) : ℝ))) (slabMeasure N s) :=
    (Integrable.mul_prod (Fan.major_integrable hδ) h3).const_mul K
  have hi : Integrable (slabDens (only S k) d) (slabMeasure N s) := by
    refine h4.mono' (slabDens_measurable _ _).aestronglyMeasurable
      ((slab_mem N s).mono fun q hq => ?_)
    have hy : 0 < √q.2 := Real.sqrt_pos.mpr hq.2
    refine (Complex.abs_re_le_norm _).trans
      ((H _ (Fan.point_pos hq.1 hy)).trans (mul_le_mul_of_nonneg_left ?_ hK))
    rw [Real.rpow_neg hq.2.le, ← Real.sqrt_eq_rpow]
    exact Fan.pMaj_point hδ.le hq.1 hy
  refine (hi.abs.integral_prod_left.const_mul (1 / 8)).mono'
    (pieceAt_measurable _ d hs).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with α hα
  rw [Real.norm_eq_abs, pieceAt_eq _ d hs]
  exact weight_le hs le_rfl hα

/-! ### The condition from the checks of a table -/

open QED.ThreeLoopE.ThmR.Fast in
/-- The rays that pass the check without cancellation have only positive orders. -/
theorem alone_free {N : ℕ} {S : Data} (hw : S.wfOK (N + 1) = true) {b : ℕ}
    (h : Fan.Check.triv N 1 6 1 34 S b = true) {X : Term} (hX : X ∈ S.terms) :
    (Fan.Check.free N S b).flat X = true ∨
      ∀ m ∈ X.num, 0 < S.oM (Fan.Check.free N S b) X m.2 := by
  simp only [Fan.Check.triv, Check.il_eq, Tab.strict_eq, is_eq, Bool.and_eq_true] at h
  refine (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h.2 X hX)).imp id fun h m hm => ?_
  have h4 := of_decide_eq_true (List.all_eq_true.1 h m hm)
  simp only [Data.wfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact h4.trans_eq (Check.ordT_table (r := Fan.Check.free N S b) X m.2 ((hw.2 X hX).2 m hm))

/-- The condition `Alone` on one ray, as a computation. -/
def aloneRay (S : Data) (r : Ray) : Bool :=
  S.terms.all fun X => r.flat X || decide (0 < r.oP.getD X.u 0) ||
    X.num.all fun m => decide (0 < S.oM r X m.2)

/-- **The condition for one term from the checks of its table**: only the rays in the list need a
further computation. -/
theorem alone_of_checks {N : ℕ} {S : Data} {rays : List Ray} {crit : List (ℕ × List (List ℕ))}
    (w n : ℕ) (hwn : w * n = 2 ^ (N + 2)) (hw0 : 0 < w) (hwf : S.wfOK (N + 1) = true)
    (hlen : crit.length = rays.length)
    (hcrit : rays.all (aloneRay S) = true)
    (hall : ∀ i < n, ((List.range w).all fun k => (crit.any fun c => c.1 == w * i + k) ||
      w * i + k == 0 || w * i + k + 1 == 2 ^ (N + 2) ||
        Fan.Check.triv N 1 6 1 34 S (w * i + k)) = true) :
    Alone N S (Fan.Check.rayOf N S rays crit) := by
  intro b h0 h1 X hX
  rcases hf : (crit.zip rays).find? fun x => x.1.1 == b with _ | x
  · have er : Fan.Check.rayOf N S rays crit b = Fan.Check.free N S b := by
      rw [Fan.Check.rayOf, hf]
    rw [er]
    have h2 := List.all_eq_true.1 (hall (b / w) (Nat.div_lt_of_lt_mul (by omega))) (b % w)
      (List.mem_range.2 (Nat.mod_lt _ hw0))
    rw [Nat.div_add_mod] at h2
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h2
    rcases h2 with ((⟨c, hc, e⟩ | h2) | h2) | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have := List.find?_eq_none.1 hf (crit[i], rays[i]'(hlen ▸ hi))
        (List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hlen ▸ hi⟩, by simp⟩)
      simp [e] at this
    · omega
    · omega
    · exact (alone_free hwf h2 hX).imp_right .inr
  · have er : Fan.Check.rayOf N S rays crit b = x.2 := by rw [Fan.Check.rayOf, hf]
    rw [er]
    have := List.all_eq_true.1 (List.all_eq_true.1 hcrit x.2
      (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2) X hX
    simpa [or_assoc] using this

end

end QED.FourLoop.QuenchedLoop.Num
end
