/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRTerm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound on one simplicial cone

A group of terms with the same flat faces and the same orders of `U`, whose sum vanishes on every
face that is not flat, is bounded by the product of the coordinates (`group_bound`). Summed over the
groups, this bounds the density by `SetEPC.pMaj` on the cone (`cone_bound`).
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conditions on a group of terms on a simplicial cone with rays `R`: `-σ`: lowest orders
(`0` or `-1`; for `-1` the first derivative vanishes as well), `J` are the flat faces,
`κ` the orders of `U`, `V` the lengths of the rays, `r` the radius in `d`. -/
structure Grp (S : Data) (R : ι → Ray) (σ : ι → ℕ) (ρ r δ : ℝ) (V : ι → ℝ) (h : ρ ≤ 1)
    (G : List Term)
    (J : ι → Bool) (κ : ι → ℤ) : Prop where
  good : ∀ X ∈ G, Good S R σ X
  flat : ∀ X ∈ G, ∀ j, (R j).flat X = J j
  kap : ∀ X ∈ G, ∀ j, (R j).oP.getD X.u 0 = κ j
  marg : ∀ j, J j = false → δ * V j + |(κ j : ℝ)| * r / 2 ≤ 1
  van : ∀ (d : ℂ) (z : ι → ℂ) (i : ι), J i = false → (∀ j, j ≠ i → z j ≠ 0) →
    (∀ j, z j ∈ near ρ h) → (G.map fun X => S.rtm R σ X d (Function.update z i 0)).sum = 0
  der : ∀ (d : ℂ) (z : ι → ℂ) (i : ι), J i = false → (∀ j, j ≠ i → z j ≠ 0) →
    (∀ j, z j ∈ near ρ h) → σ i = 0 ∨ σ i = 1 ∧
      HasDerivAt (fun w => (G.map fun X => S.rtm R σ X d (Function.update z i w)).sum) 0 0

variable {S : Data} {R : ι → Ray} {σ : ι → ℕ} {ρ r δ : ℝ} {V : ι → ℝ}
  {G : List Term} {J : ι → Bool} {κ : ι → ℤ}

/-- **The bound of a group.** -/
theorem group_bound (g : Geo S R ρ) (hG : Grp S R σ ρ r δ V g.h1 G J κ) (A : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖(G.map fun X => S.rtm R σ X d fun j => t j).sum‖ ≤
        C * ∏ j, if J j = true then t j ^ N else t j ^ (σ j + 1) := by
  have sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ A → ∀ z, Reg J ρ g.h1 z →
      ‖(G.map fun X => S.rtm R σ X d z).sum‖ ≤ C * ∏ j with J j = true, ‖z j‖ ^ N := by
    have h1 := hG.good
    have h2 := hG.flat
    clear hG
    induction G with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons X G ih =>
      obtain ⟨C, h0, H⟩ := ih (fun Y hY => h1 Y (by simp [hY])) fun Y hY => h2 Y (by simp [hY])
      obtain ⟨D, hD, HD⟩ := (h1 X (by simp)).bound g A N
      have e : (fun j => (R j).flat X) = J := funext (h2 X (by simp))
      refine ⟨D + C, by positivity, fun d hd z hz => ?_⟩
      rw [List.map_cons, List.sum_cons, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ (H d hd z hz))
      have := HD d hd z (e ▸ hz)
      simpa only [congrFun e] using this
  obtain ⟨C, hC, H⟩ := sup
  have hρ := g.h0
  refine ⟨C * ∏ j : ι, ρ⁻¹ ^ (σ j + 1), by positivity, fun d hd t ht => ?_⟩
  set I : Finset ι := {j | J j = false ∧ t j < ρ}
  have reg : ∀ z, Adm I ρ (fun j => (t j : ℂ)) z → Reg J ρ g.h1 z ∧ ∀ j, z j ≠ 0 := by
    intro z hz
    have h : ∀ j ∉ I, z j = t j := hz.2
    refine ⟨⟨fun j => ?_, fun j hj => ⟨t j, (ht j).1, (ht j).2, h j (by simp [I, hj])⟩⟩, ?_⟩
    · by_cases hj : j ∈ I
      · exact near_small (hz.1 j hj).2.le
      · rw [h j hj]; exact near_ofReal (ht j).1.le (ht j).2
    · intro j
      by_cases hj : j ∈ I
      · exact (hz.1 j hj).1
      · rw [h j hj]; exact_mod_cast (ht j).1.ne'
  have hI : ∀ {j}, j ∈ I → J j = false ∧ t j < ρ := fun hj => (mem_filter.1 hj).2
  have dif : ∀ z, Adm I ρ (fun j => (t j : ℂ)) z → ∀ i ∈ I, DifferentiableOn ℂ
      (fun w => (G.map fun X => S.rtm R σ X d (Function.update z i w)).sum) (Metric.ball 0 ρ) := by
    intro z hz i hi
    have h1 := hG.good
    have h2 := hG.flat
    clear hG H
    induction G with
    | nil => simp
    | cons X G ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((h1 X (by simp)).diff g (reg z hz).1.1 ((h2 X (by simp) i).trans (hI hi).1) d).add
        (ih (fun Y hY => h1 Y (by simp [hY])) fun Y hY => h2 Y (by simp [hY]))
  have key := iterSchwarz (f := fun z => (G.map fun X => S.rtm R σ X d z).sum) σ
    (C := C * ∏ j with J j = true, t j ^ N) hρ (I := I) (t := fun j => (t j : ℂ)) dif
    (fun z hz i hi => hG.van d z i (hI hi).1 (fun j _ => (reg z hz).2 j) (reg z hz).1.1)
    (fun z hz i hi => by
      have h0 := hG.van d z i (hI hi).1 (fun j _ => (reg z hz).2 j) (reg z hz).1.1
      rcases hG.der d z i (hI hi).1 (fun j _ => (reg z hz).2 j) (reg z hz).1.1 with h | ⟨h, h'⟩
      · have := ((dif z hz i hi).differentiableAt (Metric.ball_mem_nhds 0 hρ)).continuousAt.tendsto
        simpa [h, h0, Asymptotics.isLittleO_one_iff] using this
      · simpa [h, h0] using (hasDerivAt_iff_isLittleO.1 h').norm_right)
    (fun z hz => by
      refine (H d hd z (reg z hz).1).trans (le_of_eq ?_)
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [hz.2 j (by simp [I, (mem_filter.1 hj).2]), Complex.norm_real,
        Real.norm_of_nonneg (ht j).1.le])
    (fun j => (t j : ℂ)) ⟨fun j hj => ⟨Complex.ofReal_ne_zero.2 (ht j).1.ne', by
      rw [Complex.norm_real, Real.norm_of_nonneg (ht j).1.le]; exact (hI hj).2⟩, fun _ _ => rfl⟩
  refine key.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have := (ht j).1
    split_ifs <;> positivity
  · have h1 := (ht j).1
    have h2 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 g.h1
    cases hj : J j with
    | true =>
      have h5 := le_mul_of_one_le_left (pow_pos h1 N).le (one_le_pow₀ h2 (n := σ j + 1))
      simpa using h5
    | false =>
      by_cases h4 : t j < ρ
      · simp [h4, div_eq_inv_mul, abs_of_pos h1, mul_pow]
      · simpa [h4, mul_pow] using
          one_le_pow₀ (n := σ j + 1) ((one_le_inv_mul₀ hρ).2 (not_lt.1 h4))

/-! ### The density in the coordinates of the cone -/

omit [DecidableEq ι] in
/-- The powers of the coordinates in a monomial, distributed over the atoms. -/
theorem mon_split {z : ι → ℂ} (h0 : ∀ j, z j ≠ 0) (X : Term) (m : List (ℕ × ℕ)) (N P : ℕ → ℂ) :
    (∏ j, z j ^ S.oM (R j) X m) * (m.map fun p => (N p.1 / P (S.at p.1).2) ^ p.2).prod =
      (∏ j, z j ^ (idot S.nu (R j).v - 2 * (R j).oP.getD X.u 0)) * (m.map fun p =>
        ((∏ j, z j ^ (R j).oN.getD p.1 0) * N p.1 /
          ((∏ j, z j ^ (R j).oP.getD (S.at p.1).2 0) * P (S.at p.1).2)) ^ p.2).prod := by
  induction m with
  | nil => simp [Data.oM]
  | cons p m ih =>
    have e1 : ∏ j, z j ^ S.oM (R j) X (p :: m) =
        (∏ j, z j ^ S.oA (R j) p.1) ^ p.2 * ∏ j, z j ^ S.oM (R j) X m := by
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (h0 j)]
      simp only [Data.oM, List.foldr_cons]; congr 1; ring
    have e2 : ∏ j, z j ^ S.oA (R j) p.1 = (∏ j, z j ^ (R j).oN.getD p.1 0) /
        ∏ j, z j ^ (R j).oP.getD (S.at p.1).2 0 := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun j _ => zpow_sub₀ (h0 j) _ _
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_div_mul_comm, ← e2,
      mul_pow, e1]
    linear_combination ((∏ j, z j ^ S.oA (R j) p.1) ^ p.2 *
      (N p.1 / P (S.at p.1).2) ^ p.2) * ih

/-- The shift of the orders is a factor. -/
theorem prod_shift {ι : Type*} [Fintype ι] {z : ι → ℂ} (h0 : ∀ j, z j ≠ 0) (e : ι → ℤ) (σ : ι → ℕ) :
    ∏ j, z j ^ (e j + σ j) = (∏ j, z j ^ σ j) * ∏ j, z j ^ e j := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [zpow_add₀ (h0 j), zpow_natCast, mul_comm]

section chart

variable {t : ι → ℝ} (ht : ∀ j, 0 < t j)

include ht

omit [DecidableEq ι] in
theorem rmon_chart (X : Term) (m : List (ℕ × ℕ)) :
    S.rmon R σ X m (fun j => t j) = (∏ j, (t j : ℂ) ^ σ j) * (∏ j, (t j : ℂ) ^ (idot S.nu (R j).v -
      2 * (R j).oP.getD X.u 0)) * S.evA m (pt (fun j => (R j).v) fun j => t j) := by
  have h0 : ∀ j, (t j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (ht j).ne'
  rw [Data.rmon, prod_shift h0, mul_assoc, mul_assoc, mon_split h0 X m
    (fun a => S.rN R a fun j => t j) fun k => S.rP R k fun j => t j,
    Data.evA]
  congr 3
  refine List.map_congr_left fun p _ => ?_
  rw [ev_pt h0 _ fun j => (R j).oN.getD p.1 0, ev_pt h0 _ fun j => (R j).oP.getD (S.at p.1).2 0]
  rfl

omit [DecidableEq ι] in
/-- One term with all its factors, in the coordinates. -/
theorem term_chart (g : Geo S R ρ) {X : Term} (h : S.Wf X) (h1 : ∀ j, t j ≤ 1) (d : ℂ) :
    (∏ j, (t j : ℂ) ^ σ j) * (evM S.nu (pt (fun j => (R j).v) fun j => t j) *
      S.tval X d (pt (fun j => (R j).v) fun j => t j)) =
      ((∏ j, t j ^ (R j).oP.getD X.u 0 : ℝ) : ℂ) ^ (-(d - 4) / 2) *
        S.rtm R σ X d fun j => t j := by
  have h0 : ∀ j, (t j : ℂ) ≠ 0 := fun j => by exact_mod_cast (ht j).ne'
  have hn : ∀ j, (t j : ℂ) ∈ near ρ g.h1 := fun j => near_ofReal (ht j).le (h1 j)
  set T : ℝ := ∏ j, t j ^ (R j).oP.getD X.u 0
  have hT : 0 < T := prod_pos fun j _ => zpow_pos (ht j) _
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have eT : (T : ℂ) = ∏ j, (t j : ℂ) ^ (R j).oP.getD X.u 0 := by simp only [T]; push_cast; rfl
  have hu := g.ne h.1 hn
  have eU : ev (S.p X.u) (pt (fun j => (R j).v) fun j => t j) ^ (-d / 2) =
      (T : ℂ) ^ (-2 : ℤ) * (T : ℂ) ^ (-(d - 4) / 2) * S.rP R X.u (fun j => t j) ^ (-d / 2) := by
    rw [ev_pt h0 _ fun j => (R j).oP.getD X.u 0, ← eT, ← Complex.cpow_intCast,
      ← Complex.cpow_add _ _ hT0]
    change ((T : ℂ) * S.rP R X.u fun j => t j) ^ (-d / 2) = _
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hT0 hu), Complex.log_ofReal_mul hT hu,
      Complex.cpow_def_of_ne_zero hT0, Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add,
      Complex.ofReal_log hT.le]
    congr 1; push_cast; ring
  have eE : ∀ e ∈ X.ex, ev (S.p e.1) (pt (fun j => (R j).v) fun j => t j) /
      ev (S.p e.2) (pt (fun j => (R j).v) fun j => t j) = S.rex R e fun j => t j := by
    intro e _
    rw [ev_pt h0 _ fun j => (R j).oP.getD e.1 0, ev_pt h0 _ fun j => (R j).oP.getD e.2 0,
      mul_div_mul_comm, ← prod_div_distrib, Data.rex]
    congr 1
    exact prod_congr rfl fun j _ => (zpow_sub₀ (h0 j) _ _).symm
  have eW : ∏ j, (t j : ℂ) ^ (idot S.nu (R j).v - 2 * (R j).oP.getD X.u 0) =
      evM S.nu (pt (fun j => (R j).v) fun j => t j) * (T : ℂ) ^ (-2 : ℤ) := by
    rw [evM_pt h0, eT, ← prod_zpow (fun j => (t j : ℂ) ^ (R j).oP.getD X.u 0), ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← zpow_mul, ← zpow_add₀ (h0 j)]; congr 1; ring
  have eM : (X.num.map fun m => evC m.1 d * S.rmon R σ X m.2 fun j => t j).sum =
      (∏ j, (t j : ℂ) ^ σ j) * evM S.nu (pt (fun j => (R j).v) fun j => t j) * (T : ℂ) ^ (-2 : ℤ) *
        (X.num.map fun m => evC m.1 d * S.evA m.2 (pt (fun j => (R j).v) fun j => t j)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [rmon_chart ht, eW]; ring
  rw [Data.tval, Data.rtm, List.map_congr_left eE, eU, eM]
  ring

omit [DecidableEq ι] in
theorem norm_kap_le (h1 : ∀ j, t j ≤ 1) (κ : ι → ℤ) {d : ℂ} (hd : ‖d - 4‖ ≤ r) :
    ‖((∏ j, t j ^ κ j : ℝ) : ℂ) ^ (-(d - 4) / 2)‖ ≤ ∏ j, t j ^ (-(|(κ j : ℝ)| * r / 2)) := by
  have hT : 0 < ∏ j, t j ^ κ j := prod_pos fun j _ => zpow_pos (ht j) _
  have h2 := abs_le.1 ((Complex.abs_re_le_norm (d - 4)).trans hd)
  have e : (-(d - 4) / 2).re = -(d - 4).re / 2 := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hT, e, ← Real.finsetProd_rpow _ _
    fun j _ => (zpow_pos (ht j) _).le]
  refine prod_le_prod₀ (fun j _ => Real.rpow_nonneg (zpow_pos (ht j) _).le _) fun j _ => ?_
  rw [← Real.rpow_intCast, ← Real.rpow_mul (ht j).le]
  refine Real.rpow_le_rpow_of_exponent_ge (ht j) (h1 j) ?_
  have h3 := abs_le.1 (abs_mul (κ j : ℝ) (d - 4).re).le
  have h4 : |(κ j : ℝ)| * |(d - 4).re| ≤ |(κ j : ℝ)| * r :=
    mul_le_mul_of_nonneg_left (abs_le.2 h2) (abs_nonneg _)
  linarith [h3.2]

end chart

/-! ### Comparison with the majorant -/

omit [DecidableEq ι] in
/-- The coordinates in logarithmic form: `t j = exp (-s j)`. -/
theorem pMaj_ge {n : ℕ} {v : ι → List ℤ} (hδ : 0 ≤ δ) (hV : ∀ j, ∑ i : Fin n,
      |((v j).getD i 0 : ℝ)| ≤ V j) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) {s : ι → ℝ}
    (hs : ∀ j, 0 ≤ s j) (h : ∀ i : Fin n, -Real.log (α i) = ∑ j, s j * (v j).getD i 0) :
    ∏ j, Real.exp (-s j) ^ (δ * V j) ≤ (∏ i, α i) * SetEPC.pMaj δ α := by
  have e1 : (∏ i, α i) * SetEPC.pMaj δ α = ∏ i, Real.exp (-(δ * |Real.log (α i)|)) := by
    rw [SetEPC.pMaj, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [SetEPC.pMaj₁, mul_div_cancel₀ _ (hα i).ne']
  rw [e1, ← Real.exp_sum]
  simp_rw [← Real.exp_mul]
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, ← mul_sum]
  have h1 : ∑ i, |Real.log (α i)| ≤ ∑ j, s j * V j := by
    calc _ ≤ ∑ i : Fin n, ∑ j, s j * |((v j).getD i 0 : ℝ)| := by
          refine sum_le_sum fun i _ => ?_
          rw [← abs_neg, h i]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
          rw [abs_mul, abs_of_nonneg (hs j)]
      _ = ∑ j, s j * ∑ i : Fin n, |((v j).getD i 0 : ℝ)| := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hV j) (hs j)
  have h2 : ∑ j, -s j * (δ * V j) = -(δ * ∑ j, s j * V j) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h2]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h1 hδ)

/-- **The bound on a simplicial cone.** -/
theorem cone_bound {n : ℕ} (g : Geo S R ρ) (hδ : 0 ≤ δ) (hn : S.nu.length = n)
    (hnu : ∀ a ∈ S.nu, 1 ≤ a) (hl : ∀ j, (R j).v.length ≤ n)
    (hV : ∀ j, ∑ i : Fin n, |((R j).v.getD i 0 : ℝ)| ≤ V j) (Gs : List (List Term))
    (hp : Gs.flatten.Perm S.terms) (hG : ∀ G ∈ Gs, ∃ J κ, Grp S R σ ρ r δ V g.h1 G J κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d - 4‖ ≤ r → ∀ α : Fin n → ℝ, (∀ i, 0 < α i) → ∀ s : ι → ℝ,
      (∀ j, 0 ≤ s j) → (∀ i : Fin n, -Real.log (α i) = ∑ j, s j * (R j).v.getD i 0) →
      ‖S.dens d α‖ ≤ C * SetEPC.pMaj δ α := by
  have grp : ∀ G J κ, Grp S R σ ρ r δ V g.h1 G J κ → ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d - 4‖ ≤ r →
      ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖(G.map fun X => evM S.nu (pt (fun j => (R j).v) fun j => t j) *
        S.tval X d (pt (fun j => (R j).v) fun j => t j)).sum‖ ≤ C * ∏ j, t j ^ (δ * V j) := by
    intro G J κ hG
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ j, |δ * V j + |(κ j : ℝ)| * r / 2 + σ j|)
    obtain ⟨C, hC, H⟩ := group_bound g hG (4 + r) N
    refine ⟨C, hC, fun d hd t ht => ?_⟩
    have hd' : ‖d‖ ≤ 4 + r := by
      have := norm_add_le (d - 4) 4
      rw [sub_add_cancel] at this
      have h4 : ‖(4 : ℂ)‖ = 4 := by simp
      linarith
    have hσ : 0 < ∏ j, t j ^ σ j := prod_pos fun j _ => pow_pos (ht j).1 _
    have e : ((∏ j, t j ^ σ j : ℝ) : ℂ) * (G.map fun X => evM S.nu (pt (fun j => (R j).v)
        fun j => t j) * S.tval X d (pt (fun j => (R j).v) fun j => t j)).sum =
        ((∏ j, t j ^ κ j : ℝ) : ℂ) ^ (-(d - 4) / 2) *
          (G.map fun X => S.rtm R σ X d fun j => t j).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun X hX => ?_
      rw [show ((∏ j, t j ^ σ j : ℝ) : ℂ) = ∏ j, (t j : ℂ) ^ σ j by push_cast; rfl,
        term_chart (fun j => (ht j).1) g (hG.good X hX).wf fun j => (ht j).2]
      simp only [hG.kap X hX]
    refine le_of_mul_le_mul_left ?_ hσ
    rw [← Real.norm_of_nonneg hσ.le, ← Complex.norm_real, ← norm_mul, e, norm_mul,
      Complex.norm_real,
      Real.norm_of_nonneg hσ.le]
    refine (mul_le_mul (norm_kap_le (fun j => (ht j).1) (fun j => (ht j).2) κ hd) (H d hd' t ht)
      (norm_nonneg _) (prod_nonneg fun j _ => Real.rpow_nonneg (ht j).1.le _)).trans ?_
    rw [mul_left_comm, mul_left_comm _ C, ← prod_mul_distrib, ← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_) hC
    · have := (ht j).1; split_ifs <;> positivity
    · have h0 := (ht j).1
      cases hj : J j with
      | true =>
        rw [ite_eq_left rfl, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add h0,
          ← Real.rpow_add h0]
        refine Real.rpow_le_rpow_of_exponent_ge h0 (ht j).2 ?_
        have := single_le_sum (f := fun j => |δ * V j + |(κ j : ℝ)| * r / 2 + σ j|)
          (fun _ _ => abs_nonneg _) (mem_univ j)
        linarith [le_abs_self (δ * V j + |(κ j : ℝ)| * r / 2 + σ j)]
      | false =>
        rw [ite_eq_right (by simp)]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add h0, ← Real.rpow_add h0]
        refine Real.rpow_le_rpow_of_exponent_ge h0 (ht j).2 ?_
        push_cast; linarith [hG.marg j hj]
  have all : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d - 4‖ ≤ r → ∀ t : ι → ℝ, (∀ j, 0 < t j ∧ t j ≤ 1) →
      ‖(Gs.flatten.map fun X => evM S.nu (pt (fun j => (R j).v) fun j => t j) *
        S.tval X d (pt (fun j => (R j).v) fun j => t j)).sum‖ ≤ C * ∏ j, t j ^ (δ * V j) := by
    clear hp
    induction Gs with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons G Gs ih =>
      obtain ⟨C, h0, H⟩ := ih fun G' h => hG G' (by simp [h])
      obtain ⟨J, κ, hG⟩ := hG G (by simp)
      obtain ⟨D, hD, HD⟩ := grp G J κ hG
      refine ⟨D + C, by positivity, fun d hd t ht => ?_⟩
      rw [List.flatten_cons, List.map_append, List.sum_append, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (HD d hd t ht) (H d hd t ht))
  obtain ⟨C, hC, H⟩ := all
  refine ⟨C, hC, fun d hd α hα s hs h => ?_⟩
  have key := H d hd (fun j => Real.exp (-s j)) fun j =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (hs j))⟩
  have ex : pt (fun j => (R j).v) (fun j => (Real.exp (-s j) : ℂ)) = ext α := by
    funext i
    rw [pt, ext]
    split_ifs with hi
    · have : α ⟨i, hi⟩ = ∏ j, Real.exp (-s j) ^ (R j).v.getD i 0 := by
        rw [← Real.exp_log (hα ⟨i, hi⟩), ← neg_neg (Real.log _), h ⟨i, hi⟩, ← sum_neg_distrib,
          Real.exp_sum]
        exact prod_congr rfl fun j _ => by
          rw [← Real.rpow_intCast, ← Real.exp_mul]; congr 1; ring
      rw [this]; push_cast; rfl
    · exact prod_eq_one fun j _ => by
        simp [List.getD, List.getElem?_eq_none ((hl j).trans (not_lt.1 hi))]
  have enu : evM S.nu (ext α) =
      (∏ i, (α i : ℂ)) * ∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1) := by
    have h1 : ∀ (m : List ℕ) (x : ℕ → ℂ), evM m x = ∏ i ∈ range m.length, x i ^ m.getD i 0 := by
      intro m
      induction m with
      | nil => simp [evM]
      | cons a m ih => intro x; rw [evM, ih, List.length_cons, prod_range_succ']; simp [mul_comm]
    rw [h1, hn, ← Fin.prod_univ_eq_prod_range (fun i => ext α i ^ S.nu.getD i 0),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h2 : 1 ≤ S.nu.getD i 0 := by
      rw [List.getD, List.getElem?_eq_getElem (hn ▸ i.2)]; exact hnu _ (List.getElem_mem _)
    rw [ext, dite_eq_left i.2, ← pow_succ']; congr 1; lia
  rw [ex, (hp.map _).sum_eq, List.sum_map_mul_left, enu, mul_assoc] at key
  change ‖(∏ i, (α i : ℂ)) * S.dens d α‖ ≤ _ at key
  have hP : 0 < ∏ i, α i := prod_pos fun i _ => hα i
  rw [norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg hP.le] at key
  refine le_of_mul_le_mul_left (key.trans ?_) hP
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pMaj_ge hδ hV hα hs h) hC

end QED.ThreeLoopE.ThmR
