/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerKernelPlain
public import QED.FourLoop.SetFour.InnerPowers

/-!
# Group IV(d): the plain majorant is integrable

`plainMajorant a` is the counting function `plain a` times the factors `(1 + ‖a j‖⁻¹) ^ 3`, which
allow for up to three propagators of each electron line on the shifted path. It is integrable
(`integrable_plainMajorant`).

The largest photon momentum cancels against the growth of the loop. The other three are independent
and have the power `4`, and the electron lines give the power `1 / 3` for each of them. If electron
momenta are small, they replace some of the three photon momenta.
-/

public section

open MeasureTheory Set

namespace QED.FourLoop.InnerLight

/-- The function `plain` with the singularities of the electron lines at zero momentum. -/
@[expose] noncomputable def plainMajorant (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  plain a * ∏ j, (1 + ‖a j‖⁻¹) ^ 3

theorem plain_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ plain a := by
  unfold plain
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity))
    (Finset.prod_nonneg fun j _ => by positivity)

theorem plain_le_majorant (a : Fin 3 → Fin 4 → ℝ) : plain a ≤ plainMajorant a := by
  refine le_mul_of_one_le_right (plain_nonneg a) ?_
  have h (j : Fin 3) : 1 ≤ (1 + ‖a j‖⁻¹) ^ 3 :=
    one_le_pow₀ (by have : 0 ≤ ‖a j‖⁻¹ := by positivity
                    linarith)
  rw [Fin.prod_univ_three]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h 0) (h 1)) (h 2)

/-! ### The choice of three momenta -/

/-- The photon momenta among the five vectors `form`. -/
private def slot : Fin 4 → Fin 5 := ![0, 3, 4, 2]

private theorem norm_slot (a : Fin 3 → Fin 4 → ℝ) (j : Fin 4) :
    ‖realPhoton a j‖ = ‖form (slot j) a‖ := by
  fin_cases j <;> simp [realPhoton, slot, form]

/-- The three vectors of a triple as a set. -/
private def tripleSet (B : Fin 8) : Finset (Fin 5) := Finset.univ.image (triple B)

private theorem triple_inj (B : Fin 8) : Function.Injective (triple B) := by
  revert B; decide

private theorem prod_tripleSet (B : Fin 8) (f : Fin 5 → ℝ) :
    ∏ i ∈ tripleSet B, f i = ∏ j, f (triple B j) :=
  Finset.prod_image fun _ _ _ _ h => triple_inj B h

/-- The small electron momenta `J` and enough photon momenta form a triple, without the photon
`j`. -/
private theorem exists_tripleSet : ∀ (j : Fin 4) (J : Finset (Fin 5)), J ⊆ {0, 1, 2} →
    ∃ B, J ⊆ tripleSet B ∧ tripleSet B \ J ⊆ (Finset.univ.erase j).image slot := by
  decide

/-! ### The pointwise bound -/

private theorem slot_inj : Function.Injective slot := by decide

/-- The sum of the majorants of the triples. -/
private noncomputable def tails (a : Fin 3 → Fin 4 → ℝ) : ℝ :=
  ∑ B : Fin 8, ∏ j, tail 3 (4 / 3) (form (triple B j) a)

private theorem far_le_tail {x : Fin 4 → ℝ} (hx : x ≠ 0) :
    (1 + ‖x‖) ^ (-(13 / 3) : ℝ) ≤ tail 3 (4 / 3) x := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : 0 < 1 + ‖x‖ := by linarith
  rw [tail, show (-(13 / 3) : ℝ) = -3 + -(4 / 3) by norm_num, Real.rpow_add h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos h (by linarith) (by norm_num)) (by positivity)

private theorem near_le_tail {x : Fin 4 → ℝ} (hx : x ≠ 0) (h1 : ‖x‖ ≤ 1) :
    (1 + ‖x‖⁻¹) ^ 3 ≤ 32 * tail 3 (4 / 3) x := by
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  have a : 1 + ‖x‖⁻¹ ≤ 2 * ‖x‖⁻¹ := by
    have := (one_le_inv₀ h).2 h1
    linarith
  have b : (1 / 4 : ℝ) ≤ (1 + ‖x‖) ^ (-(4 / 3) : ℝ) := by
    have c : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(4 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have d : (2 : ℝ) ^ (-(4 / 3) : ℝ) ≤ (1 + ‖x‖) ^ (-(4 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    refine le_trans (le_of_eq ?_) (c.trans d)
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have e : ‖x‖ ^ (-3 : ℝ) = ‖x‖⁻¹ ^ 3 := by
    rw [Real.rpow_neg h.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have p : 0 ≤ ‖x‖⁻¹ ^ 3 := by positivity
  calc (1 + ‖x‖⁻¹) ^ 3 ≤ (2 * ‖x‖⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) a 3
    _ = 32 * (‖x‖⁻¹ ^ 3 * (1 / 4)) := by ring
    _ ≤ 32 * tail 3 (4 / 3) x := by
      rw [tail, e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b p) (by norm_num)

/-- The largest photon momentum cancels, and the electron lines are shared among the other
three. -/
private theorem plain_le_far (a : Fin 3 → Fin 4 → ℝ) : ∃ j : Fin 4,
    plain a ≤ ∏ i ∈ (Finset.univ.erase j).image slot, (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖realPhoton a j‖
  have hN : ‖realPhoton a‖ = ‖realPhoton a j‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) (norm_le_pi_norm _ j)
  refine ⟨j, ?_⟩
  set e : ℝ := ∏ j, (1 + ‖a j‖) with he
  have h0 := norm_nonneg (a 0)
  have h1 := norm_nonneg (a 1)
  have h2 := norm_nonneg (a 2)
  have e0 : e = (1 + ‖a 0‖) * (1 + ‖a 1‖) * (1 + ‖a 2‖) := by rw [he, Fin.prod_univ_three]
  have m01 := mul_nonneg h0 h1
  have m02 := mul_nonneg h0 h2
  have m12 := mul_nonneg h1 h2
  have m012 := mul_nonneg m01 h2
  have hle (i : Fin 4) : 1 + ‖realPhoton a i‖ ≤ e := by
    rw [e0]
    have t1 := norm_sub_le (a 1) (a 0)
    have t2 := norm_sub_le (a 2) (a 1)
    fin_cases i <;> simp only [realPhoton] <;> dsimp <;> (try rw [norm_neg]) <;> nlinarith
  have hepos : 0 < e := (by positivity : 0 < 1 + ‖realPhoton a 0‖).trans_le (hle 0)
  have share (i : Fin 4) : e ^ (-(1 / 3) : ℝ) ≤ (1 + ‖realPhoton a i‖) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (hle i) (by norm_num)
  have hcard : (Finset.univ.erase j).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hinv : ∏ j, (1 + ‖a j‖)⁻¹ = ∏ _i ∈ Finset.univ.erase j, e ^ (-(1 / 3) : ℝ) := by
    rw [Finset.prod_const, hcard, ← Real.rpow_natCast, ← Real.rpow_mul hepos.le,
      Finset.prod_inv_distrib, ← he, ← Real.rpow_neg_one]
    norm_num
  rw [Finset.prod_image fun _ _ _ _ h => slot_inj h, plain, hinv, hN,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hc : ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ * (1 + ‖realPhoton a j‖) ^ 4 = 1 :=
    inv_mul_cancel₀ (by positivity)
  calc _ = ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ * (1 + ‖realPhoton a j‖) ^ 4 *
        ∏ i ∈ Finset.univ.erase j, ((1 + ‖realPhoton a i‖) ^ 4)⁻¹ * e ^ (-(1 / 3) : ℝ) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = ∏ i ∈ Finset.univ.erase j, ((1 + ‖realPhoton a i‖) ^ 4)⁻¹ * e ^ (-(1 / 3) : ℝ) := by
        rw [hc, one_mul]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [← norm_slot]
        refine (mul_le_mul_of_nonneg_left (share i) (by positivity)).trans_eq ?_
        have hp : 0 < 1 + ‖realPhoton a i‖ := by positivity
        rw [show (-(13 / 3) : ℝ) = -((4 : ℕ) : ℝ) + -(1 / 3) by norm_num, Real.rpow_add hp,
          Real.rpow_neg hp.le ((4 : ℕ) : ℝ), Real.rpow_natCast]

private theorem majorant_le_tails {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) :
    plainMajorant a ≤ 32 ^ 3 * tails a := by
  obtain ⟨j, hj⟩ := plain_le_far a
  set J : Finset (Fin 5) := ({0, 1, 2} : Finset (Fin 5)).filter fun i => ‖form i a‖ ≤ 1 with hJ
  obtain ⟨B, hB, hB'⟩ := exists_tripleSet j J (Finset.filter_subset _ _)
  have t0 (i : Fin 5) : 0 ≤ tail 3 (4 / 3) (form i a) := tail_nonneg _ _ _
  have f0 (i : Fin 5) : 0 ≤ (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) := by positivity
  have f1 (i : Fin 5) : (1 + ‖form i a‖) ^ (-(13 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (form i a)]) (by norm_num)
  have s1 : plain a ≤ ∏ i ∈ tripleSet B \ J, tail 3 (4 / 3) (form i a) := by
    refine hj.trans ((Finset.prod_le_prod_of_subset_of_le_one₀ hB' (fun i _ => f0 i)
      fun i _ _ => f1 i).trans ?_)
    exact Finset.prod_le_prod₀ (fun i _ => f0 i) fun i _ => far_le_tail (h i)
  have s2 : ∏ j, (1 + ‖a j‖⁻¹) ^ 3 ≤ 32 ^ 3 * ∏ i ∈ J, tail 3 (4 / 3) (form i a) := by
    have e1 : ∏ j, (1 + ‖a j‖⁻¹) ^ 3 = ∏ i ∈ ({0, 1, 2} : Finset (Fin 5)),
        (1 + ‖form i a‖⁻¹) ^ 3 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        Fin.prod_univ_three, mul_assoc]
      rfl
    have e2 : 32 ^ 3 * ∏ i ∈ J, tail 3 (4 / 3) (form i a) = ∏ i ∈ ({0, 1, 2} : Finset (Fin 5)),
        32 * if ‖form i a‖ ≤ 1 then tail 3 (4 / 3) (form i a) else 1 := by
      rw [Finset.prod_mul_distrib, hJ, Finset.prod_filter, Finset.prod_const]
      rfl
    rw [e1, e2]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    split_ifs with hi
    · exact near_le_tail (h i) hi
    · have hx : ‖form i a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_le.1 hi).le
      have hx0 : 0 ≤ ‖form i a‖⁻¹ := by positivity
      calc (1 + ‖form i a‖⁻¹) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ ≤ 32 * 1 := by norm_num
  have s3 : (∏ i ∈ tripleSet B \ J, tail 3 (4 / 3) (form i a)) *
      ∏ i ∈ J, tail 3 (4 / 3) (form i a) ≤ tails a := by
    rw [Finset.prod_sdiff hB, prod_tripleSet B fun i => tail 3 (4 / 3) (form i a)]
    exact Finset.single_le_sum (f := fun B : Fin 8 => ∏ j, tail 3 (4 / 3) (form (triple B j) a))
      (fun B _ => Finset.prod_nonneg fun j _ => t0 _) (Finset.mem_univ B)
  rw [plainMajorant]
  refine (mul_le_mul s1 s2 (Finset.prod_nonneg fun j _ => by positivity)
    (Finset.prod_nonneg fun i _ => t0 i)).trans ?_
  calc _ = 32 ^ 3 * ((∏ i ∈ tripleSet B \ J, tail 3 (4 / 3) (form i a)) *
        ∏ i ∈ J, tail 3 (4 / 3) (form i a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s3 (by norm_num)

/-! ### Integrability -/

theorem measurable_plain : Measurable plain := by
  have h (j : Fin 4) : Measurable fun a => realPhoton a j := by
    fin_cases j <;> simp only [realPhoton] <;> dsimp <;> fun_prop
  have h' : Measurable realPhoton := measurable_pi_iff.2 h
  unfold plain
  fun_prop

theorem measurable_plainMajorant : Measurable plainMajorant := by
  have := measurable_plain
  unfold plainMajorant
  fun_prop

/-- **The plain majorant is integrable.** -/
theorem integrable_plainMajorant : Integrable plainMajorant := by
  have hi : Integrable fun a => 32 ^ 3 * tails a :=
    (integrable_finsetSum _ fun B _ =>
      integrable_triple (by norm_num) (by norm_num) (by norm_num) B).const_mul _
  refine hi.mono' measurable_plainMajorant.aestronglyMeasurable ?_
  filter_upwards [ae_form_ne] with a ha
  rw [Real.norm_of_nonneg ((plain_nonneg a).trans (plain_le_majorant a))]
  exact majorant_le_tails ha

theorem integrable_plain : Integrable plain :=
  integrable_plainMajorant.mono' measurable_plain.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (plain_nonneg a)]; exact plain_le_majorant a)

/-! ### Neighbouring points -/

private theorem one_add_norm_le {E : Type*} [NormedAddCommGroup E] {x y : E} (h : ‖x - y‖ ≤ 2) :
    1 + ‖x‖ ≤ 3 * (1 + ‖y‖) := by
  have := norm_sub_norm_le x y
  linarith [norm_nonneg y]

/-- The values of `plain` at points of distance at most `1` are comparable. -/
theorem plain_near {a b : Fin 3 → Fin 4 → ℝ} (h : ‖a - b‖ ≤ 1) :
    plain a ≤ 3 ^ 23 * plain b := by
  have h1 (j : Fin 3) : ‖a j - b j‖ ≤ 1 := (norm_le_pi_norm (a - b) j).trans h
  have hk (j : Fin 4) : ‖realPhoton a j - realPhoton b j‖ ≤ 2 := by
    have t1 := (norm_sub_le (a 1 - b 1) (a 0 - b 0)).trans (add_le_add (h1 1) (h1 0))
    have t2 := (norm_sub_le (a 2 - b 2) (a 1 - b 1)).trans (add_le_add (h1 2) (h1 1))
    fin_cases j
    · exact (h1 0).trans (by norm_num)
    · refine le_trans (le_of_eq (congrArg _ ?_)) (t1.trans (by norm_num))
      simp only [realPhoton]; dsimp; abel
    · refine le_trans (le_of_eq (congrArg _ ?_)) (t2.trans (by norm_num))
      simp only [realPhoton]; dsimp; abel
    · refine le_trans (le_of_eq ?_) ((h1 2).trans (by norm_num : (1 : ℝ) ≤ 2))
      rw [← norm_neg]
      refine congrArg _ ?_
      simp only [realPhoton]; dsimp; abel
  have hK : ‖realPhoton a - realPhoton b‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 hk
  have inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 3 * x) : x⁻¹ ≤ 3 * y⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_le_iff₀ hx]
    linarith
  have p1 : ∏ j, ((1 + ‖realPhoton a j‖) ^ 4)⁻¹ ≤
      3 ^ 16 * ∏ j, ((1 + ‖realPhoton b j‖) ^ 4)⁻¹ := by
    have e : (3 : ℝ) ^ 16 * ∏ j, ((1 + ‖realPhoton b j‖) ^ 4)⁻¹ =
        ∏ j, 3 ^ 4 * ((1 + ‖realPhoton b j‖) ^ 4)⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [e]
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
    have := pow_le_pow_left₀ (by positivity) (inv (by positivity) (by positivity)
      (one_add_norm_le (by rw [norm_sub_rev]; exact hk j)) :
        (1 + ‖realPhoton a j‖)⁻¹ ≤ 3 * (1 + ‖realPhoton b j‖)⁻¹) 4
    rwa [mul_pow, inv_pow, inv_pow] at this
  have p2 : (1 + ‖realPhoton a‖) ^ 4 ≤ 3 ^ 4 * (1 + ‖realPhoton b‖) ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_norm_le hK) 4
  have p3 : ∏ j, (1 + ‖a j‖)⁻¹ ≤ 3 ^ 3 * ∏ j, (1 + ‖b j‖)⁻¹ := by
    have e : (3 : ℝ) ^ 3 * ∏ j, (1 + ‖b j‖)⁻¹ = ∏ j, 3 * (1 + ‖b j‖)⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => inv (by positivity)
      (by positivity) (one_add_norm_le (by rw [norm_sub_rev]; exact (h1 j).trans (by norm_num)))
  have q1 : 0 ≤ ∏ j, ((1 + ‖realPhoton b j‖) ^ 4)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
  have q3 : 0 ≤ ∏ j, (1 + ‖a j‖)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
  rw [plain, plain]
  refine (mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3 q3
    (by positivity)).trans_eq (by ring)

end QED.FourLoop.InnerLight

end
