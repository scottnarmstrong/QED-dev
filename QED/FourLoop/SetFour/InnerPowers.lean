/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRegulators
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(d): power counting for the three momenta

The products `‖a₀‖^-α ‖a₁‖^-β ‖a₂‖^-γ ‖a₁ - a₀‖^-s ‖a₂ - a₁‖^-t` are integrable at small and at
large momenta if every group of momenta which can vanish together has a power below its dimension.

No momentum is integrated before the others. Eight triples of the five vectors are coordinates of
the space (`triple`). At every point the product is bounded by a sum over these triples of products
of three equal powers `d < 4` (`exists_triple`, `form_bound`), and the three integrals of each term
are independent (`integrable_triple`).

* `integrableOn_powers_small`, `integrableOn_powers_large`: the power counting;
* `integrable_majorant`: the majorant of the integrand is integrable.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.InnerLight

/-! ### The choice of three vectors -/

/-- The case in which `x` and `y` are the larger ones in their triangles. -/
theorem greedy {α β γ s t d x b y w z : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : α ≤ d ∧ β ≤ d ∧ γ ≤ d) (h2 : α + β + s ≤ 2 * d ∧ β + γ + t ≤ 2 * d)
    (h3 : α + β + γ + s + t ≤ 3 * d) (hw : 0 ≤ w) (hz : 0 ≤ z) (hwx : w ≤ x) (hzy : z ≤ y) :
    ∃ m, (m = b ∨ m = w ∨ m = z) ∧
      α * x + β * b + γ * y + s * w + t * z ≤ d * (x + y + m) := by
  obtain ⟨m, hm, hb, hw', hz'⟩ : ∃ m, (m = b ∨ m = w ∨ m = z) ∧ b ≤ m ∧ w ≤ m ∧ z ≤ m := by
    rcases le_total b w with h | h <;> rcases le_total w z with h' | h' <;>
      rcases le_total b z with h'' | h''
    all_goals first
      | exact ⟨b, by simp, by linarith, by linarith, by linarith⟩
      | exact ⟨w, by simp, by linarith, by linarith, by linarith⟩
      | exact ⟨z, by simp, by linarith, by linarith, by linarith⟩
  refine ⟨m, hm, ?_⟩
  have key : ∀ {p q u v : ℝ}, p ≤ d → 0 ≤ q → 0 ≤ v → v ≤ u → v ≤ m →
      ∃ r, 0 ≤ r ∧ (r = 0 ∨ r = p + q - d) ∧ p * u + q * v ≤ d * u + r * m := by
    intro p q u v hp hq hv hvu hvm
    rcases le_total (p + q) d with h | h
    · exact ⟨0, le_rfl, .inl rfl, by nlinarith⟩
    · refine ⟨p + q - d, by linarith, .inr rfl, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hvm),
        mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hvu)]
  obtain ⟨r, hr, hr', h4⟩ := key h1.1 hs hw hwx hw'
  obtain ⟨r', hq, hq', h5⟩ := key h1.2.2 ht hz hzy hz'
  have h6 : r + r' + β ≤ d := by
    rcases hr' with rfl | rfl <;> rcases hq' with rfl | rfl <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hβ, mul_le_mul_of_nonneg_right h6 (hw.trans hw')]

/-- The five vectors `a₀, a₁, a₂, a₁ - a₀, a₂ - a₁`. -/
noncomputable def form : Fin 5 → (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  ![.proj 0, .proj 1, .proj 2, .proj 1 - .proj 0, .proj 2 - .proj 1]

/-- The triples of vectors which are coordinates of the space. -/
def triple : Fin 8 → Fin 3 → Fin 5 :=
  ![![0, 2, 1], ![0, 2, 3], ![0, 2, 4], ![0, 4, 1], ![0, 4, 3], ![3, 2, 1], ![3, 2, 4], ![3, 4, 1]]

/-- The power counting with the bound `d` for one vector. -/
structure Count (d : ℝ) (e : Fin 5 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ e i
  one : ∀ i, e i ≤ d
  left : e 0 + e 1 + e 3 ≤ 2 * d
  right : e 1 + e 2 + e 4 ≤ 2 * d
  all : ∑ i, e i ≤ 3 * d

/-- Some triple takes over all powers. -/
theorem exists_triple {d : ℝ} {e u : Fin 5 → ℝ} (h : Count d e) (hu : ∀ i, 0 ≤ u i) :
    ∃ B, ∑ i, e i * u i ≤ d * ∑ j, u (triple B j) := by
  have h3 := h.all
  have hl := h.left
  have hr := h.right
  simp only [Fin.sum_univ_five] at h3 ⊢
  simp only [Fin.sum_univ_three]
  rcases le_total (u 3) (u 0) with hx | hx <;> rcases le_total (u 4) (u 2) with hy | hy
  · obtain ⟨m, hm, hb⟩ := greedy (b := u 1) (h.nonneg 1) (h.nonneg 3) (h.nonneg 4)
      ⟨h.one 0, h.one 1, h.one 2⟩ ⟨hl, hr⟩ h3 (hu 3) (hu 4) hx hy
    rcases hm with rfl | rfl | rfl
    · exact ⟨0, by simpa [triple] using hb⟩
    · exact ⟨1, by simpa [triple] using hb⟩
    · exact ⟨2, by simpa [triple] using hb⟩
  · obtain ⟨m, hm, hb⟩ := greedy (b := u 1) (h.nonneg 1) (h.nonneg 3) (h.nonneg 2)
      ⟨h.one 0, h.one 1, h.one 4⟩ ⟨hl, by linarith⟩ (by linarith) (hu 3) (hu 2) hx hy
    rcases hm with rfl | rfl | rfl
    · exact ⟨3, by simp [triple]; linarith⟩
    · exact ⟨4, by simp [triple]; linarith⟩
    · exact ⟨2, by simp [triple]; linarith⟩
  · obtain ⟨m, hm, hb⟩ := greedy (b := u 1) (h.nonneg 1) (h.nonneg 0) (h.nonneg 4)
      ⟨h.one 3, h.one 1, h.one 2⟩ ⟨by linarith, hr⟩ (by linarith) (hu 0) (hu 4) hx hy
    rcases hm with rfl | rfl | rfl
    · exact ⟨5, by simp [triple]; linarith⟩
    · exact ⟨1, by simp [triple]; linarith⟩
    · exact ⟨6, by simp [triple]; linarith⟩
  · obtain ⟨m, hm, hb⟩ := greedy (b := u 1) (h.nonneg 1) (h.nonneg 0) (h.nonneg 2)
      ⟨h.one 3, h.one 1, h.one 4⟩ ⟨by linarith, by linarith⟩ (by linarith) (hu 0) (hu 2) hx hy
    rcases hm with rfl | rfl | rfl
    · exact ⟨7, by simp [triple]; linarith⟩
    · exact ⟨4, by simp [triple]; linarith⟩
    · exact ⟨6, by simp [triple]; linarith⟩

/-- **The pointwise bound**, for five positive numbers which are at most `S`. -/
theorem form_bound {d S : ℝ} {e n : Fin 5 → ℝ} (h : Count d e) (hn : ∀ i, 0 < n i)
    (hS : ∀ i, n i ≤ S) : ∏ i, n i ^ (-e i) ≤
      S ^ (3 * d - ∑ i, e i) * ∑ B, ∏ j, n (triple B j) ^ (-d) := by
  have hS0 : 0 < S := (hn 0).trans_le (hS 0)
  obtain ⟨B, hB⟩ := exists_triple (u := fun i => Real.log S - Real.log (n i)) h fun i =>
    sub_nonneg.2 (Real.log_le_log (hn i) (hS i))
  have h1 : ∏ i, n i ^ (-e i) = Real.exp (∑ i, Real.log (n i) * -e i) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => Real.rpow_def_of_pos (hn i) _
  have h2 : ∏ j, n (triple B j) ^ (-d) = Real.exp (∑ j, Real.log (n (triple B j)) * -d) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => Real.rpow_def_of_pos (hn _) _
  calc ∏ i, n i ^ (-e i) ≤ S ^ (3 * d - ∑ i, e i) * ∏ j, n (triple B j) ^ (-d) := by
        rw [h1, h2, Real.rpow_def_of_pos hS0, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        simp only [Fin.sum_univ_five, Fin.sum_univ_three] at hB ⊢
        linarith
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS0.le _)
        exact Finset.single_le_sum (f := fun B => ∏ j, n (triple B j) ^ (-d))
          (fun B _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hn _).le _)
          (Finset.mem_univ B)

/-! ### The integrals of the triples -/

/-- One integrable function of a vector: the power `d` at zero and `d + ε` at infinity. -/
noncomputable def tail (d ε : ℝ) (x : Fin 4 → ℝ) : ℝ := ‖x‖ ^ (-d) * (1 + ‖x‖) ^ (-ε)

theorem tail_nonneg (d ε : ℝ) (x : Fin 4 → ℝ) : 0 ≤ tail d ε x := by unfold tail; positivity

theorem measurable_tail (d ε : ℝ) : Measurable (tail d ε) := by unfold tail; fun_prop

theorem integrable_tail {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 4) (h : 4 < d + ε) :
    Integrable (tail d ε) := by
  have hm := (measurable_tail d ε).aestronglyMeasurable (μ := volume)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Fin 4 → ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := d) (by simp) (by simpa) ?_ hm
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (tail_nonneg d ε x), one_mul]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith))
  · have hi := (integrable_one_add_norm (E := Fin 4 → ℝ) (μ := volume) (r := d + ε)
      (by simpa using h)).const_mul (2 ^ d)
    refine Integrable.mono' hi.integrableOn hm.restrict ?_
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).2 (.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa using hx
    rw [Real.norm_of_nonneg (tail_nonneg d ε x), neg_add, Real.rpow_add (by positivity),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ‖x‖ ^ (-d) ≤ ((1 + ‖x‖) / 2) ^ (-d) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ d * (1 + ‖x‖) ^ (-d) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]

/-- The three vectors of a triple determine the point. -/
theorem triple_injective (B : Fin 8) :
    Function.Injective (LinearMap.pi fun j => form (triple B j)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have key : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
    fin_cases B <;> simp [triple, form, sub_eq_zero] at h0 h1 h2 <;> simp_all
  funext j
  fin_cases j
  exacts [key.1, key.2.1, key.2.2]

theorem integrable_triple {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 4) (h : 4 < d + ε)
    (B : Fin 8) : Integrable fun a => ∏ j, tail d ε (form (triple B j) a) := by
  set Φ : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 4 → ℝ) :=
    LinearMap.pi fun j => form (triple B j) with hΦ
  have hdet : LinearMap.det Φ ≠ 0 := by
    refine (LinearMap.isUnit_det Φ ?_).ne_zero
    exact (LinearMap.isUnit_iff_ker_eq_bot Φ).2 (LinearMap.ker_eq_bot.2 (triple_injective B))
  have hF : Integrable fun a : Fin 3 → Fin 4 → ℝ => ∏ j, tail d ε (a j) :=
    Integrable.fintype_prod fun _ => integrable_tail hd hd' h
  have hm : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  refine Integrable.comp_aemeasurable (f := Φ) (g := fun a => ∏ j, tail d ε (a j)) ?_
    hm.aemeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
  exact hF.smul_measure ENNReal.ofReal_ne_top

/-- Almost everywhere no vector vanishes. -/
theorem ae_form_ne : ∀ᵐ a, ∀ i, form i a ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  have h : LinearMap.ker (form i) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    have h1 := congrFun (LinearMap.congr_fun h ![1, 0, 1]) 0
    have h2 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 0
    fin_cases i <;> simp [form] at h1 h2
  exact measure_mono_null (fun a ha => by simpa using ha) (Measure.addHaar_submodule volume _ h)

/-! ### Power counting -/

theorem powers_eq (e : Fin 5 → ℝ) (a : Fin 3 → Fin 4 → ℝ) :
    powers (e 0) (e 1) (e 2) (e 3) (e 4) a = ∏ i, ‖form i a‖ ^ (-e i) := by
  simp [powers, Fin.prod_univ_five, form]

theorem powers_nonneg (α β γ s t : ℝ) (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ powers α β γ s t a := by
  unfold powers; positivity

theorem measurable_powers (α β γ s t : ℝ) : Measurable (powers α β γ s t) := by
  unfold powers; fun_prop

theorem norm_form_le (i : Fin 5) (a : Fin 3 → Fin 4 → ℝ) : ‖form i a‖ ≤ 2 * ‖a‖ := by
  have h := norm_le_pi_norm a
  have h0 := norm_nonneg a
  fin_cases i <;> simp only [form]
  · exact (h 0).trans (by linarith)
  · exact (h 1).trans (by linarith)
  · exact (h 2).trans (by linarith)
  · exact (norm_sub_le (a 1) (a 0)).trans (by linarith [h 0, h 1])
  · exact (norm_sub_le (a 2) (a 1)).trans (by linarith [h 1, h 2])

/-- The bound by the triples gives the integral. -/
theorem integrableOn_of_bound {d ε K : ℝ} (hd : 0 ≤ d) (hd' : d < 4) (h : 4 < d + ε)
    {f : (Fin 3 → Fin 4 → ℝ) → ℝ} (hf : Measurable f) {S : Set (Fin 3 → Fin 4 → ℝ)}
    (hS : MeasurableSet S) (hb : ∀ a ∈ S, (∀ i, form i a ≠ 0) →
      ‖f a‖ ≤ K * ∑ B, ∏ j, tail d ε (form (triple B j) a)) : IntegrableOn f S := by
  have hi := (integrable_finsetSum Finset.univ fun B _ =>
    integrable_triple hd hd' h B).const_mul K
  refine Integrable.mono' hi.integrableOn hf.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [ae_form_ne] with a ha haS using hb a haS ha

/-- Three factors of the scale make the triples integrable at infinity. -/
theorem scale_bound {d ε S : ℝ} (hε : 0 ≤ ε) (hS : 0 < S) (a : Fin 3 → Fin 4 → ℝ)
    (h : ∀ i, 1 + ‖form i a‖ ≤ 2 * S) : S ^ (-(3 * ε)) * ∑ B, ∏ j, ‖form (triple B j) a‖ ^ (-d) ≤
      2 ^ (3 * ε) * ∑ B, ∏ j, tail d ε (form (triple B j) a) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  have h1 : ∀ i, S ^ (-ε) ≤ 2 ^ ε * (1 + ‖form i a‖) ^ (-ε) := fun i => by
    calc S ^ (-ε) ≤ ((1 + ‖form i a‖) / 2) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [h i]) (by linarith)
      _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]
  have e1 : ∀ x : ℝ, 0 < x → ∀ r : ℝ, x ^ (3 * r) = ∏ _j : Fin 3, x ^ r := fun x hx r => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hx.le,
      mul_comm]
    norm_num
  rw [show -(3 * ε) = 3 * (-ε) by ring, e1 S hS, e1 2 two_pos, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  calc _ ≤ 2 ^ ε * (1 + ‖form (triple B j) a‖) ^ (-ε) * ‖form (triple B j) a‖ ^ (-d) :=
        mul_le_mul_of_nonneg_right (h1 _) (by positivity)
    _ = _ := by rw [tail]; ring

/-- **Power counting**, small momenta: every group of momenta which can vanish together. -/
theorem integrableOn_powers_small {α β γ s t : ℝ} (h0 : 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ s ∧ 0 ≤ t)
    (h1 : α < 4 ∧ β < 4 ∧ γ < 4 ∧ s < 4 ∧ t < 4)
    (h2 : α + β + s < 8 ∧ β + γ + t < 8 ∧ s + t < 8) (h3 : α + β + γ + s + t < 12) :
    IntegrableOn (powers α β γ s t) {a | ‖a‖ ≤ 1} := by
  obtain ⟨d, hd, hc⟩ : ∃ d < 4, Count d ![α, β, γ, s, t] := by
    refine ⟨max (max (max α β) (max γ (max s t))) (max (max ((α + β + s) / 2) ((β + γ + t) / 2))
      ((α + β + γ + s + t) / 3)), ?_, ?_⟩
    · simp only [max_lt_iff]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
    · set d := max (max (max α β) (max γ (max s t))) (max (max ((α + β + s) / 2)
        ((β + γ + t) / 2)) ((α + β + γ + s + t) / 3)) with hd
      have h := hd.ge
      simp only [max_le_iff] at h
      obtain ⟨⟨⟨a1, a2⟩, a3, a4, a5⟩, ⟨a6, a7⟩, a8⟩ := h
      refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
      · fin_cases i <;> simp [h0]
      · fin_cases i <;> simpa
      · simp; linarith
      · simp; linarith
      · simp [Fin.sum_univ_five]; linarith
  have hd0 : 0 ≤ d := (hc.nonneg 0).trans (hc.one 0)
  refine integrableOn_of_bound (ε := 5)
    (K := 2 ^ (3 * d - ∑ i, ![α, β, γ, s, t] i) * (2 ^ (3 * 5 : ℝ) * 2 ^ (3 * 5 : ℝ)))
    hd0 hd (by linarith)
    (measurable_powers α β γ s t) (measurableSet_le measurable_norm measurable_const)
    fun a (ha : ‖a‖ ≤ 1) hne => ?_
  have hle : ∀ i, ‖form i a‖ ≤ 2 := fun i => (norm_form_le i a).trans (by linarith)
  have hb := form_bound (n := fun i => ‖form i a‖) hc (fun i => norm_pos_iff.2 (hne i)) hle
  have hs := scale_bound (d := d) (ε := 5) (by norm_num) two_pos a fun i => by linarith [hle i]
  rw [Real.norm_of_nonneg (powers_nonneg _ _ _ _ _ a)]
  refine (powers_eq ![α, β, γ, s, t] a).trans_le (hb.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at hs
  rwa [mul_assoc]

/-- Large momenta where the vector `k` is large: its power is not needed for the counting. -/
theorem integrableOn_large_aux {d : ℝ} (hd : d < 4) {e : Fin 5 → ℝ} (k : Fin 5) (he : 0 ≤ e k)
    (hc : Count d (Function.update e k 0)) (h : 12 < ∑ i, e i) :
    IntegrableOn (powers (e 0) (e 1) (e 2) (e 3) (e 4)) {a | 1 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * ‖form k a‖} := by
  have hd0 : 0 ≤ d := (hc.nonneg 0).trans (hc.one 0)
  set ε := (∑ i, e i - 3 * d) / 3 with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  refine integrableOn_of_bound (ε := ε) (K := 4 ^ e k * 2 ^ (3 * ε)) hd0 hd
    (by rw [hε]; linarith) (measurable_powers _ _ _ _ _) ?_ ?_
  · exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm
        ((form k).continuous_of_finiteDimensional.measurable.norm.const_mul 2))
  rintro a ⟨ha, hk⟩ hne
  have hS : 0 < 2 * ‖a‖ := by linarith
  have hpos : ∀ i, 0 < ‖form i a‖ := fun i => norm_pos_iff.2 (hne i)
  have hb := form_bound (n := fun i => ‖form i a‖) hc hpos fun i => norm_form_le i a
  have hs := scale_bound (d := d) hε0 hS a fun i => by linarith [norm_form_le i a]
  have hsum : ∑ i, e i = e k + ∑ i, Function.update e k 0 i := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ k), zero_add, Finset.sdiff_singleton_eq_erase,
      Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hprod : ∏ i, ‖form i a‖ ^ (-e i) =
      ‖form k a‖ ^ (-e k) * ∏ i, ‖form i a‖ ^ (-Function.update e k 0 i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => ‖form i a‖ ^ (-Function.update e k 0 i))
        (Finset.mem_univ k)]
    simp only [Function.update_self, neg_zero, Real.rpow_zero, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hlast : ‖form k a‖ ^ (-e k) ≤ 4 ^ e k * (2 * ‖a‖) ^ (-e k) := by
    calc _ ≤ (2 * ‖a‖ / 4) ^ (-e k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
          rw [Real.div_rpow hS.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_inv_eq_mul, mul_comm]
  rw [Real.norm_of_nonneg (powers_nonneg _ _ _ _ _ a), powers_eq, hprod]
  calc _ ≤ 4 ^ e k * (2 * ‖a‖) ^ (-e k) * ((2 * ‖a‖) ^ (3 * d - ∑ i, Function.update e k 0 i) *
        ∑ B, ∏ j, ‖form (triple B j) a‖ ^ (-d)) :=
        mul_le_mul hlast hb (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
    _ = 4 ^ e k * ((2 * ‖a‖) ^ (-(3 * ε)) * ∑ B, ∏ j, ‖form (triple B j) a‖ ^ (-d)) := by
        rw [show -(3 * ε) = -e k + (3 * d - ∑ i, Function.update e k 0 i) by
          rw [hε, hsum]; ring, Real.rpow_add hS]
        ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- **Power counting**, large momenta. -/
theorem integrableOn_powers_large {α β γ s t : ℝ} (h0 : 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ s ∧ 0 ≤ t)
    (h1 : α < 4 ∧ β < 4 ∧ γ < 4 ∧ s < 4 ∧ t < 4)
    (h2 : α + β + s < 8 ∧ β + γ + t < 8 ∧ s + t < 8) (h3 : 12 < α + β + γ + s + t) :
    IntegrableOn (powers α β γ s t) {a | 1 ≤ ‖a‖} := by
  obtain ⟨d, hd, ⟨⟨a1, a2⟩, a3, a4, a5⟩, a6, a7⟩ : ∃ d < 4, ((α ≤ d ∧ β ≤ d) ∧ γ ≤ d ∧ s ≤ d ∧
      t ≤ d) ∧ (α + β + s) / 2 ≤ d ∧ (β + γ + t) / 2 ≤ d := by
    refine ⟨max (max (max α β) (max γ (max s t))) (max ((α + β + s) / 2) ((β + γ + t) / 2)),
      ?_, ?_⟩
    · simp only [max_lt_iff]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · simp only [← max_le_iff]; exact le_rfl
  obtain ⟨b1, b2, b3, b4, b5⟩ := h0
  have hd0 : 0 ≤ d := b1.trans a1
  have hsum : 12 < ∑ i, ![α, β, γ, s, t] i := by simpa [Fin.sum_univ_five] using h3
  have hcount : ∀ k : Fin 5, k = 0 ∨ k = 2 ∨ k = 3 →
      Count d (Function.update ![α, β, γ, s, t] k 0) := by
    rintro k (rfl | rfl | rfl)
    all_goals
      refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
      · fin_cases i <;> simp [Function.update, *]
      · fin_cases i <;> simp [Function.update, *]
      · simp [Function.update]; linarith
      · simp [Function.update]; linarith
      · simp [Function.update, Fin.sum_univ_five]; linarith
  have i0 := integrableOn_large_aux hd 0 b1 (hcount 0 (by simp)) hsum
  have i2 := integrableOn_large_aux hd 2 b3 (hcount 2 (by simp)) hsum
  have i3 := integrableOn_large_aux hd 3 b4 (hcount 3 (by simp)) hsum
  refine ((i0.union i2).union i3).mono_set fun a (ha : 1 ≤ ‖a‖) => ?_
  obtain ⟨j, hj⟩ : ∃ j, ‖a j‖ = ‖a‖ := by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖a j‖
    exact ⟨j, le_antisymm (norm_le_pi_norm a j) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj)⟩
  have h : ‖a‖ ≤ 2 * ‖a 0‖ ∨ ‖a‖ ≤ 2 * ‖a 2‖ ∨ ‖a‖ ≤ 2 * ‖a 1 - a 0‖ := by
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact .inl (by linarith [norm_nonneg a])
    · by_contra! hn
      have := norm_sub_norm_le (a 1) (a 0)
      linarith [hn.1, hn.2.2]
    · exact .inr (.inl (by linarith [norm_nonneg a]))
  rcases h with h | h | h
  · exact .inl (.inl ⟨ha, h⟩)
  · exact .inl (.inr ⟨ha, h⟩)
  · exact .inr ⟨ha, h⟩

/-! ### The majorant -/

/-- The product of powers with the exponents `e`. -/
noncomputable def mono (e : Fin 5 → ℝ) : (Fin 3 → Fin 4 → ℝ) → ℝ :=
  powers (e 0) (e 1) (e 2) (e 3) (e 4)

theorem mono_add (e e' : Fin 5 → ℝ) {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) :
    mono (e + e') a = mono e a * mono e' a := by
  simp only [mono, powers_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, neg_add, Real.rpow_add (norm_pos_iff.2 (h i))]

theorem mono_single (k : Fin 5) (r : ℝ) (a : Fin 3 → Fin 4 → ℝ) :
    mono (Pi.single k r) a = ‖form k a‖ ^ (-r) := by
  rw [mono, powers_eq, Finset.prod_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- The exponents of the photons, the lines and the softness, with one doubled line. -/
noncomputable def power (j : Fin 3) : Fin 5 → ℝ :=
  ![23 / 8, 1, 23 / 8, 2, 2] + Pi.single (j.castLE (by norm_num)) 1

theorem power_apply (j : Fin 3) (i : Fin 5) : power j i =
    (![23 / 8, 1, 23 / 8, 2, 2] : Fin 5 → ℝ) i + if i.val = j.val then 1 else 0 := by
  simp [power, Pi.single_apply, Fin.ext_iff]

theorem size_mul_soft {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) :
    size a * soft a = (1 + ‖a‖) ^ (-(1 / 4) : ℝ) * ∑ j, mono (power j) a := by
  have h0 : 0 < ‖a 0‖ := norm_pos_iff.2 (h 0)
  have h2 : 0 < ‖a 2‖ := norm_pos_iff.2 (h 2)
  have hR : 0 < 1 + ‖a‖ := by positivity
  have hs : soft a = ‖a 0‖ ^ (1 / 8 : ℝ) * ‖a 2‖ ^ (1 / 8 : ℝ) * (1 + ‖a‖) ^ (-(1 / 4) : ℝ) := by
    rw [soft, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow h0.le h2.le,
      ← Real.rpow_natCast_mul hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le]
    norm_num
  have hz : (‖a 0‖ ^ 2 * ‖a 1 - a 0‖ ^ 2 * ‖a 2 - a 1‖ ^ 2 * ‖a 2‖ ^ 2)⁻¹ *
      (‖a 0‖ * ‖a 1‖ * ‖a 2‖)⁻¹ * (‖a 0‖ ^ (1 / 8 : ℝ) * ‖a 2‖ ^ (1 / 8 : ℝ)) =
      mono ![23 / 8, 1, 23 / 8, 2, 2] a := by
    have e : ∀ x : ℝ, 0 < x → x ^ (-(23 / 8) : ℝ) = (x ^ 2)⁻¹ * x⁻¹ * x ^ (1 / 8 : ℝ) := by
      intro x hx
      rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le, ← Real.rpow_neg_one, ← Real.rpow_add hx,
        ← Real.rpow_add hx]
      norm_num
    have e2 : ∀ x : ℝ, 0 ≤ x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
      rw [Real.rpow_neg hx, Real.rpow_ofNat]
    change _ = ‖a 0‖ ^ (-(23 / 8) : ℝ) * ‖a 1‖ ^ (-1 : ℝ) * ‖a 2‖ ^ (-(23 / 8) : ℝ) *
      ‖a 1 - a 0‖ ^ (-2 : ℝ) * ‖a 2 - a 1‖ ^ (-2 : ℝ)
    rw [e _ h0, e _ h2, e2 _ (norm_nonneg _), e2 _ (norm_nonneg _), Real.rpow_neg_one]
    simp only [mul_inv]
    ring
  have hj : ∑ j, mono (power j) a = mono ![23 / 8, 1, 23 / 8, 2, 2] a * ∑ j, ‖a j‖⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [power, mono_add _ _ h, mono_single, Real.rpow_neg_one]
    fin_cases j <;> rfl
  rw [hj, ← hz, hs, size]
  ring

theorem mono_nonneg (e : Fin 5 → ℝ) (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ mono e a :=
  powers_nonneg _ _ _ _ _ a

theorem measurable_majorant : Measurable majorant := by
  unfold majorant size soft gain
  fun_prop

theorem majorant_nonneg (a : Fin 3 → Fin 4 → ℝ) : 0 ≤ majorant a := by
  unfold majorant size soft gain
  positivity

theorem majorant_small {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) :
    majorant a ≤ ∑ j, mono (power j) a := by
  have hs : 0 ≤ ∑ j, mono (power j) a := Finset.sum_nonneg fun j _ => mono_nonneg _ a
  rw [majorant, size_mul_soft h]
  have h1 : (1 + ‖a‖) ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg a]) (by norm_num)
  refine (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans ?_
  exact mul_le_of_le_one_left hs h1

/-- The exponents at large momenta: a part of the softness on `a₁` and the gain on one vector. -/
noncomputable def farPower (j : Fin 3) (k : Fin 5) : Fin 5 → ℝ :=
  power j + Pi.single 1 (1 / 4) + Pi.single k (1 / 16)

theorem farPower_apply (j : Fin 3) (k i : Fin 5) : farPower j k i =
    power j i + (if i.val = 1 then 1 / 4 else 0) + if i.val = k.val then 1 / 16 else 0 := by
  simp [farPower, Pi.single_apply, Fin.ext_iff]

theorem majorant_large {a : Fin 3 → Fin 4 → ℝ} (h : ∀ i, form i a ≠ 0) :
    majorant a ≤ ∑ j, ∑ k, mono (farPower j k) a := by
  have hs : 0 ≤ ∑ j, mono (power j) a := Finset.sum_nonneg fun j _ => mono_nonneg _ a
  have hp : 0 < ‖a 1‖ := norm_pos_iff.2 (h 1)
  have h1 : (1 + ‖a‖) ^ (-(1 / 4) : ℝ) ≤ ‖a 1‖ ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hp (by linarith [norm_le_pi_norm a 1]) (by norm_num)
  have h2 : gain a ≤ ∑ k, ‖form k a‖ ^ (-(1 / 16) : ℝ) := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_three, Fin.sum_univ_five]
    rfl
  have hg : 0 ≤ gain a := by unfold gain; positivity
  have h3 : ∑ j, ∑ k, mono (farPower j k) a = ‖a 1‖ ^ (-(1 / 4) : ℝ) * (∑ j, mono (power j) a) *
      ∑ k, ‖form k a‖ ^ (-(1 / 16) : ℝ) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [farPower, mono_add _ _ h, mono_add _ _ h, mono_single, mono_single, mul_comm (mono _ a),
      mul_assoc]
    rfl
  rw [majorant, size_mul_soft h, h3]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hs) h2 hg (by positivity)

theorem integrable_majorant : Integrable majorant := by
  have hm := measurable_majorant.aestronglyMeasurable (μ := volume)
  have i1 : IntegrableOn majorant {a | ‖a‖ ≤ 1} := by
    have hi : IntegrableOn (fun a => ∑ j, mono (power j) a) {a | ‖a‖ ≤ 1} := by
      refine integrable_finsetSum _ fun j _ => ?_
      refine integrableOn_powers_small ?_ ?_ ?_ ?_ <;>
        simp only [power_apply] <;> fin_cases j <;> norm_num
    refine Integrable.mono' hi hm.restrict (ae_restrict_of_ae ?_)
    filter_upwards [ae_form_ne] with a ha
    rw [Real.norm_of_nonneg (majorant_nonneg a)]
    exact majorant_small ha
  have i2 : IntegrableOn majorant {a | 1 ≤ ‖a‖} := by
    have hi : IntegrableOn (fun a => ∑ j, ∑ k, mono (farPower j k) a) {a | 1 ≤ ‖a‖} := by
      refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
      refine integrableOn_powers_large ?_ ?_ ?_ ?_ <;>
        simp only [farPower_apply, power_apply] <;> fin_cases j <;> fin_cases k <;> norm_num
    refine Integrable.mono' hi hm.restrict (ae_restrict_of_ae ?_)
    filter_upwards [ae_form_ne] with a ha
    rw [Real.norm_of_nonneg (majorant_nonneg a)]
    exact majorant_large ha
  rw [← integrableOn_univ]
  exact (i1.union i2).mono_set fun a _ => le_total ‖a‖ 1

end QED.FourLoop.InnerLight
