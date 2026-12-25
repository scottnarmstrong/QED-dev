/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The remainder estimate from its parts

`targetRem_of_parts`: the parts of `LblRemParts.lean` imply `TargetRem`. For each of the twelve
terms, the integral over `t` is estimated by `PartPair` (or `PartPairFree` for the ninth term) with
the data of `PartCoef` and `PartLoopBound`, and then the integral over `Q₁, Q₂` by `PartMomOne` or
`PartMomThree`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The loop functions as integrals over the triangle -/

theorem thirdSq_nonneg {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) :
    0 ≤ thirdSq Q₁ Q₂ t :=
  (sq_nonneg _).trans (sq_sub_le_thirdSq h1 h2 ht)

theorem volume_feynTri_lt_top : volume feynTri < ⊤ := by
  refine (measure_mono (t := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ?_).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  rintro p ⟨h1, h2, h3⟩
  exact ⟨⟨h1.le, by linarith⟩, ⟨h2.le, by linarith⟩⟩

theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans ((one_mul b).trans_le hb)

theorem abs_loop_kinds_le {s₁ s₂ s₃ x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) :
    |loopP s₁ s₂ s₃ x y| ≤ 200 ∧ |loopQ s₁ s₂ s₃ x y| ≤ 200 ∧ |loopR s₁ s₂ s₃ x y| ≤ 200 ∧
      |loopS s₁ s₂ s₃ x y| ≤ 200 ∧ |loopT s₁ s₂ s₃ x y| ≤ 200 ∧ |loopU s₁ s₂ s₃ x y| ≤ 200 := by
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hz1 : 1 - x - y ≤ 1 := by linarith
  have a1 := one_le_denA h1 h3 h2 hx hy hz
  have a2 := one_le_denA h3 h1 h2 hx hy hz
  have b1 := one_le_denB h3 h2 hx hy hz
  have b2 := one_le_denB h1 h2 hx hy hz
  have m1 : x * y ≤ 1 := mul_le_one_aux hx1 hy hy1
  have m2 : x * (1 - x - y) ≤ 1 := mul_le_one_aux hx1 hz hz1
  have m3 : y * (1 - x - y) ≤ 1 := mul_le_one_aux hy1 hz hz1
  have p1 : 0 ≤ x * y := mul_nonneg hx hy
  have p2 : 0 ≤ x * (1 - x - y) := mul_nonneg hx hz
  have p3 : 0 ≤ y * (1 - x - y) := mul_nonneg hy hz
  have key : ∀ {n D c : ℝ}, 0 ≤ n → n ≤ c → 1 ≤ D → n * D⁻¹ ≤ c := fun h0 hn hD =>
    (mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ hD)).trans hn
  refine ⟨(abs_loopP_le h1 h2 h3 hx hy hz).trans ?_, (abs_loopQ_le h1 h2 h3 hx hy hz).trans ?_,
    (abs_loopR_le h1 h2 h3 hx hy hz).trans ?_, (abs_loopS_le h1 h2 h3 hx hy hz).trans ?_,
    (abs_loopT_le h1 h2 h3 hx hy hz).trans ?_, (abs_loopU_le h1 h2 h3 hx hy hz).trans ?_⟩
  · have k1 := key (c := 16) (by positivity) (by linarith) (one_le_pow₀ a1 (n := 2))
      (n := 16 * (x * (1 - x - y)))
    have k2 := key (c := 16) (by positivity) (by linarith) (one_le_mul_of_one_le_of_one_le a1 b1)
      (n := 16 * (x * y))
    linarith
  · have k1 := key (c := 128) (by nlinarith) (by nlinarith) (one_le_pow₀ a2 (n := 2))
      (n := 64 * ((x + y) * (1 - x - y)))
    have k2 := key (c := 32) (by positivity) (by linarith) (one_le_mul_of_one_le_of_one_le a2 b2)
      (n := 32 * (x * y))
    linarith
  · refine (key (c := 64) (by positivity) ?_ (one_le_pow₀ a1)).trans (by norm_num)
    have : x * y ^ 2 * (1 - x - y) = (x * y) * (y * (1 - x - y)) := by ring
    rw [this]
    linarith [mul_le_one_aux m1 p3 m3]
  · refine (key (c := 32) (by positivity) ?_
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a2) b2)).trans (by norm_num)
    have : x ^ 2 * y ^ 2 = (x * y) * (x * y) := by ring
    rw [this]
    linarith [mul_le_one_aux m1 p1 m1]
  · have q0 : 0 ≤ y * (x + (1 - x - y)) + x * (1 - x - y) := by positivity
    have q1 : y * (x + (1 - x - y)) + x * (1 - x - y) ≤ 3 := by linarith
    have q2 : x * y * (1 - x - y) ≤ 1 := mul_le_one_aux m1 hz hz1
    refine (key (c := 192) (by positivity) ?_ (one_le_pow₀ a1)).trans (by norm_num)
    nlinarith [mul_le_mul q2 q1 q0 zero_le_one]
  · have q2 : x * y * (1 - x - y) ≤ 1 := mul_le_one_aux m1 hz hz1
    have k1 := key (c := 16) (n := 16 * (x * y * (1 - x - y))) (by positivity) (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a2 (n := 2)) b2)
    have k2 := key (c := 16) (n := 16 * (x * y * (1 - x - y))) (by positivity) (by linarith)
      (one_le_mul_of_one_le_of_one_le a2 (one_le_pow₀ b2 (n := 2)))
    linarith

theorem abs_loopInt_le {s₁ s₂ s₃ x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) (i : Fin 12) :
    |loopInt s₁ s₂ s₃ x y i| ≤ 200 := by
  have a := abs_loop_kinds_le h1 h2 h3 hx hy hz
  have b := abs_loop_kinds_le h1 h3 h2 hx hy hz
  have c := abs_loop_kinds_le h3 h1 h2 hx hy hz
  have d := abs_loop_kinds_le h3 h2 h1 hx hy hz
  fin_cases i
  · exact a.1
  · exact b.1
  · exact a.2.1
  · exact b.2.1
  · exact a.2.2.1
  · exact c.2.2.1
  · exact b.2.2.1
  · exact d.2.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2.1
  · exact (abs_neg _).trans_le b.2.2.2.2.2
  · exact a.2.2.2.2.2

/-- The loop function as an integral over the triangle. -/
noncomputable def loopTri (Q₁ Q₂ t : ℝ) (i : Fin 12) : ℝ :=
  ∫ p in feynTri, loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i

theorem measurable_loopInt_angle (Q₁ Q₂ : ℝ) (i : Fin 12) : Measurable fun q : ℝ × ℝ × ℝ =>
    loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ q.1) q.2.1 q.2.2 i :=
  (measurable_loopInt i).comp
    (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => ((Q₁, Q₂, q.1), q.2))

theorem integrableOn_loopInt {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t)
    (i : Fin 12) :
    IntegrableOn (fun p : ℝ × ℝ => loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i)
      feynTri := by
  refine IntegrableOn.of_bound volume_feynTri_lt_top
    ((measurable_loopInt_angle Q₁ Q₂ i).comp measurable_prodMk_left).aestronglyMeasurable 200 ?_
  refine ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_
  have := hp.2.2
  exact abs_loopInt_le (sq_nonneg _) (sq_nonneg _) (thirdSq_nonneg h1 h2 ht) hp.1.le hp.2.1.le
    (by linarith) i

theorem loopFun_eq_loopTri {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t)
    (i : Fin 12) : loopFun Q₁ Q₂ t i = loopTri Q₁ Q₂ t i :=
  (setIntegral_feynTri (integrableOn_loopInt h1 h2 ht i)).symm

theorem measurable_loopTri (Q₁ Q₂ : ℝ) (i : Fin 12) :
    Measurable fun t => loopTri Q₁ Q₂ t i :=
  ((measurable_loopInt_angle Q₁ Q₂ i).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict feynTri)).measurable

/-! ### The integral over the angle for one term -/

/-- One term of `lblMaster m - lblLead m²`. -/
noncomputable def remTerm (m : ℝ) (i : Fin 12) (q : ℝ × ℝ × ℝ) : ℝ :=
  weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i -
    m ^ 2 * (weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i)

/-- The numerator of the remainder kernel, written with the kernels. -/
noncomputable def remNum (m Q₁ Q₂ t : ℝ) (i : Fin 12) : ℝ :=
  Q₁ ^ 3 * Q₂ ^ 3 * (kernel Q₁ Q₂ t m i / m ^ 2 - leadKernel Q₁ Q₂ t i) * denom Q₁ Q₂ t i

theorem denom_cases (i : Fin 12) : (i ≠ 8 ∧ ∀ Q₁ Q₂ t, denom Q₁ Q₂ t i = thirdSq Q₁ Q₂ t) ∨
    (i = 8 ∧ ∀ Q₁ Q₂ t, denom Q₁ Q₂ t i = 1) := by
  fin_cases i <;> first
    | exact Or.inl ⟨by decide, fun _ _ _ => rfl⟩
    | exact Or.inr ⟨rfl, fun _ _ _ => rfl⟩

theorem denom_ne_zero {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1) (i : Fin 12) :
    denom Q₁ Q₂ t i ≠ 0 := by
  rcases denom_cases i with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
    exact (third_pos h1 h2 ht).ne'
  · rw [h]
    exact one_ne_zero

theorem measurable_third {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Measurable fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (Q₁ Q₂ : ℝ) :
    Measurable fun t => F Q₁ Q₂ t :=
  hF.comp (by fun_prop : Measurable fun t : ℝ => (Q₁, Q₂, t))

theorem measurable_remNum (m Q₁ Q₂ : ℝ) (i : Fin 12) : Measurable fun t => remNum m Q₁ Q₂ t i := by
  have hk : Measurable fun t => kernel Q₁ Q₂ t m i :=
    measurable_third (F := fun a b c => kernel a b c m i) (measurable_kernel m i) Q₁ Q₂
  have hl : Measurable fun t => leadKernel Q₁ Q₂ t i :=
    measurable_third (F := fun a b c => leadKernel a b c i) (measurable_leadKernel i) Q₁ Q₂
  have hd : Measurable fun t => denom Q₁ Q₂ t i := by
    rcases denom_cases i with ⟨-, h⟩ | ⟨-, h⟩
    · simp only [h]
      unfold thirdSq
      fun_prop
    · simp only [h]
      fun_prop
  unfold remNum
  fun_prop

theorem remNum_eq {m Q₁ Q₂ t : ℝ} (hm : 0 < m) (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1)
    (i : Fin 12) : remNum m Q₁ Q₂ t i =
      numer (shrink Q₁ m) (shrink Q₂ m) (angleZ Q₁ Q₂ m) (angleRem Q₁ Q₂ t m) t Q₁ Q₂ i -
        numer 1 1 0 0 t Q₁ Q₂ i := by
  have hd := denom_ne_zero h1 h2 ht i
  have e : remNum m Q₁ Q₂ t i = (Q₁ ^ 3 * Q₂ ^ 3 * kernel Q₁ Q₂ t m i / m ^ 2 -
      Q₁ ^ 3 * Q₂ ^ 3 * leadKernel Q₁ Q₂ t i) * denom Q₁ Q₂ t i := by unfold remNum; ring
  rw [e, kernel_eq_numer h1 h2 hm ht, leadKernel_eq_numer h1 h2 ht]
  field_simp

theorem remTerm_eq {m Q₁ Q₂ t : ℝ} (hm : 0 < m) (h1 : 0 < Q₁) (h2 : 0 < Q₂) (h3 : -1 < t)
    (h4 : t < 1) (i : Fin 12) : remTerm m i (Q₁, Q₂, t) =
      m ^ 2 * (√(1 - t ^ 2) * (remNum m Q₁ Q₂ t i / denom Q₁ Q₂ t i) * loopTri Q₁ Q₂ t i) := by
  have hd := denom_ne_zero h1 h2 (sq_lt_one_of_mem h3 h4) i
  unfold remTerm remNum weight
  simp only
  rw [loopFun_eq_loopTri h1 h2 h3, mul_div_cancel_right₀ _ hd]
  field_simp

theorem massCut_nonneg (Q : ℝ) : 0 ≤ massCut Q := by unfold massCut; positivity

theorem one_sub_shrink_le_massCut {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m) (hm' : m ≤ 1 / 200) :
    1 - shrink Q m ≤ massCut Q := by
  refine (one_sub_shrink_le hQ hm).trans ?_
  unfold massCut
  have : m ^ 2 ≤ 1 / 40000 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg Q]

theorem max_sq_ge {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    Q₁ ^ 2 ≤ max Q₁ Q₂ ^ 2 ∧ Q₂ ^ 2 ≤ max Q₁ Q₂ ^ 2 :=
  ⟨by gcongr; exact le_max_left _ _, by gcongr; exact le_max_right _ _⟩

theorem loopLip_nonneg (i : Fin 12) : 0 ≤ loopLip i := by
  fin_cases i <;> norm_num [loopLip]

theorem loopMaj_nonneg {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) {i : Fin 12} (hL : PartLoopBound i) :
    0 ≤ loopMaj Q₁ Q₂ i :=
  (abs_nonneg _).trans ((hL Q₁ Q₂ h1 h2).1 0 ⟨by norm_num, by norm_num⟩)

/-- The data of one term in the form needed for the pairing lemma. -/
theorem exists_pairData {m : ℝ} (hm : 0 < m) {i : Fin 12} (hB : PartCoef i) (hL : PartLoopBound i)
    {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) : ∃ g h r : ℝ → ℝ,
    PairData Q₁ Q₂ (loopMaj Q₁ Q₂ i) (loopLip i) (coefMa i) (coefMb i)
      (max Q₁ Q₂ ^ (2 * halfDeg i - 2) *
        ((1 - shrink Q₁ m) * (coefLa i * (Q₁ * Q₂) + coefOa i * Q₁ ^ 2) +
          (1 - shrink Q₂ m) * (coefLb i * (Q₁ * Q₂) + coefOb i * Q₂ ^ 2)))
      (fun t => loopTri Q₁ Q₂ t i) g h r ∧
    ∀ t, remNum m Q₁ Q₂ t i = (1 - shrink Q₁ m) * g t * Q₂ ^ (2 * halfDeg i) +
      (1 - shrink Q₂ m) * h t * Q₁ ^ (2 * halfDeg i) + r t := by
  obtain ⟨g, h, mg, mh, og, oh, H⟩ := hB
  have hA : shrink Q₁ m ∈ Icc (0 : ℝ) 1 := ⟨(shrink_pos _ _).le, (shrink_lt_one h1 hm).le⟩
  have hB' : shrink Q₂ m ∈ Icc (0 : ℝ) 1 := ⟨(shrink_pos _ _).le, (shrink_lt_one h2 hm).le⟩
  have key := fun t (ht : t ∈ Ioo (-1 : ℝ) 1) =>
    H (shrink Q₁ m) (shrink Q₂ m) (angleZ Q₁ Q₂ m) (angleRem Q₁ Q₂ t m) t Q₁ Q₂ hA hB'
      (angleZ_pos h1 h2 hm).le (angleZ_sq h1 h2 hm)
      (abs_le.1 (abs_angleRem_le h1 h2 hm (sq_lt_one_of_mem ht.1 ht.2))) ⟨ht.1.le, ht.2.le⟩ h1 h2
  have L := hL Q₁ Q₂ h1 h2
  refine ⟨g (shrink Q₁ m), h (shrink Q₂ m), fun t => remNum m Q₁ Q₂ t i -
    ((1 - shrink Q₁ m) * g (shrink Q₁ m) t * Q₂ ^ (2 * halfDeg i) +
      (1 - shrink Q₂ m) * h (shrink Q₂ m) t * Q₁ ^ (2 * halfDeg i)), ?_, fun t => by ring⟩
  refine ⟨h1, h2, loopLip_nonneg i, measurable_loopTri Q₁ Q₂ i, mg _, mh _, ?_, og _, oh _, ?_, ?_,
    fun t ht => (key t ht).1, fun t ht => (key t ht).2.1, ?_⟩
  · have a := measurable_remNum m Q₁ Q₂ i
    have b := mg (shrink Q₁ m)
    have c := mh (shrink Q₂ m)
    fun_prop
  · intro t ht
    rw [← loopFun_eq_loopTri h1 h2 ht.1]
    exact L.1 t ht
  · intro t ht
    rw [← loopFun_eq_loopTri h1 h2 (by linarith [ht.1]),
      ← loopFun_eq_loopTri h1 h2 (by linarith [ht.2])]
    exact L.2 t ht
  · intro t ht
    rw [remNum_eq hm h1 h2 (sq_lt_one_of_mem ht.1 ht.2)]
    exact (key t ht).2.2

theorem integral_remTerm_eq {m Q₁ Q₂ : ℝ} (hm : 0 < m) (h1 : 0 < Q₁) (h2 : 0 < Q₂) (i : Fin 12) :
    ∫ t in Ioo (-1 : ℝ) 1, remTerm m i (Q₁, Q₂, t) = m ^ 2 * ∫ t in Ioo (-1 : ℝ) 1,
      √(1 - t ^ 2) * (remNum m Q₁ Q₂ t i / denom Q₁ Q₂ t i) * loopTri Q₁ Q₂ t i := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => remTerm_eq hm h1 h2 ht.1 ht.2 i

theorem coef_nonneg (i : Fin 12) : 0 ≤ coefMa i ∧ 0 ≤ coefMb i ∧ 0 ≤ coefLa i ∧ 0 ≤ coefLb i ∧
    0 ≤ coefOa i ∧ 0 ≤ coefOb i := by
  fin_cases i <;> norm_num [coefMa, coefMb, coefLa, coefLb, coefOa, coefOb]

theorem momWeight_mono_of_le {la lb oa ob Q₁ Q₂ α β : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hoa : 0 ≤ oa) (hob : 0 ≤ ob) (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ha : α ≤ massCut Q₁)
    (hb : β ≤ massCut Q₂) :
    α * (la * (Q₁ * Q₂) + oa * Q₁ ^ 2) + β * (lb * (Q₁ * Q₂) + ob * Q₂ ^ 2) ≤
      momWeight la lb oa ob Q₁ Q₂ := by
  unfold momWeight
  gcongr

/-- Terms 1 to 4. -/
theorem abs_integral_remTerm_one (hA : PartPair) {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1 / 200)
    {i : Fin 12} (hB : PartCoef i) (hL : PartLoopBound i) (hd : halfDeg i = 1) (hi : i ≠ 8)
    {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |∫ t in Ioo (-1 : ℝ) 1, remTerm m i (Q₁, Q₂, t)| ≤ m ^ 2 * (Real.pi / 2 *
      (momWeight (coefLa i + (2 + 0.85 * loopLip i) * coefMa i)
        (coefLb i + (2 + 0.85 * loopLip i) * coefMb i) (coefOa i + coefMa i) (coefOb i + coefMb i)
        Q₁ Q₂ / max Q₁ Q₂ ^ 2 * loopMaj Q₁ Q₂ i)) := by
  obtain ⟨g, h, r, D, E⟩ := exists_pairData hm hB hL h1 h2
  have hS : ∀ t, denom Q₁ Q₂ t i = thirdSq Q₁ Q₂ t := by
    rcases denom_cases i with ⟨-, h⟩ | ⟨h, -⟩
    · exact fun t => h _ _ t
    · exact absurd h hi
  have a0 : 0 ≤ 1 - shrink Q₁ m := by linarith [shrink_lt_one h1 hm]
  have b0 : 0 ≤ 1 - shrink Q₂ m := by linarith [shrink_lt_one h2 hm]
  have k := hA _ _ _ _ _ _ _ (1 - shrink Q₁ m) (1 - shrink Q₂ m) _ _ _ _ D a0 b0
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := coef_nonneg i
  have nk := loopLip_nonneg i
  have nG := loopMaj_nonneg h1 h2 hL
  have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left h1
  rw [integral_remTerm_eq hm h1 h2, abs_mul, abs_of_nonneg (sq_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
  simp only [E, hS]
  simp only [hd] at k ⊢
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have w := momWeight_mono_of_le (la := coefLa i + (2 + 0.85 * loopLip i) * coefMa i)
    (lb := coefLb i + (2 + 0.85 * loopLip i) * coefMb i) (oa := coefOa i + coefMa i)
    (ob := coefOb i + coefMb i) (by positivity) (by positivity) (by positivity) (by positivity)
    h1 h2 (one_sub_shrink_le_massCut h1 hm hm') (one_sub_shrink_le_massCut h2 hm hm')
  have w' := mul_le_mul_of_nonneg_left w
    (by positivity : 0 ≤ loopMaj Q₁ Q₂ i / max Q₁ Q₂ ^ 2)
  have p0 : max Q₁ Q₂ ^ (2 * 1 - 2) = 1 := pow_zero _
  rw [p0]
  refine (le_of_eq ?_).trans (w'.trans (le_of_eq ?_)) <;> ring

/-- Terms 5 to 8 and 10 to 12. -/
theorem abs_integral_remTerm_two (hA : PartPair) {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1 / 200)
    {i : Fin 12} (hB : PartCoef i) (hL : PartLoopBound i) (hd : halfDeg i = 2) (hi : i ≠ 8)
    {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |∫ t in Ioo (-1 : ℝ) 1, remTerm m i (Q₁, Q₂, t)| ≤ m ^ 2 * (Real.pi / 2 *
      (momWeight (coefLa i + (2 + 0.85 * loopLip i) * coefMa i)
        (coefLb i + (2 + 0.85 * loopLip i) * coefMb i) (coefOa i + coefMa i) (coefOb i + coefMb i)
        Q₁ Q₂ * loopMaj Q₁ Q₂ i)) := by
  obtain ⟨g, h, r, D, E⟩ := exists_pairData hm hB hL h1 h2
  have hS : ∀ t, denom Q₁ Q₂ t i = thirdSq Q₁ Q₂ t := by
    rcases denom_cases i with ⟨-, h⟩ | ⟨h, -⟩
    · exact fun t => h _ _ t
    · exact absurd h hi
  have a0 : 0 ≤ 1 - shrink Q₁ m := by linarith [shrink_lt_one h1 hm]
  have b0 : 0 ≤ 1 - shrink Q₂ m := by linarith [shrink_lt_one h2 hm]
  have k := hA _ _ _ _ _ _ _ ((1 - shrink Q₁ m) * Q₂ ^ 2) ((1 - shrink Q₂ m) * Q₁ ^ 2)
    _ _ _ _ D (by positivity) (by positivity)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := coef_nonneg i
  have nk := loopLip_nonneg i
  have nG := loopMaj_nonneg h1 h2 hL
  have hM : 0 < max Q₁ Q₂ := lt_max_of_lt_left h1
  have M1 := (max_sq_ge h1 h2).1
  have M2 := (max_sq_ge h1 h2).2
  rw [integral_remTerm_eq hm h1 h2, abs_mul, abs_of_nonneg (sq_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
  have E' : ∀ t, remNum m Q₁ Q₂ t i = (1 - shrink Q₁ m) * Q₂ ^ 2 * g t * Q₂ ^ 2 +
      (1 - shrink Q₂ m) * Q₁ ^ 2 * h t * Q₁ ^ 2 + r t := by
    intro t
    rw [E, hd]
    ring
  simp only [E', hS]
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have w := momWeight_mono_of_le (la := coefLa i + (2 + 0.85 * loopLip i) * coefMa i)
    (lb := coefLb i + (2 + 0.85 * loopLip i) * coefMb i) (oa := coefOa i + coefMa i)
    (ob := coefOb i + coefMb i) (by positivity) (by positivity) (by positivity) (by positivity)
    h1 h2 (one_sub_shrink_le_massCut h1 hm hm') (one_sub_shrink_le_massCut h2 hm hm')
  have w' := mul_le_mul_of_nonneg_left w nG
  rw [mul_comm (momWeight _ _ _ _ _ _)]
  refine le_trans ?_ w'
  have p2 : max Q₁ Q₂ ^ (2 * halfDeg i - 2) = max Q₁ Q₂ ^ 2 := by rw [hd]
  rw [p2]
  have x1 : (1 - shrink Q₁ m) * Q₂ ^ 2 * coefMa i *
      ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₁ ^ 2) ≤
      max Q₁ Q₂ ^ 2 * ((1 - shrink Q₁ m) * coefMa i *
        ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₁ ^ 2)) := by
    have := mul_le_mul_of_nonneg_right M2 (by positivity : 0 ≤ (1 - shrink Q₁ m) * coefMa i *
        ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₁ ^ 2))
    linarith
  have x2 : (1 - shrink Q₂ m) * Q₁ ^ 2 * coefMb i *
      ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₂ ^ 2) ≤
      max Q₁ Q₂ ^ 2 * ((1 - shrink Q₂ m) * coefMb i *
        ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₂ ^ 2)) := by
    have := mul_le_mul_of_nonneg_right M1 (by positivity : 0 ≤ (1 - shrink Q₂ m) * coefMb i *
        ((2 + 0.85 * loopLip i) * (Q₁ * Q₂) + Q₂ ^ 2))
    linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add x1 x2) le_rfl)
    (by positivity)).trans (le_of_eq ?_)
  generalize max Q₁ Q₂ = M at *
  field_simp
  ring

/-- Term 9. -/
theorem abs_integral_remTerm_nine (hA : PartPairFree) {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1 / 200)
    (hB : PartCoef 8) (hL : PartLoopBound 8) {Q₁ Q₂ : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) :
    |∫ t in Ioo (-1 : ℝ) 1, remTerm m 8 (Q₁, Q₂, t)| ≤ m ^ 2 * (Real.pi / 2 *
      (momWeight (coefLa 8 + 0.85 * loopLip 8 * coefMa 8)
        (coefLb 8 + 0.85 * loopLip 8 * coefMb 8) (coefOa 8) (coefOb 8)
        Q₁ Q₂ * loopMaj Q₁ Q₂ 8)) := by
  obtain ⟨g, h, r, D, E⟩ := exists_pairData hm hB hL h1 h2
  have hS : ∀ t, denom Q₁ Q₂ t 8 = 1 := fun t => rfl
  have hd : halfDeg 8 = 1 := rfl
  have a0 : 0 ≤ 1 - shrink Q₁ m := by linarith [shrink_lt_one h1 hm]
  have b0 : 0 ≤ 1 - shrink Q₂ m := by linarith [shrink_lt_one h2 hm]
  have k := hA _ _ _ _ _ _ _ (1 - shrink Q₁ m) (1 - shrink Q₂ m) _ _ _ _ D a0 b0
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := coef_nonneg 8
  have nk := loopLip_nonneg 8
  have nG := loopMaj_nonneg h1 h2 hL
  rw [integral_remTerm_eq hm h1 h2, abs_mul, abs_of_nonneg (sq_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
  simp only [E, hS, div_one]
  simp only [hd] at k ⊢
  refine k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have w := momWeight_mono_of_le (la := coefLa 8 + 0.85 * loopLip 8 * coefMa 8)
    (lb := coefLb 8 + 0.85 * loopLip 8 * coefMb 8) (oa := coefOa 8)
    (ob := coefOb 8) (by positivity) (by positivity) (by positivity) (by positivity)
    h1 h2 (one_sub_shrink_le_massCut h1 hm hm') (one_sub_shrink_le_massCut h2 hm hm')
  have w' := mul_le_mul_of_nonneg_left w nG
  have p0 : max Q₁ Q₂ ^ (2 * 1 - 2) = 1 := pow_zero _
  rw [p0]
  refine (le_of_eq ?_).trans (w'.trans (le_of_eq ?_)) <;> ring

/-! ### The momentum integrals -/

theorem integrableOn_remTerm {m : ℝ} (hm : 0 < m) (i : Fin 12) :
    IntegrableOn (remTerm m i) domain :=
  (integrableOn_kernel_mul_loopFun hm i).sub
    ((integrableOn_leadKernel_mul_loopFun i).const_mul (m ^ 2))

/-- From a bound of the integral over the angle to a bound of the whole integral. -/
theorem abs_setIntegral_domain_le {f : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f domain)
    {H : ℝ × ℝ → ℝ} (hH : IntegrableOn H (Ioi 0 ×ˢ Ioi 0))
    (h : ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → |∫ t in Ioo (-1 : ℝ) 1, f (Q₁, Q₂, t)| ≤ H (Q₁, Q₂)) :
    |∫ q in domain, f q| ≤ ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H q := by
  have hp := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have he := (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).measurableEmbedding
  have hs : (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) ⁻¹' domain =
      (Ioi 0 ×ˢ Ioi 0) ×ˢ Ioo (-1) 1 := by
    ext ⟨⟨a, b⟩, c⟩
    simp [domain, MeasurableEquiv.prodAssoc, and_assoc]
  have hi : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2, q.2))
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ Ioo (-1) 1) := by
    have := (hp.integrableOn_comp_preimage he (f := f) (s := domain)).2 hf
    rwa [hs] at this
  have e : ∫ q in domain, f q = ∫ q in (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ Ioo (-1 : ℝ) 1,
      f (q.1.1, q.1.2, q.2) := by
    rw [← hp.setIntegral_preimage_emb he f domain, hs]
    rfl
  rw [e, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  refine norm_integral_le_of_norm_le (f := fun q : ℝ × ℝ => ∫ t in Ioo (-1 : ℝ) 1,
    f (q.1, q.2, t)) hH ?_
  exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun q hq =>
    h q.1 q.2 hq.1 hq.2

/-- The value of the bound of `PartMomOne`, in units of `1/40000`. -/
noncomputable def valOne (F K₁ K₂ la lb oa ob : ℝ) : ℝ :=
  F * (24 * (la + lb) + 14.3 * (oa + ob)) + K₂ * (3.9 * la + 0.28 * lb + 0.55 * (oa + ob)) +
    K₁ * (0.28 * la + 3.9 * lb + 0.55 * (oa + ob))

/-- The value of the bound of `PartMomThree`, in units of `1/40000`. -/
noncomputable def valThree (F K₁ K₂ la lb oa ob : ℝ) : ℝ :=
  F * (34 * (la + lb) + 10 * (oa + ob)) + K₂ * (2.75 * la + 0.19 * lb + 0.37 * (oa + ob)) +
    K₁ * (0.19 * la + 2.75 * lb + 0.37 * (oa + ob))

/-- The bounds of the twelve terms, in units of `π m² / 80000`. -/
noncomputable def termVal (i : Fin 12) : ℝ :=
  if i = 8 then
    valThree (loopCap 8) (loopDecOne 8) (loopDecTwo 8) (coefLa 8 + 0.85 * loopLip 8 * coefMa 8)
      (coefLb 8 + 0.85 * loopLip 8 * coefMb 8) (coefOa 8) (coefOb 8)
  else (if halfDeg i = 1 then valOne else valThree) (loopCap i) (loopDecOne i) (loopDecTwo i)
    (coefLa i + (2 + 0.85 * loopLip i) * coefMa i) (coefLb i + (2 + 0.85 * loopLip i) * coefMb i)
    (coefOa i + coefMa i) (coefOb i + coefMb i)

theorem loopConst_nonneg (i : Fin 12) :
    0 ≤ loopCap i ∧ 0 ≤ loopDecOne i ∧ 0 ≤ loopDecTwo i := by
  fin_cases i <;> norm_num [loopCap, loopDecOne, loopDecTwo]

theorem halfDeg_cases (i : Fin 12) : i = 8 ∨ (i ≠ 8 ∧ halfDeg i = 1 ∧ loopPow i = 1) ∨
    (i ≠ 8 ∧ halfDeg i = 2 ∧ loopPow i = 3) := by
  fin_cases i <;> decide

theorem abs_integral_term_le (hA : PartPair) (hA' : PartPairFree) (hL : ∀ i, PartLoopBound i)
    (h1 : PartMomOne) (h3 : PartMomThree) (hB : ∀ i, PartCoef i) {m : ℝ} (hm : 0 < m)
    (hm' : m ≤ 1 / 200) (i : Fin 12) :
    |∫ q in domain, remTerm m i q| ≤ m ^ 2 * (Real.pi / 2 * (1 / 40000 * termVal i)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := coef_nonneg i
  obtain ⟨c1, c2, c3⟩ := loopConst_nonneg i
  have nk := loopLip_nonneg i
  have hi := integrableOn_remTerm hm i
  have fin : ∀ {H : ℝ × ℝ → ℝ} {v : ℝ}, IntegrableOn H (Ioi 0 ×ˢ Ioi 0) →
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), H q ≤ v → (∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ →
        |∫ t in Ioo (-1 : ℝ) 1, remTerm m i (Q₁, Q₂, t)| ≤
          m ^ 2 * (Real.pi / 2 * H (Q₁, Q₂))) →
      |∫ q in domain, remTerm m i q| ≤ m ^ 2 * (Real.pi / 2 * v) := by
    intro H v hH hv h
    refine (abs_setIntegral_domain_le hi ((hH.const_mul _).const_mul _) h).trans ?_
    rw [integral_const_mul, integral_const_mul]
    gcongr
  rcases halfDeg_cases i with rfl | ⟨hi8, hd, hp⟩ | ⟨hi8, hd, hp⟩
  · have M := h3 (loopCap 8) (loopDecOne 8) (loopDecTwo 8)
      (coefLa 8 + 0.85 * loopLip 8 * coefMa 8) (coefLb 8 + 0.85 * loopLip 8 * coefMb 8)
      (coefOa 8) (coefOb 8) c1 c2 c3 (by positivity) (by positivity) n5 n6
    refine fin M.1 M.2 fun Q₁ Q₂ q1 q2 => ?_
    exact abs_integral_remTerm_nine hA' hm hm' (hB 8) (hL 8) q1 q2
  · have M := h1 (loopCap i) (loopDecOne i) (loopDecTwo i)
      (coefLa i + (2 + 0.85 * loopLip i) * coefMa i) (coefLb i + (2 + 0.85 * loopLip i) * coefMb i)
      (coefOa i + coefMa i) (coefOb i + coefMb i) c1 c2 c3 (by positivity) (by positivity)
      (by positivity) (by positivity)
    unfold termVal
    rw [ite_eq_right hi8, ite_eq_left hd]
    refine fin M.1 M.2 fun Q₁ Q₂ q1 q2 => ?_
    have := abs_integral_remTerm_one hA hm hm' (hB i) (hL i) hd hi8 q1 q2
    unfold loopMaj at this
    rwa [hp] at this
  · have M := h3 (loopCap i) (loopDecOne i) (loopDecTwo i)
      (coefLa i + (2 + 0.85 * loopLip i) * coefMa i) (coefLb i + (2 + 0.85 * loopLip i) * coefMb i)
      (coefOa i + coefMa i) (coefOb i + coefMb i) c1 c2 c3 (by positivity) (by positivity)
      (by positivity) (by positivity)
    unfold termVal
    rw [ite_eq_right hi8, ite_eq_right (by rw [hd]; decide)]
    refine fin M.1 M.2 fun Q₁ Q₂ q1 q2 => ?_
    have := abs_integral_remTerm_two hA hm hm' (hB i) (hL i) hd hi8 q1 q2
    unfold loopMaj at this
    rwa [hp] at this

theorem sum_termVal_le : ∑ i, termVal i ≤ 53760 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [termVal, valOne, valThree, halfDeg, loopCap, loopDecOne, loopDecTwo, loopLip, coefMa,
    coefMb, coefLa, coefLb, coefOa, coefOb]
  norm_num

theorem lblMaster_sub_eq {m : ℝ} (hm : 0 < m) : lblMaster m - lblLead * m ^ 2 =
    1 / (24 * Real.pi) * ∑ i, ∫ q in domain, remTerm m i q := by
  have e1 : lblMaster m = 1 / (24 * Real.pi) * ∑ i, ∫ q in domain,
      weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i := by
    rw [← integral_finsetSum _ fun i _ => integrableOn_kernel_mul_loopFun hm i]
    unfold lblMaster
    simp only [Finset.mul_sum, mul_assoc]
  have e2 : lblLead = 1 / (24 * Real.pi) * ∑ i, ∫ q in domain,
      weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i := by
    rw [← integral_finsetSum _ fun i _ => integrableOn_leadKernel_mul_loopFun i]
    unfold lblLead
    simp only [Finset.mul_sum, mul_assoc]
  have e3 : ∀ i, ∫ q in domain, remTerm m i q = (∫ q in domain,
      weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i) -
      m ^ 2 * ∫ q in domain,
        weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i := by
    intro i
    rw [← integral_const_mul]
    exact integral_sub (integrableOn_kernel_mul_loopFun hm i)
      ((integrableOn_leadKernel_mul_loopFun i).const_mul (m ^ 2))
  simp only [e3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e1, e2]
  ring

/-- The remainder estimate from its parts. -/
theorem targetRem_of_parts (hA : PartPair) (hA' : PartPairFree) (hL : ∀ i, PartLoopBound i)
    (h1 : PartMomOne) (h3 : PartMomThree) (hB : ∀ i, PartCoef i) : TargetRem := by
  intro y hy hy'
  have hpi := Real.pi_pos
  rw [lblMaster_sub_eq hy, abs_mul, abs_of_pos (by positivity : 0 < 1 / (24 * Real.pi))]
  calc _ ≤ 1 / (24 * Real.pi) * ∑ i, y ^ 2 * (Real.pi / 2 * (1 / 40000 * termVal i)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          abs_integral_term_le hA hA' hL h1 h3 hB hy hy' i)
    _ = y ^ 2 / 1920000 * ∑ i, termVal i := by
        simp only [← Finset.mul_sum]
        field_simp
        ring
    _ ≤ y ^ 2 / 1920000 * 53760 := by
        gcongr
        exact sum_termVal_le
    _ = _ := by ring

end QED.TotalProof.Lbl

end
