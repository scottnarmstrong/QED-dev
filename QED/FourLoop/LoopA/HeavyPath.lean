/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.HeavyValue
public import QED.FourLoop.LoopA.EuclideanForm
public import QED.FourLoop.LoopC.LinkValue
import QED.FourLoop.LoopA.OuterExchange

/-!
# Group IV(a): the products at `d = 4` are the Euclidean integrals

The products with a massive photon at `d = 4` have three factors: the photons and the electron
line, the closed loop, and three lines of a tadpole in the inner momentum.

* `integral_shift_outer`: the energies of the two photon momenta are moved from the path to the
  real line; the factor `s / (s + T)` is holomorphic there, since the real part of `s` is positive;
* `integral_real`: at real momenta the integral over the loop momentum is the contraction of the
  electron line with the closed loop;
* `integral_heavyMean`: **the integral of the products** is `-π ^ 4 / 4` times the Euclidean
  integral with the massive photon.
-/

@[expose] public section

open Matrix MeasureTheory Complex Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open QED.FourLoop.LoopC

namespace QED.FourLoop.LoopA

variable {M a h₁ h₃ T : ℝ} {p₁ p₃ : Fin 3 → ℝ} {F : Fin 2}

/-! ### The photon factor -/

/-- The square of the momentum of the massive photon. -/
noncomputable def photSq (F : Fin 2) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  sqAt m ((![k₁, k₃ - k₁] : Fin 2 → Mom) F)

/-- The factor `s / (s + T)` of the massive photon. -/
noncomputable def photFac (F : Fin 2) (T : ℝ) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  photSq F m / (photSq F m + T)

theorem photSq_line (F : Fin 2) (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) :
    photSq F m = lineVal M m F.val := by
  fin_cases F <;> rfl

theorem facP_path (F : Fin 2) (T : ℝ) (k : Fin 4 → E4) :
    facP F T (k, 0) = photFac F T (momP k) := by
  have h : ∀ F : Fin 2, (heavyLine F).val = F.val := by decide
  rw [facP_eq, heavySq, gram_path, lineAt_gram 1 (momP k) (heavyLine F) (by rw [h]; omega), h,
    photFac, ← photSq_line]

theorem photSq_up (F : Fin 2) (h₁ h₃ : ℝ) (q₁ q₃ : E4) (l r : Fin 4 → ℂ) :
    photSq F (moms (up h₁ q₁) (up h₃ q₃) l r) =
      dotC (up ((![h₁, h₃ - h₁] : Fin 2 → ℝ) F) ((![q₁, q₃ - q₁] : Fin 2 → E4) F))
        (up ((![h₁, h₃ - h₁] : Fin 2 → ℝ) F) ((![q₁, q₃ - q₁] : Fin 2 → E4) F)) := by
  have h : vecAt (moms (up h₁ q₁) (up h₃ q₃) l r) ((![k₁, k₃ - k₁] : Fin 2 → Mom) F) =
      up ((![h₁, h₃ - h₁] : Fin 2 → ℝ) F) ((![q₁, q₃ - q₁] : Fin 2 → E4) F) := by
    rw [vecAt_moms]
    funext μ
    fin_cases F
    · simp [k₁]
    · simp only [k₁, k₃, up]
      split_ifs <;> simp <;> ring
  rw [photSq, sqAt, h]

theorem photSq_re (F : Fin 2) (H : Shifts a p₁ p₃ h₁ h₃) (x₁ x₃ : ℝ) (l r : Fin 4 → ℂ) :
    0 < (photSq F (moms (up h₁ (consE x₁ p₁)) (up h₃ (consE x₃ p₃)) l r)).re := by
  have hp := H.pos
  have h1 := H.one
  have h2 := H.two
  rw [photSq_up, dotC_up_re, sqE_eq]
  fin_cases F
  · change 0 < x₁ ^ 2 + nS p₁ - h₁ ^ 2
    nlinarith [sq_nonneg x₁]
  · change 0 < (x₃ - x₁) ^ 2 + nS (p₃ - p₁) - (h₃ - h₁) ^ 2
    nlinarith [sq_nonneg (x₃ - x₁)]

theorem photDen_ne (hT : 0 < T) {z : ℂ} (hz : 0 < z.re) : z + T ≠ 0 := by
  intro h
  have := congrArg re h
  rw [add_re, ofReal_re, zero_re] at this
  linarith

/-! ### The products on a fibre -/

/-- The products without inner photon do not contain the inner momentum. -/
theorem sumV_tree_inner (M : ℂ) (q₁ q₃ l r r' : Fin 4 → ℂ) :
    sumV M (moms q₁ q₃ l r) [treeTerm []] = sumV M (moms q₁ q₃ l r') [treeTerm []] := by
  rw [sumV_plain rfl (plain_tree _), sumV_plain rfl (plain_tree _), photV_inner,
    photV_inner M q₁ q₃ l r']
  refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_)
  rw [loopVal_inner M _ _ _ r r', tree_form, tree_form]

theorem photFac_inner (F : Fin 2) (T : ℝ) (q₁ q₃ l r l' r' : Fin 4 → ℂ) :
    photFac F T (moms q₁ q₃ l r) = photFac F T (moms q₁ q₃ l' r') := by
  have h0 : ∀ F : Fin 2, ((![k₁, k₃ - k₁] : Fin 2 → Mom) F) 2 = 0 ∧
      ((![k₁, k₃ - k₁] : Fin 2 → Mom) F) 3 = 0 := by decide
  have h : photSq F (moms q₁ q₃ l r) = photSq F (moms q₁ q₃ l' r') := by
    simp only [photSq, sqAt, vecAt_moms, (h0 F).1, (h0 F).2, Int.cast_zero, zero_mul]
  rw [photFac, photFac, h]

/-- The momenta of a fibre, with the outer energies moved by `h₁`, `h₃`. -/
noncomputable def treeM (p₁ p₃ : Fin 3 → ℝ) (h₁ h₃ : ℝ) (z : (ℝ × ℝ) × E4) :
    Fin 5 → Fin 4 → ℂ :=
  moms (up h₁ (consE z.1.1 p₁)) (up h₃ (consE z.1.2 p₃)) (castE z.2) 0

/-- The products with a massive photon on a fibre, without the tadpole. -/
noncomputable def treeF (F : Fin 2) (T M : ℝ) (p₁ p₃ : Fin 3 → ℝ) (h₁ h₃ : ℝ)
    (z : (ℝ × ℝ) × E4) : ℂ :=
  photFac F T (treeM p₁ p₃ h₁ h₃ z) * sumV M (treeM p₁ p₃ h₁ h₃ z) [treeTerm []]

theorem measurable_treeF : Measurable (treeF F T M p₁ p₃ h₁ h₃) := by
  have m1 : Measurable fun z : (ℝ × ℝ) × E4 => consE z.1.1 p₁ :=
    measurable_consE.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
  have m3 : Measurable fun z : (ℝ × ℝ) × E4 => consE z.1.2 p₃ :=
    measurable_consE.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
  have m : Measurable (treeM p₁ p₃ h₁ h₃) := measurable_moms (measurable_up measurable_const m1)
    (measurable_up measurable_const m3) (measurable_castE' measurable_snd) measurable_const
  have s : Measurable fun z => photSq F (treeM p₁ p₃ h₁ h₃ z) := by
    simp only [photSq_line F M]
    exact measurable_lineVal (M : ℂ) m F.val
  exact (s.div (s.add_const _)).mul (measurable_sumV M m (fun _ => rfl) _)

open scoped Matrix.Norms.Operator in
/-- The bound of the electron line. -/
theorem openTree_le (M : ℂ) (ha : 0 < a) : ∃ C, 0 ≤ C ∧
    ∀ (h₁ h₃ hr : ℝ) (q₁ q₃ r : E4) (l : Fin 4 → ℂ) (v : Fin 3 → Fin 4) (u ρ : Fin 4),
      Apart a (1 / 2) h₁ h₃ hr q₁ q₃ r →
        ‖openVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) [treeTerm []] (idxAt v u ρ)‖ ≤ C := by
  have g0 : 0 ≤ gamS := zero_le_one.trans gamS_parts.1
  set B := 1 + (a / 4)⁻¹ with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set K := 5 * gamS * B with hK
  have K0 : 0 ≤ K := by positivity
  set Q := ∑ u, ∑ ρ, ‖pauliE 1 u ρ‖ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨4 * Q * gamS ^ 6 * (K * K), by positivity, fun h₁ h₃ hr q₁ q₃ r l v u ρ H => ?_⟩
  have hQ1 : ‖pauliE 1 u ρ‖ ≤ Q :=
    (Finset.single_le_sum (f := fun ρ => ‖pauliE 1 u ρ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)).trans (Finset.single_le_sum (f := fun u => ∑ ρ, ‖pauliE 1 u ρ‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  obtain ⟨-, b4, b5, -⟩ := poles_le ha (by norm_num) (by norm_num) H hB
  obtain ⟨s4, s5, -, -, -⟩ := propS_electron M l (by norm_num) H
  set m := moms (up h₁ q₁) (up h₃ q₃) l (up hr r) with hm
  have s4' : propS M 1 m 4 ≤ K := s4.trans (mul_le_mul_of_nonneg_left b4 (by positivity))
  have s5' : propS M 1 m 5 ≤ K := s5.trans (mul_le_mul_of_nonneg_left b5 (by positivity))
  have n4 := propS_nonneg M 1 m 4
  have n5 := propS_nonneg M 1 m 5
  have h := term_le M 1 m (idxAt v u ρ) (pauliE 1 u ρ) (w := (treeTerm []).word) (d := [4, 5]) rfl
  have e : openVal M m [treeTerm []] (idxAt v u ρ) =
      (wordMat 1 m (idxAt v u ρ) (treeTerm []).word * pauliE 1 u ρ).trace *
        ([4, 5].map fun n => (lineVal M m n)⁻¹).prod := by
    simp only [openVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      treeTerm, Int.cast_one, one_mul]
    rfl
  rw [e]
  refine h.trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [show (treeTerm []).word.length + 1 = 6 from rfl]
  gcongr

/-- The majorant on a fibre. -/
noncomputable def treeG (a : ℝ) (p₁ p₃ : Fin 3 → ℝ) (z : (ℝ × ℝ) × E4) : ℝ :=
  ((z.1.1 ^ 2 + a)⁻¹ * (z.1.2 ^ 2 + a)⁻¹) *
    (fall z.2 + fall (z.2 + consE z.1.1 p₁) + fall (z.2 + consE z.1.2 p₃))

/-- **The bound on a fibre.** -/
theorem treeF_le (hM : 1 / 2 < M) (ha : 0 < a) (hT : 0 < T) (F : Fin 2) (p₁ p₃ : Fin 3 → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (h₁ h₃ : ℝ) (z : (ℝ × ℝ) × E4), Shifts a p₁ p₃ h₁ h₃ →
      ‖treeF F T M p₁ p₃ h₁ h₃ z‖ ≤ C * treeG a p₁ p₃ z := by
  obtain ⟨C₁, c1, l1⟩ := loopVal_le hM
  obtain ⟨C₂, c2, l2⟩ := openTree_le (M : ℂ) ha
  obtain ⟨r, r0, r1, r3⟩ := (ae_inner p₁ p₃).exists
  refine ⟨1024 * (a⁻¹ * (C₁ * C₂)), by positivity, fun h₁ h₃ z H => ?_⟩
  have A := H.apart z.1.1 z.1.2 r0 r1 r3
  have f0 := fall_nonneg z.2
  have f1 := fall_nonneg (z.2 + consE z.1.1 p₁)
  have f3 := fall_nonneg (z.2 + consE z.1.2 p₃)
  set W := fall z.2 + fall (z.2 + consE z.1.1 p₁) + fall (z.2 + consE z.1.2 p₃) with hW
  have hW0 : 0 ≤ W := by positivity
  have h0 : ‖photFac F T (treeM p₁ p₃ h₁ h₃ z)‖ ≤ 1 :=
    norm_factor_le hT (photSq_re F H z.1.1 z.1.2 _ _).le
  rw [treeF, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) h0).trans ?_
  rw [treeM, sumV_tree_inner M _ _ _ 0 (up 0 r), sumV_plain rfl (plain_tree _), norm_mul]
  have h1 := photV_le M (castE z.2) (up 0 r) ha A.one A.three A.two
  have h2 : ‖∑ v, ∑ u, ∑ ρ, loopVal M (moms (up h₁ (consE z.1.1 p₁)) (up h₃ (consE z.1.2 p₃))
      (castE z.2) (up 0 r)) (idxAt v u ρ) * openVal M (moms (up h₁ (consE z.1.1 p₁))
        (up h₃ (consE z.1.2 p₃)) (castE z.2) (up 0 r)) [treeTerm []] (idxAt v u ρ)‖ ≤
        ∑ _v : Fin 3 → Fin 4, ∑ _u : Fin 4, ∑ _ρ : Fin 4, C₁ * W * C₂ := by
    refine norm_sum_le_of_le _ fun v _ => norm_sum_le_of_le _ fun u _ => norm_sum_le_of_le _
      fun ρ _ => ?_
    rw [norm_mul]
    exact mul_le_mul (l1 h₁ h₃ _ _ z.2 _ _ H.pos₁ H.le₁ H.pos₃ H.le₃) (l2 h₁ h₃ 0 _ _ r _ v u ρ A)
      (norm_nonneg _) (by positivity)
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  simp only [consE_zero, treeG, ← hW]
  simp
  ring

theorem integrable_treeG (ha : 0 < a) (p₁ p₃ : Fin 3 → ℝ) : Integrable (treeG a p₁ p₃) := by
  have hf : Integrable fun x : ℝ × ℝ => (x.1 ^ 2 + a)⁻¹ * (x.2 ^ 2 + a)⁻¹ :=
    (integrable_lorentz ha).mul_prod (integrable_lorentz ha)
  have key {u : ℝ × ℝ → E4} (hu : Measurable u) : Integrable fun z : (ℝ × ℝ) × E4 =>
      ((z.1.1 ^ 2 + a)⁻¹ * (z.1.2 ^ 2 + a)⁻¹) * fall (z.2 + u z.1) := by
    have hS : MeasurePreserving fun z : (ℝ × ℝ) × E4 => (z.1, z.2 + u z.1) :=
      (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product (g := fun x y => y + u x)
        (by fun_prop) (.of_forall fun x => (measurePreserving_add_right volume (u x)).map_eq)
    exact hS.integrable_comp_of_integrable (hf.mul_prod integrable_fall)
  have m1 : Measurable fun x : ℝ × ℝ => consE x.1 p₁ :=
    measurable_consE.comp (measurable_fst.prodMk measurable_const)
  have m3 : Measurable fun x : ℝ × ℝ => consE x.2 p₃ :=
    measurable_consE.comp (measurable_snd.prodMk measurable_const)
  refine (((key (measurable_const (a := (0 : E4)))).add (key m1)).add (key m3)).congr
    (.of_forall fun z => ?_)
  simp only [Pi.add_apply, add_zero, treeG]
  ring

theorem integrable_treeF (hM : 1 / 2 < M) (hT : 0 < T) (F : Fin 2)
    (H : Shifts a p₁ p₃ h₁ h₃) : Integrable (treeF F T M p₁ p₃ h₁ h₃) := by
  obtain ⟨C, -, h⟩ := treeF_le hM H.pos hT F p₁ p₃
  exact ((integrable_treeG H.pos p₁ p₃).const_mul C).mono' measurable_treeF.aestronglyMeasurable
    (.of_forall fun z => h h₁ h₃ z H)

/-! ### The shift of the outer energies -/

/-- **The outer energies move together** from the path to the real line. -/
theorem integral_shift_outer (hM : 1 / 2 < M) (hT : 0 < T) (F : Fin 2)
    (H : Shifts a p₁ p₃ h₁ h₃) (h0 : 0 < h₁) :
    ∫ z, treeF F T M p₁ p₃ h₁ h₃ z = ∫ z, treeF F T M p₁ p₃ 0 0 z := by
  set κ := h₃ / h₁ with hκ
  have κ0 : 0 ≤ κ := div_nonneg H.pos₃ h0.le
  have κ1 : κ * h₁ = h₃ := by rw [hκ]; field_simp
  have mid (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ h₁) : Shifts a p₁ p₃ y (κ * y) := by
    have i1 : κ * y ≤ h₃ := κ1 ▸ mul_le_mul_of_nonneg_left y1 κ0
    have i0 : 0 ≤ κ * y := by positivity
    refine ⟨H.pos, y0, i0, y1.trans H.le₁, i1.trans H.le₃, ?_, ?_, ?_⟩
    · nlinarith [H.one]
    · nlinarith [H.three]
    · have e1 : (κ * y - y) ^ 2 = (κ - 1) ^ 2 * y ^ 2 := by ring
      have e2 : (h₃ - h₁) ^ 2 = (κ - 1) ^ 2 * h₁ ^ 2 := by rw [← κ1]; ring
      have := H.two
      rw [e2] at this
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y1 2) (sq_nonneg (κ - 1))]
  have H0 : Shifts a p₁ p₃ 0 0 := by simpa using mid 0 le_rfl h0.le
  have i1 := integrable_treeF hM hT F H
  have i0 := integrable_treeF hM hT F H0
  obtain ⟨C, hC, hb⟩ := treeF_le hM H.pos hT F p₁ p₃
  obtain ⟨r, r0, r1, r3⟩ := (ae_inner p₁ p₃).exists
  rw [Measure.volume_eq_prod, integral_prod_symm _ i1, integral_prod_symm _ i0]
  refine integral_congr_ae ?_
  filter_upwards [i1.prod_left_ae, i0.prod_left_ae] with q j1 j0
  obtain ⟨k1, e1⟩ := integral_shear j1 κ
  obtain ⟨k0, e0⟩ := integral_shear j0 κ
  rw [e1, e0]
  refine integral_congr_ae ?_
  filter_upwards [k1, k0] with w l1 l0
  let m : ℂ → Fin 5 → Fin 4 → ℂ := fun z =>
    moms (energy z p₁) (energy (w + κ * z) p₃) (castE q) (castE r)
  let f : ℂ → ℂ := fun z => photFac F T (m z) * sumV M (m z) [treeTerm []]
  have ez (x y : ℝ) :
      (w : ℂ) + κ * (x + y * I) = ((w + κ * x : ℝ) : ℂ) + ((κ * y : ℝ) : ℂ) * I := by
    push_cast; ring
  have ef (x y : ℝ) : f (x + y * I) = treeF F T M p₁ p₃ y (κ * y) ((x, w + κ * x), q) := by
    simp only [f, m, treeF, treeM, ez, energy_eq_up]
    rw [photFac_inner F T _ _ (castE q) (castE r) (castE q) 0, sumV_tree_inner M _ _ _ (castE r) 0]
  have ef0 (x : ℝ) : f x = treeF F T M p₁ p₃ 0 0 ((x, w + κ * x), q) := by
    have := ef x 0
    simpa using this
  have ef1 (x : ℝ) : f (x + h₁ * I) = treeF F T M p₁ p₃ h₁ h₃ ((x, w + κ * x), q) := by
    rw [ef, κ1]
  have fone (k : E4) : fall k ≤ 1 := by
    unfold fall
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg k]))
  have ha := H.pos
  have hlim : Tendsto (fun t : ℝ => C * ((t ^ 2 + a)⁻¹ * a⁻¹ * 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2 + a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have := ((h1.inv_tendsto_atTop.mul_const a⁻¹).mul_const 3).const_mul C
    simpa using this
  have res := integral_upper (f := f) h0.le (fun x y y0 y1 => ?_) (by simpa only [ef0] using l0)
    (by simpa only [ef1] using l1) hlim (fun x y y0 y1 => ?_)
  · simpa only [ef0, ef1] using res
  · have d : Differentiable ℂ m := differentiable_moms (differentiable_energy differentiable_id p₁)
      (differentiable_energy (by fun_prop) p₃) (differentiable_const _) (differentiable_const _)
    have em : m (x + y * I) = moms (up y (consE x p₁)) (up (κ * y) (consE (w + κ * x) p₃))
        (castE q) (castE r) := by simp only [m, ez, energy_eq_up]
    have s : DifferentiableAt ℂ (fun z => photSq F (m z)) (x + y * I) := by
      simp only [photSq_line F M]
      exact ((differentiable_lineVal M F.val).comp d) _
    have n : photSq F (m (x + y * I)) + T ≠ 0 := by
      rw [em]
      exact photDen_ne hT (photSq_re F (mid y y0 y1) x (w + κ * x) _ _)
    refine (s.fun_div (s.add_const _) n).fun_mul (differentiableAt_sumV M d (fun _ => rfl)
      (fun n => ?_) _)
    have := lines_ne hM ha (by norm_num) ((mid y y0 y1).apart x (w + κ * x) r0 r1 r3)
      (mid y y0 y1).le₁ (mid y y0 y1).le₃ q n
    rw [em]
    simpa only [up_zero] using this
  · rw [ef, sq_abs]
    refine (hb y (κ * y) _ (mid y y0 y1)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have f0 := fone q
    have f1 := fone (q + consE x p₁)
    have f3 := fone (q + consE (w + κ * x) p₃)
    have g0 := fall_nonneg q
    have g1 := fall_nonneg (q + consE x p₁)
    have g3 := fall_nonneg (q + consE (w + κ * x) p₃)
    have i3 : ((w + κ * x) ^ 2 + a)⁻¹ ≤ a⁻¹ :=
      inv_anti₀ ha (le_add_of_nonneg_left (sq_nonneg _))
    calc _ ≤ (x ^ 2 + a)⁻¹ * a⁻¹ * (1 + 1 + 1) := by unfold treeG; gcongr
      _ = _ := by ring

/-! ### Real momenta -/

/-- **The contraction as an integral over the loop momentum.** -/
theorem contraction_eq_integral (q₁ q₃ : E4) (r : Fin 4 → ℂ) :
    euclidContraction 1 (-q₁) (-q₃) = -(2 / (Real.pi : ℂ) ^ 2) *
      ∑ a, ∑ u, ∑ ρ, electronLine 1 (-q₁) (-q₃) a u ρ *
        ∫ l : E4, loopVal (1 : ℝ) (moms (castE q₁) (castE q₃) (castE l) r) (idxAt a u ρ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [euclidContraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set R := fun u ρ => electronLine 1 (-q₁) (-q₃) a u ρ with hR
  set L := fun u ρ => loopTensor (-q₁) (-q₃) a u ρ with hL
  set J := fun u ρ => ∫ l : E4, loopVal (1 : ℝ) (moms (castE q₁) (castE q₃) (castE l) r)
    (idxAt a u ρ) with hJ
  have h1 (u ρ : Fin 4) : (Real.pi : ℂ) ^ 2 * (L u ρ - L ρ u) = -2 * (J u ρ - J ρ u) := by
    have h := loopTensor_sub_swap q₁ q₃ r one_pos a u ρ
    rw [inv_one, one_smul, one_smul, integral_sub (integrable_loopVal q₁ q₃ r one_pos a u ρ)
      (integrable_loopVal q₁ q₃ r one_pos a ρ u)] at h
    rw [hL, hJ, h, ofReal_one, mul_one]
  have h2 (G : Fin 4 → Fin 4 → ℂ) :
      ∑ u, ∑ ρ, R u ρ * (G u ρ - G ρ u) = 2 * ∑ u, ∑ ρ, R u ρ * G u ρ := by
    have h3 : ∑ u, ∑ ρ, R u ρ * G ρ u = -∑ u, ∑ ρ, R u ρ * G u ρ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => by
        rw [hR]; simp only [electronLine_anti 1 (-q₁) (-q₃) a u ρ]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h3]
    ring
  have h4 : ∑ u, ∑ ρ, R u ρ * (L u ρ - L ρ u) = -(2 / (Real.pi : ℂ) ^ 2) *
      ∑ u, ∑ ρ, R u ρ * (J u ρ - J ρ u) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
    have : L u ρ - L ρ u = -(2 / (Real.pi : ℂ) ^ 2) * (J u ρ - J ρ u) := by
      have := h1 u ρ
      field_simp
      linear_combination this
    rw [this]; ring
  rw [h2, h2] at h4
  change ∑ u, ∑ ρ, R u ρ * L u ρ = _ * ∑ u, ∑ ρ, R u ρ * J u ρ
  linear_combination h4 / 2

/-- The propagators with a massive outer photon or a massive middle photon. -/
noncomputable def heavyPh (F : Fin 2) (T : ℝ) : ℝ → ℝ → ℝ → ℝ := ![heavyOuter T, heavyMiddle T] F

/-- The integrand at real momenta, before the real part is taken. -/
noncomputable def realF (F : Fin 2) (T : ℝ) (k : E4 × E4) : ℂ :=
  (heavyPh F T (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) : ℂ) * euclidContraction 1 k.1 k.2

theorem realF_re (F : Fin 2) (T : ℝ) (k : E4 × E4) :
    (realF F T k).re = euclidWith (heavyPh F T) 1 k := by
  rw [realF, re_ofReal_mul, euclidWith]

theorem sqE_pos {p : Fin 3 → ℝ} (hp : 0 < nS p) (x : ℝ) : 0 < sqE (consE x p) := by
  rw [sqE_eq, tl_consE]
  positivity

/-- The photon factors at real momenta. -/
theorem phot_real (F : Fin 2) (hT : 0 < T) {q₁ q₃ : E4} (h₁ : 0 < sqE q₁)
    (h₂ : 0 < sqE (q₃ - q₁)) (l r : Fin 4 → ℂ) :
    photFac F T (moms (castE q₁) (castE q₃) l r) * photV (1 : ℝ) (moms (castE q₁) (castE q₃) l r) =
      (heavyPh F T (sqE (-q₁)) (sqE (-q₃ - -q₁)) (sqE (-q₃)) : ℂ) := by
  have n (k : E4) : sqE (-k) = sqE k := by simp [sqE]
  have e := photSq_up F 0 0 q₁ q₃ l r
  rw [up_zero, up_zero] at e
  rw [photV_cast, LoopB.masslessPhotons, photFac, e, n, n,
    show -q₃ - -q₁ = -(q₃ - q₁) by abel, n]
  have c1 : (sqE q₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁.ne'
  have c2 : (sqE (q₃ - q₁) : ℂ) ≠ 0 := ofReal_ne_zero.2 h₂.ne'
  have d1 : (sqE q₁ : ℂ) + T ≠ 0 := by exact_mod_cast (by positivity : sqE q₁ + T ≠ 0)
  have d2 : (sqE (q₃ - q₁) : ℂ) + T ≠ 0 := by
    exact_mod_cast (by positivity : sqE (q₃ - q₁) + T ≠ 0)
  fin_cases F
  · have e0 : dotC (up 0 q₁) (up 0 q₁) = (sqE q₁ : ℂ) := by rw [up_zero, dotC_castE]
    change dotC (up 0 q₁) (up 0 q₁) / (dotC (up 0 q₁) (up 0 q₁) + T) * _ =
      ((heavyOuter T _ _ _ : ℝ) : ℂ)
    rw [e0, heavyOuter]
    push_cast
    rcases eq_or_ne (sqE q₃ : ℂ) 0 with h | h
    · simp [h]
    · field_simp
  · have e0 : dotC (up (0 - 0) (q₃ - q₁)) (up (0 - 0) (q₃ - q₁)) = (sqE (q₃ - q₁) : ℂ) := by
      rw [sub_zero, up_zero, dotC_castE]
    change dotC (up (0 - 0) (q₃ - q₁)) (up (0 - 0) (q₃ - q₁)) /
      (dotC (up (0 - 0) (q₃ - q₁)) (up (0 - 0) (q₃ - q₁)) + T) * _ =
        ((heavyMiddle T _ _ _ : ℝ) : ℂ)
    rw [e0, heavyMiddle]
    push_cast
    rcases eq_or_ne (sqE q₃ : ℂ) 0 with h | h
    · simp [h]
    · field_simp

/-- **The integral over the loop momentum at real photon momenta.** -/
theorem integral_real (F : Fin 2) (hT : 0 < T) (h₁ : 0 < nS p₁) (h₂ : 0 < nS (p₃ - p₁))
    (x : ℝ × ℝ) : ∫ l : E4, treeF F T (1 : ℝ) p₁ p₃ 0 0 (x, l) =
      -((Real.pi : ℂ) ^ 2 / 2) * realF F T (-consE x.1 p₁, -consE x.2 p₃) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set q₁ := consE x.1 p₁ with hq₁
  set q₃ := consE x.2 p₃ with hq₃
  have s1 : 0 < sqE q₁ := sqE_pos h₁ _
  have s2 : 0 < sqE (q₃ - q₁) := by
    rw [sqE_eq]
    have : tl (q₃ - q₁) = p₃ - p₁ := rfl
    rw [this]
    positivity
  let W (l : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
    loopVal (1 : ℝ) (moms (castE q₁) (castE q₃) (castE l) 0) (idxAt a u ρ)
  set G : ℂ := (heavyPh F T (sqE (-q₁)) (sqE (-q₃ - -q₁)) (sqE (-q₃)) : ℂ) with hG
  have e (l : E4) : treeF F T (1 : ℝ) p₁ p₃ 0 0 (x, l) =
      G * ∑ a, ∑ u, ∑ ρ, W l a u ρ * electronLine 1 (-q₁) (-q₃) a u ρ := by
    simp only [treeF, treeM, up_zero, ← hq₁, ← hq₃]
    rw [sumV_plain rfl (plain_tree _), ← mul_assoc, phot_real F hT s1 s2]
    simp only [← tree_openVal, W, ← hG]
  have j0 (a : Fin 3 → Fin 4) (u ρ : Fin 4) := (integrable_loopVal q₁ q₃ 0 one_pos a u ρ).mul_const
    (electronLine 1 (-q₁) (-q₃) a u ρ)
  have j1 (a : Fin 3 → Fin 4) (u : Fin 4) := integrable_finsetSum Finset.univ fun ρ _ => j0 a u ρ
  have j2 (a : Fin 3 → Fin 4) := integrable_finsetSum Finset.univ fun u _ => j1 a u
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => j2 a, realF,
    contraction_eq_integral q₁ q₃ 0]
  have h2 : ∑ a, ∫ l : E4, ∑ u, ∑ ρ, W l a u ρ * electronLine 1 (-q₁) (-q₃) a u ρ =
      ∑ a, ∑ u, ∑ ρ, electronLine 1 (-q₁) (-q₃) a u ρ * ∫ l : E4, W l a u ρ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun u _ => j1 a u]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun ρ _ => j0 a u ρ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_mul_const, mul_comm]
  rw [h2, ← hG]
  simp only [W]
  field_simp

/-! ### The path -/

/-- The products on the path. -/
noncomputable def heavySum (F : Fin 2) (T : ℝ) (k : Fin 4 → E4) : ℂ := ∑ i, heavyMean F T i k

theorem heavySum_eq (F : Fin 2) (T : ℝ) (P : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (x : ℝ × ℝ) (l r : E4) :
    heavySum F T (quadE P (x, (l, r))) =
      ((treeF F T (1 : ℝ) P.1 P.2 (etaP P.1) (etaP P.2) (x, l) +
        treeF F T (1 : ℝ) P.1 P.2 (etaP P.1) (etaP P.2) (x, -l)) * (1 / 2)) *
          (dotC (up (etaP (tl r)) r) (up (etaP (tl r)) r) + 1)⁻¹ ^ 3 := by
  have h0 : (full lU [treeTerm [12, 12, 12]]) = List.ofFn topU := rfl
  have h1 := sum_mean 1 (L := [treeTerm [12, 12, 12]]) (fun τ h => List.mem_append_left _
    (List.mem_append_right _ h)) (quadE P (x, (l, r)))
  rw [h0, List.map_ofFn, List.sum_ofFn] at h1
  have e1 : momP (quadE P (x, (l, r))) = moms (up (etaP P.1) (consE x.1 P.1))
      (up (etaP P.2) (consE x.2 P.2)) (castE l) (up (etaP (tl r)) r) := rfl
  have e2 : momP (negL (quadE P (x, (l, r)))) = moms (up (etaP P.1) (consE x.1 P.1))
      (up (etaP P.2) (consE x.2 P.2)) (castE (-l)) (up (etaP (tl r)) r) := by
    have : negL (quadE P (x, (l, r))) = quadE P (x, (-l, r)) := by
      funext i; fin_cases i <;> simp [negL, quadE]
    rw [this]; rfl
  simp only [Function.comp_apply] at h1
  simp only [heavySum, heavyMean]
  rw [← Finset.mul_sum, h1, facP_path, e1, e2, tree_extra, tree_extra]
  simp only [treeF, treeM]
  rw [photFac_inner F T _ _ (castE l) (up (etaP (tl r)) r) (castE l) 0,
    photFac_inner F T _ _ (castE (-l)) 0 (castE l) 0]
  ring

/-- **The integral of a fibre.** -/
theorem integral_heavySum_fibre (F : Fin 2) (hT : 0 < T) {P : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h₁ : 0 < nS P.1) (h₃ : 0 < nS P.2) (h₂ : 0 < nS (P.2 - P.1))
    (hi : Integrable fun y => heavySum F T (quadE P y)) :
    Integrable (fun x : ℝ × ℝ => realF F T (-(twoE P x).1, -(twoE P x).2)) ∧
      ∫ y, heavySum F T (quadE P y) = -((Real.pi ^ 4 / 4 : ℝ) : ℂ) *
        ∫ x : ℝ × ℝ, realF F T (-(twoE P x).1, -(twoE P x).2) := by
  have hM : (1 : ℝ) / 2 < 1 := by norm_num
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨a, H⟩ := shifts_path h₁ h₃ h₂
  have H0 : Shifts a P.1 P.2 0 0 := by
    have := H.one
    have := H.three
    have := H.two
    exact ⟨H.pos, le_rfl, le_rfl, by norm_num, by norm_num,
      by nlinarith [sq_nonneg (etaP P.1)], by nlinarith [sq_nonneg (etaP P.2)],
      by nlinarith [sq_nonneg (etaP P.2 - etaP P.1)]⟩
  have η0 : 0 < etaP P.1 := by
    have := Real.sqrt_pos.2 h₁
    unfold etaP; positivity
  set Q := treeF F T (1 : ℝ) P.1 P.2 (etaP P.1) (etaP P.2) with hQ
  have iQ : Integrable Q := integrable_treeF hM hT F H
  have i0 := integrable_treeF hM hT F H0
  have hN : MeasurePreserving fun z : (ℝ × ℝ) × E4 => (z.1, -z.2) :=
    (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod
      (Measure.measurePreserving_neg (volume : Measure E4))
  have iQ' := hN.integrable_comp_of_integrable iQ
  have hA := volume_preserving_prodAssoc (α₁ := ℝ × ℝ) (β₁ := E4) (γ₁ := E4)
  have key : ∫ x : ℝ × ℝ, ∫ l : E4, treeF F T (1 : ℝ) P.1 P.2 0 0 (x, l) =
      -((Real.pi : ℂ) ^ 2 / 2) * ∫ x : ℝ × ℝ, realF F T (-(twoE P x).1, -(twoE P x).2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => integral_real F hT h₁ h₂ x)
  refine ⟨?_, ?_⟩
  · refine (i0.integral_prod_left.const_mul (-(2 / (Real.pi : ℂ) ^ 2))).congr
      (.of_forall fun x => ?_)
    simp only [integral_real F hT h₁ h₂ x, twoE]
    field_simp
  · have a1 : ∫ z : (ℝ × ℝ) × E4, (Q z + Q (z.1, -z.2)) * (1 / 2) = ∫ z, Q z := by
      have h : ∫ z, (Q z + Q (z.1, -z.2)) = (∫ z, Q z) + ∫ z : (ℝ × ℝ) × E4, Q (z.1, -z.2) :=
        integral_add iQ iQ'
      rw [integral_mul_const, h, integral_preserving hN iQ]
      ring
    have a2 : ∫ y, heavySum F T (quadE P y) = ∫ w : ((ℝ × ℝ) × E4) × E4,
        ((Q w.1 + Q (w.1.1, -w.1.2)) * (1 / 2)) *
          (dotC (up (etaP (tl w.2)) w.2) (up (etaP (tl w.2)) w.2) + 1)⁻¹ ^ 3 := by
      rw [← integral_preserving hA hi]
      exact integral_congr_ae (.of_forall fun w => heavySum_eq F T P w.1.1 w.1.2 w.2)
    have a3 := integral_prod_mul (μ := (volume : Measure ((ℝ × ℝ) × E4)))
      (ν := (volume : Measure E4)) (fun z => (Q z + Q (z.1, -z.2)) * (1 / 2))
      fun r : E4 => (dotC (up (etaP (tl r)) r) (up (etaP (tl r)) r) + 1)⁻¹ ^ 3
    rw [a2]
    refine a3.trans ?_
    rw [a1, tadpole_path.2, hQ, integral_shift_outer hM hT F H η0, Measure.volume_eq_prod,
      integral_prod _ i0, key]
    push_cast
    ring

theorem integrable_heavyWith (F : Fin 2) (hT : 0 ≤ T) :
    Integrable (euclidWith (heavyPh F T) 1) := by
  fin_cases F
  exacts [integrable_euclidWith_heavyOuter hT, integrable_euclidWith_heavyMiddle hT]

/-- **The integral of the products at `d = 4`** is the Euclidean integral with the massive
photon. -/
theorem integral_heavyMean (F : Fin 2) (hT : 0 < T) : (∑ i, ∫ k, heavyMean F T i k).re =
    -(Real.pi ^ 4 / 4) * ∫ k : E4 × E4, euclidWith (heavyPh F T) 1 k := by
  have iS : Integrable (heavySum F T) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_heavyMean F hT i
  have e0 : ∑ i, ∫ k, heavyMean F T i k = ∫ k, heavySum F T k :=
    (integral_finsetSum _ fun i _ => integrable_heavyMean F hT i).symm
  obtain ⟨h1, h2, h3⟩ := integral_quadE iS
  have hn : MeasurePreserving fun k : E4 × E4 => (-k.1, -k.2) :=
    (Measure.measurePreserving_neg (volume : Measure E4)).prod
      (Measure.measurePreserving_neg (volume : Measure E4))
  have iE : Integrable fun k : E4 × E4 => ((euclidWith (heavyPh F T) 1 k : ℝ) : ℂ) :=
    (integrable_heavyWith F hT.le).ofReal
  have iN := hn.integrable_comp_of_integrable iE
  obtain ⟨-, t2⟩ := integral_twoE iN
  have t3 : ((∫ k : E4 × E4, euclidWith (heavyPh F T) 1 k : ℝ) : ℂ) =
      ((∫ P, ∫ x, euclidWith (heavyPh F T) 1 (-(twoE P x).1, -(twoE P x).2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_preserving hn iE, ← integral_complex_ofReal]
    refine t2.trans (integral_congr_ae (.of_forall fun P => ?_))
    exact integral_complex_ofReal
  rw [e0, h3, ofReal_inj.1 t3, ← integral_const_mul]
  refine (reCLM.integral_comp_comm h2).symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_pairs, h1] with P hP hi
  obtain ⟨f1, f2⟩ := integral_heavySum_fibre F hT hP.1 hP.2.1 hP.2.2 hi
  have f3 := reCLM.integral_comp_comm f1
  simp only [reCLM_apply, realF_re] at f3
  rw [reCLM_apply, f2, f3, ← ofReal_neg, re_ofReal_mul]

end QED.FourLoop.LoopA

end
