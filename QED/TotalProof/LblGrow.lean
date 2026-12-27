/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblGrowCore
public import QED.TotalProof.LblRemInt
public import QED.TotalProof.LblRemMain
public import QED.TotalProof.LblAvgLimit
public import QED.TotalProof.LeptonIntRho
public import QED.TotalProof.LblPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The light-by-light integrand with a slowly growing weight

* `boundFun`: the integral over the Feynman triangle of the positive bounds of the twelve loop
  integrands; `|loopFun| ≤ boundFun`;
* `integrableOn_growMaj`: the majorants of the twelve terms with the weight `(1 + Q₁² + Q₂²)^δ`,
  `0 ≤ δ ≤ 1/8`;
* `integrableOn_integrand_mul`: `integrand m` times a function `O((1 + Q₁² + Q₂²)^(1/8))` is
  integrable, for every electron mass `m > 0`;
* `integrableOn_integrand_piSum`: the case of the one-loop vacuum polarization at the three photon
  momenta.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoop (piHatTwo)

namespace QED.TotalProof.Lbl

/-! ### The bounds integrated over the triangle -/

/-- The integral over the triangle of the bound of the `i`-th loop integrand. -/
noncomputable def boundFun (Q₁ Q₂ t : ℝ) (i : Fin 12) : ℝ :=
  ∫ p in feynTri, loopBound (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i

theorem measurable_loopBound {α : Type*} [MeasurableSpace α] {f g h x y : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hx : Measurable x)
    (hy : Measurable y) (i : Fin 12) :
    Measurable fun q => loopBound (f q) (g q) (h q) (x q) (y q) i := by
  have kinds : ∀ f g h : α → ℝ, Measurable f → Measurable g → Measurable h →
      Measurable (fun q => boundP (f q) (g q) (h q) (x q) (y q)) ∧
      Measurable (fun q => boundQ (f q) (g q) (h q) (x q) (y q)) ∧
      Measurable (fun q => boundR (f q) (g q) (h q) (x q) (y q)) ∧
      Measurable (fun q => boundS (f q) (g q) (h q) (x q) (y q)) ∧
      Measurable (fun q => boundT (f q) (g q) (h q) (x q) (y q)) ∧
      Measurable (fun q => boundU (f q) (g q) (h q) (x q) (y q)) := by
    intro f g h hf hg hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold boundP denA denB; fun_prop
    · unfold boundQ denA denB; fun_prop
    · unfold boundR denA; fun_prop
    · unfold boundS denA denB; fun_prop
    · unfold boundT denA; fun_prop
    · unfold boundU denA denB; fun_prop
  fin_cases i
  · exact (kinds _ _ _ hf hg hh).1
  · exact (kinds _ _ _ hf hh hg).1
  · exact (kinds _ _ _ hf hg hh).2.1
  · exact (kinds _ _ _ hf hh hg).2.1
  · exact (kinds _ _ _ hf hg hh).2.2.1
  · exact (kinds _ _ _ hh hf hg).2.2.1
  · exact (kinds _ _ _ hf hh hg).2.2.1
  · exact (kinds _ _ _ hh hg hf).2.2.2.1
  · exact (kinds _ _ _ hf hg hh).2.2.2.1
  · exact (kinds _ _ _ hf hg hh).2.2.2.2.1
  · exact (kinds _ _ _ hf hh hg).2.2.2.2.2
  · exact (kinds _ _ _ hf hg hh).2.2.2.2.2

theorem loopBound_nonneg {s₁ s₂ s₃ x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) (i : Fin 12) :
    0 ≤ loopBound s₁ s₂ s₃ x y i :=
  (abs_nonneg _).trans (abs_loopInt_le_loopBound h1 h2 h3 hx hy hz i)

/-- The bounds are bounded on the triangle. -/
theorem loopBound_le {s₁ s₂ s₃ x y : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ 1 - x - y) (i : Fin 12) :
    loopBound s₁ s₂ s₃ x y i ≤ 128 := by
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hz1 : 1 - x - y ≤ 1 := by linarith
  have u2 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 :=
    fun ha ha1 hb hb1 => ⟨mul_nonneg ha hb, (mul_le_of_le_one_left hb ha1).trans hb1⟩
  have xy := u2 hx hx1 hy hy1
  have xz := u2 hx hx1 hz hz1
  have xyz := u2 xy.1 xy.2 hz hz1
  have kinds : ∀ s₁ s₂ s₃ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ →
      boundP s₁ s₂ s₃ x y ≤ 128 ∧ boundQ s₁ s₂ s₃ x y ≤ 128 ∧ boundR s₁ s₂ s₃ x y ≤ 128 ∧
      boundS s₁ s₂ s₃ x y ≤ 128 ∧ boundT s₁ s₂ s₃ x y ≤ 128 ∧ boundU s₁ s₂ s₃ x y ≤ 128 := by
    intro s₁ s₂ s₃ h1 h2 h3
    have hA : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 1 ≤ denA a b c x y :=
      fun ha hb hc => one_le_denA ha hb hc hx hy hz
    have hB : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 1 ≤ denB a b x y :=
      fun ha hb => one_le_denB ha hb hx hy hz
    have inv1 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ a⁻¹ ∧ a⁻¹ ≤ 1 := fun ha =>
      ⟨inv_nonneg.2 (zero_le_one.trans ha), inv_le_one_of_one_le₀ ha⟩
    have A1 := hA h1 h3 h2
    have A2 := hA h3 h1 h2
    have B1 := hB h3 h2
    have B2 := hB h1 h2
    have m1 : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun ha hb =>
      one_le_mul_of_one_le_of_one_le ha hb
    have term : ∀ {c n d : ℝ}, 0 ≤ c → 0 ≤ n ∧ n ≤ 1 → 0 ≤ d ∧ d ≤ 1 → c * n * d ≤ c := by
      intro c n d hc hn hd
      calc c * n * d ≤ c * 1 * 1 := by gcongr; exacts [hd.1, hn.2, hd.2]
        _ = c := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have t1 := term (c := 16) (by norm_num) xz (inv1 (one_le_pow₀ (n := 2) A1))
      have t2 := term (c := 16) (by norm_num) xy (inv1 (m1 A1 B1))
      unfold boundP; linarith
    · have t1 := term (c := 64) (by norm_num) (u2 (add_nonneg hx hy) (by linarith) hz hz1)
        (inv1 (one_le_pow₀ (n := 2) A2))
      have t2 := term (c := 32) (by norm_num) xy (inv1 (m1 A2 B2))
      unfold boundQ; linarith
    · have t1 := term (c := 64) (by norm_num)
        (u2 (u2 hx hx1 (sq_nonneg y) (pow_le_one₀ hy hy1)).1
          (u2 hx hx1 (sq_nonneg y) (pow_le_one₀ hy hy1)).2 hz hz1)
        (inv1 (one_le_pow₀ (n := 3) A1))
      unfold boundR; linarith
    · have t1 := term (c := 32) (by norm_num)
        (u2 (sq_nonneg x) (pow_le_one₀ hx hx1) (sq_nonneg y) (pow_le_one₀ hy hy1))
        (inv1 (m1 (one_le_pow₀ (n := 2) A2) B2))
      unfold boundS; linarith
    · have n0 : 0 ≤ y * (x + (1 - x - y)) + x * (1 - x - y) ∧
          y * (x + (1 - x - y)) + x * (1 - x - y) ≤ 1 := by
        refine ⟨by nlinarith [mul_nonneg hy hz], ?_⟩
        nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, sq_nonneg x, sq_nonneg y,
          sq_nonneg (1 - x - y)]
      have t1 := term (c := 64) (by norm_num) (u2 xyz.1 xyz.2 n0.1 n0.2)
        (inv1 (one_le_pow₀ (n := 3) A1))
      unfold boundT; linarith
    · have t1 := term (c := 16) (by norm_num) xyz (inv1 (m1 (one_le_pow₀ (n := 2) A2) B2))
      have t2 := term (c := 16) (by norm_num) xyz (inv1 (m1 A2 (one_le_pow₀ (n := 2) B2)))
      unfold boundU; linarith
  fin_cases i
  · exact (kinds _ _ _ h1 h2 h3).1
  · exact (kinds _ _ _ h1 h3 h2).1
  · exact (kinds _ _ _ h1 h2 h3).2.1
  · exact (kinds _ _ _ h1 h3 h2).2.1
  · exact (kinds _ _ _ h1 h2 h3).2.2.1
  · exact (kinds _ _ _ h3 h1 h2).2.2.1
  · exact (kinds _ _ _ h1 h3 h2).2.2.1
  · exact (kinds _ _ _ h3 h2 h1).2.2.2.1
  · exact (kinds _ _ _ h1 h2 h3).2.2.2.1
  · exact (kinds _ _ _ h1 h2 h3).2.2.2.2.1
  · exact (kinds _ _ _ h1 h3 h2).2.2.2.2.2
  · exact (kinds _ _ _ h1 h2 h3).2.2.2.2.2

theorem integrableOn_loopBound {s₁ s₂ s₃ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (i : Fin 12) : IntegrableOn (fun p : ℝ × ℝ => loopBound s₁ s₂ s₃ p.1 p.2 i) feynTri := by
  refine Measure.integrableOn_of_bounded volume_feynTri_lt_top.ne
    (measurable_loopBound measurable_const measurable_const measurable_const measurable_fst
      measurable_snd i).aestronglyMeasurable (M := 128) ?_
  refine ae_restrict_of_forall_mem measurableSet_feynTri fun p hp => ?_
  have hz : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
  rw [Real.norm_of_nonneg (loopBound_nonneg h1 h2 h3 hp.1.le hp.2.1.le hz i)]
  exact loopBound_le h1 h2 h3 hp.1.le hp.2.1.le hz i

theorem measurable_loopInt_fixed (s₁ s₂ s₃ : ℝ) (i : Fin 12) :
    Measurable fun p : ℝ × ℝ => loopInt s₁ s₂ s₃ p.1 p.2 i := by
  have kinds : ∀ s₁ s₂ s₃ : ℝ,
      Measurable (fun p : ℝ × ℝ => loopP s₁ s₂ s₃ p.1 p.2) ∧
      Measurable (fun p : ℝ × ℝ => loopQ s₁ s₂ s₃ p.1 p.2) ∧
      Measurable (fun p : ℝ × ℝ => loopR s₁ s₂ s₃ p.1 p.2) ∧
      Measurable (fun p : ℝ × ℝ => loopS s₁ s₂ s₃ p.1 p.2) ∧
      Measurable (fun p : ℝ × ℝ => loopT s₁ s₂ s₃ p.1 p.2) ∧
      Measurable (fun p : ℝ × ℝ => loopU s₁ s₂ s₃ p.1 p.2) := by
    intro s₁ s₂ s₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold loopP denA denB; fun_prop
    · unfold loopQ denA denB; fun_prop
    · unfold loopR denA; fun_prop
    · unfold loopS denA denB; fun_prop
    · unfold loopT denA; fun_prop
    · unfold loopU denA denB; fun_prop
  fin_cases i
  · exact (kinds _ _ _).1
  · exact (kinds _ _ _).1
  · exact (kinds _ _ _).2.1
  · exact (kinds _ _ _).2.1
  · exact (kinds _ _ _).2.2.1
  · exact (kinds _ _ _).2.2.1
  · exact (kinds _ _ _).2.2.1
  · exact (kinds _ _ _).2.2.2.1
  · exact (kinds _ _ _).2.2.2.1
  · exact (kinds _ _ _).2.2.2.2.1
  · exact (kinds _ _ _).2.2.2.2.2.neg
  · exact (kinds _ _ _).2.2.2.2.2

theorem integrableOn_loopInt_of_nonneg {s₁ s₂ s₃ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (i : Fin 12) : IntegrableOn (fun p : ℝ × ℝ => loopInt s₁ s₂ s₃ p.1 p.2 i) feynTri :=
  Integrable.mono' (integrableOn_loopBound h1 h2 h3 i)
    (measurable_loopInt_fixed s₁ s₂ s₃ i).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_feynTri fun p hp =>
      abs_loopInt_le_loopBound h1 h2 h3 hp.1.le hp.2.1.le (by linarith [hp.2.2]) i)

/-- The loop functions as integrals over the triangle. -/
theorem loopFun_eq {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) (i : Fin 12) :
    loopFun Q₁ Q₂ t i =
      ∫ p in feynTri, loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i :=
  (setIntegral_feynTri (integrableOn_loopInt_of_nonneg (sq_nonneg _) (sq_nonneg _)
    (thirdSq_pos h1 h2 ht).le i)).symm

theorem abs_loopFun_le {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) (i : Fin 12) :
    |loopFun Q₁ Q₂ t i| ≤ boundFun Q₁ Q₂ t i := by
  rw [loopFun_eq h1 h2 ht]
  refine norm_integral_le_of_norm_le (f := fun p : ℝ × ℝ =>
      loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) p.1 p.2 i)
    (integrableOn_loopBound (sq_nonneg _) (sq_nonneg _) (thirdSq_pos h1 h2 ht).le i) ?_
  exact ae_restrict_of_forall_mem measurableSet_feynTri fun p hp =>
    abs_loopInt_le_loopBound (sq_nonneg _) (sq_nonneg _) (thirdSq_pos h1 h2 ht).le hp.1.le
      hp.2.1.le (by linarith [hp.2.2]) i

theorem boundFun_nonneg {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : -1 < t) (i : Fin 12) :
    0 ≤ boundFun Q₁ Q₂ t i := (abs_nonneg _).trans (abs_loopFun_le h1 h2 ht i)

theorem momentumWeight_nonneg (Q₁ Q₂ : ℝ) (i : Fin 12) : 0 ≤ momentumWeight Q₁ Q₂ i := by
  have h : 0 ≤ Q₁ ^ 2 + Q₂ ^ 2 := by positivity
  fin_cases i
  · exact zero_le_one
  · exact zero_le_one
  · exact zero_le_one
  · exact zero_le_one
  all_goals exact h

/-! ### The majorants with the weight -/

/-- The majorant of the `i`-th term, with the weight `(1 + Q₁² + Q₂²)^δ`. -/
noncomputable def growMaj (δ : ℝ) (i : Fin 12) (q : ℝ × ℝ × ℝ) : ℝ :=
  (√(1 - q.2.2 ^ 2))⁻¹ *
    (grow δ q.1 q.2.1 * (momentumWeight q.1 q.2.1 i * boundFun q.1 q.2.1 q.2.2 i))

theorem measurable_momentumWeight (i : Fin 12) :
    Measurable fun q : ℝ × ℝ × ℝ => momentumWeight q.1 q.2.1 i := by
  have h : Measurable fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.1 ^ 2 := by fun_prop
  fin_cases i
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  all_goals exact h

theorem measurable_grow (δ : ℝ) : Measurable fun q : ℝ × ℝ × ℝ => grow δ q.1 q.2.1 := by
  unfold grow; fun_prop

theorem growMaj_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin 12) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    0 ≤ growMaj δ i q := by
  have h1 := boundFun_nonneg hq.1 hq.2.1 hq.2.2.1 i
  have h2 := momentumWeight_nonneg q.1 q.2.1 i
  have h3 : 0 ≤ grow δ q.1 q.2.1 := zero_le_one.trans (one_le_grow hδ _ _)
  unfold growMaj
  positivity

theorem integrableOn_growMaj {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (i : Fin 12) :
    IntegrableOn (growMaj δ i) domain := by
  obtain ⟨G, hG, hGb⟩ := (hasCore_loopBound i).exists_grow h0 hδ
  let F : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => (√(1 - q.1.2.2 ^ 2))⁻¹ *
    (grow δ q.1.1 q.1.2.1 * (momentumWeight q.1.1 q.1.2.1 i *
      loopBound (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i))
  have m3 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => thirdSq q.1.1 q.1.2.1 q.1.2.2 := by
    unfold thirdSq; fun_prop
  have hF : IntegrableOn F (domain ×ˢ feynTri) := by
    refine Integrable.mono' hG ?_ ?_
    · have k1 := (measurable_grow δ).comp
        (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1)
      have k2 := (measurable_momentumWeight i).comp
        (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1)
      have k3 := measurable_loopBound (α := (ℝ × ℝ × ℝ) × ℝ × ℝ) (f := fun q => q.1.1 ^ 2)
        (g := fun q => q.1.2.1 ^ 2) (by fun_prop) (by fun_prop) m3
        (x := fun q => q.2.1) (y := fun q => q.2.2) (by fun_prop) (by fun_prop) i
      exact ((by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
        (√(1 - q.1.2.2 ^ 2))⁻¹).mul (k1.mul (k2.mul k3))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem (measurableSet_domain.prod measurableSet_feynTri) ?_
      intro q hq
      have h1 := loopBound_nonneg (sq_nonneg q.1.1) (sq_nonneg q.1.2.1)
        (thirdSq_pos hq.1.1 hq.1.2.1 hq.1.2.2.1).le hq.2.1.le hq.2.2.1.le
        (by linarith [hq.2.2.2]) i
      have h2 := momentumWeight_nonneg q.1.1 q.1.2.1 i
      have h3 : 0 ≤ grow δ q.1.1 q.1.2.1 := zero_le_one.trans (one_le_grow h0 _ _)
      rw [Real.norm_of_nonneg (by simp only [F]; positivity)]
      exact hGb q hq
  have h' : Integrable F ((volume.restrict domain).prod (volume.restrict feynTri)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine h'.integral_prod_left.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [F, integral_const_mul]
  rfl

/-! ### The integrand -/

/-- The integrand is bounded by the majorants. -/
theorem exists_integrand_bound {m : ℝ} (hm : 0 < m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ domain,
    ∀ δ : ℝ, |integrand m q| * grow δ q.1 q.2.1 ≤ C * ∑ i, growMaj δ i q := by
  choose C hC h using fun i => exists_kernel_bound hm i
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun q hq δ => ?_⟩
  have g0 : 0 ≤ grow δ q.1 q.2.1 := by unfold grow; positivity
  have t0 : ∀ i, 0 ≤ growMaj δ i q := fun i => by
    have h1 := boundFun_nonneg hq.1 hq.2.1 hq.2.2.1 i
    have h2 := momentumWeight_nonneg q.1 q.2.1 i
    unfold growMaj
    positivity
  calc |integrand m q| * grow δ q.1 q.2.1
      ≤ (∑ i, |weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 m i| *
          |loopFun q.1 q.2.1 q.2.2 i|) * grow δ q.1 q.2.1 := by
        refine mul_le_mul_of_nonneg_right ?_ g0
        rw [integrand, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [← mul_assoc, abs_mul]
    _ ≤ (∑ i, C i * ((√(1 - q.2.2 ^ 2))⁻¹ * momentumWeight q.1 q.2.1 i) *
          boundFun q.1 q.2.1 q.2.2 i) * grow δ q.1 q.2.1 := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) g0
        have h2 := momentumWeight_nonneg q.1 q.2.1 i
        have h3 := hC i
        exact mul_le_mul (h i _ _ _ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
          (abs_loopFun_le hq.1 hq.2.1 hq.2.2.1 i) (abs_nonneg _) (by positivity)
    _ = ∑ i, C i * growMaj δ i q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold growMaj
        ring
    _ ≤ ∑ i, (∑ j, C j) * growMaj δ i q := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
          (t0 i)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- **Integrability with a slowly growing weight.** For every electron mass `m > 0` the
light-by-light integrand stays absolutely integrable after multiplication by a function which is
`O((1 + Q₁² + Q₂²)^(1/8))`. -/
theorem integrableOn_integrand_mul {m : ℝ} (hm : 0 < m) {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : Measurable ρ)
    {D : ℝ} (hD : ∀ q ∈ domain, |ρ q| ≤ D * grow (1 / 8) q.1 q.2.1) :
    IntegrableOn (fun q => integrand m q * ρ q) domain := by
  obtain ⟨C, hC, h⟩ := exists_integrand_bound hm
  have hG := (integrable_finsetSum Finset.univ fun i _ =>
    integrableOn_growMaj (δ := 1 / 8) (by norm_num) le_rfl i).const_mul (|D| * C)
  refine Integrable.mono' hG ((integrableOn_lblMaster hm).aestronglyMeasurable.mul
    hρ.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_)
  have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := zero_le_one.trans (one_le_grow (by norm_num) _ _)
  change |integrand m q * ρ q| ≤ _
  calc |integrand m q * ρ q| ≤ |integrand m q| * (|D| * grow (1 / 8) q.1 q.2.1) := by
        rw [abs_mul]
        gcongr
        exact (hD q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self D) g0)
    _ = |D| * (|integrand m q| * grow (1 / 8) q.1 q.2.1) := by ring
    _ ≤ |D| * (C * ∑ i, growMaj (1 / 8) i q) := 
        mul_le_mul_of_nonneg_left (h q hq _) (abs_nonneg D)
    _ = _ := by ring

/-! ### The vacuum polarization as a weight -/

theorem thirdSq_le {Q₁ Q₂ t : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t < 1) :
    thirdSq Q₁ Q₂ t ≤ 2 * (Q₁ ^ 2 + Q₂ ^ 2) := by
  have := mul_pos (mul_pos h1 h2) (sub_pos.2 ht)
  unfold thirdSq
  nlinarith [sq_nonneg (Q₁ - Q₂)]

/-- The three squares of the photon momenta are at most `2 (Q₁² + Q₂²)`. -/
theorem sq_le_of_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    q.1 ^ 2 ≤ 2 * (q.1 ^ 2 + q.2.1 ^ 2) ∧ q.2.1 ^ 2 ≤ 2 * (q.1 ^ 2 + q.2.1 ^ 2) ∧
      thirdSq q.1 q.2.1 q.2.2 ≤ 2 * (q.1 ^ 2 + q.2.1 ^ 2) :=
  ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1], by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1],
    thirdSq_le hq.1 hq.2.1 hq.2.2.2⟩

/-- The logarithm grows more slowly than the power `1/8`. -/
theorem piHatTwo_le_rpow {s : ℝ} (hs : 0 ≤ s) : piHatTwo s ≤ 8 / 3 * (1 + s) ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_rpow_div (x := 1 + s) (by linarith) (ε := 1 / 8) (by norm_num)
  linarith [LeptonInt.piHatTwo_le_log hs]

theorem piHatTwo_mul_le_grow {c s Q₁ Q₂ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : s ≤ 2 * (Q₁ ^ 2 + Q₂ ^ 2)) :
    piHatTwo (c * s) ≤ 8 / 3 * (1 + 2 * c) ^ (1 / 8 : ℝ) * grow (1 / 8) Q₁ Q₂ := by
  refine (piHatTwo_le_rpow (mul_nonneg hc hs)).trans ?_
  rw [mul_assoc, grow, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left h hc, sq_nonneg Q₁, sq_nonneg Q₂]

/-- The sum over the three photons of a function of the square of the momentum. -/
noncomputable def photonSum (P : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  P (q.1 ^ 2) + P (q.2.1 ^ 2) + P (thirdSq q.1 q.2.1 q.2.2)

theorem measurable_thirdSq : Measurable fun q : ℝ × ℝ × ℝ => thirdSq q.1 q.2.1 q.2.2 := by
  unfold thirdSq; fun_prop

theorem measurable_photonSum {P : ℝ → ℝ} (hP : Measurable P) : Measurable (photonSum P) :=
  ((hP.comp (by fun_prop)).add (hP.comp (by fun_prop))).add (hP.comp measurable_thirdSq)

theorem abs_photonSum_le {P : ℝ → ℝ} {D : ℝ} {q : ℝ × ℝ × ℝ} (hq : q ∈ domain)
    (h : ∀ s : ℝ, 0 < s → s ≤ 2 * (q.1 ^ 2 + q.2.1 ^ 2) → |P s| ≤ D) : |photonSum P q| ≤ 3 * D := by
  obtain ⟨h1, h2, h3⟩ := sq_le_of_mem hq
  have a1 := h _ (pow_pos hq.1 2) h1
  have a2 := h _ (pow_pos hq.2.1 2) h2
  have a3 := h _ (thirdSq_pos hq.1 hq.2.1 hq.2.2.1) h3
  have := abs_add_three (P (q.1 ^ 2)) (P (q.2.1 ^ 2)) (P (thirdSq q.1 q.2.1 q.2.2))
  unfold photonSum
  linarith

theorem abs_photonSum_piHat_le {c : ℝ} (hc : 0 ≤ c) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    |photonSum (fun s => piHatTwo (c * s)) q| ≤
      8 * (1 + 2 * c) ^ (1 / 8 : ℝ) * grow (1 / 8) q.1 q.2.1 := by
  have h := abs_photonSum_le (P := fun s => piHatTwo (c * s)) hq fun s hs h => by
    rw [abs_of_nonneg (LeptonInt.piHatTwo_nonneg (mul_nonneg hc hs.le))]
    exact piHatTwo_mul_le_grow hc hs.le h
  linarith

/-- **Integrability with the vacuum polarization.** The light-by-light integrand times the sum of
the renormalized one-loop vacuum polarization `piHatTwo (c Q²)` at the three photon momenta is
absolutely integrable, for every electron mass `m > 0` and every `c ≥ 0`. -/
theorem integrableOn_integrand_piSum {m : ℝ} (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun q => integrand m q * photonSum (fun s => piHatTwo (c * s)) q) domain :=
  integrableOn_integrand_mul hm (measurable_photonSum (measurable_piHatTwo.comp (by fun_prop)))
    fun _ hq => abs_photonSum_piHat_le hc hq

end QED.TotalProof.Lbl

end
