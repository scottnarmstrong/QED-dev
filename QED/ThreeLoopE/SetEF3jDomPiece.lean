/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite differences of one monomial

`jdP d m si ti α` is the prefactor times the integral over the interpolation parameters of the
norm of the kernel times the monomial `m`. It is dominated, uniformly in the dimension, when the
exponent condition holds (`jdP_dom`). The differences of the kernel times a monomial, in one or in
both parameters, are bounded by such integrals of the derivative monomials.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE.SetEF3j

open SetESep

/-- The integrated norm of a monomial. -/
@[expose] noncomputable def jdP (d : ℂ) (m : JMon) (si ti : Bool) (α : Fin 6 → ℝ) : ℝ :=
  jdPre α * ∫ p in sepSquare, ‖jdK d m (jdSel si p.1) (jdSel ti p.2) α‖

variable {α : Fin 6 → ℝ}

/-- The closed unit square. -/
@[expose] def jdSq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private theorem sq_sub : sepSquare ⊆ jdSq := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem blocks_cont (h : ∀ i, 0 < α i) {p : ℝ × ℝ} (h1 : 0 ≤ p.1) :
    ContinuousAt (fun p : ℝ × ℝ => jdB p.1 α) p ∧ ContinuousAt (fun p : ℝ × ℝ => jdW p.1 α) p ∧
      ContinuousAt (fun p : ℝ × ℝ => jdC p.1 p.2 α) p ∧
      ContinuousAt (fun p : ℝ × ℝ => jdT p.1 p.2 α) p := by
  have cB : ContinuousAt (fun p : ℝ × ℝ => jdB p.1 α) p := by unfold jdB; fun_prop
  have cW : ContinuousAt (fun p : ℝ × ℝ => jdW p.1 α) p := continuousAt_const.add cB
  have cC : ContinuousAt (fun p : ℝ × ℝ => jdC p.1 p.2 α) p :=
    continuousAt_const.add (continuousAt_snd.mul
      ((continuousAt_const.mul cB).div cW (jdW_pos h h1).ne'))
  exact ⟨cB, cW, cC, continuousAt_const.add cC⟩

private theorem jdMon_cont (h : ∀ i, 0 < α i) (m : JMon) {p : ℝ × ℝ} (h1 : 0 ≤ p.1)
    (h2 : 0 ≤ p.2) : ContinuousAt (fun p : ℝ × ℝ => p.2 ^ m.n * jdMon m p.1 p.2 α) p := by
  obtain ⟨cB, cW, cC, cT⟩ := blocks_cont h h1
  have pW := (jdW_pos h h1).ne'; have pT := (jdT_pos h h1 h2).ne'
  have pB := (jdB_pos h h1).ne'; have pC := (jdC_pos h h1 h2).ne'
  have p1 := (h 1).ne'
  unfold jdMon
  exact (continuousAt_snd.pow _).mul ((((continuousAt_const.mul
    ((cW.inv₀ pW).zpow₀ _ (Or.inl (inv_ne_zero pW)))).mul
    ((cT.inv₀ pT).zpow₀ _ (Or.inl (inv_ne_zero pT)))).mul continuousAt_const).mul
    (((cB.div cW pW).zpow₀ _ (Or.inl (div_ne_zero pB pW))).mul
      ((continuousAt_const.div cW pW).zpow₀ _ (Or.inl (div_ne_zero p1 pW)))) |>.mul
    ((cC.div cT pT).zpow₀ _ (Or.inl (div_ne_zero pC pT))))

private theorem jdPhi_cont (h : ∀ i, 0 < α i) {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) :
    ContinuousAt (fun p : ℝ × ℝ => jdPhi p.1 p.2 α) p ∧ ContinuousAt (fun p : ℝ × ℝ =>
      Real.log (jV α) + Real.log (jdW p.1 α) + Real.log (jdT p.1 p.2 α)) p := by
  obtain ⟨cB, cW, cC, cT⟩ := blocks_cont h h1
  have pW := (jdW_pos h h1).ne'; have pT := (jdT_pos h h1 h2).ne'
  exact ⟨(continuousAt_const.add ((cB.pow 2).div cW pW)).add ((cC.pow 2).div cT pT),
    (continuousAt_const.add (cW.log pW)).add (cT.log pT)⟩

theorem continuousAt_jdK (d : ℂ) (m : JMon) (h : ∀ i, 0 < α i) {p : ℝ × ℝ} (h1 : 0 ≤ p.1)
    (h2 : 0 ≤ p.2) : ContinuousAt (fun p : ℝ × ℝ => jdK d m p.1 p.2 α) p := by
  obtain ⟨c1, c2⟩ := jdPhi_cont h h1 h2
  exact (Complex.continuous_ofReal.continuousAt.comp (jdMon_cont h m h1 h2)).mul
    (Complex.continuous_exp.continuousAt.comp ((continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp c2)).sub
        (Complex.continuous_ofReal.continuousAt.comp c1)))

theorem continuousAt_jdMaj (m : JMon) (h : ∀ i, 0 < α i) {p : ℝ × ℝ} (h1 : 0 ≤ p.1)
    (h2 : 0 ≤ p.2) : ContinuousAt (fun p : ℝ × ℝ => jdMaj m p.1 p.2 α) p := by
  obtain ⟨c1, c2⟩ := jdPhi_cont h h1 h2
  obtain ⟨-, cW, -, cT⟩ := blocks_cont h h1
  have pW := (jdW_pos h h1).ne'; have pT := (jdT_pos h h1 h2).ne'
  have two {f : ℝ × ℝ → ℝ} (hf : ContinuousAt f p) (h0 : f p ≠ 0) :
      ContinuousAt (fun p => jdTwo (f p)) p :=
    (hf.rpow_const (Or.inl h0)).add (hf.rpow_const (Or.inl h0))
  exact ((continuousAt_const.mul (jdMon_cont h m h1 h2)).mul
    ((continuousAt_const.mul (two cW pW)).mul (two cT pT))).mul
    (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul c2).sub c1))

private theorem sel_cont (si ti : Bool) :
    Continuous fun p : ℝ × ℝ => (jdSel si p.1, jdSel ti p.2) := by
  cases si <;> cases ti <;> simp only [jdSel, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

private theorem sel_nonneg (i : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ jdSel i x := by
  cases i <;> simp [jdSel, hx]

private theorem sel_integrable {f : ℝ × ℝ → ℝ} (si ti : Bool)
    (hf : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → ContinuousAt f p) :
    IntegrableOn (fun p : ℝ × ℝ => f (jdSel si p.1, jdSel ti p.2)) sepSquare := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => f (jdSel si p.1, jdSel ti p.2)) jdSq := fun p hp =>
    ((hf _ (sel_nonneg si hp.1.1) (sel_nonneg ti hp.2.1)).comp
      (f := fun p : ℝ × ℝ => (jdSel si p.1, jdSel ti p.2))
        (sel_cont si ti).continuousAt).continuousWithinAt
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set sq_sub

theorem jdK_integrable (d : ℂ) (m : JMon) (h : ∀ i, 0 < α i) (si ti : Bool) :
    IntegrableOn (fun p : ℝ × ℝ => ‖jdK d m (jdSel si p.1) (jdSel ti p.2) α‖) sepSquare :=
  sel_integrable (f := fun p => ‖jdK d m p.1 p.2 α‖) si ti fun _ h1 h2 =>
    (continuousAt_jdK d m h h1 h2).norm

/-- **Domination of one admissible monomial**, uniformly in the dimension. -/
theorem jdP_dom {m : JMon} {si ti : Bool} (hm : jdOk si ti m = true) :
    ∃ g : (Fin 6 → ℝ) → ℝ, IntegrableOn g jdOrth ∧
      ∀ d : ℂ, ‖d - 4‖ ≤ 1 / 50 → ∀ α ∈ jdOrth, jdP d m si ti α ≤ g α := by
  refine ⟨_, jdMaj_integrable hm, fun d hd α hα => ?_⟩
  have h := mem_jdOrth.1 hα
  rw [jdP, ← integral_const_mul]
  refine setIntegral_mono_on ((jdK_integrable d m h si ti).const_mul _)
    (sel_integrable (f := fun p => jdMaj m p.1 p.2 α) si ti fun _ h1 h2 =>
      continuousAt_jdMaj m h h1 h2) (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
  exact norm_jdK_le hd m h (jdSel_pos hp.1.1).le (jdSel_pos hp.2.1).le

theorem jdP_nonneg (d : ℂ) (m : JMon) (si ti : Bool) (h : ∀ i, 0 < α i) :
    0 ≤ jdP d m si ti α :=
  mul_nonneg (jdPre_pos h).le (integral_nonneg fun _ => norm_nonneg _)

/-! ### Derivative monomials -/

theorem mem_jpDs (d : ℂ) (m : JMon) : ∀ q ∈ jdDs d m, q.1 = 0 ∨ q.2 ∈ jpDs m := by
  intro q hq
  simp only [jdDs, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold jpDs
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · cases h : QED.Algebra.IBPCert.intIsZero m.b
    · simp
    · left; simp [QED.Algebra.IBPCert.eq_zero_of_intIsZero h]
  · simp
  · simp
  · simp
  · cases h : QED.Algebra.IBPCert.intIsZero m.c
    · simp
    · left; simp [QED.Algebra.IBPCert.eq_zero_of_intIsZero h]
  · simp
  · simp

theorem mem_jpDt (d : ℂ) (m : JMon) : ∀ q ∈ jdDt d m, q.1 = 0 ∨ q.2 ∈ jpDt m := by
  intro q hq
  simp only [jdDt, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold jpDt
  rcases hq with rfl | rfl | rfl | rfl
  · simp
  · cases h : QED.Algebra.IBPCert.intIsZero m.c
    · simp
    · left; simp [QED.Algebra.IBPCert.eq_zero_of_intIsZero h]
  · simp
  · simp

/-! ### Finite differences -/

/-- The weighted sum of the integrated norms of a list of terms. -/
@[expose] noncomputable def jdQ (d : ℂ) (L : List (ℂ × JMon)) (si ti : Bool)
    (α : Fin 6 → ℝ) : ℝ := (L.map fun q => ‖q.1‖ * jdP d q.2 si ti α).sum

private theorem norm_jdSum_le (d : ℂ) (L : List (ℂ × JMon)) (s t : ℝ) :
    ‖jdSum d L s t α‖ ≤ (L.map fun q => ‖q.1‖ * ‖jdK d q.2 s t α‖).sum := by
  induction L with
  | nil => simp [jdSum]
  | cons q L ih =>
    simp only [jdSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ih)

private theorem jdSum_contAt (d : ℂ) (L : List (ℂ × JMon)) (h : ∀ i, 0 < α i) {p : ℝ × ℝ}
    (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) : ContinuousAt (fun p : ℝ × ℝ => jdSum d L p.1 p.2 α) p := by
  induction L with
  | nil => simpa [jdSum] using continuousAt_const
  | cons q L ih =>
    simp only [jdSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (continuousAt_const.mul (continuousAt_jdK d q.2 h h1 h2)).add ih

private theorem integral_jdSum_le (d : ℂ) (L : List (ℂ × JMon)) (h : ∀ i, 0 < α i)
    (si ti : Bool) : jdPre α * ∫ p in sepSquare, ‖jdSum d L (jdSel si p.1) (jdSel ti p.2) α‖ ≤
      jdQ d L si ti α := by
  have hi (L : List (ℂ × JMon)) : IntegrableOn (fun p : ℝ × ℝ =>
      (L.map fun q => ‖q.1‖ * ‖jdK d q.2 (jdSel si p.1) (jdSel ti p.2) α‖).sum) sepSquare := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((jdK_integrable d q.2 h si ti).const_mul _).add ih
  refine (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hi L)
    (Filter.Eventually.of_forall fun p => norm_jdSum_le d L _ _)) (jdPre_pos h).le).trans_eq ?_
  induction L with
  | nil => simp [jdQ]
  | cons q L ih =>
    simp only [jdQ, List.map_cons, List.sum_cons] at ih ⊢
    rw [integral_add ((jdK_integrable d q.2 h si ti).const_mul _) (hi L), mul_add, ih,
      integral_const_mul, jdP]
    ring

private theorem vol_one : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp

private theorem sq_fst (f : ℝ → ℝ) : ∫ p in sepSquare, f p.1 = ∫ s in Ioo (0 : ℝ) 1, f s := by
  have h := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) f fun _ => (1 : ℝ)
  rw [vol_one, mul_one, Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  simpa only [sepSquare, mul_one] using h

private theorem sq_snd (f : ℝ → ℝ) : ∫ p in sepSquare, f p.2 = ∫ s in Ioo (0 : ℝ) 1, f s := by
  have h := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) (fun _ => (1 : ℝ)) f
  rw [vol_one, one_mul, Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  simpa only [sepSquare, one_mul] using h

/-- The value at the exponent `(1, 1)`. -/
theorem jdK_le (d : ℂ) (m : JMon) : jdPre α * ‖jdK d m 1 1 α‖ = jdP d m false false α := by
  have := sq_fst fun _ => ‖jdK d m 1 1 α‖
  simp only [jdP, jdSel, Bool.false_eq_true, ite_false]
  rw [this]; simp

private theorem cont_fst (d : ℂ) (L : List (ℂ × JMon)) (h : ∀ i, 0 < α i) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun s => jdSum d L s t α) (Icc 0 1) := fun s hs =>
  ((jdSum_contAt d L h (p := (s, t)) hs.1 ht).comp (f := fun s : ℝ => (s, t))
    (by fun_prop)).continuousWithinAt

private theorem cont_snd (d : ℂ) (L : List (ℂ × JMon)) (h : ∀ i, 0 < α i) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t => jdSum d L s t α) (Icc 0 1) := fun t ht =>
  ((jdSum_contAt d L h (p := (s, t)) hs ht.1).comp (f := fun t : ℝ => (s, t))
    (by fun_prop)).continuousWithinAt

/-- The difference in `s` at `t = 1`. -/
theorem jdK_diff_s (d : ℂ) (m : JMon) (h : ∀ i, 0 < α i) :
    jdPre α * ‖jdK d m 1 1 α - jdK d m 0 1 α‖ ≤ jdQ d (jdDs d m) true false α := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (jdPre_pos h).le)
    (integral_jdSum_le d (jdDs d m) h true false)
  refine (sep_norm_sub_le (fun s hs => hasDerivAt_jdK_s d m h hs.1 zero_le_one)
    (cont_fst d _ h zero_le_one)).trans_eq ?_
  exact (sq_fst fun s => ‖jdSum d (jdDs d m) s 1 α‖).symm

/-- The difference in `t` at `s = 1`. -/
theorem jdK_diff_t (d : ℂ) (m : JMon) (hn : m.n = 0) (h : ∀ i, 0 < α i) :
    jdPre α * ‖jdK d m 1 1 α - jdK d m 1 0 α‖ ≤ jdQ d (jdDt d m) false true α := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (jdPre_pos h).le)
    (integral_jdSum_le d (jdDt d m) h false true)
  refine (sep_norm_sub_le (fun t ht => hasDerivAt_jdK_t d m hn h zero_le_one ht.1)
    (cont_snd d _ h zero_le_one)).trans_eq ?_
  exact (sq_snd fun t => ‖jdSum d (jdDt d m) 1 t α‖).symm

private theorem jdSum_square_integrable (d : ℂ) (L : List (ℂ × JMon)) (h : ∀ i, 0 < α i) :
    Integrable (fun p : ℝ × ℝ => ‖jdSum d L p.1 p.2 α‖)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have := sel_integrable (f := fun p => ‖jdSum d L p.1 p.2 α‖) true true fun _ h1 h2 =>
    (jdSum_contAt d L h h1 h2).norm
  simpa only [sepSquare, IntegrableOn, jdSel, ite_true] using this

/-- One term of the mixed difference. -/
private theorem mixed_one (d : ℂ) (m : JMon) (h : ∀ i, 0 < α i) :
    ∫ t in Ioo (0 : ℝ) 1, ‖jdK d m 1 t α - jdK d m 0 t α‖ ≤
      ∫ p in sepSquare, ‖jdSum d (jdDs d m) p.1 p.2 α‖ := by
  have hi := jdSum_square_integrable d (jdDs d m) h
  have e : ∫ p in sepSquare, ‖jdSum d (jdDs d m) p.1 p.2 α‖ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, ‖jdSum d (jdDs d m) s t α‖ := by
    rw [sepSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm _ hi
  rw [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_right ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  exact sep_norm_sub_le (fun s hs => hasDerivAt_jdK_s d m h hs.1 ht.1.le)
    (cont_fst d _ h ht.1.le)

private theorem mixed_list (d : ℂ) (h : ∀ i, 0 < α i) : ∀ L : List (ℂ × JMon),
    ∫ t in Ioo (0 : ℝ) 1, ‖jdSum d L 1 t α - jdSum d L 0 t α‖ ≤
      (L.map fun q => ‖q.1‖ * ∫ p in sepSquare, ‖jdSum d (jdDs d q.2) p.1 p.2 α‖).sum
  | [] => by simp [jdSum]
  | q :: L => by
    have ih := mixed_list d h L
    have ci (L : List (ℂ × JMon)) : IntegrableOn
        (fun t => ‖jdSum d L 1 t α - jdSum d L 0 t α‖) (Ioo 0 1) :=
      ((((cont_snd d L h zero_le_one).sub (cont_snd d L h le_rfl)).norm).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have c1 : IntegrableOn (fun t => ‖jdK d q.2 1 t α - jdK d q.2 0 t α‖) (Ioo 0 1) := by
      simpa [jdSum] using ci [(1, q.2)]
    calc _ ≤ ∫ t in Ioo (0 : ℝ) 1, (‖q.1‖ * ‖jdK d q.2 1 t α - jdK d q.2 0 t α‖ +
          ‖jdSum d L 1 t α - jdSum d L 0 t α‖) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((c1.const_mul _).add (ci L)) (Filter.Eventually.of_forall fun t => ?_)
          have e : jdSum d (q :: L) 1 t α - jdSum d (q :: L) 0 t α =
              q.1 * (jdK d q.2 1 t α - jdK d q.2 0 t α) + (jdSum d L 1 t α - jdSum d L 0 t α) := by
            simp only [jdSum, List.map_cons, List.sum_cons]; ring
          simp only [e]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le le_rfl)
      _ = ‖q.1‖ * (∫ t in Ioo (0 : ℝ) 1, ‖jdK d q.2 1 t α - jdK d q.2 0 t α‖) +
          ∫ t in Ioo (0 : ℝ) 1, ‖jdSum d L 1 t α - jdSum d L 0 t α‖ := by
          rw [integral_add (c1.const_mul _) (ci L), integral_const_mul]
      _ ≤ _ := by
          rw [List.map_cons, List.sum_cons]
          exact add_le_add (mul_le_mul_of_nonneg_left (mixed_one d q.2 h) (norm_nonneg _)) ih

/-- The mixed difference. -/
theorem jdK_diff_st (d : ℂ) (m : JMon) (hn : m.n = 0) (h : ∀ i, 0 < α i) :
    jdPre α * ‖jdK d m 1 1 α - jdK d m 0 1 α - (jdK d m 1 0 α - jdK d m 0 0 α)‖ ≤
      ((jdDt d m).map fun q => ‖q.1‖ * jdQ d (jdDs d q.2) true true α).sum := by
  have h1 := sep_norm_sub_le (F := fun t => jdK d m 1 t α - jdK d m 0 t α)
    (F' := fun t => jdSum d (jdDt d m) 1 t α - jdSum d (jdDt d m) 0 t α)
    (fun t ht => (hasDerivAt_jdK_t d m hn h zero_le_one ht.1).sub
      (hasDerivAt_jdK_t d m hn h le_rfl ht.1))
    ((cont_snd d _ h zero_le_one).sub (cont_snd d _ h le_rfl))
  refine (mul_le_mul_of_nonneg_left (h1.trans (mixed_list d h _)) (jdPre_pos h).le).trans ?_
  induction jdDt d m with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ ih
    have := integral_jdSum_le d (jdDs d q.2) h true true
    simp only [jdSel, ite_true] at this
    calc _ = ‖q.1‖ * (jdPre α * ∫ p in sepSquare, ‖jdSum d (jdDs d q.2) p.1 p.2 α‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)

end QED.ThreeLoopE.SetEF3j
