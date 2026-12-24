/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartCorner
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The swap rule for iterated finite parts

For `F` with a decomposition `SwapDecomp m F h` both iterated finite parts exist, and

  `FP_y FP_x F - FP_x FP_y F = ∑_{k ≤ m} FP_v [h k v * (-log v) ^ (k + 1) / (k + 1)]`

(`SwapDecomp.swap`). Products and integrable functions contribute nothing; each corner term
contributes one summand. The constructors and closure lemmas for `SwapDecomp` allow one to verify
the hypothesis term by term.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {F F' : ℝ → ℝ → ℝ} {A B c c' : ℝ} {m : ℕ} {h h' : ℕ → ℝ → ℝ}

/-! ### Iterated finite parts -/

theorem HasIterFP.congr (H : HasIterFP F A) (e : ∀ x, 0 < x → ∀ y, 0 < y → F x y = F' x y) :
    HasIterFP F' A := by
  obtain ⟨G, h1, h2⟩ := H
  refine ⟨G, ?_, h2⟩
  filter_upwards [h1, ae_dlog_pos] with y hy hy0
  exact hy.congr fun x hx => e x hx y hy0

theorem HasIterFP.add (H : HasIterFP F A) (H' : HasIterFP F' B) :
    HasIterFP (fun x y => F x y + F' x y) (A + B) := by
  obtain ⟨G, h1, h2⟩ := H
  obtain ⟨G', h1', h2'⟩ := H'
  refine ⟨fun y => G y + G' y, ?_, h2.add h2'⟩
  filter_upwards [h1, h1'] with y hy hy' using hy.add hy'

theorem HasIterFP.const_mul (H : HasIterFP F A) (q : ℝ) :
    HasIterFP (fun x y => q * F x y) (q * A) := by
  obtain ⟨G, h1, h2⟩ := H
  exact ⟨fun y => q * G y, h1.mono fun y hy => hy.const_mul q, h2.const_mul q⟩

theorem hasIterFP_mul {a b : ℝ → ℝ} (ha : HasFP a A) (hb : HasFP b B) :
    HasIterFP (fun x y => a x * b y) (A * B) :=
  ⟨fun y => A * b y, .of_forall fun y =>
    (by simpa only [mul_comm] using ha.const_mul (b y)), hb.const_mul A⟩

theorem hasIterFP_of_integrable
    (hF : Integrable (Function.uncurry F) (dlogMeasure.prod dlogMeasure)) :
    HasIterFP F (∫ z, Function.uncurry F z ∂dlogMeasure.prod dlogMeasure) := by
  refine ⟨fun y => ∫ x, F x y ∂dlogMeasure,
    hF.prod_left_ae.mono fun y hy => hasFP_of_integrable hy, ?_⟩
  rw [integral_prod_symm _ hF]
  exact hasFP_of_integrable hF.integral_prod_right

/-- The value of an iterated finite part, in terms of `FP`; the function `FP` is applied only to
functions that have a finite part, except on a null set of `y`. -/
theorem HasIterFP.fp_eq (H : HasIterFP F A) :
    (∀ᵐ y ∂dlogMeasure, FPable fun x => F x y) ∧ FPable (fun y => FP fun x => F x y) ∧
      (FP fun y => FP fun x => F x y) = A := by
  obtain ⟨G, h1, h2⟩ := H
  have h3 : HasFP (fun y => FP fun x => F x y) A := h2.congr_ae (h1.mono fun y hy => hy.fp_eq.symm)
  exact ⟨h1.mono fun y hy => hy.fpable, h3.fpable, h3.fp_eq⟩

theorem HasIterFP.unique (H : HasIterFP F A) (H' : HasIterFP F B) : A = B :=
  H.fp_eq.2.2.symm.trans H'.fp_eq.2.2

private theorem hasIterFP_of_log {G : ℝ → ℝ}
    (h1 : ∀ t, HasFPR (fun s => F (exp s) (exp t)) (G t)) (h2 : HasFPR G A) : HasIterFP F A := by
  refine ⟨fun y => G (log y), ae_dlog_iff.2 (.of_forall fun t => ?_), hasFP_iff.2 ?_⟩
  · simpa only [log_exp] using hasFP_iff.2 (h1 t)
  · simpa only [log_exp] using h2

/-! ### The two orders -/

/-- Both iterated finite parts exist, and "first `x`, then `y`" minus "first `y`, then `x`"
is `c`. -/
def HasSwapDefect (F : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ A B, HasIterFP F A ∧ HasIterFP (fun y x => F x y) B ∧ A - B = c

theorem HasSwapDefect.congr (H : HasSwapDefect F c)
    (e : ∀ x, 0 < x → ∀ y, 0 < y → F x y = F' x y) : HasSwapDefect F' c := by
  obtain ⟨A, B, h1, h2, h3⟩ := H
  exact ⟨A, B, h1.congr e, h2.congr fun y hy x hx => e x hx y hy, h3⟩

theorem HasSwapDefect.add (H : HasSwapDefect F c) (H' : HasSwapDefect F' c') :
    HasSwapDefect (fun x y => F x y + F' x y) (c + c') := by
  obtain ⟨A, B, h1, h2, rfl⟩ := H
  obtain ⟨A', B', h1', h2', rfl⟩ := H'
  exact ⟨_, _, h1.add h1', h2.add h2', by ring⟩

theorem hasSwapDefect_mul {a b : ℝ → ℝ} (ha : FPable a) (hb : FPable b) :
    HasSwapDefect (fun x y => a x * b y) 0 :=
  ⟨_, _, hasIterFP_mul ha.hasFP hb.hasFP,
    (hasIterFP_mul hb.hasFP ha.hasFP).congr fun _ _ _ _ => mul_comm _ _, by ring⟩

theorem hasSwapDefect_of_integrable
    (hF : Integrable (Function.uncurry F) (dlogMeasure.prod dlogMeasure)) :
    HasSwapDefect F 0 := by
  refine ⟨_, _, hasIterFP_of_integrable hF, hasIterFP_of_integrable hF.swap, ?_⟩
  exact sub_eq_zero.2 (integral_prod_swap (Function.uncurry F)).symm

theorem hasSwapDefect_zero : HasSwapDefect (fun _ _ => 0) 0 :=
  hasSwapDefect_of_integrable (integrable_zero _ _ _)

/-- The corner term: first `x`, then `y` gives zero; the other order gives minus the moment. -/
theorem hasSwapDefect_corner {g : ℝ → ℝ} (hg : ClassE g) (k : ℕ) :
    HasSwapDefect (cornerTerm k g) (FP fun v => g v * (-log v) ^ (k + 1) / (k + 1)) := by
  obtain ⟨P, Q, hG⟩ := (classE_iff.1 hg).exists_moments
  have e (s t : ℝ) : cornerTerm k g (exp s) (exp t) =
      if t < 0 then t ^ k * g (exp (s - t)) else 0 := by
    simp only [cornerTerm, exp_lt_one_iff, log_exp, exp_sub]
  obtain ⟨G, h1, h2⟩ := corner_fst (H := fun s => g (exp s)) (by simpa using hG 0) k
  have hM : HasFP (fun v => g v * (-log v) ^ (k + 1) / (k + 1)) _ :=
    hasFP_iff.2 (by simpa only [log_exp] using corner_moment hG k)
  rw [hM.fp_eq]
  refine ⟨0, _, hasIterFP_of_log (by simpa only [e] using h1) h2,
    hasIterFP_of_log (fun s => ?_) (corner_snd_outer hG P Q k), by rw [zero_sub, neg_neg]⟩
  simpa only [e] using corner_snd_inner hG k s

theorem hasSwapDefect_list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ → ℝ} {c : β → ℝ}
    (H : ∀ q ∈ L, HasSwapDefect (F q) (c q)) :
    HasSwapDefect (fun x y => (L.map fun q => F q x y).sum) (L.map c).sum := by
  induction L with
  | nil => simpa using hasSwapDefect_zero
  | cons q L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (H q (by simp)).add (ih fun r hr => H r (by simp [hr]))

/-! ### The swap rule -/

/-- **Swap rule**, in terms of the values of the two iterated finite parts. -/
theorem SwapDecomp.hasSwapDefect (H : SwapDecomp m F h) : HasSwapDefect F
    (∑ k ∈ Finset.range (m + 1), FP fun v => h k v * (-log v) ^ (k + 1) / (k + 1)) := by
  obtain ⟨hh, L, R, hL, hR, e⟩ := H
  have h1 := hasSwapDefect_list_sum L (F := fun p x y => p.1 x * p.2 y) (c := fun _ => 0)
    fun p hp => hasSwapDefect_mul (hL p hp).1 (hL p hp).2
  have h2 := hasSwapDefect_list_sum (Finset.range (m + 1)).toList
    fun k _ => hasSwapDefect_corner (hh k) k
  simp only [Finset.sum_map_toList] at h2
  have h3 := ((h1.add h2).add (hasSwapDefect_of_integrable hR)).congr
    fun x hx y hy => (e x hx y hy).symm
  simpa using h3

theorem SwapDecomp.hasIterFP (H : SwapDecomp m F h) :
    ∃ A B : ℝ, HasIterFP F A ∧ HasIterFP (fun y x => F x y) B ∧
      A - B = ∑ k ∈ Finset.range (m + 1), FP fun v => h k v * (-log v) ^ (k + 1) / (k + 1) :=
  H.hasSwapDefect

/-- **Swap rule** for iterated finite parts. For almost every value of the outer variable the
inner finite part exists, it has a finite part as a function of the outer variable, and the
difference of the two orders is the sum of the finite parts of the corner profiles. -/
theorem SwapDecomp.swap (H : SwapDecomp m F h) :
    (∀ᵐ y ∂dlogMeasure, FPable fun x => F x y) ∧ FPable (fun y => FP fun x => F x y) ∧
    (∀ᵐ x ∂dlogMeasure, FPable fun y => F x y) ∧ FPable (fun x => FP fun y => F x y) ∧
    (FP fun y => FP fun x => F x y) - (FP fun x => FP fun y => F x y) =
      ∑ k ∈ Finset.range (m + 1), FP fun v => h k v * (-log v) ^ (k + 1) / (k + 1) := by
  obtain ⟨A, B, h1, h2, h3⟩ := H.hasSwapDefect
  obtain ⟨a1, a2, a3⟩ := h1.fp_eq
  obtain ⟨b1, b2, b3⟩ := h2.fp_eq
  exact ⟨a1, a2, b1, b2, by rw [a3, b3, h3]⟩

/-! ### Constructors and closure of the decomposition -/

theorem SwapDecomp.congr (H : SwapDecomp m F h)
    (e : ∀ x, 0 < x → ∀ y, 0 < y → F x y = F' x y) : SwapDecomp m F' h := by
  obtain ⟨hh, L, R, hL, hR, e'⟩ := H
  exact ⟨hh, L, R, hL, hR, fun x hx y hy => (e x hx y hy).symm.trans (e' x hx y hy)⟩

theorem SwapDecomp.remainder {R : ℝ → ℝ → ℝ}
    (hR : Integrable (Function.uncurry R) (dlogMeasure.prod dlogMeasure)) : SwapDecomp m R 0 :=
  ⟨fun _ => classE_zero, [], R, by simp, hR, fun x _ y _ => by simp [cornerTerm]⟩

theorem SwapDecomp.zero : SwapDecomp m (fun _ _ => 0) 0 :=
  .remainder (integrable_zero _ _ _)

theorem SwapDecomp.tensor {a b : ℝ → ℝ} (ha : FPable a) (hb : FPable b) :
    SwapDecomp m (fun x y => a x * b y) 0 :=
  ⟨fun _ => classE_zero, [(a, b)], fun _ _ => 0, by simp [ha, hb], integrable_zero _ _ _,
    fun x _ y _ => by simp [cornerTerm]⟩

theorem SwapDecomp.corner {g : ℝ → ℝ} {k : ℕ} (hk : k ≤ m) (hg : ClassE g) :
    SwapDecomp m (cornerTerm k g) (Pi.single k g) := by
  refine ⟨fun j => ?_, [], fun _ _ => 0, by simp, integrable_zero _ _ _, fun x _ y _ => ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · simpa using hg
    · simpa [hj] using classE_zero
  · rw [Finset.sum_eq_single_of_mem k (by simpa [Nat.lt_succ_iff] using hk)]
    · simp
    · intro j _ hj
      simp [hj, cornerTerm]

theorem SwapDecomp.add (H : SwapDecomp m F h) (H' : SwapDecomp m F' h') :
    SwapDecomp m (fun x y => F x y + F' x y) (fun k v => h k v + h' k v) := by
  obtain ⟨hh, L, R, hL, hR, e⟩ := H
  obtain ⟨hh', L', R', hL', hR', e'⟩ := H'
  refine ⟨fun k => (hh k).add (hh' k), L ++ L', fun x y => R x y + R' x y, fun p hp => ?_,
    hR.add hR', fun x hx y hy => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [hL p hp, hL' p hp]
  · have h1 (k : ℕ) : cornerTerm k (fun v => h k v + h' k v) x y =
        cornerTerm k (h k) x y + cornerTerm k (h' k) x y := by
      unfold cornerTerm; split_ifs <;> ring
    simp only [e x hx y hy, e' x hx y hy, h1, Finset.sum_add_distrib, List.map_append,
      List.sum_append]
    ring

theorem SwapDecomp.const_mul (H : SwapDecomp m F h) (q : ℝ) :
    SwapDecomp m (fun x y => q * F x y) (fun k v => q * h k v) := by
  obtain ⟨hh, L, R, hL, hR, e⟩ := H
  refine ⟨fun k => (hh k).const_mul q, L.map fun p => (fun x => q * p.1 x, p.2),
    fun x y => q * R x y, fun p hp => ?_, hR.const_mul q, fun x hx y hy => ?_⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨(hL p' hp').1.const_mul q, (hL p' hp').2⟩
  · have h1 (k : ℕ) : cornerTerm k (fun v => q * h k v) x y = q * cornerTerm k (h k) x y := by
      unfold cornerTerm; split_ifs <;> ring
    simp only [e x hx y hy, h1, ← Finset.mul_sum, List.map_map, Function.comp_def, mul_assoc,
      List.sum_map_mul_left]
    ring

theorem SwapDecomp.list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ → ℝ} {h : β → ℕ → ℝ → ℝ}
    (H : ∀ q ∈ L, SwapDecomp m (F q) (h q)) :
    SwapDecomp m (fun x y => (L.map fun q => F q x y).sum)
      (fun k v => (L.map fun q => h q k v).sum) := by
  induction L with
  | nil => exact SwapDecomp.zero
  | cons q L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (H q (by simp)).add (ih fun r hr => H r (by simp [hr]))

/-- A pointwise bound that gives integrability on the quadrant. -/
theorem integrable_prod_of_le {R : ℝ → ℝ → ℝ} {η C : ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry R) (dlogMeasure.prod dlogMeasure)) (hη : 0 < η)
    (hR : ∀ x, 0 < x → ∀ y, 0 < y → |R x y| ≤ C * min x x⁻¹ ^ η * min y y⁻¹ ^ η) :
    Integrable (Function.uncurry R) (dlogMeasure.prod dlogMeasure) := by
  have h1 : Integrable (fun x : ℝ => min x x⁻¹ ^ η) dlogMeasure := by
    refine integrable_dlog_iff.2 ((integrable_exp_neg_mul_abs hη).congr (.of_forall fun s => ?_))
    beta_reduce
    rw [← exp_neg, ← exp_monotone.map_min, ← exp_mul, mul_comm η, ← neg_mul]
    congr 2
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, min_eq_right (by linarith)]
    · rw [abs_of_nonpos hs, min_eq_left (by linarith), neg_neg]
  refine ((h1.const_mul C).mul_prod h1).mono' hm ?_
  have hp : ∀ᵐ z ∂dlogMeasure.prod dlogMeasure, 0 < z.1 ∧ 0 < z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_dlog_pos).and
      (Measure.quasiMeasurePreserving_snd.ae ae_dlog_pos)
  filter_upwards [hp] with z hz
  exact hR z.1 hz.1 z.2 hz.2

/-- A pointwise bound that gives an integrable remainder. -/
theorem SwapDecomp.remainder_of_le {R : ℝ → ℝ → ℝ} {η C : ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry R) (dlogMeasure.prod dlogMeasure)) (hη : 0 < η)
    (hR : ∀ x, 0 < x → ∀ y, 0 < y → |R x y| ≤ C * min x x⁻¹ ^ η * min y y⁻¹ ^ η) :
    SwapDecomp m R 0 :=
  .remainder (integrable_prod_of_le hm hη hR)

end QED.Polylog
