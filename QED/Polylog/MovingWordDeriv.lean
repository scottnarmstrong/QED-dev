/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total differential of words in moving letters

When the letters of a word depend on a parameter `y`, the derivative of the word is a sum over
the deletions of one letter. The coefficient of a deletion is the difference of the logarithmic
derivatives `g` of the gaps to the two neighbours; the neighbour after the last letter is the
base point, and before the first letter it is the endpoint. At infinity the endpoint term is
absent. Only gaps between adjacent letters enter.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.Polylog

variable {ι : Type*}

/-- Sum over the deletions of one letter of a word that is preceded by the letter `p`. -/
noncomputable def mwordGapSum (g : ι → ι → ℝ) (o p : ι) (F : List ι → ℝ) : List ι → ℝ
  | [] => 0
  | a :: w => (g p a - g a (w.headD o)) * F w + mwordGapSum g o a (fun u => F (a :: u)) w

/-- Sum over the deletions of one letter of a word whose endpoint is at infinity. -/
noncomputable def mwordVar (g : ι → ι → ℝ) (o : ι) (F : List ι → ℝ) : List ι → ℝ
  | [] => 0
  | a :: w => -g a (w.headD o) * F w + mwordGapSum g o a (fun u => F (a :: u)) w

section Algebra

variable (g : ι → ι → ℝ) (o : ι)

theorem mwordGapSum_sum {β : Type*} (s : Finset β) (F : β → List ι → ℝ) (p : ι) (w : List ι) :
    mwordGapSum g o p (fun u => ∑ j ∈ s, F j u) w = ∑ j ∈ s, mwordGapSum g o p (F j) w := by
  induction w generalizing p F with
  | nil => simp [mwordGapSum]
  | cons a w ih =>
    simp only [mwordGapSum, ih, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem mwordVar_sum {β : Type*} (s : Finset β) (F : β → List ι → ℝ) (w : List ι) :
    mwordVar g o (fun u => ∑ j ∈ s, F j u) w = ∑ j ∈ s, mwordVar g o (F j) w := by
  cases w with
  | nil => simp [mwordVar]
  | cons a w => simp only [mwordVar, mwordGapSum_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem mwordGapSum_mul (k : ℝ) (F : List ι → ℝ) (p : ι) (w : List ι) :
    mwordGapSum g o p (fun u => k * F u) w = k * mwordGapSum g o p F w := by
  induction w generalizing p F with
  | nil => simp [mwordGapSum]
  | cons a w ih => simp only [mwordGapSum, ih]; ring

theorem mwordVar_mul (k : ℝ) (F : List ι → ℝ) (w : List ι) :
    mwordVar g o (fun u => k * F u) w = k * mwordVar g o F w := by
  cases w with
  | nil => simp [mwordVar]
  | cons a w => simp only [mwordVar, mwordGapSum_mul]; ring

theorem mwordGapSum_sub (F G : List ι → ℝ) (p : ι) (w : List ι) :
    mwordGapSum g o p (fun u => F u - G u) w =
      mwordGapSum g o p F w - mwordGapSum g o p G w := by
  induction w generalizing p F G with
  | nil => simp [mwordGapSum]
  | cons a w ih => simp only [mwordGapSum, ih]; ring

theorem mwordVar_sub (F G : List ι → ℝ) (w : List ι) :
    mwordVar g o (fun u => F u - G u) w = mwordVar g o F w - mwordVar g o G w := by
  cases w with
  | nil => simp [mwordVar]
  | cons a w => simp only [mwordVar, mwordGapSum_sub]; ring

theorem mwordGapSum_congr {F G : List ι → ℝ} (p : ι) {w : List ι}
    (h : ∀ u, u.Sublist w → u.length + 1 = w.length → F u = G u) :
    mwordGapSum g o p F w = mwordGapSum g o p G w := by
  induction w generalizing p F G with
  | nil => rfl
  | cons a w ih =>
    simp only [mwordGapSum]
    rw [h w (List.sublist_cons_self a w) rfl, ih a fun u hu hl =>
      h (a :: u) (hu.cons_cons a) (by simpa using hl)]

theorem mwordVar_congr {F G : List ι → ℝ} {w : List ι}
    (h : ∀ u, u.Sublist w → u.length + 1 = w.length → F u = G u) :
    mwordVar g o F w = mwordVar g o G w := by
  cases w with
  | nil => rfl
  | cons a w =>
    simp only [mwordVar]
    rw [h w (List.sublist_cons_self a w) rfl, mwordGapSum_congr g o a fun u hu hl =>
      h (a :: u) (hu.cons_cons a) (by simpa using hl)]

/-- A functional that only removes the first letter commutes with the deletions. -/
theorem mwordVar_shift {F G : List ι → ℝ} {k : ℝ} (h0 : F [] = 0)
    (h : ∀ a u, F (a :: u) = k * G u) (a : ι) (w : List ι) :
    mwordVar g o F (a :: w) = k * mwordVar g o G w := by
  cases w with
  | nil => simp [mwordVar, mwordGapSum, h0]
  | cons b w =>
    simp only [mwordVar, mwordGapSum, List.headD_cons, h, mwordGapSum_mul]
    ring

theorem mwordGapSum_le {F : List ι → ℝ} {M E : ℝ} (hM : 0 ≤ M) (p : ι)
    {w : List ι} (hg : ∀ i ∈ o :: p :: w, ∀ j ∈ o :: p :: w, |g i j| ≤ M)
    (hF : ∀ u, u.Sublist w → u.length + 1 = w.length → |F u| ≤ E) :
    |mwordGapSum g o p F w| ≤ w.length * (2 * M * E) := by
  induction w generalizing p F with
  | nil => simp [mwordGapSum]
  | cons a w ih =>
    have hh : w.headD o ∈ o :: p :: a :: w := by cases w <;> simp
    have h1 := hg p (by simp) a (by simp)
    have h2 := hg a (by simp) _ hh
    have h3 := ih a (F := fun u => F (a :: u)) (fun i hi j hj => hg i (by
      simp only [List.mem_cons] at hi ⊢; tauto) j (by simp only [List.mem_cons] at hj ⊢; tauto))
      fun u hu hl => hF (a :: u) (hu.cons_cons a) (by simpa using hl)
    have h4 := hF w (List.sublist_cons_self a w) rfl
    have h5 : |(g p a - g a (w.headD o)) * F w| ≤ 2 * M * E := by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) h4 (abs_nonneg _) (by positivity)
    simp only [mwordGapSum, List.length_cons]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

theorem mwordVar_le {F : List ι → ℝ} {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {w : List ι} (hg : ∀ i ∈ o :: w, ∀ j ∈ o :: w, |g i j| ≤ M)
    (hF : ∀ u, u.Sublist w → u.length + 1 = w.length → |F u| ≤ E) :
    |mwordVar g o F w| ≤ w.length * (2 * M * E) := by
  cases w with
  | nil => simp [mwordVar]
  | cons a w =>
    have hh : w.headD o ∈ o :: a :: w := by cases w <;> simp
    have h2 := hg a (by simp) _ hh
    have h3 := mwordGapSum_le g o hM a (F := fun u => F (a :: u)) hg
      fun u hu hl => hF (a :: u) (hu.cons_cons a) (by simpa using hl)
    have h4 := hF w (List.sublist_cons_self a w) rfl
    have h5 : |-g a (w.headD o) * F w| ≤ 2 * M * E := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul h2 h4 (abs_nonneg _) hM).trans (by nlinarith [mul_nonneg hM hE])
    simp only [mwordVar, List.length_cons]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

theorem mwordGapSum_zeros (hoo : g o o = 0) (F : List ι → ℝ) {w : List ι}
    (hw : MwordZeros o w) : mwordGapSum g o o F w = 0 := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨rfl, hw⟩ := mwordZeros_cons.1 hw
    have hh : w.headD a = a := by
      cases w with
      | nil => rfl
      | cons b w => exact hw b List.mem_cons_self
    rw [mwordGapSum, ih _ hw, hh, hoo]
    ring

end Algebra

/-- Uniform data for the moving letters of the word `w` for parameters in `J`. -/
structure MwordLoc (J : Set ℝ) (c c' : ι → ℝ → ℝ) (g : ι → ι → ℝ → ℝ) (o : ι) (μ M : ℝ)
    (w : List ι) : Prop where
  μ_pos : 0 < μ
  μ_le : μ ≤ 1
  M_le : 1 ≤ M
  zero : ∀ y ∈ J, c o y = 0
  zero' : ∀ y ∈ J, c' o y = 0
  letter : ∀ i ∈ w, i ≠ o → ∀ y ∈ J, μ ≤ c i y ∧ c i y ≤ M
  deriv : ∀ i ∈ w, ∀ y ∈ J, HasDerivAt (c i) (c' i y) y
  deriv_le : ∀ i ∈ w, ∀ y ∈ J, |c' i y| ≤ M
  gap_le : ∀ i ∈ o :: w, ∀ j ∈ o :: w, ∀ y ∈ J, |g i j y| ≤ M
  symm : ∀ i j y, g i j y = g j i y
  gap_zero : ∀ y, g o o y = 0
  gap : ∀ y ∈ J, List.IsChain (fun i j => g i j y * (c i y - c j y) = c' i y - c' j y) (w ++ [o])

namespace MwordLoc

variable {J : Set ℝ} {c c' : ι → ℝ → ℝ} {g : ι → ι → ℝ → ℝ} {o : ι} {μ M : ℝ} {w : List ι}
  {a : ι}

theorem tail (h : MwordLoc J c c' g o μ M (a :: w)) : MwordLoc J c c' g o μ M w where
  μ_pos := h.μ_pos
  μ_le := h.μ_le
  M_le := h.M_le
  zero := h.zero
  zero' := h.zero'
  letter i hi := h.letter i (List.mem_cons_of_mem _ hi)
  deriv i hi := h.deriv i (List.mem_cons_of_mem _ hi)
  deriv_le i hi := h.deriv_le i (List.mem_cons_of_mem _ hi)
  gap_le i hi j hj := h.gap_le i (by simp only [List.mem_cons] at hi ⊢; tauto) j
    (by simp only [List.mem_cons] at hj ⊢; tauto)
  symm := h.symm
  gap_zero := h.gap_zero
  gap y hy := (h.gap y hy).tail

theorem letters (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) {u : List ι}
    (hu : ∀ i ∈ u, i ∈ w) : MwordIn μ M (u.map (c · y)) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  by_cases hio : i = o
  · exact Or.inl (hio ▸ h.zero y hy)
  · exact Or.inr (h.letter i (hu i hi) hio y hy)

theorem nonneg (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) {u : List ι}
    (hu : ∀ i ∈ u, i ∈ w) : ∀ r ∈ u.map (c · y), 0 ≤ r :=
  (h.letters hy hu).nonneg h.μ_pos

theorem ne_zero (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) {i : ι} (hi : i ∈ w) :
    c i y = 0 ↔ i = o := by
  constructor
  · intro h0
    by_contra hio
    linarith [(h.letter i hi hio y hy).1, h.μ_pos]
  · rintro rfl
    exact h.zero y hy

theorem zeros (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) {u : List ι}
    (hu : ∀ i ∈ u, i ∈ w) : MwordZeros 0 (u.map (c · y)) ↔ MwordZeros o u := by
  simp only [MwordZeros, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun i hi => h.ne_zero hy (hu i hi)

end MwordLoc

/-- Derivative of the word in the parameter at the finite endpoint `t`. -/
noncomputable def mwordVarAt (c c' : ι → ℝ → ℝ) (g : ι → ι → ℝ → ℝ) (o : ι) (y t : ℝ)
    (w : List ι) : ℝ :=
  (match w with
    | [] => 0
    | a :: w => c' a y * (t + c a y)⁻¹ * mword (w.map (c · y)) t) +
  mwordVar (fun i j => g i j y) o (fun u => mword (u.map (c · y)) t) w

section Finite

variable {J : Set ℝ} {c c' : ι → ℝ → ℝ} {g : ι → ι → ℝ → ℝ} {o : ι} {μ M : ℝ} {w : List ι}
  {a : ι}

theorem mwordGapSum_hasDerivAt {g : ι → ι → ℝ} {F G : List ι → ℝ → ℝ} {k x : ℝ} (p : ι)
    (w : List ι) (h : ∀ u, u.Sublist w → HasDerivAt (F u) (k * G u x) x) :
    HasDerivAt (fun t => mwordGapSum g o p (fun u => F u t) w)
      (k * mwordGapSum g o p (fun u => G u x) w) x := by
  induction w generalizing p F G with
  | nil => simpa only [mwordGapSum, mul_zero] using hasDerivAt_const x (0 : ℝ)
  | cons a w ih =>
    refine (((h w (List.sublist_cons_self a w)).const_mul (g p a - g a (w.headD o))).add
      (ih a (F := fun u => F (a :: u)) (G := fun u => G (a :: u))
        fun u hu => h (a :: u) (hu.cons_cons a))).congr_deriv ?_
    simp only [mwordGapSum]
    ring

/-- The endpoint derivative of the variation is the variation of the integrand. -/
theorem mwordVarAt_hasDerivAt (h : MwordLoc J c c' g o μ M (a :: w)) {y t : ℝ} (hy : y ∈ J)
    (ht : 0 < t) :
    HasDerivAt (fun t => mwordVarAt c c' g o y t (a :: w))
      (-c' a y * (t + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) t +
        (t + c a y)⁻¹ * mwordVarAt c c' g o y t w) t := by
  have hnn := h.nonneg hy (u := a :: w) fun i hi => hi
  have hca : 0 ≤ c a y := hnn _ (by simp)
  have hta : t + c a y ≠ 0 := by positivity
  have hW (b : ι) (u : List ι) (hu : ∀ i ∈ b :: u, i ∈ a :: w) :
      HasDerivAt (fun t => mword ((b :: u).map (c · y)) t)
        ((t + c b y)⁻¹ * mword (u.map (c · y)) t) t :=
    mword_hasDerivAt (h.nonneg hy hu) ht
  have hK : HasDerivAt (fun t => c' a y * (t + c a y)⁻¹) (-c' a y * (t + c a y)⁻¹ ^ 2) t := by
    refine ((((hasDerivAt_id t).add_const (c a y)).inv hta).const_mul (c' a y)).congr_deriv ?_
    simp only [id]
    field_simp
  have hG := mwordGapSum_hasDerivAt (o := o) (g := fun i j => g i j y) a w
    (F := fun u t => mword ((a :: u).map (c · y)) t) (G := fun u t => mword (u.map (c · y)) t)
    (k := (t + c a y)⁻¹) (x := t) fun u hu => hW a u fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hu.subset hi)
  cases w with
  | nil =>
    refine ((hK.add_const (-g a o y)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · simp [mwordVarAt, mwordVar]
    · simp [mwordVarAt, mwordVar, mwordGapSum]
  | cons b w =>
    have hb : 0 ≤ c b y := hnn _ (by simp)
    have htb : t + c b y ≠ 0 := by positivity
    have hgap : g a b y * (c a y - c b y) = c' a y - c' b y := by
      have := h.gap y hy
      simp only [List.cons_append, List.isChain_cons_cons] at this
      exact this.1
    have hF := hW b w fun i hi => List.mem_cons_of_mem _ hi
    refine ((((hK.sub_const (g a b y)).mul hF).add hG).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · simp only [mwordVarAt, mwordVar, mwordGapSum]
      have hx : (c' a y * (t + c a y)⁻¹ - g a b y) * (t + c b y)⁻¹ + (t + c a y)⁻¹ * g a b y =
          (t + c a y)⁻¹ * (c' b y * (t + c b y)⁻¹) := by
        field_simp
        linear_combination -hgap
      linear_combination mword (w.map (c · y)) t * hx
    · simp only [mwordVarAt, mwordVar, List.headD_cons, Pi.add_apply, Pi.mul_apply]
      ring

/-- Deletions tend to `0` at the base point. -/
theorem mwordGapSum_tendsto (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J)
    (v u : List ι) (p : ι) (hv : ∀ i ∈ v, i ∈ w) (hu : ∀ i ∈ u, i ∈ w)
    (hp : MwordZeros o v → p = o) :
    Tendsto (fun t => mwordGapSum (fun i j => g i j y) o p
      (fun x => mword ((v ++ x).map (c · y)) t) u) (𝓝[>] 0) (𝓝 0) := by
  induction u generalizing v p with
  | nil => simp [mwordGapSum]
  | cons a u ih =>
    have hu' : ∀ i ∈ u, i ∈ w := fun i hi => hu i (List.mem_cons_of_mem _ hi)
    have h1 : Tendsto (fun t => (g p a y - g a (u.headD o) y) *
        mword ((v ++ u).map (c · y)) t) (𝓝[>] 0) (𝓝 0) := by
      have hvu : ∀ i ∈ v ++ u, i ∈ w := fun i hi => (List.mem_append.1 hi).elim (hv i) (hu' i)
      by_cases hz : MwordZeros o (v ++ u)
      · have e1 : p = o := hp fun i hi => hz i (List.mem_append_left _ hi)
        have e2 : u.headD o = o := by
          cases u with
          | nil => rfl
          | cons b u => exact hz b (by simp)
        simp only [e1, e2, h.symm a o y, sub_self, zero_mul, tendsto_const_nhds]
      · have := mwordK_tendsto_zero (K := mwordKernel) (o := (0 : ℝ)) one_pos
          (fun r hr => mwordGood_real (Or.inl (h.nonneg hy hvu r hr)))
          fun hh => hz ((h.zeros hy hvu).1 hh)
        simpa only [mul_zero, mword] using this.const_mul (g p a y - g a (u.headD o) y)
    have h2 := ih (v ++ [a]) a (fun i hi => (List.mem_append.1 hi).elim (hv i) fun hi =>
      hu i (by simp_all)) hu' fun hz => hz a (by simp)
    simpa only [mwordGapSum, List.append_assoc, List.singleton_append, add_zero] using h1.add h2

/-- The variation tends to `0` at the base point. -/
theorem mwordVarAt_tendsto (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) :
    Tendsto (fun t => mwordVarAt c c' g o y t w) (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil => simp [mwordVarAt, mwordVar]
  | cons a w =>
    have h2 := mwordGapSum_tendsto h hy [a] w a (fun i hi => by simp_all)
      (fun i hi => List.mem_cons_of_mem _ hi) fun hz => hz a (by simp)
    suffices h1 : Tendsto (fun t => (c' a y * (t + c a y)⁻¹ - g a (w.headD o) y) *
        mword (w.map (c · y)) t) (𝓝[>] 0) (𝓝 0) by
      have := h1.add h2
      rw [add_zero] at this
      refine this.congr fun t => ?_
      simp only [mwordVarAt, mwordVar, List.singleton_append]
      ring
    have hw : ∀ i ∈ w, i ∈ a :: w := fun i hi => List.mem_cons_of_mem _ hi
    have hcoef (ha : a ≠ o) : Tendsto (fun t => c' a y * (t + c a y)⁻¹ - g a (w.headD o) y)
        (𝓝[>] 0) (𝓝 (c' a y * (0 + c a y)⁻¹ - g a (w.headD o) y)) := by
      have hpos : 0 < c a y := h.μ_pos.trans_le (h.letter a List.mem_cons_self ha y hy).1
      refine Tendsto.sub_const (Tendsto.const_mul _ (Tendsto.inv₀ ?_ (by linarith))) _
      exact ((continuous_id.add continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    by_cases hz : MwordZeros o w
    · have e2 : w.headD o = o := by
        cases w with
        | nil => rfl
        | cons b u => exact hz b (by simp)
      by_cases ha : a = o
      · subst ha
        simp only [e2, h.zero' y hy, h.gap_zero y, zero_mul, sub_self, tendsto_const_nhds]
      · have hpos : 0 < c a y := h.μ_pos.trans_le (h.letter a List.mem_cons_self ha y hy).1
        have hg : g a o y * c a y = c' a y := by
          have := h.gap y hy
          cases w with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at this
            simpa [h.zero y hy, h.zero' y hy] using this.1
          | cons b u =>
            simp only [List.cons_append, List.isChain_cons_cons] at this
            have hb : b = o := hz b (by simp)
            simpa [hb, h.zero y hy, h.zero' y hy] using this.1
        obtain ⟨C, hC, hlog⟩ := mword_log_pow_le w.length (δ := 1 / 2) (by norm_num)
        refine squeeze_zero_norm' (a := fun t => |g a o y| * (c a y)⁻¹ * (2 * C) *
          t ^ (1 / 2 : ℝ)) ?_ (by
            simpa using (tendsto_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).const_mul
              (|g a o y| * (c a y)⁻¹ * (2 * C)))
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        have ht0 := ht.1
        have e3 : c' a y * (t + c a y)⁻¹ - g a (w.headD o) y =
            -(g a o y * (t * (t + c a y)⁻¹)) := by
          rw [e2, ← hg]
          have : t + c a y ≠ 0 := by positivity
          field_simp
          ring
        have e4 : |mword (w.map (c · y)) t| ≤ C * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) := by
          rw [mword, mwordK_of_zeros ((h.zeros hy hw).2 hz), abs_div, abs_pow, Nat.abs_cast,
            List.length_map]
          exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
            (hlog t ht0)
        have e5 : t ^ (1 / 2 : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
          rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by norm_num)
        have e6 : t * t ^ (-(1 / 2) : ℝ) = t ^ (1 / 2 : ℝ) := by
          rw [← rpow_one_add' ht0.le (by norm_num)]
          norm_num
        have e7 : (t + c a y)⁻¹ ≤ (c a y)⁻¹ := inv_anti₀ hpos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, e3, abs_neg, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ t * (t + c a y)⁻¹)]
        calc
          _ ≤ (|g a o y| * (t * (c a y)⁻¹)) * (C * (2 * t ^ (-(1 / 2) : ℝ))) :=
            mul_le_mul (by gcongr) (e4.trans (by gcongr; linarith)) (abs_nonneg _)
              (by positivity)
          _ = |g a o y| * (c a y)⁻¹ * (2 * C) * (t * t ^ (-(1 / 2) : ℝ)) := by ring
          _ = _ := by rw [e6]
    · have h3 := mwordK_tendsto_zero (K := mwordKernel) (o := (0 : ℝ)) one_pos
        (fun r hr => mwordGood_real (Or.inl (h.nonneg hy hw r hr)))
        fun hh => hz ((h.zeros hy hw).1 hh)
      by_cases ha : a = o
      · subst ha
        simpa [h.zero' y hy, mword] using h3.const_mul (-g a (w.headD a) y)
      · simpa only [mul_zero, mword] using (hcoef ha).mul h3

theorem mwordVarAt_continuousOn (h : MwordLoc J c c' g o μ M w) {y : ℝ} (hy : y ∈ J) :
    ContinuousOn (fun t => mwordVarAt c c' g o y t w) (Ioi 0) := by
  cases w with
  | nil => simpa [mwordVarAt, mwordVar] using continuousOn_const
  | cons a w => exact fun t ht => (mwordVarAt_hasDerivAt h hy ht).continuousAt.continuousWithinAt

/-- The variation is the integral of its derivative, with a uniform bound. -/
theorem mwordVarAt_bound (h : MwordLoc J c c' g o μ M w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ J, ∀ t > 0, |mwordVarAt c c' g o y t w| ≤ C * t ^ (1 / 4 : ℝ) ∧
      ∀ a, MwordLoc J c c' g o μ M (a :: w) →
        |-c' a y * (t + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) t +
          (t + c a y)⁻¹ * mwordVarAt c c' g o y t w| ≤ C * t ^ (1 / 4 - 1 : ℝ) ∧
        ∫ s in (0 : ℝ)..t, (-c' a y * (s + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) s +
          (s + c a y)⁻¹ * mwordVarAt c c' g o y s w) = mwordVarAt c c' g o y t (a :: w) := by
  have step (w : List ι) (h : MwordLoc J c c' g o μ M w) (C : ℝ) (hC : 0 ≤ C)
      (H : ∀ y ∈ J, ∀ t > 0, |mwordVarAt c c' g o y t w| ≤ C * t ^ (1 / 4 : ℝ)) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ J, ∀ t > 0, |mwordVarAt c c' g o y t w| ≤ D * t ^ (1 / 4 : ℝ) ∧
        ∀ a, MwordLoc J c c' g o μ M (a :: w) →
          |-c' a y * (t + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) t +
            (t + c a y)⁻¹ * mwordVarAt c c' g o y t w| ≤ D * t ^ (1 / 4 - 1 : ℝ) ∧
          ∫ s in (0 : ℝ)..t, (-c' a y * (s + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) s +
            (s + c a y)⁻¹ * mwordVarAt c c' g o y s w) = mwordVarAt c c' g o y t (a :: w) := by
    obtain ⟨E, hE, hW⟩ := mwordK_bound (α := ℝ) w.length (ε := 1 / 4) (by norm_num) le_rfl
      (le_refl (1 : ℝ))
    have hμ := h.μ_pos
    have hM : 0 ≤ M := zero_le_one.trans h.M_le
    set A := μ ^ (-(2 * (1 / 4)) : ℝ)
    have hA : 0 ≤ A := by positivity
    refine ⟨C + M * μ⁻¹ * (E * A), by positivity, fun y hy t ht => ?_⟩
    have hbd (a : ι) (ha : MwordLoc J c c' g o μ M (a :: w)) (s : ℝ) (hs : 0 < s) :
        |-c' a y * (s + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) s +
          (s + c a y)⁻¹ * mwordVarAt c c' g o y s w| ≤
            (C + M * μ⁻¹ * (E * A)) * s ^ (1 / 4 - 1 : ℝ) := by
      have hca : 0 ≤ c a y := ha.nonneg hy (u := a :: w) (fun i hi => hi) _ (by simp)
      have b1 : |(s + c a y)⁻¹ * mwordVarAt c c' g o y s w| ≤ C * s ^ (1 / 4 - 1 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + c a y)⁻¹), rpow_sub_one hs.ne']
        calc
          _ ≤ s⁻¹ * (C * s ^ (1 / 4 : ℝ)) :=
            mul_le_mul (inv_anti₀ hs (by linarith)) (H y hy s hs) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have b2 : |-c' a y * (s + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) s| ≤
          M * μ⁻¹ * (E * A) * s ^ (1 / 4 - 1 : ℝ) := by
        by_cases hao : a = o
        · subst hao
          rw [ha.zero' y hy]
          simp only [neg_zero, zero_mul, abs_zero]
          positivity
        · have l1 := (ha.letter a List.mem_cons_self hao y hy).1
          have hin := ha.letters hy (u := a :: w) fun i hi => hi
          have := (hW mwordKernel 0 (w.map (c · y)) (by simp) μ s hμ h.μ_le hs
            ((MwordIn.tail hin).bound hμ s)).2.2 (c a y)
            (MwordIn.bound (Λ := M) hμ (fun r hr => hin r (by simp_all)) s)
            (fun hz => by
              have := (mwordZeros_cons.1 hz).1
              linarith)
          have e : -c' a y * (s + c a y)⁻¹ ^ 2 * mword (w.map (c · y)) s =
              (-c' a y * (s + c a y)⁻¹) * (mwordKernel (c a y) s *
                mwordK mwordKernel 0 (w.map (c · y)) s) := by
            simp only [mwordKernel, mword]; ring
          rw [e, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (s + c a y)⁻¹)]
          calc
            _ ≤ (M * μ⁻¹) * (E * A * s ^ (1 / 4 - 1 : ℝ)) :=
              mul_le_mul (mul_le_mul (ha.deriv_le a List.mem_cons_self y hy)
                (inv_anti₀ hμ (by linarith)) (by positivity) hM) this (abs_nonneg _)
                (by positivity)
            _ = _ := by ring
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨(H y hy t ht).trans (by gcongr; linarith [show 0 ≤ M * μ⁻¹ * (E * A) by positivity]),
      fun a ha => ⟨hbd a ha t ht, ?_⟩⟩
    have hca : 0 ≤ c a y := ha.nonneg hy (u := a :: w) (fun i hi => hi) _ (by simp)
    have hKc : ContinuousOn (fun s : ℝ => (s + c a y)⁻¹) (Ioi 0) :=
      ContinuousOn.inv₀ (by fun_prop) fun s hs => by
        have : 0 < s := hs
        positivity
    have hc := ((continuousOn_const (c := -c' a y)).mul (hKc.pow 2)).mul
      (mword_continuousOn (h.nonneg hy fun i hi => hi)) |>.add
        (hKc.mul (mwordVarAt_continuousOn h hy))
    have hI := mword_intervalIntegrable (B := t + 1) ht.le (by linarith) (by norm_num)
      (hc.mono fun s hs => hs.1) fun s hs => hbd a ha s hs.1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
      (fun s hs => mwordVarAt_hasDerivAt ha hy hs.1) hI (mwordVarAt_tendsto ha hy)
      ((mwordVarAt_hasDerivAt ha hy ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [this, sub_zero]
  induction w with
  | nil => exact step [] h 0 le_rfl fun y _ t _ => by simp [mwordVarAt, mwordVar]
  | cons a w ih =>
    obtain ⟨C, hC, H⟩ := ih h.tail
    refine step (a :: w) h (4 * C) (by positivity) fun y hy t ht => ?_
    rw [← ((H y hy t ht).2 a h).2]
    refine (abs_integral_le_of_le_rpow ht.le (r := 1 / 4 - 1) (by norm_num) (K := C)
      fun s hs => ((H y hy s hs.1).2 a h).1).trans (le_of_eq ?_)
    norm_num
    ring

/-- **Parameter derivative at a finite endpoint.** -/
theorem mword_param_hasDerivAt (hJ : IsOpen J) (h : MwordLoc J c c' g o μ M w) {y : ℝ}
    (hy : y ∈ J) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => mword (w.map (c · y)) t) (mwordVarAt c c' g o y t w) y := by
  induction w generalizing y t with
  | nil => simpa [mwordVarAt, mwordVar] using hasDerivAt_const y (1 : ℝ)
  | cons a w ih =>
    have hw : ∀ i ∈ a :: w, i ∈ a :: w := fun i hi => hi
    by_cases hz : MwordZeros o (a :: w)
    · have h0 : mwordVarAt c c' g o y t (a :: w) = 0 := by
        obtain ⟨rfl, hz'⟩ := mwordZeros_cons.1 hz
        have hh : w.headD a = a := by
          cases w with
          | nil => rfl
          | cons b w => exact hz' b List.mem_cons_self
        simp only [mwordVarAt, mwordVar, h.zero' y hy, hh, h.gap_zero y,
          mwordGapSum_zeros (fun i j => g i j y) a (h.gap_zero y) _ hz']
        ring
      rw [h0]
      refine (hasDerivAt_const y (log t ^ (a :: w).length /
        ((a :: w).length.factorial : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hJ.mem_nhds hy] with x hx
      rw [mword, mwordK_of_zeros ((h.zeros hx hw).2 hz), List.length_map]
    · obtain ⟨C, hC, H⟩ := mwordVarAt_bound h.tail
      have hnn {x : ℝ} (hx : x ∈ J) := h.nonneg hx hw
      have hgood {x : ℝ} (hx : x ∈ J) : ∀ r ∈ (c a x) :: w.map (c · x),
          MwordGood mwordKernel 0 (t + 1) r := fun r hr => mwordGood_real (Or.inl (hnn hx r hr))
      have hz' {x : ℝ} (hx : x ∈ J) : ¬MwordZeros 0 (c a x :: w.map (c · x)) :=
        fun hh => hz ((h.zeros hx hw).1 hh)
      have hI {x : ℝ} (hx : x ∈ J) := mwordK_integrable (hgood hx) (hz' hx)
        (⟨ht, by linarith⟩ : t ∈ Ioo 0 (t + 1))
      have hca {x : ℝ} (hx : x ∈ J) : 0 ≤ c a x := hnn hx _ (by simp)
      have hKc : ContinuousOn (fun s : ℝ => (s + c a y)⁻¹) (Ioi 0) :=
        ContinuousOn.inv₀ (by fun_prop) fun s hs => by
          have : 0 < s := hs
          have := hca hy
          positivity
      have hF'c := ((continuousOn_const (c := -c' a y)).mul (hKc.pow 2)).mul
        (mword_continuousOn (h.tail.nonneg hy fun i hi => hi)) |>.add
          (hKc.mul (mwordVarAt_continuousOn h.tail hy))
      have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := 0) (b := t) (s := J) (x₀ := y)
        (F := fun x s => mwordKernel (c a x) s * mwordK mwordKernel 0 (w.map (c · x)) s)
        (F' := fun x s => -c' a x * (s + c a x)⁻¹ ^ 2 * mword (w.map (c · x)) s +
          (s + c a x)⁻¹ * mwordVarAt c c' g o x s w)
        (bound := fun s => C * s ^ (1 / 4 - 1 : ℝ)) (hJ.mem_nhds hy)
        (by
          filter_upwards [hJ.mem_nhds hy] with x hx
          exact (intervalIntegrable_iff.1 (hI hx)).aestronglyMeasurable) (hI hy)
        (by
          rw [uIoc_of_le ht.le]
          exact (hF'c.mono fun s hs => hs.1).aestronglyMeasurable measurableSet_Ioc)
        (ae_of_all _ fun s hs x hx => by
          rw [uIoc_of_le ht.le] at hs
          exact ((H x hx s hs.1).2 a h).1)
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C)
        (ae_of_all _ fun s hs x hx => by
          rw [uIoc_of_le ht.le] at hs
          have hs0 : s + c a x ≠ 0 := by
            have := hs.1
            have := hca hx
            positivity
          have d1 := ((h.deriv a List.mem_cons_self x hx).const_add s).inv hs0
          refine (d1.mul (ih h.tail hx hs.1)).congr_deriv ?_
          simp only [Pi.inv_apply]
          field_simp)
      have h2 := key.2
      rw [((H y hy t ht).2 a h).2] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hJ.mem_nhds hy] with x hx
      exact mwordK_cons (hz' hx) t

end Finite

section Infinite

theorem mwordAsym_coeff_eq_zero {w : List ℝ} {j : ℕ} (h : w.length < j) :
    (mwordAsym w).coeff j = 0 := by
  induction w generalizing j with
  | nil =>
    have : j ≠ 0 := by simpa using h.ne'
    simp [mwordAsym, coeff_one, this]
  | cons a w ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [mwordAsym_coeff_succ, ih (by simpa using h), zero_div]

theorem mwordAsym_eval {w : List ℝ} {N : ℕ} (h : w.length < N) (x : ℝ) :
    (mwordAsym w).eval x = ∑ j ∈ Finset.range N, (mwordAsym w).coeff j * x ^ j := by
  refine eval_eq_sum_range' (lt_of_le_of_lt ?_ h) x
  exact natDegree_le_iff_coeff_eq_zero.2 fun j hj => mwordAsym_coeff_eq_zero hj

variable {J : Set ℝ} {c c' : ι → ℝ → ℝ} {g : ι → ι → ℝ → ℝ} {o : ι} {μ M : ℝ} {w : List ι}
  {a : ι}

/-- The variation at a finite endpoint approaches the one at infinity uniformly. -/
theorem mwordVarAt_asym (h : MwordLoc J c c' g o μ M (a :: w)) :
    ∃ D : ℝ, ∀ y ∈ J, ∀ x ≥ M, |mwordVarAt c c' g o y x (a :: w) -
      mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).eval (log x))
        (a :: w)| ≤ D * x ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC, h1⟩ := mwordAsym_bound w.length (ε := 1 / 4) (by norm_num) le_rfl
  obtain ⟨E, hE, h2⟩ := mwordK_bound (α := ℝ) w.length (ε := 1 / 4) (by norm_num) le_rfl
    (le_refl (1 : ℝ))
  have hμ := h.μ_pos
  have hM : 0 < M := zero_lt_one.trans_le h.M_le
  set A := μ ^ (-(2 * (1 / 4)) : ℝ)
  have hA : 0 ≤ A := by positivity
  set R := C * A * M ^ (1 / 2 : ℝ) * 2
  have hR : 0 ≤ R := by positivity
  refine ⟨M * (E * A * 2) + (a :: w).length * (2 * M * R), fun y hy x hx => ?_⟩
  have hx1 : 1 ≤ x := h.M_le.trans hx
  have hx0 : 0 < x := by linarith
  have hw : ∀ i ∈ w, i ∈ a :: w := fun i hi => List.mem_cons_of_mem _ hi
  have hca : 0 ≤ c a y := h.nonneg hy (u := a :: w) (fun i hi => hi) _ (by simp)
  have q0 := rpow_pos_of_pos hx0 (-(1 / 4) : ℝ)
  have k1 : |c' a y * (x + c a y)⁻¹ * mword (w.map (c · y)) x| ≤
      M * (E * A * 2) * x ^ (-(1 / 4) : ℝ) := by
    have b1 := (h2 mwordKernel 0 (w.map (c · y)) (by simp) μ x hμ h.μ_le hx0
      ((h.letters hy hw).bound hμ x)).1
    have b2 : x ^ (-(1 / 4) : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have b3 : x⁻¹ * x ^ (1 / 4 : ℝ) ≤ x ^ (-(1 / 4) : ℝ) := by
      rw [← rpow_neg_one, ← rpow_add hx0]
      exact rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x + c a y)⁻¹)]
    calc
      _ ≤ (M * x⁻¹) * (E * A * (2 * x ^ (1 / 4 : ℝ))) :=
        mul_le_mul (mul_le_mul (h.deriv_le a List.mem_cons_self y hy)
          (inv_anti₀ hx0 (by linarith)) (by positivity) hM.le)
          (b1.trans (by gcongr; linarith)) (abs_nonneg _) (by positivity)
      _ = M * (E * A * 2) * (x⁻¹ * x ^ (1 / 4 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have k2 := mwordVar_le (fun i j => g i j y) o hM.le (E := R * x ^ (-(1 / 4) : ℝ))
    (by positivity) (w := a :: w)
    (F := fun u => mword (u.map (c · y)) x - (mwordAsym (u.map (c · y))).eval (log x))
    (fun i hi j hj => h.gap_le i hi j hj y hy) fun u hu hl => by
      have hu' : ∀ i ∈ u, i ∈ a :: w := fun i hi => hu.subset hi
      have hlen : (u.map (c · y)).length = w.length := by simpa using hl
      refine (h1 _ hlen μ M hμ h.μ_le (h.μ_le.trans h.M_le) (h.letters hy hu') x hx).trans ?_
      have b1 : x ^ (-(1 / 2 + 1 / 4) : ℝ) ≤ x ^ (-(1 / 4) : ℝ) :=
        rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have b2 : (-(1 / 2 - 1 / 4) : ℝ) = -(1 / 4) := by norm_num
      rw [b2, mul_assoc _ (2 : ℝ)]
      gcongr
      linarith
  rw [mwordVar_sub] at k2
  have e : mwordVarAt c c' g o y x (a :: w) -
      mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).eval (log x))
        (a :: w) = c' a y * (x + c a y)⁻¹ * mword (w.map (c · y)) x +
      (mwordVar (fun i j => g i j y) o (fun u => mword (u.map (c · y)) x) (a :: w) -
      mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).eval (log x))
        (a :: w)) := by
    rw [mwordVarAt]; ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

/-- Parameter derivative of every coefficient of the expansion at infinity. -/
theorem mwordAsym_coeff_hasDerivAt (hJ : IsOpen J) (h : MwordLoc J c c' g o μ M w) (j : ℕ)
    {y : ℝ} (hy : y ∈ J) :
    HasDerivAt (fun y => (mwordAsym (w.map (c · y))).coeff j)
      (mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).coeff j) w) y := by
  induction w generalizing j y with
  | nil => simpa [mwordVar] using hasDerivAt_const y ((mwordAsym []).coeff j)
  | cons a w ih =>
    have shift (j : ℕ) (y : ℝ) :
        mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).coeff (j + 1))
          (a :: w) = ((j : ℝ) + 1)⁻¹ * mwordVar (fun i j => g i j y) o
            (fun u => (mwordAsym (u.map (c · y))).coeff j) w :=
      mwordVar_shift _ o (by simp [mwordAsym, coeff_one])
        (fun b u => by rw [List.map_cons, mwordAsym_coeff_succ]; ring) a w
    cases j with
    | succ j =>
      rw [shift]
      refine ((ih h.tail j hy).const_mul ((j : ℝ) + 1)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)
      simp only [List.map_cons, mwordAsym_coeff_succ]
      ring
    | zero =>
      let N := w.length + 1
      let f : ℝ → ℝ → ℝ := fun x y => mword ((a :: w).map (c · y)) x -
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ * log x ^ (j + 1) *
          (mwordAsym (w.map (c · y))).coeff j
      let f' : ℝ → ℝ → ℝ := fun x y => mwordVarAt c c' g o y x (a :: w) -
        ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ * log x ^ (j + 1) *
          mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).coeff j) w
      refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := f) (f' := f')
        (g' := fun y => mwordVar (fun i j => g i j y) o
          (fun u => (mwordAsym (u.map (c · y))).coeff 0) (a :: w)) hJ ?_ ?_ ?_ hy
      · obtain ⟨D, hD⟩ := mwordVarAt_asym h
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul D
        rw [mul_zero] at ht
        filter_upwards [ht.eventually_lt_const hε, eventually_ge_atTop M] with x hx hxM y hy
        have e : f' x y - mwordVar (fun i j => g i j y) o
            (fun u => (mwordAsym (u.map (c · y))).coeff 0) (a :: w) =
            mwordVarAt c c' g o y x (a :: w) - mwordVar (fun i j => g i j y) o
              (fun u => (mwordAsym (u.map (c · y))).eval (log x)) (a :: w) := by
          have e1 : mwordVar (fun i j => g i j y) o
              (fun u => (mwordAsym (u.map (c · y))).eval (log x)) (a :: w) =
              ∑ j ∈ Finset.range (N + 1), log x ^ j * mwordVar (fun i j => g i j y) o
                (fun u => (mwordAsym (u.map (c · y))).coeff j) (a :: w) := by
            simp only [← mwordVar_mul, ← mwordVar_sum]
            refine mwordVar_congr _ o fun u _ hl => ?_
            rw [mwordAsym_eval (N := N + 1) (by simp only [List.length_map, N]; simp at hl; omega)]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [e1, Finset.sum_range_succ']
          simp only [f', shift, pow_zero, one_mul]
          rw [Finset.sum_congr rfl fun (j : ℕ) _ => show log x ^ (j + 1) * (((j : ℝ) + 1)⁻¹ *
            mwordVar (fun i j => g i j y) o (fun u => (mwordAsym (u.map (c · y))).coeff j) w) =
            ((j : ℝ) + 1)⁻¹ * log x ^ (j + 1) * mwordVar (fun i j => g i j y) o
              (fun u => (mwordAsym (u.map (c · y))).coeff j) w by ring]
          ring
        rw [dist_comm, Real.dist_eq, e]
        exact (hD y hy x hxM).trans_lt hx
      · filter_upwards [eventually_gt_atTop 0] with x hx y hy
        refine (mword_param_hasDerivAt hJ h hy hx).sub ?_
        exact HasDerivAt.fun_sum fun j _ => (ih h.tail j hy).const_mul _
      · intro y hy
        have h0 := (mword_expansion_atTop (h.nonneg hy fun i hi => hi)) 0
        simp only [pow_zero, mul_one] at h0
        have h1 := h0.add_const ((mwordAsym ((a :: w).map (c · y))).coeff 0)
        rw [zero_add] at h1
        refine h1.congr fun x => ?_
        rw [mwordAsym_eval (N := N + 1) (by simp [N]), Finset.sum_range_succ']
        simp only [f, List.map_cons, mwordAsym_coeff_succ, pow_zero, mul_one]
        rw [Finset.sum_congr rfl fun (j : ℕ) _ => show (mwordAsym (w.map (c · y))).coeff j /
          ((j : ℝ) + 1) * log x ^ (j + 1) = ((j : ℝ) + 1)⁻¹ * log x ^ (j + 1) *
            (mwordAsym (w.map (c · y))).coeff j by ring]
        ring

/-- **Total differential of a regularized word at infinity.** The letters `c i` depend on `y`,
with derivatives `c' i`; `g i j` is the logarithmic derivative of `c i - c j`, needed for
neighbours in the word followed by the base point letter `o`. -/
theorem mwordInf_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    (h0 : ∀ y ∈ U, c o y = 0) (hpos : ∀ i ∈ w, i ≠ o → ∀ y ∈ U, 0 < c i y)
    (hd : ∀ i ∈ o :: w, ∀ y ∈ U, HasDerivAt (c i) (c' i y) y)
    (hc' : ∀ i ∈ o :: w, ContinuousOn (c' i) U)
    (hg : ∀ i ∈ o :: w, ∀ j ∈ o :: w, ContinuousOn (g i j) U)
    (hsymm : ∀ i j y, g i j y = g j i y) (hoo : ∀ y, g o o y = 0)
    (hgap : ∀ y ∈ U, List.IsChain (fun i j => g i j y * (c i y - c j y) = c' i y - c' j y)
      (w ++ [o])) {y : ℝ} (hy : y ∈ U) :
    HasDerivAt (fun y => mwordInf (w.map (c · y)))
      (mwordVar (fun i j => g i j y) o (fun u => mwordInf (u.map (c · y))) w) y := by
  -- finitely many conditions hold near `y`
  have near {f : ℝ → ℝ} (hf : ContinuousOn f U) : ∀ᶠ x in 𝓝 y, |f x| ≤ |f y| + 1 :=
    ((hf.continuousAt (hU.mem_nhds hy)).abs.eventually_lt_const (by linarith)).mono
      fun _ hx => hx.le
  have all {β : Type _} (L : List β) (P : β → ℝ → ℝ → Prop)
      (hm : ∀ b x M N, M ≤ N → P b M x → P b N x)
      (hP : ∀ b ∈ L, ∃ M, ∀ᶠ x in 𝓝 y, P b M x) : ∃ M, ∀ᶠ x in 𝓝 y, ∀ b ∈ L, P b M x := by
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons b L ih =>
      obtain ⟨M, h1⟩ := hP b List.mem_cons_self
      obtain ⟨N, h2⟩ := ih fun b hb => hP b (List.mem_cons_of_mem _ hb)
      refine ⟨max M N, ?_⟩
      filter_upwards [h1, h2] with x h1 h2 b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hm _ x _ _ (le_max_left _ _) h1
      · exact hm _ x _ _ (le_max_right _ _) (h2 b' hb')
  have hcont (i : ι) (hi : i ∈ o :: w) : ContinuousOn (c i) U :=
    fun x hx => (hd i hi x hx).continuousAt.continuousWithinAt
  obtain ⟨M₁, h1⟩ := all (o :: w) (fun i M x => |c i x| ≤ M ∧ |c' i x| ≤ M)
    (fun _ _ _ _ h hh => ⟨hh.1.trans h, hh.2.trans h⟩) fun i hi =>
      ⟨max (|c i y| + 1) (|c' i y| + 1), by
        filter_upwards [near (hcont i hi), near (hc' i hi)] with x h1 h2
        exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩⟩
  obtain ⟨M₂, h2⟩ := all (o :: w) (fun i M x => ∀ j ∈ o :: w, |g i j x| ≤ M)
    (fun _ _ _ _ h hh j hj => (hh j hj).trans h) fun i hi =>
      all (o :: w) (fun j M x => |g i j x| ≤ M) (fun _ _ _ _ h hh => hh.trans h)
        fun j hj => ⟨_, near (hg i hi j hj)⟩
  obtain ⟨M₃, h3⟩ := all w (fun i M x => i ≠ o → (max M 1)⁻¹ ≤ c i x)
    (fun i x M N h hh hio => (inv_anti₀ (by positivity)
      (max_le_max h le_rfl)).trans (hh hio)) fun i hi => by
      by_cases hio : i = o
      · exact ⟨0, Eventually.of_forall fun x h => (h hio).elim⟩
      · have h4 := hpos i hi hio y hy
        have h5 := ((hcont i (List.mem_cons_of_mem _ hi)).continuousAt
          (hU.mem_nhds hy)).eventually_const_lt (half_lt_self h4)
        refine ⟨(c i y / 2)⁻¹, h5.mono fun x hx _ => ?_⟩
        refine (inv_anti₀ (by positivity) (le_max_left _ _)).trans ?_
        rw [inv_inv]
        exact hx.le
  obtain ⟨J, hJs, hJ, hyJ⟩ := eventually_nhds_iff.1 (h1.and (h2.and (h3.and (hU.mem_nhds hy))))
  have hM1 : M₁ ≤ max 1 (max M₁ M₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : M₂ ≤ max 1 (max M₁ M₂) := (le_max_right _ _).trans (le_max_right _ _)
  have hw (i : ι) (hi : i ∈ w) : i ∈ o :: w := List.mem_cons_of_mem _ hi
  have hloc : MwordLoc J c c' g o (max M₃ 1)⁻¹ (max 1 (max M₁ M₂)) w :=
    { μ_pos := by positivity
      μ_le := inv_le_one_of_one_le₀ (le_max_right _ _)
      M_le := le_max_left _ _
      zero := fun x hx => h0 x (hJs x hx).2.2.2
      zero' := fun x hx => by
        have h6 := hd o List.mem_cons_self x (hJs x hx).2.2.2
        have h7 : HasDerivAt (c o) 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds (hJs x hx).2.2.2) h0)
        exact h6.unique h7
      letter := fun i hi hio x hx => ⟨(hJs x hx).2.2.1 i hi hio,
        (le_abs_self _).trans (((hJs x hx).1 i (hw i hi)).1.trans hM1)⟩
      deriv := fun i hi x hx => hd i (hw i hi) x (hJs x hx).2.2.2
      deriv_le := fun i hi x hx => ((hJs x hx).1 i (hw i hi)).2.trans hM1
      gap_le := fun i hi j hj x hx => ((hJs x hx).2.1 i hi j hj).trans hM2
      symm := hsymm
      gap_zero := hoo
      gap := fun x hx => hgap x (hJs x hx).2.2.2 }
  exact mwordAsym_coeff_hasDerivAt hJ hloc 0 hyJ

end Infinite

end QED.Polylog

end
