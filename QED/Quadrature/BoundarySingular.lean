/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.LinearSystem
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounded solutions at a singular end point

`D` solves `D' = (N / t + M t) D + ρ t` on `(0, b]` and is bounded. The rows of `N` in a set `Z`
vanish, and there `D` tends to zero. The other rows are diagonally dominant with a negative
diagonal. If `ρ` is of the order `t ^ (m - 1)` with `m > 0`, then `D` is of the order `t ^ m`; in
particular it is of the order `t` if `ρ` is bounded. This is the hypothesis of
`LinearSystem.singular_out`.
-/

@[expose] public section

open Real Set Filter Topology Finset
namespace QED.Quadrature.LinearSystem
variable {n : ℕ} {w : Fin n → ℝ}

theorem power_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ε : ℝ => ε ^ q) (𝓝[>] 0) (𝓝 0) := by
  have := (continuousAt_rpow_const (0 : ℝ) q (.inr hq.le)).tendsto
  rw [zero_rpow hq.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The increment of a function with derivative of the order `t ^ (q - 1)`. -/
theorem increment_bound {g g' : ℝ → ℝ} {b q S ε t : ℝ} (hq : 0 < q)
    (hg : ∀ t ∈ Ioc 0 b, HasDerivWithinAt g (g' t) (Ioc 0 b) t)
    (hS : ∀ t ∈ Ioc 0 b, |g' t| ≤ S * t ^ (q - 1)) (ht : t ∈ Ioc 0 b) (hε : ε ∈ Ioc 0 t) :
    |g t - g ε| ≤ S / q * t ^ q - S / q * ε ^ q := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => S / q * x ^ q) (S * x ^ (q - 1)) x := by
    refine ((hasDerivAt_rpow_const (p := q) (.inl hx.ne')).const_mul (S / q)).congr_deriv ?_
    field_simp
  have hs : Icc ε t ⊆ Ioc 0 b := fun x hx => ⟨hε.1.trans_le hx.1, hx.2.trans ht.2⟩
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := ε) (b := t)
    (f := fun x => g x - g ε) (f' := g') (B := fun x => S / q * x ^ q - S / q * ε ^ q)
    (B' := fun x => S * x ^ (q - 1)) (fun x hx => ?_) (fun x hx => ?_) (by simp)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) ⟨hε.2, le_rfl⟩
  · exact ((hg x (hs hx)).continuousWithinAt.mono hs).sub continuousWithinAt_const
  · refine ((hg x (hs (Ico_subset_Icc_self hx))).sub_const _).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE_of_mem hx) hs
  · exact ((hd x (hs hx).1).sub_const _).continuousAt.continuousWithinAt
  · exact ((hd x (hs (Ico_subset_Icc_self hx)).1).sub_const _).hasDerivWithinAt
  · exact hS x (hs (Ico_subset_Icc_self hx))

/-- A function with derivative of the order `t ^ (q - 1)` and limit zero is of the order
`t ^ q`. -/
theorem primitive_bound {g g' : ℝ → ℝ} {b q S : ℝ} (hq : 0 < q)
    (hg : ∀ t ∈ Ioc 0 b, HasDerivWithinAt g (g' t) (Ioc 0 b) t)
    (hS : ∀ t ∈ Ioc 0 b, |g' t| ≤ S * t ^ (q - 1)) (h₀ : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Ioc 0 b, |g t| ≤ S / q * t ^ q := by
  intro t ht
  have l₁ : Tendsto (fun ε => |g t - g ε|) (𝓝[>] 0) (𝓝 |g t - 0|) := (h₀.const_sub _).abs
  have l₂ : Tendsto (fun ε : ℝ => S / q * t ^ q - S / q * ε ^ q) (𝓝[>] 0)
      (𝓝 (S / q * t ^ q - S / q * 0)) := ((power_zero hq).const_mul _).const_sub _
  have := le_of_tendsto_of_tendsto l₁ l₂ (eventually_of_mem (Ioc_mem_nhdsGT ht.1)
    fun ε hε => increment_bound hq hg hS ht hε)
  simpa using this

/-- Finitely many numbers are bounded by one multiple of the weights. -/
theorem weight_const (hw : ∀ i, 0 < w i) (u : Fin n → ℝ) : ∃ c, 0 ≤ c ∧ ∀ i, u i ≤ w i * c := by
  have hn (j : Fin n) : 0 ≤ |u j| / w j := div_nonneg (abs_nonneg _) (hw j).le
  refine ⟨∑ j, |u j| / w j, sum_nonneg fun j _ => hn j, fun i => ?_⟩
  calc u i ≤ |u i| := le_abs_self _
    _ = w i * (|u i| / w i) := (mul_div_cancel₀ _ (hw i).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) (hw i).le

section Bounded
variable {D ρ : ℝ → Fin n → ℝ} {N : Fin n → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ}
  {Z : Finset (Fin n)} {b c L R m : ℝ}

/-- The rows with a negative diagonal, if the source is of the order `t ^ (q - 1)`. -/
theorem damped_rows {E r : ℝ → Fin n → ℝ} {A S q : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hq : 0 < q)
    (hE : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt E (fun i => ∑ j, N i j / t * E t j + r t i) (Ioc 0 b) t)
    (hN : ∀ i, N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ -c * w i)
    (hr : ∀ t ∈ Ioc 0 b, ∀ i, |r t i| ≤ w i * (S * t ^ (q - 1)))
    (hA : ∀ t ∈ Ioc 0 b, ∀ i, |E t i| ≤ w i * A) :
    ∀ t ∈ Ioc 0 b, ∀ i, |E t i| ≤ w i * (S / (q + c) * t ^ q) := by
  intro t ht i
  have hqc : 0 < q + c := by linarith
  have key : ∀ ε ∈ Ioc 0 t, |E t i| ≤
      w i * (A * ε ^ c * t ^ (-c) + S / (q + c) * t ^ q) := by
    intro ε hε
    have hs : Icc ε t ⊆ Ioc 0 b := fun x hx => ⟨hε.1.trans_le hx.1, hx.2.trans ht.2⟩
    refine forward (D := E) (K := fun t i j => N i j / t) (r := r) (κ := fun t => -c / t)
      (δ := fun t => S * t ^ (q - 1))
      (B := fun t => A * ε ^ c * t ^ (-c) + S / (q + c) * t ^ q)
      (B' := fun t => -c / t * (A * ε ^ c * t ^ (-c) + S / (q + c) * t ^ q) + S * t ^ (q - 1))
      (k := 0) hw (fun x hx => (hE x (hs hx)).mono hs) (fun x hx j => ?_)
      (fun x hx => hr x (hs hx)) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => le_rfl)
      (fun j => ?_) t ⟨hε.2, le_rfl⟩ i
    · have hx0 : 0 < x := (hs hx).1
      have h := div_le_div_of_nonneg_right (hN j) hx0.le
      calc _ = (N j j * w j + ∑ l ∈ univ.erase j, |N j l| * w l) / x := by
            rw [add_div, sum_div]
            congr 1
            · ring
            · refine sum_congr rfl fun l _ => ?_
              rw [abs_div, abs_of_pos hx0]
              ring
        _ ≤ _ := h
        _ = _ := by ring
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hs hx).1.le
    · have hx0 : 0 < x := (hs hx).1
      refine (((hasDerivAt_rpow_const (p := -c) (.inl hx0.ne')).const_mul _).add
        ((hasDerivAt_rpow_const (p := q) (.inl hx0.ne')).const_mul _)).congr_deriv ?_
      rw [rpow_sub_one hx0.ne', rpow_sub_one hx0.ne']
      field_simp
      ring
    · have hε0 := hε.1
      have h₁ : A * ε ^ c * ε ^ (-c) = A := by
        rw [mul_assoc, ← rpow_add hε0, add_neg_cancel, rpow_zero, mul_one]
      have hS : 0 ≤ S := by
        have := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hr t ht j)) (hw j)
        exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos ht.1 _)
      rw [h₁]
      refine (hA ε (hs ⟨le_rfl, hε.2⟩) j).trans (mul_le_mul_of_nonneg_left ?_ (hw j).le)
      exact le_add_of_nonneg_right (by positivity)
  have hl : Tendsto (fun ε : ℝ => w i * (A * ε ^ c * t ^ (-c) + S / (q + c) * t ^ q)) (𝓝[>] 0)
      (𝓝 (w i * (A * 0 * t ^ (-c) + S / (q + c) * t ^ q))) :=
    ((((power_zero hc).const_mul A).mul_const _).add_const _).const_mul _
  have := ge_of_tendsto hl (eventually_of_mem (Ioc_mem_nhdsGT ht.1) key)
  simpa using this

/-- One step: the order `t ^ a` is improved to the order `t ^ q` with `q ≤ a + 1`, `q ≤ m`. -/
theorem decay_step {a q : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hD : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt D (fun i => ∑ j, (N i j / t + M t i j) * D t j + ρ t i) (Ioc 0 b) t)
    (hZ : ∀ i ∈ Z, ∀ j, N i j = 0)
    (hN : ∀ i ∉ Z, N i i * w i + ∑ j ∈ univ.erase i \ Z, |N i j| * w j ≤ -c * w i)
    (hM : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hρ : ∀ t ∈ Ioc 0 b, ∀ i, |ρ t i| ≤ R * t ^ (m - 1))
    (h₀ : ∀ i ∈ Z, Tendsto (fun t => D t i) (𝓝[>] 0) (𝓝 0)) (ha : 0 ≤ a) (hq : 0 < q)
    (hqa : q ≤ a + 1) (hqm : q ≤ m) (hA : ∃ A, ∀ t ∈ Ioc 0 b, ∀ i, |D t i| ≤ A * t ^ a) :
    ∃ C, ∀ t ∈ Ioc 0 b, ∀ i, |D t i| ≤ C * t ^ q := by
  rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun t _ i => isEmptyElim i⟩
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, fun t ht => absurd ht.2 (not_le.2 (hb.trans_lt ht.1))⟩
  have hbb : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  obtain ⟨A, hA⟩ := hA
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA b hbb i₀))
    (rpow_pos_of_pos hb _)
  have hR0 : 0 ≤ R := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hρ b hbb i₀))
    (rpow_pos_of_pos hb _)
  have hL := rate_nonneg hw i₀ (hM b hbb)
  obtain ⟨A', hA'0, hA'⟩ := weight_const hw fun _ => A
  -- powers with a larger exponent
  have pw {t e f : ℝ} (ht : t ∈ Ioc 0 b) (h : e ≤ f) : t ^ f ≤ b ^ (f - e) * t ^ e := by
    calc t ^ f = t ^ (f - e) * t ^ e := by rw [← rpow_add ht.1]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow ht.1.le ht.2 (sub_nonneg.2 h))
        (rpow_nonneg ht.1.le _)
  -- the regular part of the right side
  set G : ℝ → Fin n → ℝ := fun t i => ∑ j, M t i j * D t j + ρ t i with hG
  set S : ℝ := (∑ i, w i) * L * A' * b ^ (a - (q - 1)) + R * b ^ (m - 1 - (q - 1)) with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => (hw i).le
    positivity
  have bG : ∀ t ∈ Ioc 0 b, ∀ i, |G t i| ≤ S * t ^ (q - 1) := by
    intro t ht i
    have t0 := rpow_nonneg ht.1.le a
    have h₁ : |∑ j, M t i j * D t j| ≤ (∑ i, w i) * L * A' * t ^ a := by
      calc |∑ j, M t i j * D t j| ≤ ∑ j, |M t i j| * w j * (A' * t ^ a) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
            rw [abs_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((hA t ht j).trans ?_) (abs_nonneg _)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hA' j) t0
        _ = (∑ j, |M t i j| * w j) * (A' * t ^ a) := (sum_mul _ _ _).symm
        _ ≤ (L * ∑ i, w i) * (A' * t ^ a) := by
            refine mul_le_mul_of_nonneg_right ((hM t ht i).trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (single_le_sum (fun j _ => (hw j).le) (mem_univ i)) hL
        _ = _ := by ring
    have hW : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => (hw i).le
    calc |G t i| ≤ (∑ i, w i) * L * A' * t ^ a + R * t ^ (m - 1) :=
          (abs_add_le _ _).trans (add_le_add h₁ (hρ t ht i))
      _ ≤ (∑ i, w i) * L * A' * (b ^ (a - (q - 1)) * t ^ (q - 1)) +
          R * (b ^ (m - 1 - (q - 1)) * t ^ (q - 1)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (pw ht (by linarith)) (by positivity)
          · exact mul_le_mul_of_nonneg_left (pw ht (by linarith)) hR0
      _ = _ := by rw [hS]; ring
  have split (t : ℝ) (i : Fin n) : ∑ j, (N i j / t + M t i j) * D t j + ρ t i =
      ∑ j, N i j / t * D t j + G t i := by
    simp only [hG, add_mul, sum_add_distrib]
    ring
  -- the rows without a singular term
  have bZ : ∀ i ∈ Z, ∀ t ∈ Ioc 0 b, |D t i| ≤ S / q * t ^ q := by
    intro i hi
    refine primitive_bound (g' := fun t => G t i) hq (fun t ht => ?_) (fun t ht => bG t ht i)
      (h₀ i hi)
    refine (hasDerivWithinAt_pi.mp (hD t ht) i).congr_deriv ?_
    rw [split]
    simp [hZ i hi]
  -- the other rows
  let E : ℝ → Fin n → ℝ := fun t i => if i ∈ Z then 0 else D t i
  let N' : Fin n → Fin n → ℝ := fun i j =>
    if i ∈ Z then (if j = i then -c else 0) else if j ∈ Z then 0 else N i j
  let r : ℝ → Fin n → ℝ := fun t i =>
    if i ∈ Z then 0 else ∑ j, (if j ∈ Z then N i j / t * D t j else 0) + G t i
  obtain ⟨S', hS'0, hS'⟩ := weight_const hw fun i => (∑ j, |N i j|) * (S / q) + S
  have bE := damped_rows (E := E) (r := r) (N := N') (A := A' * b ^ a) (S := S') hw hc hq
    (b := b) (fun t ht => ?_) (fun i => ?_) (fun t ht i => ?_) (fun t ht i => ?_)
  · obtain ⟨C', -, hC'⟩ : ∃ C', 0 ≤ C' ∧ ∀ i, w i * (S' / (q + c)) ≤ C' :=
      ⟨(∑ i, w i) * (S' / (q + c)), mul_nonneg (sum_nonneg fun i _ => (hw i).le) (by positivity),
        fun i => mul_le_mul_of_nonneg_right
          (single_le_sum (fun j _ => (hw j).le) (mem_univ i)) (by positivity)⟩
    refine ⟨max (S / q) C', fun t ht i => ?_⟩
    have t0 := rpow_nonneg ht.1.le q
    by_cases hi : i ∈ Z
    · exact (bZ i hi t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t0)
    · have := bE t ht i
      simp only [E, ite_eq_right hi] at this
      rw [← mul_assoc] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((hC' i).trans (le_max_right _ _)) t0)
  · refine hasDerivWithinAt_pi.mpr fun i => ?_
    by_cases hi : i ∈ Z
    · simp only [E, r, N', ite_eq_left hi]
      refine (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv ?_
      rw [add_zero, eq_comm]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    · simp only [E, r, N', ite_eq_right hi]
      refine (hasDerivWithinAt_pi.mp (hD t ht) i).congr_deriv ?_
      have e : ∑ j, (if j ∈ Z then 0 else N i j) / t * (if j ∈ Z then 0 else D t j) +
          ∑ j, (if j ∈ Z then N i j / t * D t j else 0) = ∑ j, N i j / t * D t j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ Z <;> simp [hj]
      rw [split, ← e, add_assoc]
  · by_cases hi : i ∈ Z
    · simp only [N', ite_eq_left hi, ite_true]
      rw [sum_eq_zero, add_zero]
      intro j hj
      simp [ne_of_mem_erase hj]
    · simp only [N', ite_eq_right hi]
      refine le_trans (le_of_eq ?_) (hN i hi)
      congr 1
      rw [← sum_subset (sdiff_subset : univ.erase i \ Z ⊆ univ.erase i)]
      · refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_right (mem_sdiff.1 hj).2]
      · intro j hj hj'
        have : j ∈ Z := by
          by_contra h
          exact hj' (mem_sdiff.2 ⟨hj, h⟩)
        simp [this]
  · have t0 := rpow_nonneg ht.1.le (q - 1)
    by_cases hi : i ∈ Z
    · simp only [r, ite_eq_left hi, abs_zero]
      exact mul_nonneg (hw i).le (mul_nonneg hS'0 t0)
    · simp only [r, ite_eq_right hi]
      have h₁ : |∑ j, (if j ∈ Z then N i j / t * D t j else 0)| ≤
          (∑ j, |N i j|) * (S / q * t ^ (q - 1)) := by
        rw [sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        by_cases hj : j ∈ Z
        · rw [ite_eq_left hj, abs_mul, abs_div, abs_of_pos ht.1]
          calc |N i j| / t * |D t j| ≤ |N i j| / t * (S / q * t ^ q) :=
                mul_le_mul_of_nonneg_left (bZ j hj t ht) (div_nonneg (abs_nonneg _) ht.1.le)
            _ = _ := by rw [rpow_sub_one ht.1.ne']; ring
        · rw [ite_eq_right hj, abs_zero]
          positivity
      calc _ ≤ (∑ j, |N i j|) * (S / q * t ^ (q - 1)) + S * t ^ (q - 1) :=
            (abs_add_le _ _).trans (add_le_add h₁ (bG t ht i))
        _ = ((∑ j, |N i j|) * (S / q) + S) * t ^ (q - 1) := by ring
        _ ≤ w i * S' * t ^ (q - 1) := mul_le_mul_of_nonneg_right (hS' i) t0
        _ = _ := by ring
  · by_cases hi : i ∈ Z
    · simp only [E, ite_eq_left hi, abs_zero]
      exact mul_nonneg (hw i).le (mul_nonneg hA'0 (rpow_nonneg hb.le _))
    · simp only [E, ite_eq_right hi]
      calc |D t i| ≤ A * t ^ a := hA t ht i
        _ ≤ w i * A' * b ^ a := mul_le_mul (hA' i) (rpow_le_rpow ht.1.le ht.2 ha)
            (rpow_nonneg ht.1.le _) (mul_nonneg (hw i).le hA'0)
        _ = _ := by ring

/-- **Bounded solutions at a singular end point.** If the inhomogeneity is of the order
`t ^ (m - 1)`, a bounded solution is of the order `t ^ m`. The constant is not computed. -/
theorem bounded_decay (hw : ∀ i, 0 < w i) (hc : 0 < c) (hm : 0 < m)
    (hD : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt D (fun i => ∑ j, (N i j / t + M t i j) * D t j + ρ t i) (Ioc 0 b) t)
    (hZ : ∀ i ∈ Z, ∀ j, N i j = 0)
    (hN : ∀ i ∉ Z, N i i * w i + ∑ j ∈ univ.erase i \ Z, |N i j| * w j ≤ -c * w i)
    (hM : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hρ : ∀ t ∈ Ioc 0 b, ∀ i, |ρ t i| ≤ R * t ^ (m - 1))
    (hA : ∃ A, ∀ t ∈ Ioc 0 b, ∀ i, |D t i| ≤ A)
    (h₀ : ∀ i ∈ Z, Tendsto (fun t => D t i) (𝓝[>] 0) (𝓝 0)) :
    ∃ C, ∀ t ∈ Ioc 0 b, ∀ i, |D t i| ≤ C * t ^ m := by
  have key (k : ℕ) : ∃ C, ∀ t ∈ Ioc 0 b, ∀ i, |D t i| ≤ C * t ^ min (k : ℝ) m := by
    induction k with
    | zero => simpa [min_eq_left hm.le] using hA
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      refine decay_step (a := min (k : ℝ) m) hw hc hD hZ hN hM hρ h₀ (le_min hk hm.le)
        (lt_min (by positivity) hm) ?_ (min_le_right _ _) ih
      rw [← min_add_add_right]
      push_cast
      exact min_le_min le_rfl (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge m
  simpa only [min_eq_right hk] using key k

end Bounded

section Out
variable {X P P' : ℝ → Fin n → ℝ} {N : Fin n → Fin n → ℝ} {M : ℝ → Fin n → Fin n → ℝ}
  {f : ℝ → Fin n → ℝ} {Z : Finset (Fin n)} {b c L d m : ℝ}

/-- **Singular end point, out of it, for bounded solutions.** The a priori bound of `singular_out`
is replaced by boundedness of the difference and by the limit zero in the rows without a singular
term. -/
theorem singular_out_bounded (hw : ∀ i, 0 < w i) (hc : 0 < c) (hm : 0 < m)
    (hX : ∀ t ∈ Ioc 0 b,
      HasDerivWithinAt X (fun i => ∑ j, (N i j / t + M t i j) * X t j + f t i) (Ioc 0 b) t)
    (hP : ∀ t ∈ Ioc 0 b, HasDerivWithinAt P (P' t) (Ioc 0 b) t)
    (hZ : ∀ i ∈ Z, ∀ j, N i j = 0)
    (hN : ∀ i ∉ Z, N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ -c * w i)
    (hM : ∀ t ∈ Ioc 0 b, ∀ i, ∑ j, |M t i j| * w j ≤ L * w i)
    (hA : ∃ A, ∀ t ∈ Ioc 0 b, ∀ i, |X t i - P t i| ≤ A)
    (h₀ : ∀ i ∈ Z, Tendsto (fun t => X t i - P t i) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ t ∈ Ioc 0 b, ∀ i,
      |P' t i - ∑ j, (N i j / t + M t i j) * P t j - f t i| ≤ w i * (d * t ^ (m - 1))) :
    ∀ t ∈ Ioc 0 b, ∀ i, |X t i - P t i| ≤ w i * (exp (L * t) * d * t ^ m / m) := by
  obtain ⟨C, -, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ i, w i * |d| ≤ C :=
    ⟨(∑ i, w i) * |d|, mul_nonneg (sum_nonneg fun i _ => (hw i).le) (abs_nonneg _), fun i =>
      mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => (hw j).le) (mem_univ i))
        (abs_nonneg _)⟩
  have hN₀ (i : Fin n) : N i i * w i + ∑ j ∈ univ.erase i, |N i j| * w j ≤ 0 * w i := by
    by_cases hi : i ∈ Z
    · simp [hZ i hi]
    · have := mul_pos hc (hw i)
      linarith [hN i hi]
  have h := singular_out hw hX hP hN₀ hM hm (bounded_decay (R := C) hw hc hm
    (fun t ht => difference Subset.rfl (hX t ht) (hP t ht)) hZ
    (fun i hi => le_trans (by
      have := sum_le_sum_of_subset_of_nonneg (sdiff_subset : univ.erase i \ Z ⊆ univ.erase i)
        (f := fun j => |N i j| * w j) fun j _ _ => mul_nonneg (abs_nonneg _) (hw j).le
      linarith) (hN i hi)) hM (fun t ht i => ?_) hA h₀) hd
  · simpa only [sub_zero] using h
  · rw [abs_neg]
    refine (hd t ht i).trans ?_
    have t0 := rpow_nonneg ht.1.le (m - 1)
    calc w i * (d * t ^ (m - 1)) ≤ w i * (|d| * t ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self d) t0) (hw i).le
      _ = w i * |d| * t ^ (m - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC i) t0

end Out
end QED.Quadrature.LinearSystem
end
