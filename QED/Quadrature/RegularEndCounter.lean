/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Singular end points: divergent terms and known limits

Two additions to the treatment of a regular singular end point, for a linear system of any
dimension. First, the integral of a row up to the end point when finitely many divergent terms are
subtracted from it. Second, the values of the coefficients at every point when their limits at the
end point are known. Both are also given for the approximate normal form `Normal`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Finset Matrix
namespace QED.Quadrature.RegularEnd
noncomputable section

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-- An integrable sum of terms with exponents at most `-1` is zero. -/
theorem terms_zero {ι : Type*} {U : Finset ι} {Q : ι → ℝ × ℕ} {a : ι → ℝ}
    (hQ : ∀ i ∈ U, (Q i).1 ≤ -1) (hi : IntegrableOn (fun x => ∑ i ∈ U, a i * term (Q i) x) 𝕀)
    (x : ℝ) : ∑ i ∈ U, a i * term (Q i) x = 0 := by
  classical
  have e (x : ℝ) : ∑ i ∈ U, a i * term (Q i) x =
      ∑ p ∈ U.image Q, (∑ i ∈ U with Q i = p, a i) * term p x := by
    rw [← sum_fiberwise_of_maps_to fun i hi => mem_image_of_mem Q hi]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have z := coefficients_zero one_pos (T := U.image Q) (A := fun p => ∑ i ∈ U with Q i = p, a i)
    (fun p hp => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hp; exact hQ i hi)
    (hi.congr (.of_forall fun x => e x))
  rw [e]
  exact sum_eq_zero fun p hp => by rw [z p hp, zero_mul]

/-- A finite sum of terms is measurable. -/
theorem terms_measurable {τ : Type*} (S : Finset τ) (Q : τ → ℝ × ℕ) (a : τ → ℝ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ S, a i * term (Q i) x) (volume.restrict 𝕀) :=
  ContinuousOn.aestronglyMeasurable (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((term_cont (Q i)).mono Ioc_subset_Ioi_self)) measurableSet_Ioc

/-- A sum over a row, with one bound relative to the weights. -/
theorem row_le {n : ℕ} {w u v : Fin n → ℝ} {K : ℝ} (hv : ∀ j, |v j| ≤ w j * K) :
    |∑ j, u j * v j| ≤ (∑ j, |u j| * w j) * K := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- **The integral up to a singular end point, without the divergent terms.** This extends
`regular_end_terms`: only the difference of `F = l c` and of finitely many terms
`ρ x ^ a (log x) ^ k` with `a ≤ -1` is integrable. These terms change neither the value nor the
error. -/
theorem regular_end_counter {n : ℕ} {ι κι : Type*} {I : Finset ι} {J : Finset κι}
    {P : ι → ℝ × ℕ} {P' : κι → ℝ × ℕ} {α : ι → Fin n → ℝ} {ρ : κι → ℝ} {w : Fin n → ℝ}
    {c l : ℝ → Fin n → ℝ} {F : ℝ → ℝ} {H : ℝ → Fin n → Fin n → ℝ} {γ : Fin n → ℝ}
    {g ε h μ κ lam q d ν : ℝ} (hw : ∀ i, 0 < w i) (hμ : 0 < μ)
    (hc : ∀ t ∈ 𝕀, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) 𝕀 t)
    (hH : ∀ t ∈ 𝕀, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (hγ : ∀ i, |c 1 i - γ i| ≤ w i * ε) (hg : ∀ i, |γ i| ≤ w i * g)
    (hκ : h * ((g + ε) * exp (h / μ)) / μ ≤ κ) (hκ0 : 0 ≤ κ) (hg0 : 0 ≤ g) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ 𝕀, F x = ∑ j, l x j * c x j) (hJ : ∀ j ∈ J, (P' j).1 ≤ -1)
    (hi : IntegrableOn (fun x => F x - ∑ j ∈ J, ρ j * term (P' j) x) 𝕀)
    (hl : ∀ x ∈ 𝕀, ∑ j, |l x j| * w j ≤ lam * x ^ (-q)) (hq : q < μ + 1)
    (hr : ∀ x ∈ 𝕀, ∑ j, |l x j - ∑ i ∈ I, α i j * term (P i) x| * w j ≤ d * x ^ ν)
    (hν : -1 < ν) :
    |(∫ x in 𝕀, (F x - ∑ j ∈ J, ρ j * term (P' j) x)) -
        ∑ i ∈ I with -1 < (P i).1, (∑ j, α i j * γ j) * moment (P i).1 1 (P i).2| ≤
      lam * κ / (μ - q + 1) + d * (g + ε + κ) / (ν + 1) +
        (ε + κ) * ∑ i ∈ I with -1 < (P i).1, (∑ j, |α i j| * w j) *
          |moment (P i).1 1 (P i).2| := by
  have he (i : Fin n) : |c 1 i| ≤ w i * (g + ε) := by
    have := abs_add_le (c 1 i - γ i) (γ i)
    rw [sub_add_cancel] at this
    linarith [hγ i, hg i]
  obtain ⟨c₀, h₀⟩ := coefficient_limit hw one_pos hμ hc hH he (κ := κ) (by simpa using hκ)
  have h₁ (i : Fin n) : |c₀ i - γ i| ≤ w i * (ε + κ) := by
    have h₂ := h₀ 1 ⟨one_pos, le_rfl⟩ i
    have h₃ := abs_sub_le (c₀ i) (c 1 i) (γ i)
    rw [abs_sub_comm (c₀ i) (c 1 i)] at h₃
    rw [one_rpow, mul_one] at h₂
    linarith [hγ i]
  have h₂ (i : Fin n) : |c₀ i| ≤ w i * (g + ε + κ) := by
    have := abs_add_le (c₀ i - γ i) (γ i)
    rw [sub_add_cancel] at this
    linarith [h₁ i, hg i]
  set G := g + ε + κ with hG
  have hG₀ : 0 ≤ G := by positivity
  set A : ι → ℝ := fun i => ∑ j, α i j * c₀ j with hA
  set M : ℝ → ℝ := fun x => F x - ∑ j ∈ J, ρ j * term (P' j) x with hM
  set E : ℝ → ℝ := fun x => F x - ∑ i ∈ I, A i * term (P i) x with hE
  have bE : ∀ x ∈ 𝕀, |E x| ≤ lam * κ * x ^ (μ - q) + d * G * x ^ ν := by
    intro x hx
    have e : E x = ∑ j, l x j * (c x j - c₀ j) +
        ∑ j, (l x j - ∑ i ∈ I, α i j * term (P i) x) * c₀ j := by
      have e₁ : ∑ i ∈ I, A i * term (P i) x = ∑ j, (∑ i ∈ I, α i j * term (P i) x) * c₀ j := by
        simp only [hA, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      rw [hE]
      simp only
      rw [hF x hx, e₁, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hx0 := (rpow_pos_of_pos hx.1 μ).le
    calc |E x| ≤ lam * x ^ (-q) * (κ * x ^ μ) + d * x ^ ν * G := by
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (row_le (h₀ x hx)).trans (mul_le_mul_of_nonneg_right (hl x hx) (by positivity))
          · exact (row_le h₂).trans (mul_le_mul_of_nonneg_right (hr x hx) hG₀)
      _ = lam * κ * (x ^ (-q) * x ^ μ) + d * G * x ^ ν := by ring
      _ = _ := by rw [← rpow_add hx.1]; congr 3; ring
  have pw {a : ℝ} (ha : -1 < a) := term_integral ha one_pos 0
  have pe (a : ℝ) : term (a, 0) = fun x => x ^ a := by ext x; simp [term]
  have p₁ := pw (a := μ - q) (by linarith)
  have p₂ := pw hν
  rw [pe, moment, one_rpow] at p₁ p₂
  have i₁ : IntegrableOn (fun x => lam * κ * x ^ (μ - q) + d * G * x ^ ν) 𝕀 :=
    (p₁.1.const_mul _).add (p₂.1.const_mul _)
  have iE : IntegrableOn E 𝕀 := by
    refine i₁.mono' (((hi.aestronglyMeasurable.add (terms_measurable J P' ρ)).sub
      (terms_measurable I P A)).congr
      (.of_forall fun x => ?_)) ?_
    · simp only [Pi.add_apply, Pi.sub_apply, hE]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using bE x hx
  have iT (i : ι) (hi : i ∈ I.filter fun i => -1 < (P i).1) :
      IntegrableOn (fun x => A i * term (P i) x) 𝕀 :=
    ((term_integral (mem_filter.mp hi).2 one_pos (P i).2).1).const_mul _
  have iR : IntegrableOn (fun x => ∑ i ∈ I with -1 < (P i).1, A i * term (P i) x) 𝕀 :=
    integrable_finsetSum _ iT
  -- the divergent terms cancel
  have split (x : ℝ) : ∑ i ∈ I, A i * term (P i) x = ∑ i ∈ I with -1 < (P i).1,
      A i * term (P i) x + ∑ i ∈ I with ¬ -1 < (P i).1, A i * term (P i) x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have both (x : ℝ) : ∑ i ∈ (I.filter fun i => ¬ -1 < (P i).1).disjSum J,
      Sum.elim A (fun j => -ρ j) i * term (Sum.elim P P' i) x =
        ∑ i ∈ I with ¬ -1 < (P i).1, A i * term (P i) x - ∑ j ∈ J, ρ j * term (P' j) x := by
    rw [sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib]
    ring
  have zero (x : ℝ) : ∑ i ∈ I with ¬ -1 < (P i).1, A i * term (P i) x -
      ∑ j ∈ J, ρ j * term (P' j) x = 0 := by
    rw [← both]
    refine terms_zero (fun i hi => ?_) (((hi.sub iE).sub iR).congr (.of_forall fun x => ?_)) x
    · rcases mem_disjSum.mp hi with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact not_lt.mp (mem_filter.mp ha).2
      · exact hJ a ha
    · simp only [Pi.sub_apply, hE, both, split x]
      ring
  have e : ∫ x in 𝕀, M x = (∫ x in 𝕀, E x) +
      ∑ i ∈ I with -1 < (P i).1, A i * moment (P i).1 1 (P i).2 := by
    have e₁ : ∑ i ∈ I with -1 < (P i).1, A i * moment (P i).1 1 (P i).2 =
        ∫ x in 𝕀, ∑ i ∈ I with -1 < (P i).1, A i * term (P i) x := by
      rw [integral_finsetSum _ iT]
      refine sum_congr rfl fun i hi => ?_
      rw [integral_const_mul]
      congr 1
      exact (term_integral (mem_filter.mp hi).2 one_pos (P i).2).2.symm
    rw [e₁, ← integral_add iE iR]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := zero x
    simp only [hM, hE, split x]
    linarith
  have r₁ : |∫ x in 𝕀, E x| ≤ lam * κ / (μ - q + 1) + d * G / (ν + 1) := by
    have : ∫ x in 𝕀, (lam * κ * x ^ (μ - q) + d * G * x ^ ν) =
        lam * κ / (μ - q + 1) + d * G / (ν + 1) := by
      rw [integral_add (p₁.1.const_mul _) (p₂.1.const_mul _), integral_const_mul,
        integral_const_mul, p₁.2, p₂.2, mul_one_div, mul_one_div]
    rw [← this]
    exact norm_integral_le_of_norm_le (f := E) i₁ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using bE x hx)
  have r₂ : |∑ i ∈ I with -1 < (P i).1, A i * moment (P i).1 1 (P i).2 -
      ∑ i ∈ I with -1 < (P i).1, (∑ j, α i j * γ j) * moment (P i).1 1 (P i).2| ≤
      (ε + κ) * ∑ i ∈ I with -1 < (P i).1,
        (∑ j, |α i j| * w j) * |moment (P i).1 1 (P i).2| := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [hA, ← sum_sub_distrib, mul_comm (ε + κ)]
    simp only [← mul_sub]
    exact row_le h₁
  change |(∫ x in 𝕀, M x) - _| ≤ _
  rw [e, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add r₁ r₂)

/-- **Out of a singular point.** The coefficients solve a system with an integrable matrix and have
the known limits `γ` at the singular point. Then they are known at every point, with an explicit
error. No other information on the solution is used. -/
theorem regular_start {n : ℕ} {w : Fin n → ℝ} {c : ℝ → Fin n → ℝ}
    {H : ℝ → Fin n → Fin n → ℝ} {γ : Fin n → ℝ} {g h μ : ℝ} (hw : ∀ i, 0 < w i) (hμ : 0 < μ)
    (hc : ∀ t ∈ 𝕀, HasDerivWithinAt c (fun i => ∑ j, H t i j * c t j) 𝕀 t)
    (hH : ∀ t ∈ 𝕀, ∀ i, ∑ j, |H t i j| * w j ≤ h * t ^ (μ - 1) * w i)
    (hl : Tendsto c (𝓝[>] 0) (𝓝 γ)) (hg : ∀ i, |γ i| ≤ w i * g)
    (hh : h * exp (h / μ) / μ ≤ 1 / 2) :
    ∀ x ∈ 𝕀, ∀ i, |c x i - γ i| ≤ w i * (2 * g * (h * exp (h / μ) / μ) * x ^ μ) := by
  intro x hx i
  have h1 : (1 : ℝ) ∈ 𝕀 := ⟨one_pos, le_rfl⟩
  set η := h * exp (h / μ) / μ with hη
  -- the largest component at the end of the interval
  obtain ⟨m, -, hm⟩ := (Finset.univ : Finset (Fin n)).exists_max_image (fun j => |c 1 j| / w j)
    ⟨i, Finset.mem_univ i⟩
  set e := |c 1 m| / w m with he
  have he₀ : 0 ≤ e := div_nonneg (abs_nonneg _) (hw m).le
  have hh₀ : 0 ≤ h := by
    have h₁ : 0 ≤ ∑ j, |H 1 i j| * w j :=
      sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j).le
    have h₂ := hH 1 h1 i
    rw [one_rpow, mul_one] at h₂
    exact nonneg_of_mul_nonneg_left (h₁.trans h₂) (hw i)
  have hη₀ : 0 ≤ η := by positivity
  have hb (j : Fin n) : |c 1 j| ≤ w j * e := by
    have := (div_le_iff₀ (hw j)).mp (hm j (Finset.mem_univ j))
    linarith
  obtain ⟨c₀, h₀⟩ := coefficient_limit hw one_pos hμ hc hH hb (κ := e * η)
    (by rw [one_rpow, mul_one, hη]; exact le_of_eq (by ring))
  -- the limit is the given one
  have hcl (j : Fin n) : c₀ j = γ j := by
    have t₁ : Tendsto (fun x => c x j) (𝓝[>] 0) (𝓝 (γ j)) := (tendsto_pi_nhds.mp hl) j
    have t₂ : Tendsto (fun x : ℝ => w j * (e * η * x ^ μ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((LinearSystem.power_zero hμ).const_mul (e * η)).const_mul (w j)
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => dist_nonneg) ?_ t₂)) t₁
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx using h₀ x hx j
  have hbig : e ≤ 2 * g := by
    have h₁ := h₀ 1 h1 m
    rw [one_rpow, mul_one, hcl] at h₁
    have h₂ := abs_add_le (c 1 m - γ m) (γ m)
    rw [sub_add_cancel] at h₂
    have h₃ : e ≤ e * η + g := by
      rw [he, div_le_iff₀ (hw m), ← he]
      linarith [hg m]
    nlinarith
  rw [← hcl i]
  refine (h₀ x hx i).trans (mul_le_mul_of_nonneg_left ?_ (hw i).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbig hη₀)
    (rpow_pos_of_pos hx.1 μ).le

/-! ### With the approximate normal form -/

variable {n : ℕ} {w e : Fin n → ℝ} {L : Matrix (Fin n) (Fin n) ℝ} {m p r g k : ℕ}
  {A S S' U G W : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → ℝ} {x θ Γ om up ka de ρ : ℝ}
  {v : Fin n → ℝ}

namespace Normal

variable (h : Normal w v e L m p r g k A S S' U G W D θ Γ om up ka de) {K T g₁ : ℕ}
  {R E : ℕ → ℝ → Fin n → ℝ} {q : ℕ → ℕ → Fin n → ℝ} {ro ep : ℕ → ℝ} {e₀ e₁ q₀ : ℝ}
include h

/-- **The integral of a row with divergent terms.** As `Normal.integral`, but only the difference of
the integrand and of finitely many terms with exponents at most `-1` is integrable. -/
theorem integral_counter {κι : Type*} {J : Finset κι} {P' : κι → ℝ × ℕ} {β : κι → ℝ}
    {Z : ℝ → Fin n → ℝ} {F : ℝ → ℝ} {γ : Fin n → ℝ} {b ε κ μ M N : ℝ}
    (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (hF : ∀ x ∈ 𝕀, F x = ∑ j, total ρ K R x j * Z x j)
    (hJ : ∀ j ∈ J, (P' j).1 ≤ -1)
    (hi : IntegrableOn (fun x => F x - ∑ j ∈ J, β j * term (P' j) x) 𝕀)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) (hg : g₁ ≤ g)
    (hQ : ∀ x ∈ 𝕀, ∀ k < K, R k x ᵥ* U x = polyRow q T k x + x ^ g₁ • E k x)
    (hq₀ : ∀ k < K, ∀ t < T, ∀ i, q k t i ≠ 0 → ρ - q₀ ≤ t + e i) (hg₁ : ρ - q₀ ≤ g₁ + e₀)
    (hro₀ : ∀ k < K, 0 ≤ ro k)
    (hro : ∀ k < K, ∑ i, (∑ t ∈ range T, |q k t i|) * w i ≤ ro k)
    (hep₀ : ∀ k < K, 0 ≤ ep k) (hep : ∀ x ∈ 𝕀, ∀ k < K, RowOp w (E k x) (ep k))
    (hM : Γ * ∑ k ∈ range K, k.factorial / θ ^ k * ro k ≤ M)
    (hN : Γ * ∑ k ∈ range K, k.factorial / θ ^ k * (ep k + (ro k + ep k) * ka * (1 - ka)⁻¹) ≤ N)
    (hγ : ∀ i, |(S 1 *ᵥ Z 1) i - γ i| ≤ w i * ε) (hb : ∀ i, |γ i| ≤ w i * b)
    (hb₀ : 0 ≤ b) (hε : 0 ≤ ε) (hκ₀ : 0 ≤ κ)
    (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ) (hμ₀ : 0 < μ)
    (hκ : Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de *
      ((b + ε) * exp (Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de / μ)) / μ ≤ κ)
    (hq : q₀ + 2 * θ < μ + 1) (hν : -1 < g₁ - (ρ - e₀ + 2 * θ)) :
    |(∫ x in 𝕀, (F x - ∑ j ∈ J, β j * term (P' j) x)) -
      ∑ i ∈ indices n K T m with -1 < (expo e ρ i).1,
        (∑ j, coeff L q i j * γ j) * moment (expo e ρ i).1 1 (expo e ρ i).2| ≤
      (M + N) * κ / (μ - (q₀ + 2 * θ) + 1) +
        N * (b + ε + κ) / (g₁ - (ρ - e₀ + 2 * θ) + 1) +
        (ε + κ) * ∑ i ∈ indices n K T m with -1 < (expo e ρ i).1,
          (∑ j, |coeff L q i j| * w j) * |moment (expo e ρ i).1 1 (expo e ρ i).2| := by
  obtain ⟨H, hc, hH⟩ := h.coefficients hZ he he'
  have one : coords e L m p S 1 = S 1 := by
    rw [coords, back_one h.order, Matrix.one_mul, one_pow, inv_one, one_smul]
  have row (x : ℝ) (hx : x ∈ 𝕀) (k : ℕ) (hk : k < K) :
      RowOp w (R k x ᵥ* U x) (ro k + ep k) := by
    rw [hQ x hx k hk]
    refine RowOp.add ?_ (((hep x hx k hk).smul _).mono ?_) h.weight
    · refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (h.weight i).le)
        (hro k hk)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)
    · rw [abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact mul_le_of_le_one_left (hep₀ k hk) (pow_le_one₀ hx.1.le hx.2)
  have rem (x : ℝ) (hx : x ∈ 𝕀) :
      RowOp w (total ρ K R x ᵥ* frame e L m g U G x - total ρ K (polyRow q T) x ᵥ* flow e L m x)
        (N * x ^ (g₁ - (ρ - e₀ + 2 * θ))) :=
    (h.row_remainder (ρ := ρ) he hx hg (hQ x hx) (fun k hk => add_nonneg (hro₀ k hk) (hep₀ k hk))
      (row x hx) hep₀ (hep x hx)).mono (mul_le_mul_of_nonneg_right hN (rpow_nonneg hx.1.le _))
  refine regular_end_counter (c := fun x => coords e L m p S x *ᵥ Z x)
    (l := fun x => total ρ K R x ᵥ* frame e L m g U G x) (H := H) (μ := μ) (κ := κ)
    (h := Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de) h.weight hμ₀ hc
    (fun x hx i => by rw [hμ]; exact hH x hx i) (fun i => by simpa only [one] using hγ i) hb
    hκ hκ₀ hb₀ hε (fun x hx => ?_) hJ hi (fun x hx => ?_) hq (fun x hx => ?_) hν
  · rw [hF x hx]
    exact row_coefficients (h.frame_coords hx) _ _
  · have h₁ := ((leading_bound h.weight h.rate h.size h.growth hx hq₀ hro₀ hro).mono
      (mul_le_mul_of_nonneg_right hM (rpow_nonneg hx.1.le _))).add (rem x hx) h.weight
    rw [add_sub_cancel] at h₁
    refine h₁.mono ?_
    have hN₀ : 0 ≤ N := le_trans (mul_nonneg h.size (sum_nonneg fun k hk => ?_)) hN
    · rw [add_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hN₀)
      exact rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
    · have hk' := Finset.mem_range.mp hk
      have := h.rate
      exact mul_nonneg (by positivity) (add_nonneg (hep₀ k hk') (mul_nonneg (mul_nonneg
        (add_nonneg (hro₀ k hk') (hep₀ k hk')) h.ka_nonneg)
          (inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le))))
  · refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (rem x hx)
    rw [Pi.sub_apply, total_terms hx.1]

omit x in
/-- **The solution at `x = 1` from its behaviour at the singular point.** If the coefficients have
the limits `γ` at `0`, the vector `S 1 *ᵥ Z 1` is `γ` up to an explicit error. -/
theorem start {Z : ℝ → Fin n → ℝ} {γ : Fin n → ℝ} {b μ δ : ℝ}
    (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁)
    (hl : Tendsto (fun x => coords e L m p S x *ᵥ Z x) (𝓝[>] 0) (𝓝 γ))
    (hb : ∀ i, |γ i| ≤ w i * b) (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ) (hμ₀ : 0 < μ)
    (hδ : Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de *
      exp (Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de / μ) / μ = δ) (hδ' : δ ≤ 1 / 2) :
    ∀ i, |(S 1 *ᵥ Z 1) i - γ i| ≤ w i * (2 * b * δ) := by
  obtain ⟨H, hc, hH⟩ := h.coefficients hZ he he'
  have one : coords e L m p S 1 = S 1 := by
    rw [coords, back_one h.order, Matrix.one_mul, one_pow, inv_one, one_smul]
  intro i
  have := regular_start (μ := μ) h.weight hμ₀ hc (fun x hx i => by rw [hμ]; exact hH x hx i) hl hb
    (by rw [hδ]; exact hδ') 1 ⟨one_pos, le_rfl⟩ i
  rwa [one, one_rpow, mul_one, hδ] at this

omit x in
/-- **The solution at `x = 1`.** If `S 1` takes both `Z 1` and `P` to `γ` up to an error, then `Z 1`
is `P` up to an explicit error, relative to the weight `v`. -/
theorem value {z P γ : Fin n → ℝ} {ε ε' : ℝ} (h₁ : ∀ i, |(S 1 *ᵥ z) i - γ i| ≤ w i * ε)
    (h₂ : ∀ i, |(S 1 *ᵥ P) i - γ i| ≤ w i * ε') :
    ∀ i, |z i - P i| ≤ v i * (up * (1 - ka)⁻¹ * (ε + ε')) := by
  have h1 : (1 : ℝ) ∈ 𝕀 := ⟨one_pos, le_rfl⟩
  have hka : 0 ≤ (1 - ka)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)
  have one : coords e L m p S 1 = S 1 := by
    rw [coords, back_one h.order, Matrix.one_mul, one_pow, inv_one, one_smul]
  have flow₁ : flow e L m 1 = 1 := by
    have := flow_back (e := e) h.order h.nilpotent one_pos
    rwa [back_one h.order, Matrix.mul_one] at this
  have f := h.frame_coords h1
  rw [one, frame, flow₁, Matrix.mul_one] at f
  have o (i : Fin n) : ∑ j, |(U 1 * fix G g 1) i j| * w j ≤ up * (1 - ka)⁻¹ * v i := by
    have := RowOp.vecMul (l := U 1 i) (h.bound_U 1 h1 i) (h.fix_spec h1).2.2 h.weight hka
    exact this.trans_eq (by ring)
  intro i
  have e₁ : z i - P i = ∑ j, (U 1 * fix G g 1) i j * ((S 1 *ᵥ (z - P)) j) := by
    change (z - P) i = ((U 1 * fix G g 1) *ᵥ (S 1 *ᵥ (z - P))) i
    rw [Matrix.mulVec_mulVec, f, Matrix.one_mulVec]
  have h₃ (j : Fin n) : |(S 1 *ᵥ (z - P)) j| ≤ w j * (ε + ε') := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have := abs_sub_le ((S 1 *ᵥ z) j) (γ j) ((S 1 *ᵥ P) j)
    rw [abs_sub_comm (γ j)] at this
    linarith [h₁ j, h₂ j]
  have h₀ : 0 ≤ ε + ε' := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h₃ i)) (h.weight i)
  rw [e₁]
  refine (row_le h₃).trans ((mul_le_mul_of_nonneg_right (o i) h₀).trans_eq ?_)
  ring

end Normal

end
end QED.Quadrature.RegularEnd
end
