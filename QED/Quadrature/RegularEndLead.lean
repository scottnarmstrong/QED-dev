/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndCounter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The limits of the coefficients from the leading terms of the solution

At a regular singular point `x = 0` the coefficients of a solution in the approximate normal form
have limits. If the terms `x ^ p (log x) ^ k` with `p ≤ a` of one component of the solution are
known, they give linear equations for these limits. So the limits, and with `Normal.start` the
solution itself, are determined by finitely many leading terms.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology Finset Matrix
namespace QED.Quadrature.RegularEnd
noncomputable section

local notation "𝕀" => Set.Ioc (0 : ℝ) 1

/-- If a finite sum of terms is of the order `x ^ σ`, then for every exponent below `σ` the
coefficients add up to zero. -/
theorem leading_zero {ι : Type*} {I : Finset ι} {Q : ι → ℝ × ℕ} {A : ι → ℝ} {b C σ : ℝ}
    (hb : 0 < b) (h : ∀ x ∈ Ioc 0 b, |∑ i ∈ I, A i * term (Q i) x| ≤ C * x ^ σ)
    {p : ℝ × ℕ} (hp : p.1 < σ) : ∑ i ∈ I with Q i = p, A i = 0 := by
  classical
  by_cases hpI : p ∈ I.image Q
  swap
  · refine sum_eq_zero fun i hi => ?_
    exact absurd (mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩) hpI
  -- after division by `x ^ (p + 1)` the sum is integrable
  set B : ℝ × ℕ → ℝ := fun r => ∑ i ∈ I with Q i = r, A i with hB
  set f : ℝ × ℕ → ℝ × ℕ := fun r => (r.1 - p.1 - 1, r.2) with hf
  have hfi : Function.Injective f := fun r r' e => by
    simp only [hf, Prod.mk.injEq] at e
    exact Prod.ext (by linarith [e.1]) e.2
  have shift (r : ℝ × ℕ) {x : ℝ} (hx : 0 < x) : x ^ (-p.1 - 1) * term r x = term (f r) x := by
    rw [term, term, ← mul_assoc, ← rpow_add hx]
    congr 2
    ring
  have gather {x : ℝ} (hx : 0 < x) : x ^ (-p.1 - 1) * ∑ i ∈ I, A i * term (Q i) x =
      ∑ r ∈ I.image Q, B r * term (f r) x := by
    rw [← sum_fiberwise_of_maps_to fun i hi => mem_image_of_mem Q hi, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← shift r hx, (mem_filter.mp hi).2]; ring
  have c₁ (S : Finset (ℝ × ℕ)) : ContinuousOn (fun x => ∑ r ∈ S, B r * term (f r) x) (Ioc 0 b) :=
    continuousOn_finsetSum _ fun r _ =>
      continuousOn_const.mul ((term_cont (f r)).mono Ioc_subset_Ioi_self)
  have i₁ : IntegrableOn (fun x => ∑ r ∈ I.image Q, B r * term (f r) x) (Ioc 0 b) := by
    have h₀ : IntegrableOn (fun x : ℝ => C * x ^ (σ - p.1 - 1)) (Ioc 0 b) := by
      have := (term_integral (a := σ - p.1 - 1) (by linarith) hb 0).1
      have e : term (σ - p.1 - 1, 0) = fun x => x ^ (σ - p.1 - 1) := by ext x; simp [term]
      rw [e] at this
      exact this.const_mul C
    refine h₀.mono' ((c₁ _).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx₀ : 0 < x := hx.1
    rw [← gather hx₀, norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx₀ _)]
    refine (mul_le_mul_of_nonneg_left (h x hx) (rpow_pos_of_pos hx₀ _).le).trans_eq ?_
    rw [mul_left_comm, ← rpow_add hx₀]
    congr 2; ring
  have i₂ : IntegrableOn (fun x => ∑ r ∈ I.image Q with ¬ r.1 ≤ p.1, B r * term (f r) x)
      (Ioc 0 b) :=
    integrable_finsetSum _ fun r hr => ((term_integral (a := (f r).1)
      (by have := not_le.mp (mem_filter.mp hr).2; simp only [hf]; linarith) hb r.2).1).const_mul _
  have i₃ : IntegrableOn (fun x => ∑ r ∈ ((I.image Q).filter fun r => r.1 ≤ p.1).map ⟨f, hfi⟩,
      B (r.1 + p.1 + 1, r.2) * term r x) (Ioc 0 b) := by
    refine (i₁.sub i₂).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [sum_map, ← sum_filter_add_sum_filter_not (I.image Q) (fun r => r.1 ≤ p.1),
      add_sub_cancel_right]
    refine sum_congr rfl fun r _ => ?_
    simp only [Function.Embedding.coeFn_mk, hf]
    congr 2
    exact Prod.ext (by simp only; ring) rfl
  have z := coefficients_zero hb (fun r hr => ?_) i₃ (f p) (Finset.mem_map.mpr
    ⟨p, mem_filter.mpr ⟨hpI, le_rfl⟩, rfl⟩)
  · simp only [hf, sub_self, zero_sub, neg_add_cancel_comm] at z
    exact z
  · obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
    have := (mem_filter.mp hr').2
    simp only [Function.Embedding.coeFn_mk, hf]
    linarith

namespace Normal
variable {n : ℕ} {w e : Fin n → ℝ} {L : Matrix (Fin n) (Fin n) ℝ} {m p r g k : ℕ}
  {A S S' U G W : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → ℝ} {θ Γ om up ka de : ℝ}
  {v : Fin n → ℝ}

variable (h : Normal w v e L m p r g k A S S' U G W D θ Γ om up ka de) {T g₁ : ℕ}
  {e₀ e₁ μ : ℝ} {Z : ℝ → Fin n → ℝ}
include h

/-- **The coefficients have limits**, and they are approached like `x ^ μ`. -/
theorem limits (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ)
    (hμ₀ : 0 < μ) : ∃ (c₀ : Fin n → ℝ) (κ : ℝ), 0 ≤ κ ∧
      ∀ x ∈ 𝕀, ∀ i, |(coords e L m p S x *ᵥ Z x) i - c₀ i| ≤ w i * (κ * x ^ μ) := by
  obtain ⟨H, hc, hH⟩ := h.coefficients hZ he he'
  set c := fun x => coords e L m p S x *ᵥ Z x with hcd
  set u₀ := ∑ i, |c 1 i| / w i with hu
  have hu₀ : 0 ≤ u₀ := sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (h.weight i).le
  have hb (i : Fin n) : |c 1 i| ≤ w i * u₀ := by
    rw [mul_comm, ← div_le_iff₀ (h.weight i)]
    exact single_le_sum (f := fun i => |c 1 i| / w i)
      (fun i _ => div_nonneg (abs_nonneg _) (h.weight i).le) (Finset.mem_univ i)
  set a := Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de with ha
  have ha₀ : 0 ≤ a := by
    have := h.om_nonneg
    have := h.up_nonneg
    have := h.de_pos
    have : 0 ≤ (1 - ka)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)
    positivity
  obtain ⟨c₀, h₀⟩ := coefficient_limit (μ := μ) (h := a) h.weight one_pos hμ₀ hc
    (fun x hx i => by rw [hμ]; exact hH x hx i) hb le_rfl
  exact ⟨c₀, _, by positivity, h₀⟩

/-- A bound of the row in the coordinates, with the crude order of its pole. -/
theorem row_crude {x ρ : ℝ} {K : ℕ} {R : ℕ → ℝ → Fin n → ℝ} {ro : ℕ → ℝ}
    (he : ∀ i, e₀ ≤ e i) (hx : x ∈ 𝕀) (hro₀ : ∀ k < K, 0 ≤ ro k)
    (hro : ∀ k < K, RowOp w (R k x ᵥ* U x) (ro k)) :
    RowOp w (total ρ K R x ᵥ* frame e L m g U G x)
      (Γ * ((∑ k ∈ range K, k.factorial / θ ^ k * ro k) * (1 - ka)⁻¹) *
        x ^ (-(ρ - e₀ + 2 * θ))) := by
  have hka : 0 ≤ (1 - ka)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.ka_lt.le)
  have h₁ := (total_bound (ρ := ρ) (R := fun k x => R k x ᵥ* U x) h.weight hx.1 hx.2 h.rate hro₀
    hro).vecMul (h.fix_spec hx).2.2 h.weight hka
  have gr : Op w (grow L m (log x)) (Γ * x ^ (-θ)) := by
    have := h.growth (log x)
    rwa [exp_log_abs hx.1 hx.2] at this
  have h₂ := h₁.flow (e₀ := e₀) h.weight hx.1 hx.2 he h.size gr
  rw [← total_vecMul ρ K R U x, vecMul_vecMul, vecMul_vecMul, frame_assoc] at h₂
  refine h₂.mono (le_of_eq ?_)
  rw [show -(ρ - e₀ + 2 * θ) = (-ρ - θ) + (e₀ - θ) by ring, rpow_add hx.1]
  ring

/-- **Equations for the limits.** Let the row `i₀` of the approximate inverse `U` be the polynomial
row with the coefficients `q` up to the order `x ^ g₁`, and let the terms of the component `i₀` of
the solution be known up to the order `x ^ σ`. Then, for every exponent below `σ`, the known
coefficient is a linear function of the limits. -/
theorem limits_eq {κι : Type*} {J : Finset κι} {P : κι → ℝ × ℕ} {ζ : κι → ℝ}
    {q : ℕ → ℕ → Fin n → ℝ} {E : ℝ → Fin n → ℝ} {i₀ : Fin n} {c₀ : Fin n → ℝ} {κ ep C σ : ℝ}
    (he : ∀ i, e₀ ≤ e i) (hκ : 0 ≤ κ)
    (hc : ∀ x ∈ 𝕀, ∀ i, |(coords e L m p S x *ᵥ Z x) i - c₀ i| ≤ w i * (κ * x ^ μ))
    (hg : g₁ ≤ g) (hQ : ∀ x ∈ 𝕀, U x i₀ = polyRow q T 0 x + x ^ g₁ • E x) (hep₀ : 0 ≤ ep)
    (hep : ∀ x ∈ 𝕀, RowOp w (E x) ep)
    (hz : ∀ᶠ x in 𝓝[>] 0, |Z x i₀ - ∑ j ∈ J, ζ j * term (P j) x| ≤ C * x ^ σ)
    (h₁ : σ ≤ μ + e₀ - 2 * θ) (h₂ : σ ≤ g₁ + e₀ - 2 * θ) {a : ℝ × ℕ} (ha : a.1 < σ) :
    ∑ i ∈ indices n 1 T m with expo e 0 i = a, ∑ j, coeff L q i j * c₀ j =
      ∑ j ∈ J with P j = a, ζ j := by
  classical
  set R : ℕ → ℝ → Fin n → ℝ := fun _ _ => Pi.single i₀ 1 with hR
  have row (M : Matrix (Fin n) (Fin n) ℝ) : (Pi.single i₀ 1 : Fin n → ℝ) ᵥ* M = M i₀ := by
    rw [single_one_vecMul]; rfl
  have one (x : ℝ) : total 0 1 R x = Pi.single i₀ 1 := by
    simp [total, hR]
  have ro : ∀ x ∈ 𝕀, ∀ k < 1, RowOp w (R k x ᵥ* U x) (|up * v i₀|) := fun x hx k _ => by
    rw [hR, row]; exact (h.bound_U x hx i₀).trans (le_abs_self _)
  have hro₀ : ∀ k < 1, 0 ≤ (fun _ : ℕ => |up * v i₀|) k := fun _ _ => abs_nonneg _
  set l : ℝ → Fin n → ℝ := fun x => total 0 1 R x ᵥ* frame e L m g U G x with hl
  obtain ⟨M₁, hM₁⟩ : ∃ M, ∀ x ∈ 𝕀, RowOp w (l x) (M * x ^ (-(0 - e₀ + 2 * θ))) :=
    ⟨_, fun x hx => h.row_crude (ro := fun _ => |up * v i₀|) he hx hro₀ (ro x hx)⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, ∀ x ∈ 𝕀, RowOp w (l x - total 0 1 (polyRow q T) x ᵥ* flow e L m x)
      (M * x ^ ((g₁ : ℝ) - (0 - e₀ + 2 * θ))) :=
    ⟨_, fun x hx => h.row_remainder (E := fun _ => E) (ro := fun _ => |up * v i₀|)
      (ep := fun _ => ep) he hx hg (fun k hk => by
        obtain rfl : k = 0 := by omega
        rw [hR, row]; exact hQ x hx) hro₀ (ro x hx) (fun _ _ => hep₀) fun _ _ => hep x hx⟩
  set u₀ := ∑ i, |c₀ i| / w i with hu
  have hu₀ : 0 ≤ u₀ := sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (h.weight i).le
  have hb (i : Fin n) : |c₀ i| ≤ w i * u₀ := by
    rw [mul_comm, ← div_le_iff₀ (h.weight i)]
    exact single_le_sum (f := fun i => |c₀ i| / w i)
      (fun i _ => div_nonneg (abs_nonneg _) (h.weight i).le) (Finset.mem_univ i)
  have hw₀ : ∀ x ∈ 𝕀, ∀ u : Fin n → ℝ, 0 ≤ ∑ j, |u j| * w j := fun _ _ u =>
    sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (h.weight j).le
  have h1 : (1 : ℝ) ∈ 𝕀 := ⟨one_pos, le_rfl⟩
  have m₁ : 0 ≤ M₁ := by
    have := (hw₀ 1 h1 (l 1)).trans (hM₁ 1 h1); rwa [one_rpow, mul_one] at this
  have m₂ : 0 ≤ M₂ := by
    have := (hw₀ 1 h1 _).trans (hM₂ 1 h1); rwa [one_rpow, mul_one] at this
  set B : Index n → ℝ := fun i => ∑ j, coeff L q i j * c₀ j with hB
  obtain ⟨b, hb₀, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hz.and (Ioc_mem_nhdsGT one_pos))
  have hb₀ : 0 < b := hb₀
  have key : ∀ x ∈ Ioc 0 b, |∑ i ∈ (indices n 1 T m).disjSum J, Sum.elim B (fun j => -ζ j) i *
      term (Sum.elim (expo e 0) P i) x| ≤ (M₁ * κ + M₂ * u₀ + C) * x ^ σ := by
    intro x hxb
    have hx : x ∈ 𝕀 := (hbs hxb).2
    rw [sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib]
    have e₁ : Z x i₀ = ∑ j, l x j * (coords e L m p S x *ᵥ Z x) j := by
      have := row_coefficients (h.frame_coords hx) (total 0 1 R x) (Z x)
      rw [← this, one]
      simp [Pi.single_apply]
    have e₂ : ∑ i ∈ indices n 1 T m, B i * term (expo e 0 i) x =
        ∑ j, (total 0 1 (polyRow q T) x ᵥ* flow e L m x) j * c₀ j := by
      simp only [total_terms hx.1, hB, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    have e₃ : ∑ i ∈ indices n 1 T m, B i * term (expo e 0 i) x + -∑ j ∈ J, ζ j * term (P j) x =
        (Z x i₀ - ∑ j ∈ J, ζ j * term (P j) x) -
          ∑ j, l x j * ((coords e L m p S x *ᵥ Z x) j - c₀ j) -
          ∑ j, (l x - total 0 1 (polyRow q T) x ᵥ* flow e L m x) j * c₀ j := by
      rw [e₂, e₁]
      simp only [Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
      ring
    have pow {s : ℝ} (hs : σ ≤ s) : x ^ s ≤ x ^ σ := rpow_le_rpow_of_exponent_ge hx.1 hx.2 hs
    have b₁ : |∑ j, l x j * ((coords e L m p S x *ᵥ Z x) j - c₀ j)| ≤ M₁ * κ * x ^ σ := by
      have hx0 := (rpow_pos_of_pos hx.1 μ).le
      refine (row_le (hc x hx)).trans ((mul_le_mul_of_nonneg_right (hM₁ x hx)
        (by positivity)).trans ?_)
      calc _ = M₁ * κ * (x ^ (-(0 - e₀ + 2 * θ)) * x ^ μ) := by ring
        _ = M₁ * κ * x ^ (μ + e₀ - 2 * θ) := by rw [← rpow_add hx.1]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow h₁) (by positivity)
    have b₂ : |∑ j, (l x - total 0 1 (polyRow q T) x ᵥ* flow e L m x) j * c₀ j| ≤
        M₂ * u₀ * x ^ σ := by
      refine (row_le hb).trans ((mul_le_mul_of_nonneg_right (hM₂ x hx) hu₀).trans ?_)
      calc _ = M₂ * u₀ * x ^ ((g₁ : ℝ) + e₀ - 2 * θ) := by
            rw [show (g₁ : ℝ) - (0 - e₀ + 2 * θ) = g₁ + e₀ - 2 * θ by ring]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow h₂) (by positivity)
    rw [e₃]
    have t₁ := abs_sub (Z x i₀ - ∑ j ∈ J, ζ j * term (P j) x -
      ∑ j, l x j * ((coords e L m p S x *ᵥ Z x) j - c₀ j))
      (∑ j, (l x - total 0 1 (polyRow q T) x ᵥ* flow e L m x) j * c₀ j)
    have t₂ := abs_sub (Z x i₀ - ∑ j ∈ J, ζ j * term (P j) x)
      (∑ j, l x j * ((coords e L m p S x *ᵥ Z x) j - c₀ j))
    linarith [(hbs hxb).1]
  have := leading_zero hb₀ key ha
  have f : ((indices n 1 T m).disjSum J).filter (fun i => Sum.elim (expo e 0) P i = a) =
      ((indices n 1 T m).filter fun i => expo e 0 i = a).disjSum (J.filter fun j => P j = a) := by
    ext i
    rcases i with i | i <;> simp
  rw [f, sum_disjSum] at this
  simp only [Sum.elim_inl, Sum.elim_inr, sum_neg_distrib] at this
  linarith

omit h in
/-- **The coefficient of one equation**, for integral exponents and rational data: the coefficient
of `x ^ a (log x) ^ k` in component `i₀` of the approximate fundamental matrix, for the solution
with number `j`. The rational numbers `q i₀ t i` are the coefficients of `x ^ t` in the matrix `U`,
and `Q k` is the power `L ^ k`. -/
def equation (e : Fin n → ℤ) (Q : ℕ → Fin n → Fin n → ℚ) (T m : ℕ)
    (q : Fin n → ℕ → Fin n → ℚ) (i₀ : Fin n) (a : ℤ × ℕ) (j : Fin n) : ℚ :=
  if a.2 < m then (∑ i, if 0 ≤ a.1 - e i ∧ a.1 - e i < T then
    q i₀ (a.1 - e i).toNat i * Q a.2 i j else 0) / a.2.factorial else 0

omit h in
theorem equation_val {e : Fin n → ℤ} {Q : ℕ → Fin n → Fin n → ℚ}
    (hQ : ∀ k < m, ∀ i j, (Q k i j : ℝ) = (L ^ k) i j) (T : ℕ) (q : Fin n → ℕ → Fin n → ℚ)
    (i₀ : Fin n) (a : ℤ × ℕ) (j : Fin n) :
    (equation e Q T m q i₀ a j : ℝ) = ∑ i ∈ indices n 1 T m with
      expo (fun i => (e i : ℝ)) 0 i = ((a.1 : ℝ), a.2),
        coeff L (fun _ t i => (q i₀ t i : ℝ)) i j := by
  classical
  have cond (t : ℕ) (i : Fin n) (s : ℕ) :
      expo (fun i => (e i : ℝ)) 0 ((0, t), i, s) = ((a.1 : ℝ), a.2) ↔
        (t : ℤ) = a.1 - e i ∧ s = a.2 := by
    simp only [expo, sub_zero, zero_add, Prod.mk.injEq]
    refine and_congr_left fun _ => ?_
    rw [← Int.cast_natCast, ← Int.cast_add, Int.cast_inj]
    omega
  rw [sum_filter, indices, sum_product, sum_product, sum_range_one]
  simp only [sum_product, cond, coeff]
  have inner (t : ℕ) (i : Fin n) : (∑ s ∈ range m, if (t : ℤ) = a.1 - e i ∧ s = a.2 then
      (q i₀ t i : ℝ) * ((L ^ s) i j / s.factorial) else 0) =
      if (t : ℤ) = a.1 - e i then (if a.2 < m then
        (q i₀ t i : ℝ) * ((L ^ a.2) i j / a.2.factorial) else 0) else 0 := by
    by_cases ht : (t : ℤ) = a.1 - e i
    · simp only [ht, true_and, ite_true]
      rw [sum_ite_eq']
      simp only [Finset.mem_range]
    · simp [ht]
  simp only [inner]
  rw [sum_comm, equation]
  by_cases hk : a.2 < m
  swap
  · simp [hk]
  simp only [hk, ite_true]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 0 ≤ a.1 - e i ∧ a.1 - e i < T
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hi.1
    have htT : t < T := by have := hi.2; omega
    rw [ite_eq_left hi, sum_eq_single t (fun b _ hb => ite_eq_right (by omega))
      fun h => absurd (Finset.mem_range.mpr htT) h, ite_eq_left ht.symm, ht, Int.toNat_natCast,
      ← hQ _ hk]
    push_cast
    ring
  · rw [ite_eq_right hi, Rat.cast_zero, zero_div]
    refine (sum_eq_zero fun t ht => ite_eq_right fun h => hi ?_).symm
    have := Finset.mem_range.mp ht
    omega

/-- **The limits by a finite test.** The equations are numbered by `τ`: equation `t` compares the
coefficients of `x ^ a (log x) ^ k`, `(a, k) = ex t`, in the component `row t` of the solution. If
the rational matrix `K` is a left inverse of the matrix of the equations, the coefficients of the
solution tend to `K` times the known coefficients. -/
theorem limits_solve {τ κι : Type*} [Fintype τ] {f : Fin n → ℤ} (hf : e = fun i => (f i : ℝ))
    {Q : ℕ → Fin n → Fin n → ℚ} (hL : ∀ k < m, ∀ i j, (Q k i j : ℝ) = (L ^ k) i j)
    {q : Fin n → ℕ → Fin n → ℚ} {row : τ → Fin n} {ex : τ → ℤ × ℕ} {K : Fin n → τ → ℚ}
    {J : Fin n → Finset κι} {P : Fin n → κι → ℝ × ℕ} {ζ : Fin n → κι → ℝ}
    {E : ℝ → Matrix (Fin n) (Fin n) ℝ} {ep : ℝ} {C σ : Fin n → ℝ}
    (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ)
    (hμ₀ : 0 < μ) (hg : g₁ ≤ g)
    (hQ : ∀ x ∈ 𝕀, ∀ i, U x i = polyRow (fun _ t i' => (q i t i' : ℝ)) T 0 x + x ^ g₁ • E x i)
    (hep₀ : 0 ≤ ep) (hep : ∀ x ∈ 𝕀, ∀ i, RowOp w (E x i) ep)
    (hz : ∀ t, ∀ᶠ x in 𝓝[>] 0, |Z x (row t) -
      ∑ j ∈ J (row t), ζ (row t) j * term (P (row t) j) x| ≤ C (row t) * x ^ σ (row t))
    (h₁ : ∀ t, σ (row t) ≤ μ + e₀ - 2 * θ) (h₂ : ∀ t, σ (row t) ≤ g₁ + e₀ - 2 * θ)
    (ha : ∀ t, ((ex t).1 : ℝ) < σ (row t))
    (test : ∀ i j, ∑ t, K i t * equation f Q T m q (row t) (ex t) j = if i = j then 1 else 0) :
    Tendsto (fun x => coords e L m p S x *ᵥ Z x) (𝓝[>] 0) (𝓝 fun i => ∑ t, (K i t : ℝ) *
      ∑ j ∈ J (row t) with P (row t) j = (((ex t).1 : ℝ), (ex t).2), ζ (row t) j) := by
  classical
  obtain ⟨c₀, κ, hκ, hc⟩ := h.limits hZ he he' hμ hμ₀
  have eqs (t : τ) : ∑ j, (equation f Q T m q (row t) (ex t) j : ℝ) * c₀ j =
      ∑ j ∈ J (row t) with P (row t) j = (((ex t).1 : ℝ), (ex t).2), ζ (row t) j := by
    rw [← h.limits_eq he hκ hc hg (fun x hx => hQ x hx (row t)) hep₀ (fun x hx => hep x hx (row t))
      (hz t) (h₁ t) (h₂ t) (a := (((ex t).1 : ℝ), (ex t).2)) (ha t), sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [equation_val hL, sum_mul, hf]
  have sol : c₀ = fun i => ∑ t, (K i t : ℝ) *
      ∑ j ∈ J (row t) with P (row t) j = (((ex t).1 : ℝ), (ex t).2), ζ (row t) j := by
    funext i
    have test' (j : Fin n) : ∑ t, (K i t : ℝ) * (equation f Q T m q (row t) (ex t) j : ℝ) =
        if i = j then 1 else 0 := by
      have := congrArg (fun x : ℚ => (x : ℝ)) (test i j)
      push_cast at this
      rw [this]
      split_ifs <;> simp
    simp only [← eqs, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, test', ite_mul, one_mul, zero_mul, sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [← sol]
  refine tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (g := fun x : ℝ => w i * (κ * x ^ μ)) (.of_forall fun _ => dist_nonneg) ?_ ?_)
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx using hc x hx i
  · simpa using ((LinearSystem.power_zero hμ₀).const_mul κ).const_mul (w i)

/-- **A leading coefficient from the solution at `x = 1`.** If `S 1 *ᵥ Z 1` is known up to `ε`, the
coefficient of `x ^ a (log x) ^ k` in component `i₀` of the solution is known, with an explicit
error. -/
theorem leading_value {κι : Type*} {J : Finset κι} {P : κι → ℝ × ℕ} {ζ : κι → ℝ} {f : Fin n → ℤ}
    (hf : e = fun i => (f i : ℝ)) {Q : ℕ → Fin n → Fin n → ℚ}
    (hL : ∀ k < m, ∀ i j, (Q k i j : ℝ) = (L ^ k) i j) {q : Fin n → ℕ → Fin n → ℚ}
    {E : ℝ → Fin n → ℝ} {i₀ : Fin n} {γ : Fin n → ℝ} {b ε κ ep C σ : ℝ}
    (hZ : ∀ x ∈ 𝕀, HasDerivWithinAt Z (x⁻¹ • (A x *ᵥ Z x)) 𝕀 x)
    (he : ∀ i, e₀ ≤ e i) (he' : ∀ i, e i ≤ e₁) (hμ : μ = k - r - p - (e₁ - e₀) - 2 * θ)
    (hμ₀ : 0 < μ) (hg : g₁ ≤ g)
    (hQ : ∀ x ∈ 𝕀, U x i₀ = polyRow (fun _ t i => (q i₀ t i : ℝ)) T 0 x + x ^ g₁ • E x)
    (hep₀ : 0 ≤ ep) (hep : ∀ x ∈ 𝕀, RowOp w (E x) ep)
    (hz : ∀ᶠ x in 𝓝[>] 0, |Z x i₀ - ∑ j ∈ J, ζ j * term (P j) x| ≤ C * x ^ σ)
    (h₁ : σ ≤ μ + e₀ - 2 * θ) (h₂ : σ ≤ g₁ + e₀ - 2 * θ) {a : ℤ × ℕ} (ha : (a.1 : ℝ) < σ)
    (hγ : ∀ i, |(S 1 *ᵥ Z 1) i - γ i| ≤ w i * ε) (hb : ∀ i, |γ i| ≤ w i * b) (hκ₀ : 0 ≤ κ)
    (hκ : Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de *
      ((b + ε) * exp (Γ ^ 2 * (om * up * (1 - ka)⁻¹) / de / μ)) / μ ≤ κ) :
    |∑ j ∈ J with P j = ((a.1 : ℝ), a.2), ζ j - ∑ j, (equation f Q T m q i₀ a j : ℝ) * γ j| ≤
      (∑ j, |(equation f Q T m q i₀ a j : ℝ)| * w j) * (ε + κ) := by
  classical
  obtain ⟨H, hc, hH⟩ := h.coefficients hZ he he'
  have one : coords e L m p S 1 = S 1 := by
    rw [coords, back_one h.order, Matrix.one_mul, one_pow, inv_one, one_smul]
  have hb' (i : Fin n) : |(coords e L m p S 1 *ᵥ Z 1) i| ≤ w i * (b + ε) := by
    rw [one]
    have := abs_add_le ((S 1 *ᵥ Z 1) i - γ i) (γ i)
    rw [sub_add_cancel] at this
    linarith [hγ i, hb i]
  obtain ⟨c₀, h₀⟩ := coefficient_limit (μ := μ) (κ := κ) h.weight one_pos hμ₀ hc
    (fun x hx i => by rw [hμ]; exact hH x hx i) hb' (by simpa using hκ)
  have near (i : Fin n) : |c₀ i - γ i| ≤ w i * (ε + κ) := by
    have h₂ := h₀ 1 ⟨one_pos, le_rfl⟩ i
    have h₃ := abs_sub_le (c₀ i) ((S 1 *ᵥ Z 1) i) (γ i)
    rw [one_rpow, mul_one, one, abs_sub_comm] at h₂
    linarith [hγ i]
  rw [← h.limits_eq he hκ₀ h₀ hg hQ hep₀ hep hz h₁ h₂ (a := ((a.1 : ℝ), a.2)) ha, sum_comm]
  have e₁ : ∑ j, ∑ i ∈ indices n 1 T m with expo e 0 i = ((a.1 : ℝ), a.2),
      coeff L (fun _ t i => (q i₀ t i : ℝ)) i j * c₀ j =
        ∑ j, (equation f Q T m q i₀ a j : ℝ) * c₀ j :=
    sum_congr rfl fun j _ => by rw [equation_val hL, sum_mul, hf]
  rw [e₁, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact row_le near

end Normal

end
end QED.Quadrature.RegularEnd
end
