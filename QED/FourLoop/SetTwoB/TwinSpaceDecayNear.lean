/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceDecayData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two large momenta of comparable size

In the letters adapted to nearly opposite momenta every monomial of a numerator is small enough
near `k + l = 0`. The even part of the integrand in the electron mass differs from the massless
part by at most a constant times `1 / (s |C|²)`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Decay
noncomputable section

variable {s t : ℝ}

/-- Finite sums of bounded terms are bounded. -/
theorem list_bound {ι α : Type*} (M : List ι) (f : ι → α → ℂ) (g : α → ℝ) (S : α → Prop)
    (h : ∀ i ∈ M, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, S a → ‖f i a‖ ≤ K * g a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, S a → ‖(M.map fun i => f i a).sum‖ ≤ K * g a := by
  induction M with
  | nil => exact ⟨0, le_rfl, fun a _ => by simp⟩
  | cons i M hM =>
    obtain ⟨K₁, h₁, b₁⟩ := h i List.mem_cons_self
    obtain ⟨K₂, h₂, b₂⟩ := hM fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨K₁ + K₂, add_nonneg h₁ h₂, fun a ha => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (b₁ a ha) (b₂ a ha))

/-- The letters adapted to nearly opposite momenta. -/
def turned (x : Letters) : Letters := ![x 0, whole x, 2 * x 0 + x 2, x 3, x 3 + x 4]

/-- `M` is the numerator of `T` in the adapted letters. -/
structure Matches (T M : Term) : Prop where
  i : M.i = T.i
  j : M.j = T.j
  k : M.k = T.k
  rows : ∀ μ x, top 0 T μ 1 x = top 0 M μ 1 (turned x)

/-- Every monomial has enough powers of `k + l` and of the electron mass. -/
def Close (M : Term) : Prop := (M.k = 1 ∨ M.k = 2) ∧ 1 ≤ M.i + M.j ∧ ∀ r ∈ M.rows,
  weight r.2 + 4 ≤ 2 * (M.i + M.j + M.k) ∧ 2 * M.k ≤ massPow 0 M r.2 + large r.2 + 2

instance (M : Term) : Decidable (Close M) := by unfold Close; infer_instance

/-- The size of the numerators. -/
theorem near_top {M : Term} (h : Close M) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ a : (ℝ × ℝ × ℝ) × ℂ × Letters, (0 < a.1.1 ∧ 0 ≤ a.1.2.1 ∧ a.1.2.1 ≤ a.1.2.2 ∧
      a.1.2.2 ≤ 3 * a.1.1 ∧ ‖a.2.1‖ ≤ a.1.2.2 ∧ Sized a.1.1 a.1.2.1 a.2.2) →
    ‖top 0 M a.2.1 1 a.2.2‖ ≤
      K * ((a.1.1 ^ 2) ^ (M.i + M.j - 1) * (a.1.2.2 ^ 2) ^ (M.k - 1)) := by
  refine list_bound M.rows (fun r (a : (ℝ × ℝ × ℝ) × ℂ × Letters) =>
    (r.1 : ℂ) * (a.2.1 ^ massPow 0 M r.2 * 1 ^ scalePow 0 M r.2 * mono r.2 a.2.2)) _ _ fun r hr
      => ?_
  obtain ⟨hk, hij, hall⟩ := h
  obtain ⟨h₁, h₂⟩ := hall r hr
  have h₃ := weight_split r.2
  set e := massPow 0 M r.2 with he
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₂
  have e₁ : small r.2 + d = 2 * (M.i + M.j - 1) := by
    simp only [massPow] at he; omega
  have e₂ : e + large r.2 = 2 * (M.k - 1) + d := by omega
  refine ⟨|(r.1 : ℝ)| * (2 ^ twos r.2 * 3 ^ d), by positivity, ?_⟩
  rintro ⟨⟨σ, ρ, θ⟩, μ, x⟩ ⟨hσ, hρ, hρθ, hθ, hμ, hx⟩
  have hθ0 : 0 ≤ θ := hρ.trans hρθ
  have k₃ := mono_size hσ.le hρ hx r.2
  have k₄ : 0 ≤ σ ^ small r.2 := by positivity
  simp only
  rw [norm_mul, norm_rat, mul_assoc |(r.1 : ℝ)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [one_pow, mul_one, norm_mul, norm_pow]
  calc ‖μ‖ ^ e * ‖mono r.2 x‖ ≤ θ ^ e * (2 ^ twos r.2 * (σ ^ small r.2 * θ ^ large r.2)) := by
        gcongr
        refine k₃.trans ?_
        gcongr
    _ = 2 ^ twos r.2 * σ ^ small r.2 * θ ^ (e + large r.2) := by ring
    _ = 2 ^ twos r.2 * σ ^ small r.2 * (θ ^ 2) ^ (M.k - 1) * θ ^ d := by
        rw [e₂]; ring
    _ ≤ 2 ^ twos r.2 * σ ^ small r.2 * (θ ^ 2) ^ (M.k - 1) * (3 * σ) ^ d := by gcongr
    _ = 2 ^ twos r.2 * 3 ^ d * (σ ^ (small r.2 + d) * (θ ^ 2) ^ (M.k - 1)) := by ring
    _ = _ := by rw [e₁, pow_mul]

theorem turned_sized (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    Sized √s √(re₂ s t w) (turned (point s t w)) := by
  have hx := point_sized hs ht w
  have hr := re_pos hs ht h w
  have hrr := sq_sqrt hr.le
  refine ⟨hx.zero, ?_, ?_, hx.three, ?_⟩
  · change ‖whole (point s t w)‖ ≤ _
    rw [whole_eq, Complex.norm_real, Real.norm_of_nonneg hr.le, hrr]
  · change ‖2 * point s t w 0 + point s t w 2‖ ≤ _
    set D := 2 * (√s * √t) * (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2) with hD
    have e : 2 * point s t w 0 + point s t w 2 = ((2 * s + D : ℝ) : ℂ) := by
      simp only [point, Fin.isValue, Matrix.cons_val, hD]
      push_cast
      ring
    have hr' : re₂ s t w = s + t + D := lineC_re s t w
    have hd := abs_le.1 (abs_direction w)
    have h₁ := sq_sqrt hs.le
    have h₂ := sq_sqrt ht.le
    have hDD : D ^ 2 ≤ 4 * s * t := by
      have h1 : (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]; exact abs_direction w
      calc D ^ 2 = 4 * (√s ^ 2 * √t ^ 2) *
            (cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2) ^ 2 := by rw [hD]; ring
        _ ≤ 4 * (√s ^ 2 * √t ^ 2) * 1 := by gcongr
        _ = 4 * s * t := by rw [h₁, h₂]; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, h₁, hrr, hr']
    nlinarith
  · change ‖point s t w 3 + point s t w 4‖ ≤ _
    rw [sides_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by nlinarith [im_sq_le hs ht w]) (by positivity)

/-- Two large squares of comparable size. -/
structure Pair (s t : ℝ) : Prop where
  first : 16 < s
  second : 16 < t
  le : s ≤ 4 * t
  ge : t ≤ 4 * s
  ne : s ≠ t

/-- One term, for masses up to `θ`. -/
theorem near_fam {T M : Term} (hm : Matches T M) (hc : Close M) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s t θ : ℝ) (μ : ℂ) (w : ℝ × ℝ × ℝ), Pair s t → θ ≤ 3 * √s → √(re₂ s t w) ≤ θ → ‖μ‖ ≤ θ →
      s ≤ 8 * ‖lineA' μ (point s t w)‖ → s ≤ 8 * ‖lineB' μ 1 (point s t w)‖ →
      0 < ‖lineC' μ 1 (point s t w)‖ →
      ‖fam 0 T μ 1 (point s t w)‖ ≤
        K * (θ ^ 2) ^ (T.k - 1) / (s * ‖lineC' μ 1 (point s t w)‖ ^ T.k) := by
  obtain ⟨K, hK, hb⟩ := near_top hc
  refine ⟨K * 8 ^ (T.i + T.j), by positivity, fun s t θ μ w hp hθ hr hμ hA hB hC => ?_⟩
  have hs : 0 < s := by linarith [hp.first]
  have ht : 0 < t := by linarith [hp.second]
  have h := hb ((√s, √(re₂ s t w), θ), μ, turned (point s t w))
    ⟨sqrt_pos.2 hs, sqrt_nonneg _, hr, hθ, hμ, turned_sized hs ht hp.ne w⟩
  simp only at h
  rw [← hm.rows, hm.i, hm.j, hm.k, sq_sqrt hs.le] at h
  have hij : 1 ≤ T.i + T.j := by rw [← hm.i, ← hm.j]; exact hc.2.1
  have hA0 : 0 < ‖lineA' μ (point s t w)‖ := by linarith
  have hB0 : 0 < ‖lineB' μ 1 (point s t w)‖ := by linarith
  have hθ0 : 0 ≤ θ := (sqrt_nonneg _).trans hr
  rw [fam, bottom, pow_zero, mul_one, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  set A := ‖lineA' μ (point s t w)‖
  set B := ‖lineB' μ 1 (point s t w)‖
  set C := ‖lineC' μ 1 (point s t w)‖
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hAB : s ^ (T.i + T.j) ≤ 8 ^ (T.i + T.j) * (A ^ T.i * B ^ T.j) := by
    calc s ^ (T.i + T.j) = s ^ T.i * s ^ T.j := pow_add _ _ _
      _ ≤ (8 * A) ^ T.i * (8 * B) ^ T.j := by gcongr
      _ = _ := by ring
  have hss : s ^ (T.i + T.j - 1) * s = s ^ (T.i + T.j) := by
    rw [← pow_succ, Nat.sub_add_cancel hij]
  calc ‖top 0 T μ 1 (point s t w)‖ * (s * C ^ T.k)
      ≤ K * (s ^ (T.i + T.j - 1) * (θ ^ 2) ^ (T.k - 1)) * (s * C ^ T.k) := by gcongr
    _ = K * (θ ^ 2) ^ (T.k - 1) * C ^ T.k * (s ^ (T.i + T.j - 1) * s) := by ring
    _ ≤ K * (θ ^ 2) ^ (T.k - 1) * C ^ T.k * (8 ^ (T.i + T.j) * (A ^ T.i * B ^ T.j)) := by
        rw [hss]; gcongr
    _ = _ := by ring

theorem lineC'_split (μ : ℂ) (s t : ℝ) (w : ℝ × ℝ × ℝ) : lineC' μ 1 (point s t w) =
    (re₂ s t w : ℂ) + μ * ((im₂ s t w : ℂ) * Complex.I) := by
  rw [← whole_eq, ← sides_eq, lineC', whole]
  ring

theorem norm_im_le (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    |im₂ s t w| ≤ 2 * √(re₂ s t w) :=
  abs_le_of_sq_le_sq (by nlinarith [im_sq_le hs ht w, sq_sqrt (re_pos hs ht h w).le])
    (by positivity)

theorem norm_pm {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    ‖lineC' ε 1 (point s t w)‖ = ‖lineC (point s t w)‖ := by
  rw [lineC'_split, lineC_split]
  rcases hε with rfl | rfl
  · rw [one_mul]
  · have : (re₂ s t w : ℂ) + -1 * ((im₂ s t w : ℂ) * Complex.I) =
        (starRingEnd ℂ) ((re₂ s t w : ℂ) + (im₂ s t w : ℂ) * Complex.I) := by
      simp
    rw [this, RCLike.norm_conj]

/-- The bound of `near_fam` with a fixed constant. -/
def Bounded (T : Term) (K : ℝ) : Prop :=
  ∀ (s t θ : ℝ) (μ : ℂ) (w : ℝ × ℝ × ℝ), Pair s t → θ ≤ 3 * √s → √(re₂ s t w) ≤ θ → ‖μ‖ ≤ θ →
    s ≤ 8 * ‖lineA' μ (point s t w)‖ → s ≤ 8 * ‖lineB' μ 1 (point s t w)‖ →
    0 < ‖lineC' μ 1 (point s t w)‖ →
    ‖fam 0 T μ 1 (point s t w)‖ ≤
      K * (θ ^ 2) ^ (T.k - 1) / (s * ‖lineC' μ 1 (point s t w)‖ ^ T.k)

variable {T : Term} {K : ℝ} {w : ℝ × ℝ × ℝ}

theorem near_big (hK : 0 ≤ K) (hk : T.k = 1 ∨ T.k = 2) (hb : Bounded T K) (hp : Pair s t)
    (hbig : 144 < re₂ s t w) :
    ‖2⁻¹ * (fam 0 T 1 1 (point s t w) + fam 0 T (-1) 1 (point s t w)) -
      fam 0 T 0 1 (point s t w)‖ ≤ K * 2304 * (s⁻¹ * (‖lineC (point s t w)‖ ^ 2)⁻¹) := by
  have hs : 0 < s := by linarith [hp.first]
  have ht : 0 < t := by linarith [hp.second]
  have hr := re_pos hs ht hp.ne w
  have hq := im_sq_le hs ht w
  have hqa := norm_im_le hs ht hp.ne w
  have hN := norm_lineC_sq s t w
  have hx := point_sized hs ht w
  set r := re₂ s t w with hrd
  set q := im₂ s t w with hqd
  have hrr := sq_sqrt hr.le
  have hss := sq_sqrt hs.le
  have htt := sq_sqrt ht.le
  have ps := sqrt_pos.2 hs
  have pt := sqrt_pos.2 ht
  have pr := sqrt_pos.2 hr
  have hC0 : 0 < ‖lineC (point s t w)‖ := norm_pos_iff.2 (lineC_ne hs ht hp.ne w)
  have h4 : (4 : ℝ) ≤ √s := Real.le_sqrt_of_sq_le (by linarith [hp.first])
  have hst : √s ≤ 2 * √t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, htt]; linarith [hp.le]
  have hts : √t ≤ 2 * √s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hss]; linarith [hp.ge]
  have hrle : √r ≤ √s + √t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hd := (abs_le.1 (abs_direction w)).2
    rw [hrd, re₂, lineC_re, add_sq, hss, htt]
    nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (√s * √t))]
  have a₀ : ‖point s t w 0‖ = s := by
    rw [point_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have a₁ : ‖point s t w 1‖ = t := by
    rw [point_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hC2 : ‖lineC (point s t w)‖ ^ 2 ≤ r ^ 2 + 4 * r := by rw [hN]; linarith
  have h12 : 12 < √r := Real.lt_sqrt_of_sq_lt (by linarith)
  have hR : 1 < √r / 12 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  have wide (μ : ℂ) (hμ : ‖μ‖ ≤ √r / 12) : s ≤ 8 * ‖lineA' μ (point s t w)‖ ∧
      s ≤ 8 * ‖lineB' μ 1 (point s t w)‖ ∧ r / 2 ≤ ‖lineC' μ 1 (point s t w)‖ := by
    refine ⟨?_, ?_, ?_⟩
    · have k : ‖μ * point s t w 3‖ ≤ s / 2 := by
        rw [norm_mul]
        calc ‖μ‖ * ‖point s t w 3‖ ≤ (√r / 12) * (2 * √s) := by gcongr; exact hx.three
          _ ≤ (3 * √s / 12) * (2 * √s) := by gcongr; linarith
          _ = s / 2 := by nlinarith
      have := norm_add_ge _ _ a₀.ge k
      rw [lineA']
      linarith
    · have k : ‖1 * μ * point s t w 4‖ ≤ t / 2 := by
        rw [one_mul, norm_mul]
        calc ‖μ‖ * ‖point s t w 4‖ ≤ (√r / 12) * (2 * √t) := by gcongr; exact hx.four
          _ ≤ (3 * √t / 12) * (2 * √t) := by gcongr; linarith
          _ = t / 2 := by nlinarith
      have := norm_add_ge _ _ a₁.ge k
      rw [lineB']
      linarith [hp.le]
    · have k : ‖μ * ((q : ℂ) * Complex.I)‖ ≤ r / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc ‖μ‖ * |q| ≤ (√r / 12) * (2 * √r) := by gcongr
          _ ≤ r / 2 := by nlinarith
      have := norm_add_ge (r : ℂ) _ (A := r)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]) k
      rw [lineC'_split]
      linarith
  have hS : ∀ μ ∈ Metric.ball (0 : ℂ) (√r / 12), Sound μ 1 (point s t w) := fun μ hμ => by
    obtain ⟨b₁, b₂, b₃⟩ := wide μ (ball_le hμ)
    refine ⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith),
      norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith)⟩
  have hd : DifferentiableOn ℂ (fun μ => fam 0 T μ 1 (point s t w))
      (Metric.ball 0 (√r / 12)) := by
    have := Fam_mass [(0, T)] _ hS
    simpa [Fam] using this
  have h := even_schwarz hR hd (M := K * 4 / (s * r)) fun μ hμ => by
    obtain ⟨b₁, b₂, b₃⟩ := wide μ (ball_le hμ)
    have hμ' := ball_le hμ
    refine (hb s t √r μ w hp (by linarith) le_rfl (by linarith) b₁ b₂ (by linarith)).trans ?_
    rw [hrr]
    calc K * r ^ (T.k - 1) / (s * ‖lineC' μ 1 (point s t w)‖ ^ T.k)
        ≤ K * r ^ (T.k - 1) / (s * (r / 2) ^ T.k) := by gcongr
      _ ≤ K * 4 / (s * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hz : 0 ≤ K * s * r * r := by positivity
        rcases hk with hk | hk <;> rw [hk] <;> norm_num <;> nlinarith
  rw [div_eq_inv_mul (fam 0 T 1 1 _ + fam 0 T (-1) 1 _)] at h
  refine h.trans ?_
  have e : 2 * (K * 4 / (s * r)) / (√r / 12) ^ 2 = K * 1152 * (s⁻¹ * (r ^ 2)⁻¹) := by
    rw [div_pow, hrr]; field_simp; ring
  rw [e]
  have e' : (r ^ 2)⁻¹ ≤ 2 * (‖lineC (point s t w)‖ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc K * 1152 * (s⁻¹ * (r ^ 2)⁻¹)
      ≤ K * 1152 * (s⁻¹ * (2 * (‖lineC (point s t w)‖ ^ 2)⁻¹)) := by gcongr
    _ = K * 2304 * (s⁻¹ * (‖lineC (point s t w)‖ ^ 2)⁻¹) := by ring

theorem near_small (hK : 0 ≤ K) (hk : T.k = 1 ∨ T.k = 2) (hb : Bounded T K) (hp : Pair s t)
    (hsmall : re₂ s t w ≤ 144) :
    ‖2⁻¹ * (fam 0 T 1 1 (point s t w) + fam 0 T (-1) 1 (point s t w)) -
      fam 0 T 0 1 (point s t w)‖ ≤ K * 23184 * (s⁻¹ * (‖lineC (point s t w)‖ ^ 2)⁻¹) := by
  have hs : 0 < s := by linarith [hp.first]
  have ht : 0 < t := by linarith [hp.second]
  have hr := re_pos hs ht hp.ne w
  have hq := im_sq_le hs ht w
  have hqa := norm_im_le hs ht hp.ne w
  have hN := norm_lineC_sq s t w
  have hx := point_sized hs ht w
  set r := re₂ s t w with hrd
  set q := im₂ s t w with hqd
  have hrr := sq_sqrt hr.le
  have hss := sq_sqrt hs.le
  have htt := sq_sqrt ht.le
  have ps := sqrt_pos.2 hs
  have pt := sqrt_pos.2 ht
  have pr := sqrt_pos.2 hr
  have hC0 : 0 < ‖lineC (point s t w)‖ := norm_pos_iff.2 (lineC_ne hs ht hp.ne w)
  have h4 : (4 : ℝ) ≤ √s := Real.le_sqrt_of_sq_le (by linarith [hp.first])
  have hst : √s ≤ 2 * √t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, htt]; linarith [hp.le]
  have hts : √t ≤ 2 * √s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hss]; linarith [hp.ge]
  have hrle : √r ≤ √s + √t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hd := (abs_le.1 (abs_direction w)).2
    rw [hrd, re₂, lineC_re, add_sq, hss, htt]
    nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (√s * √t))]
  have a₀ : ‖point s t w 0‖ = s := by
    rw [point_zero, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have a₁ : ‖point s t w 1‖ = t := by
    rw [point_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hC2 : ‖lineC (point s t w)‖ ^ 2 ≤ r ^ 2 + 4 * r := by rw [hN]; linarith
  have h12 : √r ≤ 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  set C := ‖lineC (point s t w)‖ with hCd
  have hC161 : C ≤ 161 := by nlinarith
  have reA (ε : ℂ) (hε : ε = 1 ∨ ε = -1 ∨ ε = 0) : s ≤ 8 * ‖lineA' ε (point s t w)‖ := by
    have h3 : (point s t w 3).re = 0 := by simp [point]
    have : (lineA' ε (point s t w)).re = s := by
      rcases hε with rfl | rfl | rfl <;> simp [lineA', point_zero, h3]
    have := (this ▸ Complex.re_le_norm (lineA' ε (point s t w)))
    linarith
  have reB (ε : ℂ) (hε : ε = 1 ∨ ε = -1 ∨ ε = 0) : s ≤ 8 * ‖lineB' ε 1 (point s t w)‖ := by
    have h3 : (point s t w 4).re = 0 := by simp [point]
    have : (lineB' ε 1 (point s t w)).re = t := by
      rcases hε with rfl | rfl | rfl <;> simp [lineB', point_one, h3]
    have := (this ▸ Complex.re_le_norm (lineB' ε 1 (point s t w)))
    linarith [hp.le]
  have pm (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
      ‖fam 0 T ε 1 (point s t w)‖ ≤ K * 23184 / 2 * (s⁻¹ * (C ^ 2)⁻¹) - K * 148 *
        (s⁻¹ * (C ^ 2)⁻¹) := by
    have hn := norm_pm hε s t w
    have h1 : ‖ε‖ ≤ 12 := by rcases hε with rfl | rfl <;> norm_num
    have hε' : ε = 1 ∨ ε = -1 ∨ ε = 0 := by tauto
    have h := hb s t 12 ε w hp (by linarith) h12 h1 (reA ε hε') (reB ε hε') (by rw [hn]; exact hC0)
    rw [hn, ← hCd] at h
    refine h.trans ?_
    have hz : 0 ≤ K * (s⁻¹ * (C ^ 2)⁻¹) := by positivity
    rcases hk with hk | hk <;> rw [hk]
    · calc K * ((12 : ℝ) ^ 2) ^ (1 - 1) / (s * C ^ 1) = K * (s⁻¹ * (C ^ 2)⁻¹) * C := by
            simp only [Nat.sub_self, pow_zero, pow_one]; field_simp
        _ ≤ K * (s⁻¹ * (C ^ 2)⁻¹) * 161 := by gcongr
        _ ≤ _ := by nlinarith
    · calc K * ((12 : ℝ) ^ 2) ^ (2 - 1) / (s * C ^ 2) = K * (s⁻¹ * (C ^ 2)⁻¹) * 144 := by
            norm_num; field_simp
        _ ≤ _ := by nlinarith
  have zero : ‖fam 0 T 0 1 (point s t w)‖ ≤ K * 148 * (s⁻¹ * (C ^ 2)⁻¹) := by
    have hn : ‖lineC' 0 1 (point s t w)‖ = r := by
      rw [lineC'_split, zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h := hb s t √r 0 w hp (by linarith) le_rfl (by simp) (reA 0 (by simp))
      (reB 0 (by simp)) (by rw [hn]; exact hr)
    rw [hn, hrr] at h
    have e : K * r ^ (T.k - 1) / (s * r ^ T.k) = K * (s⁻¹ * r⁻¹) := by
      rcases hk with hk | hk <;> rw [hk] <;> norm_num <;> field_simp
    rw [e] at h
    refine h.trans ?_
    have e' : r⁻¹ ≤ 148 * (C ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hr (by positivity)]
      nlinarith
    calc K * (s⁻¹ * r⁻¹) ≤ K * (s⁻¹ * (148 * (C ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  have p₁ := pm 1 (.inl rfl)
  have p₂ := pm (-1) (.inr rfl)
  calc _ ≤ ‖(2 : ℂ)⁻¹ * (fam 0 T 1 1 (point s t w) + fam 0 T (-1) 1 (point s t w))‖ +
        ‖fam 0 T 0 1 (point s t w)‖ := norm_sub_le _ _
    _ ≤ 2⁻¹ * (‖fam 0 T 1 1 (point s t w)‖ + ‖fam 0 T (-1) 1 (point s t w)‖) +
        ‖fam 0 T 0 1 (point s t w)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by
        have hz : 0 ≤ K * (s⁻¹ * (C ^ 2)⁻¹) := by positivity
        nlinarith

/-- **Even part minus massless part** of one term. -/
theorem near_point {T M : Term} (hm : Matches T M) (hc : Close M) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a : (ℝ × ℝ) × ℝ × ℝ × ℝ), Pair a.1.1 a.1.2 →
      ‖2⁻¹ * (fam 0 T 1 1 (point a.1.1 a.1.2 a.2) + fam 0 T (-1) 1 (point a.1.1 a.1.2 a.2)) -
        fam 0 T 0 1 (point a.1.1 a.1.2 a.2)‖ ≤
      K * (a.1.1⁻¹ * (‖lineC (point a.1.1 a.1.2 a.2)‖ ^ 2)⁻¹) := by
  obtain ⟨K, hK, hb⟩ := near_fam hm hc
  have hk : T.k = 1 ∨ T.k = 2 := by rw [← hm.k]; exact hc.1
  refine ⟨K * 23184, by positivity, fun a hp => ?_⟩
  have hs : 0 < a.1.1 := by linarith [hp.first]
  rcases lt_or_ge 144 (re₂ a.1.1 a.1.2 a.2) with h | h
  · refine (near_big hK hk hb hp h).trans ?_
    gcongr
    norm_num
  · exact near_small hK hk hb hp h

/-- Linearity of the even part minus the massless part. -/
theorem sum_even {ι : Type*} (M : List ι) (f g h : ι → ℂ) :
    2⁻¹ * ((M.map f).sum + (M.map g).sum) - (M.map h).sum =
      (M.map fun i => 2⁻¹ * (f i + g i) - h i).sum := by
  induction M with
  | nil => simp
  | cons i M ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-- The terms of a graph with natural exponents. -/
def plain (G : List Term) : List (ℕ × Term) := G.map fun T => (0, T)

/-- **Comparable momenta**: the average of the integrand of a graph is bounded by the average of
the inverse square of the common line. -/
theorem near_avg {G : List Term} (hG : ∀ T ∈ G, ∃ M, Matches T M ∧ Close M)
    (hF : MassFits (plain G)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, Pair s t →
      ‖Avg (plain G) 1 1 s t - Avg (plain G) 0 1 s t‖ ≤ K * (s⁻¹ * peak s t) := by
  obtain ⟨K, hK, hb⟩ := list_bound G
    (fun T (a : (ℝ × ℝ) × ℝ × ℝ × ℝ) => 2⁻¹ * (fam 0 T 1 1 (point a.1.1 a.1.2 a.2) +
      fam 0 T (-1) 1 (point a.1.1 a.1.2 a.2)) - fam 0 T 0 1 (point a.1.1 a.1.2 a.2))
    (fun a => a.1.1⁻¹ * (‖lineC (point a.1.1 a.1.2 a.2)‖ ^ 2)⁻¹) (fun a => Pair a.1.1 a.1.2)
    fun T hT => by
      obtain ⟨M, hm, hc⟩ := hG T hT
      exact near_point hm hc
  refine ⟨K, hK, fun s t hp => ?_⟩
  have hs : 0 < s := by linarith [hp.first]
  have ht : 0 < t := by linarith [hp.second]
  have sd (ε : ℂ) (hε : ε = 1 ∨ ε = -1 ∨ ε = 0) (w : ℝ × ℝ × ℝ) : Sound ε 1 (point s t w) := by
    have h3 : (point s t w 3).re = 0 := by simp [point]
    have h4 : (point s t w 4).re = 0 := by simp [point]
    have hr := re_pos hs ht hp.ne w
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
    · have := congrArg Complex.re e
      rcases hε with rfl | rfl | rfl <;> simp [lineA', point_zero, h3] at this <;> linarith
    · have := congrArg Complex.re e
      rcases hε with rfl | rfl | rfl <;> simp [lineB', point_one, h4] at this <;> linarith
    · rw [lineC'_split] at e
      have := congrArg Complex.re e
      rcases hε with rfl | rfl | rfl <;> simp at this <;> linarith
    · rw [point_one]; exact Complex.ofReal_ne_zero.2 ht.ne'
  have c (ε : ℂ) (hε : ε = 1 ∨ ε = -1 ∨ ε = 0) :=
    Fam_cont (plain G) (sd ε hε)
  have c₁ := c 1 (by simp)
  have c₂ := c (-1) (by simp)
  have c₀ := c 0 (by simp)
  have e : mean (fun x => 2⁻¹ * (Fam (plain G) 1 1 x + Fam (plain G) (-1) 1 x) -
      Fam (plain G) 0 1 x) s t = Avg (plain G) 1 1 s t - Avg (plain G) 0 1 s t := by
    rw [mean_sub (F := fun x => 2⁻¹ * (Fam (plain G) 1 1 x + Fam (plain G) (-1) 1 x))
      (continuous_const.mul (c₁.add c₂)) c₀, mean_mul, mean_add c₁ c₂]
    change 2⁻¹ * (Avg (plain G) 1 1 s t + Avg (plain G) (-1) 1 s t) - Avg (plain G) 0 1 s t = _
    rw [Avg_negN hF]
    ring
  have cp := peak_cont hs ht hp.ne
  have hb' := norm_mean_le (s := s) (t := t)
    (F := fun x => 2⁻¹ * (Fam (plain G) 1 1 x + Fam (plain G) (-1) 1 x) - Fam (plain G) 0 1 x)
    (G := fun x => ((K * s⁻¹ : ℝ) : ℂ) * (((‖lineC x‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (continuous_const.mul cp) fun w => by
      have h := hb ((s, t), w) hp
      simp only at h
      rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
      refine le_trans (le_of_eq ?_) h
      congr 1
      simp only [Fam, plain, List.map_map, Function.comp_def]
      exact sum_even G _ _ _
  rw [e, mean_mul, Complex.re_ofReal_mul, mul_assoc] at hb'
  exact hb'

end
end QED.ChainPilot.Twin.Space.Decay
end
