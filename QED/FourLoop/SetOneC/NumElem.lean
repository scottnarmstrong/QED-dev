module

public import QED.FourLoop.SetOneC.NumDefs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the elementary integrals over `s`

With `B = √(1 - 4 / s)` one has `w = s B`, and the integrals over `s > 4` of `s / (w q)` and
`1 / (w q)` have elementary primitives in `B`. The derivative of the logarithm `l` gives a linear
relation between the integrals `N`, `E`, `Q` and `∫ 1 / (r w q)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num
namespace Elem
variable {K L s : ℝ}

/-- The velocity `√(1 - 4 / s)`. -/
noncomputable def speed (s : ℝ) : ℝ := √(1 - 4 / s)

theorem speed_sq (hs : 4 ≤ s) : speed s ^ 2 = 1 - 4 / s :=
  sq_sqrt (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hs))

theorem speed_pos (hs : 4 < s) : 0 < speed s :=
  sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr hs))

theorem speed_nonneg (s : ℝ) : 0 ≤ speed s := sqrt_nonneg _

theorem speed_lt (hs : 0 < s) : speed s < 1 := by
  rw [speed, sqrt_lt' one_pos]
  have : 0 < 4 / s := by positivity
  linarith

theorem speed_four : speed 4 = 0 := by simp [speed]

theorem rootW_eq (hs : 0 < s) : rootW s = s * speed s := by
  rw [rootW, speed, show s * (s - 4) = s ^ 2 * (1 - 4 / s) by field_simp,
    sqrt_mul (sq_nonneg s), sqrt_sq hs.le]

theorem rootW_pos (hs : 4 < s) : 0 < rootW s := sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

theorem speed_cont (hs : s ≠ 0) : ContinuousAt speed s :=
  ((continuousAt_const.sub (continuousAt_const.div continuousAt_id hs))).sqrt

theorem speed_deriv (hs : 4 < s) : HasDerivAt speed (2 / (s * rootW s)) s := by
  have h₀ : s ≠ 0 := by linarith
  have hb := speed_pos hs
  have hp : 1 - 4 / s ≠ 0 := (sqrt_pos.mp hb).ne'
  have h := (((hasDerivAt_id' s).fun_inv h₀).const_mul 4).const_sub 1
  have h₂ : HasDerivAt (fun s => 1 - 4 / s) (-(4 * (-1 / s ^ 2))) s :=
    h.congr_of_eventuallyEq (.of_forall fun x => by simp only [div_eq_mul_inv])
  have h₁ := h₂.sqrt hp
  refine h₁.congr_deriv ?_
  rw [rootW_eq (by linarith)]
  change _ / (2 * speed s) = _
  field_simp
  ring

theorem speed_limit : Tendsto speed atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 1 - 4 / s) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have h₁ := h.sqrt
  rw [sub_zero, sqrt_one] at h₁
  exact h₁

/-- The integral of a nonnegative function with a primitive that is continuous at `4`. -/
theorem primitive {g g' : ℝ → ℝ} {l : ℝ} (h₀ : ContinuousAt g 4)
    (hd : ∀ s ∈ Ioi (4 : ℝ), HasDerivAt g (g' s) s) (hp : ∀ s ∈ Ioi (4 : ℝ), 0 ≤ g' s)
    (hl : Tendsto g atTop (𝓝 l)) :
    IntegrableOn g' (Ioi 4) ∧ ∫ s in Ioi (4 : ℝ), g' s = l - g 4 :=
  ⟨integrableOn_Ioi_deriv_of_nonneg h₀.continuousWithinAt hd hp hl,
    integral_Ioi_of_hasDerivAt_of_nonneg h₀.continuousWithinAt hd hp hl⟩

/-- The difference of logarithms which is the primitive of a simple fraction in `B`. -/
noncomputable def pair (p r s : ℝ) : ℝ := log (p + r * speed s) - log (p - r * speed s)

theorem pair_pos {p r : ℝ} (h : |r| < p) (hs : 0 < s) :
    0 < p + r * speed s ∧ 0 < p - r * speed s := by
  have h₁ : |r * speed s| < p := by
    rw [abs_mul, abs_of_nonneg (speed_nonneg s)]
    exact (mul_le_of_le_one_right (abs_nonneg r) (speed_lt hs).le).trans_lt h
  have h₂ := abs_lt.mp h₁
  constructor <;> linarith

theorem pair_deriv {p r : ℝ} (h : |r| < p) (hs : 4 < s) : HasDerivAt (pair p r)
    (4 * p * r / ((p ^ 2 - r ^ 2 * speed s ^ 2) * (s * rootW s))) s := by
  obtain ⟨h₁, h₂⟩ := pair_pos h (by linarith : 0 < s)
  have hB := speed_deriv hs
  have h₃ := ((hB.const_mul r).const_add p).log h₁.ne'
  have h₄ := ((hB.const_mul r).const_sub p).log h₂.ne'
  refine (h₃.fun_sub h₄).congr_deriv ?_
  have hw := (rootW_pos hs).ne'
  have h₀ : s ≠ 0 := by linarith
  have e : p ^ 2 - r ^ 2 * speed s ^ 2 = (p + r * speed s) * (p - r * speed s) := by ring
  rw [e]
  have h₁' := h₁.ne'
  have h₂' := h₂.ne'
  field_simp
  ring

theorem pair_cont {p r : ℝ} (h : |r| < p) : ContinuousAt (pair p r) 4 := by
  obtain ⟨h₁, h₂⟩ := pair_pos h (by norm_num : (0 : ℝ) < 4)
  have hB := speed_cont (s := 4) (by norm_num)
  exact ((continuousAt_const.add (continuousAt_const.mul hB)).log h₁.ne').sub
    ((continuousAt_const.sub (continuousAt_const.mul hB)).log h₂.ne')

theorem pair_four (p r : ℝ) : pair p r 4 = 0 := by simp [pair, speed_four]

theorem pair_limit {p r : ℝ} (h : |r| < p) :
    Tendsto (pair p r) atTop (𝓝 (log (p + r) - log (p - r))) := by
  have h₂ := abs_lt.mp h
  have hB := speed_limit.const_mul r
  rw [mul_one] at hB
  exact ((hB.const_add p).log (by linarith)).sub ((hB.const_sub p).log (by linarith))

/-! ### The denominator -/

theorem rootR_sq (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) :
    rootR K L s ^ 2 = s ^ 2 + 2 * s * (K + L) + (K - L) ^ 2 := by
  rw [rootR, sq_sqrt] <;> unfold sumN
  · ring
  · have : (s + K + L) ^ 2 - 4 * K * L = s ^ 2 + 2 * s * (K + L) + (K - L) ^ 2 := by ring
    rw [this]; positivity

theorem denQ_eq (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) :
    denQ K L s = s ^ 2 + 2 * s * (K + L) + (K - L) ^ 2 + s * K * L := by
  rw [denQ, rootR_sq hK hL hs]

theorem denQ_pos (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : 0 < denQ K L s := by
  rw [denQ_eq hK hL hs]; positivity

theorem rootR_ge (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : s ≤ rootR K L s := by
  refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
  rw [rootR_sq hK hL hs]
  have : 0 < 2 * s * (K + L) := by positivity
  nlinarith [sq_nonneg (K - L)]

theorem rootR_lt (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : rootR K L s < sumN K L s := by
  have hn : 0 < sumN K L s := by unfold sumN; positivity
  rw [rootR, sqrt_lt' hn]
  have : 0 < 4 * K * L := by positivity
  linarith

/-- The root `√(1 + 4 / X)`. -/
noncomputable def root (X : ℝ) : ℝ := √(1 + 4 / X)

theorem root_sq {X : ℝ} (h : 0 < X) : root X ^ 2 = 1 + 4 / X := sq_sqrt (by positivity)

theorem root_gt {X : ℝ} (h : 0 < X) : 1 < root X := by
  have : 0 < 4 / X := by positivity
  rw [root, lt_sqrt zero_le_one]
  linarith

theorem loopJ_eq {X : ℝ} (h : 0 < X) :
    loopJ X = 2 * (log (root X + 1) - log (root X - 1)) / (X * root X) := by
  have h₁ := root_gt h
  rw [loopJ, ← log_div (by linarith) (by linarith)]
  rfl

theorem abs_plus {a b : ℝ} (ha : 1 < a) (hb : 1 < b) : |a + b| < a * b + 1 := by
  rw [abs_of_pos (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

theorem abs_minus {a b : ℝ} (ha : 1 < a) (hb : 1 < b) : |a - b| < a * b - 1 := by
  rw [abs_lt]
  constructor <;> nlinarith

/-- The denominator as a product of two quadratic functions of `B`. -/
theorem denQ_factor (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    256 * denQ K L s = s ^ 2 * K ^ 2 * L ^ 2 *
      (((root K * root L + 1) ^ 2 - (root K + root L) ^ 2 * speed s ^ 2) *
        ((root K * root L - 1) ^ 2 - (root K - root L) ^ 2 * speed s ^ 2)) := by
  have h₀ : 0 < s := by linarith
  have e (a b B : ℝ) : ((a * b + 1) ^ 2 - (a + b) ^ 2 * B ^ 2) *
      ((a * b - 1) ^ 2 - (a - b) ^ 2 * B ^ 2) =
        (a ^ 2 * b ^ 2 + 1 - (a ^ 2 + b ^ 2) * B ^ 2) ^ 2 -
          4 * (a ^ 2 * b ^ 2) * (1 - B ^ 2) ^ 2 := by ring
  rw [e, root_sq hK, root_sq hL, speed_sq hs.le, denQ_eq hK hL h₀]
  field_simp
  ring

theorem quad_pos {p r : ℝ} (h : |r| < p) (hs : 0 < s) : 0 < p ^ 2 - r ^ 2 * speed s ^ 2 := by
  obtain ⟨h₁, h₂⟩ := pair_pos h hs
  nlinarith [mul_pos h₁ h₂]

/-- **The integral of `s / (w q)`**, with its integrability. -/
theorem integral_s_div (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => s / (rootW s * denQ K L s)) (Ioi 4) ∧
      ∫ s in Ioi (4 : ℝ), s / (rootW s * denQ K L s) = (loopJ K + loopJ L) / (K + L + 4) := by
  have ha := root_gt hK
  have hb := root_gt hL
  have ea := root_sq hK
  have eb := root_sq hL
  have h₁ := abs_plus ha hb
  have h₂ := abs_minus ha hb
  have fac := fun s (hs : 4 < s) => denQ_factor hK hL hs
  have ja := loopJ_eq hK
  have jb := loopJ_eq hL
  generalize root K = a at *
  generalize root L = b at *
  have hm : 0 < a * b - 1 := by nlinarith
  have hq : 0 < a * b + 1 := by linarith
  have h := primitive (g := fun s => 1 / (K * L * a * b) *
      ((a + b) / (a * b + 1) * pair (a * b + 1) (a + b) s -
        (a - b) / (a * b - 1) * pair (a * b - 1) (a - b) s))
    (g' := fun s => s / (rootW s * denQ K L s))
    (((((pair_cont h₁).const_mul _).sub ((pair_cont h₂).const_mul _))).const_mul _)
    (fun s hs => ?_) (fun s hs => ?_)
    ((((pair_limit h₁).const_mul _).sub ((pair_limit h₂).const_mul _)).const_mul _)
  · refine ⟨h.1, h.2.trans ?_⟩
    have e₁ : a * b + 1 + (a + b) = (a + 1) * (b + 1) := by ring
    have e₂ : a * b + 1 - (a + b) = (a - 1) * (b - 1) := by ring
    have e₃ : a * b - 1 + (a - b) = (a - 1) * (b + 1) := by ring
    have e₄ : a * b - 1 - (a - b) = (a + 1) * (b - 1) := by ring
    have p₁ : a - 1 ≠ 0 := by linarith
    have p₂ : b - 1 ≠ 0 := by linarith
    have p₃ : a + 1 ≠ 0 := by linarith
    have p₄ : b + 1 ≠ 0 := by linarith
    simp only [pair_four, mul_zero, sub_zero]
    rw [e₁, e₂, e₃, e₄, log_mul p₃ p₄, log_mul p₁ p₂, log_mul p₁ p₄, log_mul p₃ p₂, ja, jb]
    have hKa : K * a ^ 2 = K + 4 := by rw [ea]; field_simp
    have hLb : L * b ^ 2 = L + 4 := by rw [eb]; field_simp
    have hd : K * L * ((a * b + 1) * (a * b - 1)) = 4 * (K + L + 4) := by
      linear_combination L * b ^ 2 * hKa + (K + 4) * hLb
    have hd' : K + L + 4 = K * L * ((a * b + 1) * (a * b - 1)) / 4 := by rw [hd]; ring
    have c₁ : L * (b ^ 2 - 1) = 4 := by linear_combination hLb
    have c₂ : K * (a ^ 2 - 1) = 4 := by linear_combination hKa
    rw [hd']
    have q₁ := hm.ne'
    have q₂ := hq.ne'
    have q₃ : a ≠ 0 := by linarith
    have q₄ : b ≠ 0 := by linarith
    generalize log (a + 1) = x
    generalize log (a - 1) = y
    generalize log (b + 1) = z
    generalize log (b - 1) = v
    have k : (a + b) / (a * b + 1) * (x + z - (y + v)) - (a - b) / (a * b - 1) * (y + z - (x + v))
        = (2 * b * (a ^ 2 - 1) * (x - y) + 2 * a * (b ^ 2 - 1) * (z - v)) /
          ((a * b + 1) * (a * b - 1)) := by
      field_simp
      ring
    rw [k]
    have c₁' : b ^ 2 - 1 = 4 / L := by rw [← c₁]; field_simp
    have c₂' : a ^ 2 - 1 = 4 / K := by rw [← c₂]; field_simp
    rw [c₁', c₂']
    field_simp
  · have hs' : 0 < s := by linarith [mem_Ioi.mp hs]
    have d₁ := quad_pos h₁ hs'
    have d₂ := quad_pos h₂ hs'
    have f := fac s hs
    have hw := (rootW_pos hs).ne'
    refine ((((pair_deriv h₁ hs).const_mul _).fun_sub
      ((pair_deriv h₂ hs).const_mul _)).const_mul _).congr_deriv ?_
    have hq' : denQ K L s = s ^ 2 * K ^ 2 * L ^ 2 *
      (((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) *
        ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2)) / 256 := by rw [← f]; ring
    rw [hq']
    have det : (a + b) ^ 2 * ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2) -
        (a - b) ^ 2 * ((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) = 64 * a * b / (K * L) := by
      have : (a + b) ^ 2 * ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2) -
        (a - b) ^ 2 * ((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) =
          4 * a * b * ((a ^ 2 - 1) * (b ^ 2 - 1)) := by ring
      rw [this, ea, eb]; field_simp; ring
    generalize (a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2 = u at *
    generalize (a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2 = v at *
    have k : 1 / (K * L * a * b) * ((a + b) / (a * b + 1) *
        (4 * (a * b + 1) * (a + b) / (u * (s * rootW s))) - (a - b) / (a * b - 1) *
        (4 * (a * b - 1) * (a - b) / (v * (s * rootW s)))) =
        4 * ((a + b) ^ 2 * v - (a - b) ^ 2 * u) / (K * L * a * b * (u * v) * (s * rootW s)) := by
      field_simp
    rw [k, det]
    field_simp
    ring
  · have hs' : 0 < s := by linarith [mem_Ioi.mp hs]
    have := denQ_pos hK hL hs'
    have := rootW_pos hs
    positivity

/-- **The integral of `1 / (w q)`** for `K ≠ L`, with its integrability. -/
theorem integral_one_div (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) :
    IntegrableOn (fun s => 1 / (rootW s * denQ K L s)) (Ioi 4) ∧
      ∫ s in Ioi (4 : ℝ), 1 / (rootW s * denQ K L s) =
        ((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K - L) * (K + L + 4)) := by
  have ha := root_gt hK
  have hb := root_gt hL
  have ea := root_sq hK
  have eb := root_sq hL
  have h₁ := abs_plus ha hb
  have h₂ := abs_minus ha hb
  have fac := fun s (hs : 4 < s) => denQ_factor hK hL hs
  have ja := loopJ_eq hK
  have jb := loopJ_eq hL
  generalize root K = a at *
  generalize root L = b at *
  have hm : 0 < a * b - 1 := by nlinarith
  have hq : 0 < a * b + 1 := by linarith
  have hKa : K * a ^ 2 = K + 4 := by rw [ea]; field_simp
  have hLb : L * b ^ 2 = L + 4 := by rw [eb]; field_simp
  have hs₀ : 0 < a + b := by linarith
  have hab : a - b ≠ 0 := fun h => hKL (by
    have : a = b := by linarith
    subst this
    have h₃ : (K - L) * (a ^ 2 - 1) = 0 := by linear_combination hKa - hLb
    rcases mul_eq_zero.mp h₃ with h₄ | h₄
    · linarith
    · nlinarith)
  have h := primitive (g := fun s => 4 / (K ^ 2 * L ^ 2 * a * b) *
      (1 / ((a * b - 1) * (a - b)) * pair (a * b - 1) (a - b) s -
        1 / ((a * b + 1) * (a + b)) * pair (a * b + 1) (a + b) s))
    (g' := fun s => 1 / (rootW s * denQ K L s))
    (((((pair_cont h₂).const_mul _).sub ((pair_cont h₁).const_mul _))).const_mul _)
    (fun s hs => ?_) (fun s hs => ?_)
    ((((pair_limit h₂).const_mul _).sub ((pair_limit h₁).const_mul _)).const_mul _)
  · refine ⟨h.1, h.2.trans ?_⟩
    have e₁ : a * b + 1 + (a + b) = (a + 1) * (b + 1) := by ring
    have e₂ : a * b + 1 - (a + b) = (a - 1) * (b - 1) := by ring
    have e₃ : a * b - 1 + (a - b) = (a - 1) * (b + 1) := by ring
    have e₄ : a * b - 1 - (a - b) = (a + 1) * (b - 1) := by ring
    have p₁ : a - 1 ≠ 0 := by linarith
    have p₂ : b - 1 ≠ 0 := by linarith
    have p₃ : a + 1 ≠ 0 := by linarith
    have p₄ : b + 1 ≠ 0 := by linarith
    simp only [pair_four, mul_zero, sub_zero]
    rw [e₁, e₂, e₃, e₄, log_mul p₃ p₄, log_mul p₁ p₂, log_mul p₁ p₄, log_mul p₃ p₂, ja, jb]
    have hd' : K + L + 4 = K * L * ((a * b + 1) * (a * b - 1)) / 4 := by
      linear_combination -(L * b ^ 2 * hKa + (K + 4) * hLb) / 4
    have c₁ : L * (b ^ 2 - 1) = 4 := by linear_combination hLb
    have c₂ : K * (a ^ 2 - 1) = 4 := by linear_combination hKa
    have hdiff : K - L = -(K * L * ((a - b) * (a + b))) / 4 := by
      linear_combination (L * c₂ - K * c₁) / 4
    have q₁ := hm.ne'
    have q₂ := hq.ne'
    have q₃ : a ≠ 0 := by linarith
    have q₄ : b ≠ 0 := by linarith
    have q₅ := hs₀.ne'
    generalize log (a + 1) = x
    generalize log (a - 1) = y
    generalize log (b + 1) = z
    generalize log (b - 1) = v
    have k : 1 / ((a * b - 1) * (a - b)) * (y + z - (x + v)) -
        1 / ((a * b + 1) * (a + b)) * (x + z - (y + v)) =
        (-((a * b + 1) * (a + b) + (a * b - 1) * (a - b)) * (x - y) +
          ((a * b + 1) * (a + b) - (a * b - 1) * (a - b)) * (z - v)) /
          ((a * b + 1) * (a * b - 1) * ((a - b) * (a + b))) := by
      field_simp
      ring
    have m₁ : (a * b + 1) * (a + b) + (a * b - 1) * (a - b) = 2 * b * (a ^ 2 + 1) := by ring
    have m₂ : (a * b + 1) * (a + b) - (a * b - 1) * (a - b) = 2 * a * (b ^ 2 + 1) := by ring
    have m₃ : a ^ 2 + 1 = 2 * (K + 2) / K := by rw [ea]; field_simp; ring
    have m₄ : b ^ 2 + 1 = 2 * (L + 2) / L := by rw [eb]; field_simp; ring
    rw [k, m₁, m₂, m₃, m₄, hd', hdiff]
    field_simp
    ring
  · have hs' : 0 < s := by linarith [mem_Ioi.mp hs]
    have d₁ := quad_pos h₁ hs'
    have d₂ := quad_pos h₂ hs'
    have f := fac s hs
    have hw := (rootW_pos hs).ne'
    refine ((((pair_deriv h₂ hs).const_mul _).fun_sub
      ((pair_deriv h₁ hs).const_mul _)).const_mul _).congr_deriv ?_
    have hq' : denQ K L s = s ^ 2 * K ^ 2 * L ^ 2 *
      (((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) *
        ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2)) / 256 := by rw [← f]; ring
    rw [hq']
    have det : ((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) -
        ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2) = 16 * a * b / s := by
      have : ((a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2) -
        ((a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2) = 4 * a * b * (1 - speed s ^ 2) := by ring
      rw [this, speed_sq (le_of_lt hs)]; ring
    generalize (a * b + 1) ^ 2 - (a + b) ^ 2 * speed s ^ 2 = u at *
    generalize (a * b - 1) ^ 2 - (a - b) ^ 2 * speed s ^ 2 = v at *
    have k : 4 / (K ^ 2 * L ^ 2 * a * b) * (1 / ((a * b - 1) * (a - b)) *
        (4 * (a * b - 1) * (a - b) / (v * (s * rootW s))) - 1 / ((a * b + 1) * (a + b)) *
        (4 * (a * b + 1) * (a + b) / (u * (s * rootW s)))) =
        16 * (u - v) / (K ^ 2 * L ^ 2 * a * b * (u * v) * (s * rootW s)) := by
      field_simp
      ring
    rw [k, det]
    field_simp
    ring
  · have hs' : 0 < s := by linarith [mem_Ioi.mp hs]
    have := denQ_pos hK hL hs'
    have := rootW_pos hs
    positivity

end Elem
end QED.FourLoop.DressedLoop.Num
end
